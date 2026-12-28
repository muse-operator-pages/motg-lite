#!/usr/bin/env python3
"""Pure-Python Ed25519 (RFC 8032), standard library only.

MOTG-001 L3 sandbox. No third-party dependency exists in this
environment (no `cryptography`, no PyNaCl), and MOTG must work
offline on user-controlled storage, so signing/verification is
implemented here from RFC 8032 and verified against the RFC 8032
section 7.1 test vectors plus an OpenSSL cross-check (see
tests/test_motg_l3.py and HARDENING-L3-2026-12-28.md).

Scope, deliberately narrow:
- Pure Ed25519 only. No Ed25519ph, no Ed25519ctx, no ML-DSA
  (locks: Ed25519 is the L3 algorithm for v0.1; do not add ML-DSA).
- Sign: 32-byte seed -> 32-byte public key, 64-byte signature.
- Verify is strict / fail-closed, stricter than bare RFC 8032:
  * S must be in [0, L) — malleated S+L signatures are refused.
  * Public key and R encodings must be canonical (y < q), decode
    to a point on the curve, not be the identity, not be small
    order, and lie in the prime-order subgroup ([L]P == identity).
    Honestly generated keys/signatures always satisfy this.
  * Cofactorless equation [S]B == R + [k]A, k = SHA-512(R||A||M).
- A signature proves the holder of the private key signed these
  exact bytes. It does not prove who that holder is in the world,
  and it is not encryption. Private keys never enter a package.

Implementation: extended twisted-Edwards coordinates (a = -1),
iterative double-and-add. Honest limits: pure Python is NOT
constant-time; side-channel resistance is out of scope for this
sandbox and a production signer should use an audited library.
Deterministic RFC 8032 nonces mean signing needs no RNG after
key generation.
"""

from __future__ import annotations

import hashlib

_Q = 2**255 - 19
_L = 2**252 + 27742317777372353535851937790883648493
_D = (-121665 * pow(121666, _Q - 2, _Q)) % _Q
_D2 = (2 * _D) % _Q
_I = pow(2, (_Q - 1) // 4, _Q)


def _xrecover(y: int) -> int:
    xx = (y * y - 1) * pow(_D * y * y + 1, _Q - 2, _Q) % _Q
    x = pow(xx, (_Q + 3) // 8, _Q)
    if (x * x - xx) % _Q != 0:
        x = (x * _I) % _Q
    if (x * x - xx) % _Q != 0:
        raise ValueError("point is not on the curve")
    if x % 2 != 0:
        x = _Q - x
    return x


_BY = (4 * pow(5, _Q - 2, _Q)) % _Q
_BX = _xrecover(_BY)
# Extended coordinates (X, Y, Z, T): x = X/Z, y = Y/Z, T = XY/Z.
_B = (_BX, _BY, 1, _BX * _BY % _Q)
_IDENTITY = (0, 1, 1, 0)


def _add(P, Q):
    X1, Y1, Z1, T1 = P
    X2, Y2, Z2, T2 = Q
    A = (Y1 - X1) * (Y2 - X2) % _Q
    Bv = (Y1 + X1) * (Y2 + X2) % _Q
    C = _D2 * T1 * T2 % _Q
    Dv = 2 * Z1 * Z2 % _Q
    E = (Bv - A) % _Q
    F = (Dv - C) % _Q
    G = (Dv + C) % _Q
    H = (Bv + A) % _Q
    return (E * F % _Q, G * H % _Q, F * G % _Q, E * H % _Q)


def _double(P):
    X1, Y1, Z1, _T1 = P
    A = X1 * X1 % _Q
    Bv = Y1 * Y1 % _Q
    C = 2 * Z1 * Z1 % _Q
    Dv = (-A) % _Q
    E = ((X1 + Y1) * (X1 + Y1) - A - Bv) % _Q
    G = (Dv + Bv) % _Q
    F = (G - C) % _Q
    H = (Dv - Bv) % _Q
    return (E * F % _Q, G * H % _Q, F * G % _Q, E * H % _Q)


def _scalarmult(P, e: int):
    Q = _IDENTITY
    while e > 0:
        if e & 1:
            Q = _add(Q, P)
        P = _double(P)
        e >>= 1
    return Q


def _equal(P, Q) -> bool:
    X1, Y1, Z1, _ = P
    X2, Y2, Z2, _ = Q
    return (X1 * Z2 - X2 * Z1) % _Q == 0 and \
        (Y1 * Z2 - Y2 * Z1) % _Q == 0


def _encode_point(P) -> bytes:
    X, Y, Z, _T = P
    zinv = pow(Z, _Q - 2, _Q)
    x = X * zinv % _Q
    y = Y * zinv % _Q
    bits = [(y >> i) & 1 for i in range(255)] + [x & 1]
    return bytes(
        sum(bits[i * 8 + j] << j for j in range(8)) for i in range(32))


def _decode_point(data: bytes):
    """Strict decode: canonical y, on curve, prime-order subgroup,
    not identity / small order. Raises ValueError on any failure."""
    if len(data) != 32:
        raise ValueError("encoded point must be 32 bytes")
    y = int.from_bytes(data, "little") & ((1 << 255) - 1)
    sign = data[31] >> 7
    if y >= _Q:
        raise ValueError("non-canonical point encoding (y >= q)")
    x = _xrecover(y)  # even x; raises if not on curve
    if x == 0 and sign == 1:
        raise ValueError("invalid point encoding (x = 0 with sign bit)")
    if (x & 1) != sign:
        x = _Q - x
    # On-curve check, explicit (defense in depth over _xrecover).
    if (-x * x + y * y - 1 - _D * x * x * y * y) % _Q != 0:
        raise ValueError("point is not on the curve")
    P = (x, y, 1, x * y % _Q)
    if _equal(P, _IDENTITY):
        raise ValueError("identity point refused")
    if _equal(_scalarmult(P, 8), _IDENTITY):
        raise ValueError("small-order point refused")
    if not _equal(_scalarmult(P, _L), _IDENTITY):
        raise ValueError("point outside prime-order subgroup refused")
    return P


def _clamp(h: bytes) -> int:
    a = int.from_bytes(h[:32], "little")
    a &= (1 << 254) - 8
    a |= 1 << 254
    return a


def public_key_from_seed(seed: bytes) -> bytes:
    if not isinstance(seed, (bytes, bytearray)) or len(seed) != 32:
        raise ValueError("Ed25519 seed must be 32 bytes")
    a = _clamp(hashlib.sha512(bytes(seed)).digest())
    return _encode_point(_scalarmult(_B, a))


def sign(seed: bytes, message: bytes) -> bytes:
    """RFC 8032 deterministic signature. Seed never leaves caller."""
    if not isinstance(seed, (bytes, bytearray)) or len(seed) != 32:
        raise ValueError("Ed25519 seed must be 32 bytes")
    if not isinstance(message, (bytes, bytearray)):
        raise ValueError("message must be bytes")
    message = bytes(message)
    h = hashlib.sha512(bytes(seed)).digest()
    a = _clamp(h)
    public = _encode_point(_scalarmult(_B, a))
    r = int.from_bytes(hashlib.sha512(h[32:] + message).digest(),
                       "little") % _L
    R = _encode_point(_scalarmult(_B, r))
    k = int.from_bytes(
        hashlib.sha512(R + public + message).digest(), "little") % _L
    S = (r + k * a) % _L
    return R + S.to_bytes(32, "little")


def verify(public_key: bytes, message: bytes, signature: bytes) -> bool:
    """Strict verification. Returns True only on a full pass;
    every malformation is False (callers refuse, never partial)."""
    try:
        if not isinstance(public_key, (bytes, bytearray)) or \
                len(public_key) != 32:
            return False
        if not isinstance(signature, (bytes, bytearray)) or \
                len(signature) != 64:
            return False
        if not isinstance(message, (bytes, bytearray)):
            return False
        public_key = bytes(public_key)
        signature = bytes(signature)
        message = bytes(message)
        A = _decode_point(public_key)
        R_enc, S_bytes = signature[:32], signature[32:]
        S = int.from_bytes(S_bytes, "little")
        if S >= _L:
            return False  # malleated / non-canonical S
        R = _decode_point(R_enc)
        k = int.from_bytes(
            hashlib.sha512(R_enc + public_key + message).digest(),
            "little") % _L
        return _equal(_scalarmult(_B, S), _add(R, _scalarmult(A, k)))
    except (ValueError, RecursionError):
        return False
