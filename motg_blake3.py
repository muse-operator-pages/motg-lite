#!/usr/bin/env python3
"""BLAKE3-256 (unkeyed hash mode only), pure Python, stdlib only.

Sandbox implementation for MOTG L2 so the package needs no third-party
dependency and works offline. A hash is not a signature: anyone can
recompute it. Verified against reference test vectors in
tests/test_motg_l2.py (pattern input, lengths 0..102400).

Only the 32-byte unkeyed digest is exposed. No keyed mode, no
derive-key mode, no XOF — MOTG locks BLAKE3-256 and nothing else.
"""

from __future__ import annotations

import struct

_IV = (0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
       0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19)
_MSG_PERMUTATION = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
_MASK = 0xFFFFFFFF
_CHUNK_START = 1 << 0
_CHUNK_END = 1 << 1
_PARENT = 1 << 2
_ROOT = 1 << 3
_BLOCK_LEN = 64
_CHUNK_LEN = 1024


def _rotr(x: int, n: int) -> int:
    return ((x >> n) | (x << (32 - n))) & _MASK


def _g(state, a, b, c, d, mx, my):
    state[a] = (state[a] + state[b] + mx) & _MASK
    state[d] = _rotr(state[d] ^ state[a], 16)
    state[c] = (state[c] + state[d]) & _MASK
    state[b] = _rotr(state[b] ^ state[c], 12)
    state[a] = (state[a] + state[b] + my) & _MASK
    state[d] = _rotr(state[d] ^ state[a], 8)
    state[c] = (state[c] + state[d]) & _MASK
    state[b] = _rotr(state[b] ^ state[c], 7)


def _round_fn(state, m):
    _g(state, 0, 4, 8, 12, m[0], m[1])
    _g(state, 1, 5, 9, 13, m[2], m[3])
    _g(state, 2, 6, 10, 14, m[4], m[5])
    _g(state, 3, 7, 11, 15, m[6], m[7])
    _g(state, 0, 5, 10, 15, m[8], m[9])
    _g(state, 1, 6, 11, 12, m[10], m[11])
    _g(state, 2, 7, 8, 13, m[12], m[13])
    _g(state, 3, 4, 9, 14, m[14], m[15])


def _permute(m):
    return [m[i] for i in _MSG_PERMUTATION]


def _compress(cv, block: bytes, counter: int, block_len: int, flags: int):
    m = list(struct.unpack("<16I", block))
    state = list(cv) + list(_IV[:4]) + [counter & _MASK,
                                        (counter >> 32) & _MASK,
                                        block_len, flags]
    _round_fn(state, m)
    for _ in range(6):
        m = _permute(m)
        _round_fn(state, m)
    return [(state[i] ^ state[i + 8]) & _MASK for i in range(8)] + \
           [(state[i + 8] ^ cv[i]) & _MASK for i in range(8)]


class _Output:
    def __init__(self, cv, block, counter, block_len, flags):
        self.cv, self.block = cv, block
        self.counter, self.block_len, self.flags = counter, block_len, flags

    def chaining_value(self):
        return _compress(self.cv, self.block, self.counter,
                         self.block_len, self.flags)[:8]

    def root_bytes(self, n: int) -> bytes:
        out = b""
        counter = 0
        while len(out) < n:
            words = _compress(self.cv, self.block, counter,
                              self.block_len, self.flags | _ROOT)
            out += struct.pack("<16I", *words)
            counter += 1
        return out[:n]


class _Chunk:
    def __init__(self, counter: int):
        self.cv = list(_IV)
        self.counter = counter
        self.buf = b""
        self.blocks = 0

    def __len__(self):
        return self.blocks * _BLOCK_LEN + len(self.buf)

    def update(self, data: bytes):
        while data:
            if len(self.buf) == _BLOCK_LEN:
                flags = _CHUNK_START if self.blocks == 0 else 0
                self.cv = _compress(self.cv, self.buf, self.counter,
                                    _BLOCK_LEN, flags)[:8]
                self.blocks += 1
                self.buf = b""
            want = _BLOCK_LEN - len(self.buf)
            self.buf += data[:want]
            data = data[want:]

    def output(self) -> _Output:
        flags = (_CHUNK_START if self.blocks == 0 else 0) | _CHUNK_END
        block = self.buf + b"\x00" * (_BLOCK_LEN - len(self.buf))
        return _Output(self.cv, block, self.counter, len(self.buf), flags)


def _parent_output(left_cv, right_cv) -> _Output:
    block = struct.pack("<8I", *left_cv) + struct.pack("<8I", *right_cv)
    return _Output(list(_IV), block, 0, _BLOCK_LEN, _PARENT)


def blake3_256(data: bytes) -> bytes:
    """Return the 32-byte unkeyed BLAKE3 digest of data."""
    if not isinstance(data, (bytes, bytearray)):
        raise TypeError("bytes required")
    data = bytes(data)
    chunk = _Chunk(0)
    cv_stack: list = []
    offset = 0
    while offset < len(data):
        if len(chunk) == _CHUNK_LEN:
            cv = chunk.output().chaining_value()
            total_chunks = chunk.counter + 1
            while total_chunks & 1 == 0:
                cv = _parent_output(cv_stack.pop(), cv).chaining_value()
                total_chunks >>= 1
            cv_stack.append(cv)
            chunk = _Chunk(chunk.counter + 1)
        want = _CHUNK_LEN - len(chunk)
        chunk.update(data[offset:offset + want])
        offset += want
    output = chunk.output()
    while cv_stack:
        output = _parent_output(cv_stack.pop(), output.chaining_value())
    return output.root_bytes(32)


def blake3_256_hex(data: bytes) -> str:
    return blake3_256(data).hex()
