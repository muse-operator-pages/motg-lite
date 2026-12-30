#!/usr/bin/env python3
"""Memory on the Go (MOTG-001) — L3 Authenticity, sandbox v0.1 proposed.

L3 = L2 plus Ed25519 authenticity. The L2 envelope (inner L1
package + BLAKE3 manifest) is carried unchanged and an
`authenticity` block is added: algorithm, public key, optional
signer label, signature. Spec: MOTG-001-L3.md. L1 is frozen and
L2 is proposed; neither is redefined here — this module imports
their readers/validators. L4 (XChaCha20-Poly1305 confidentiality)
stays named and unbuilt, per Dan's Dec 28, 2026 order; publish is
held.

Signed range (exact): domain prefix
b"MOTG-001 L3 Ed25519 signed range v1\\n" followed by the Canonical
JSON Encoding v1 bytes of the envelope object with only
authenticity.signature removed. The public key and signer label
are inside the signed range, so swapping either invalidates the
signature. The signature itself is the only unsigned field.

Claims discipline (locks):
- "Authentic" is allowed only after Ed25519 verification of that
  signed range succeeds, on top of readable (L1 rules) and intact
  (BLAKE3 manifest). Then claim = readable + intact + authentic.
  Never confidential at L3: L3 is plaintext, readable by anyone
  who has the drive. That is the level, not a defect.
- Authentic means: the holder of the private key matching the
  public_key in this file signed these exact bytes. It does NOT
  prove who that holder is in the world. Identifiable authority
  exists only for a holder who already holds that public key from
  a trusted source; summary() prints the full public_key and its
  BLAKE3 fingerprint for that comparison. signer_label is inside
  the signed range but is still a self-asserted label.
- declared_level is the writer's statement, not a result. This L3
  reader also reads L1 (readable only) and L2 (readable + intact)
  files — additive capability in the higher reader — and refuses
  declared_level 4 (and anything else) outright. L1 and L2
  readers refuse L3 envelopes, so protection cannot be stripped
  by ignoring the signature and re-saving.
- No boolean signed/verified/encrypted/trusted fields anywhere.
- Private keys NEVER enter the package: no field for them exists,
  extra keys are refused, and key files live separately (0600,
  symlink-refused, group/world-readable key files refused).
- Ed25519 only. No ML-DSA in v0.1, no algorithm agility:
  authenticity.algorithm must be exactly "ed25519".

Proposed sandbox. Not published, not frozen, not a product claim.
Standard library only, no network code. Ed25519 is the pure-Python
RFC 8032 implementation in motg_ed25519.py (not constant-time;
see its honest limits).
"""

from __future__ import annotations

import argparse
import base64
import copy
import re
import json
import os
import re
import secrets
import stat
import sys

import motg
import motg_l2
from motg import MotgRefusal, _refuse
from motg_blake3 import blake3_256_hex
from motg_ed25519 import public_key_from_seed, sign as _ed_sign
from motg_ed25519 import verify as _ed_verify

DECLARED_LEVEL = 3
ALGORITHM = "ed25519"
DOMAIN = b"MOTG-001 L3 Ed25519 signed range v1\n"
MAX_L3_BYTES = motg_l2.MAX_L2_BYTES + 64 * 1024
MAX_SIGNER_LABEL = 128

_HEX64_RE = re.compile(r"^[0-9a-f]{64}\Z")
_HEX128_RE = re.compile(r"^[0-9a-f]{128}\Z")
_ENVELOPE_KEYS = {"authenticity", "declared_level", "format",
                  "integrity", "motg", "package"}
_AUTH_REQUIRED = {"algorithm", "public_key", "signature"}
_AUTH_OPTIONAL = {"signer_label"}


# ------------------------------------------------------------------- keys
# Private seed files are separate from packages, always. Format is
# exactly 64 lowercase hex chars + one LF. Nothing else is accepted.

def _check_key_bytes(value, what: str) -> bytes:
    """OP-D-20261228-34: wrong-typed/short key material is a
    MotgRefusal at the library boundary, never a bare
    ValueError/TypeError from the Ed25519 primitive, and never
    silently coerced (bytes(32) is not a public key)."""
    if not isinstance(value, (bytes, bytearray)) or len(value) != 32:
        _refuse(f"{what}: must be 32 bytes")
    return bytes(value)


def generate_seed() -> bytes:
    return secrets.token_bytes(32)


def write_key_file(path, seed: bytes) -> str:
    """Create a private seed file O_EXCL 0600; never overwrite,
    never follow a symlink. Returns the public key hex."""
    seed = _check_key_bytes(seed, "key: seed")
    path = motg._check_path(path, "key")
    if path.is_symlink():
        _refuse("key: destination is a symlink; refusing")
    data = (bytes(seed).hex() + "\n").encode("ascii")
    try:
        fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    except FileExistsError:
        _refuse(f"key: {str(path)!r} already exists; refusing to "
                "overwrite a private key")
    try:
        with os.fdopen(fd, "wb") as fh:
            fh.write(data)
            fh.flush()
            os.fsync(fh.fileno())
    except BaseException:
        try:
            path.unlink()
        except OSError:
            pass
        raise
    motg._fsync_dir(path.parent)
    return public_key_from_seed(bytes(seed)).hex()


def load_seed(path) -> bytes:
    """Load a private seed file, fail closed: symlink refused,
    regular file only, bounded, group/world access refused,
    exact hex64+LF form only."""
    path = motg._check_path(path, "key")
    if path.is_symlink():
        _refuse("key: key file is a symlink; refusing")
    try:
        st = path.stat()
    except OSError as exc:
        _refuse(f"key: cannot read key file ({exc.strerror or exc})")
    if not stat.S_ISREG(st.st_mode):
        _refuse("key: key file is not a regular file")
    if stat.S_IMODE(st.st_mode) & 0o077:
        _refuse("key: key file is group/world accessible; "
                "chmod 600 it first — refusing to use it")
    raw = motg._read_bounded(path, 256, "key file")
    try:
        text = raw.decode("ascii")
    except UnicodeDecodeError:
        _refuse("key: key file is not ASCII hex")
    if not re.fullmatch(r"[0-9a-f]{64}\n", text):
        _refuse("key: key file must be exactly 64 lowercase hex "
                "chars + newline (the MOTG seed format)")
    return bytes.fromhex(text[:64])


def public_key_hex(seed: bytes) -> str:
    return public_key_from_seed(_check_key_bytes(seed, "seed")).hex()


def fingerprint(public_key: bytes) -> str:
    """BLAKE3-256 of the raw public key bytes, full hex-64. A
    comparison aid for a trusted copy, not an identity claim."""
    return blake3_256_hex(_check_key_bytes(public_key, "public_key"))


# ---------------------------------------------------------------- envelope

def _write_new_file(path, data: bytes) -> str:
    """Create O_EXCL 0600 + fsync + readback-compare (L3 bound).
    Same posture as motg_l2.write_new_file, whose readback cap is
    the L2 limit and would refuse a maximal L3 envelope."""
    path = motg._check_path(path, "write")
    if path.is_symlink():
        _refuse("write: destination is a symlink; refusing")
    try:
        fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    except FileExistsError:
        _refuse(f"write: {str(path)!r} already exists")
    try:
        with os.fdopen(fd, "wb") as fh:
            fh.write(data)
            fh.flush()
            os.fsync(fh.fileno())
    except BaseException:
        try:
            path.unlink()
        except OSError:
            pass
        raise
    motg._fsync_dir(path.parent)
    if motg._read_bounded(path, MAX_L3_BYTES, "written file") != data:
        _refuse("write: destination bytes do not match bytes written")
    return "written"



def _signed_range_bytes(env: dict) -> bytes:
    """Domain prefix + canonical bytes of the envelope minus only
    authenticity.signature. Public key / label are signed."""
    unsigned = copy.deepcopy(env)
    unsigned["authenticity"].pop("signature", None)
    return DOMAIN + motg_l2._canonical_json_bytes(unsigned)




def _check_signer_label(value) -> None:
    # OP-D-20261228-29/32: a label is a human name, never key
    # material; seed-shaped hex and control/format characters
    # (Cc incl. C1, Cf incl. bidi) are refused at validation too,
    # so a foreign signer cannot embed a seed here and have this
    # reader call it authentic. OP-D-20261228-59: the same screen
    # (motg._check_label) now guards owner_label at L1, so both
    # labels share one rule; separator-split seed shape included.
    motg._check_label(value, "authenticity.signer_label")


def _carries_seed(text: str, seed: bytes) -> bool:
    """OP-D-20261228-57: does text carry this seed in a readily
    recoverable encoding? Contiguous hex was already refused;
    separator-split hex (dashes/spaces/colons/newlines between
    groups) and base64 (standard/urlsafe, padded or not, split
    by separators) signed and read back authentic. Detection
    squashes the text to each encoding's alphabet before
    searching, so separators anywhere cannot hide the seed.
    Also: base64 of the seed's hex form, and the raw seed bytes
    as latin-1 code points in text. Squashing concatenates
    unrelated characters too, so a chance 43+/64-char exact
    match is negligible — and fail-closed is the right side.
    Named limit: a seed deliberately split across separate
    fields is not detected by this screen."""
    seed_hex = seed.hex()
    if seed_hex in re.sub(r"[^0-9a-f]", "", text.lower()):
        return True
    squashed_b64 = re.sub(r"[^A-Za-z0-9+/=_-]", "", text)
    for raw in (seed, seed_hex.encode("ascii")):
        for encoded in (base64.b64encode(raw),
                        base64.urlsafe_b64encode(raw)):
            form = encoded.decode("ascii")
            if form in squashed_b64 or \
                    form.rstrip("=") in squashed_b64:
                return True
    if "".join(chr(b) for b in seed) in text:
        return True
    # Seed as one big integer (decimal) in content.data.
    return str(int.from_bytes(seed, "big")) in text or \
        str(int.from_bytes(seed, "little")) in text


def _carries_seed_int_list(value, seed: bytes) -> bool:
    """OP-D-20261229-03: does any list in the structure carry
    this seed as a list of byte-valued integers (the JSON form
    of list(seed))? The string screen cannot see it: canonical
    bytes render [157, 97, ...], no hex/base64 form appears,
    yet the seed is trivially extractable. Walk iteratively
    (adversarial nesting must refuse, never crash); in every
    list, take its integer elements in order (booleans are not
    byte values) and refuse if the seed bytes -- or reversed,
    the other readily recoverable order -- appear as a
    contiguous run. That covers the exact int-list, nested
    int-lists, and a seed run embedded in a longer list.
    Named limit (unchanged): a seed split across separate
    fields/lists is not detected by this screen."""
    forward = list(seed)
    reverse = forward[::-1]
    stack = [value]
    while stack:
        value = stack.pop()
        if isinstance(value, dict):
            stack.extend(value.values())
        elif isinstance(value, list):
            ints = [v for v in value
                    if isinstance(v, int)
                    and not isinstance(v, bool)]
            for run in (forward, reverse):
                for i in range(len(ints) - len(run) + 1):
                    if ints[i:i + len(run)] == run:
                        return True
            stack.extend(value)
    return False


def _all_strings(value) -> list:
    """Every string (keys and values) in a JSON structure,
    iteratively. Seed screening runs over the decoded strings,
    not only canonical bytes: canonical JSON escapes a newline
    separator as backslash-n, and the 'n' would break a squashed
    base64 search that the decoded value does not."""
    out, stack = [], [value]
    while stack:
        value = stack.pop()
        if isinstance(value, str):
            out.append(value)
        elif isinstance(value, dict):
            stack.extend(value.keys())
            stack.extend(value.values())
        elif isinstance(value, list):
            stack.extend(value)
    return out


def sign_package(pkg: dict, seed: bytes,
                 signer_label: str | None = None,
                 previous_package_blake3: str | None = None) -> dict:
    """Seal an L1 package dict at L2, then sign it at L3."""
    l2 = motg_l2.seal_package(pkg, previous_package_blake3)
    return sign_envelope(l2, seed, signer_label=signer_label)


def sign_envelope(l2_env: dict, seed: bytes,
                  signer_label: str | None = None) -> dict:
    """Add the authenticity block to a valid L2 envelope and sign.
    The signer does not add the seed; if the package content already
    carries this seed (hex, either case), signing is refused.
    OP-D-20261228-29: signer_label is screened the same way,
    including separator-split hex, before it is added."""
    motg_l2.validate_envelope(l2_env)
    if signer_label is not None:
        _check_signer_label(signer_label)
    seed = _check_key_bytes(seed, "seed")
    # OP-D-20261228-57: contiguous, separator-split, and base64
    # forms of the seed anywhere in the package (owner_label
    # included — it is inside the canonical bytes) or in the
    # signer label refuse signing; L3 is plaintext, so a carried
    # seed would be published to every reader as "authentic".
    carried = motg_l2._canonical_json_bytes(l2_env).decode("utf-8") \
        + "\n" + "\n".join(_all_strings(l2_env))
    if _carries_seed(carried, seed):
        _refuse("package content carries the signing seed; "
                "remove it — L3 is plaintext")
    # OP-D-20261229-03: the seed as a JSON int-list (nested or
    # embedded) is invisible to the string screen; refuse it
    # structurally, anywhere in the envelope being signed.
    if _carries_seed_int_list(l2_env, seed):
        _refuse("package content carries the signing seed as "
                "an integer list; remove it — L3 is plaintext")
    if signer_label is not None and _carries_seed(signer_label, seed):
        _refuse("authenticity.signer_label carries the "
                "signing seed; a label is not key material "
                "— L3 is plaintext")
    public = public_key_from_seed(seed)
    env = {
        "authenticity": {
            "algorithm": ALGORITHM,
            "public_key": public.hex(),
            "signature": "0" * 128,  # replaced below; not signed
        },
        "declared_level": DECLARED_LEVEL,
        "format": motg.FORMAT,
        "integrity": copy.deepcopy(l2_env["integrity"]),
        "motg": motg.MOTG,
        "package": copy.deepcopy(l2_env["package"]),
    }
    if signer_label is not None:
        env["authenticity"]["signer_label"] = signer_label
    env["authenticity"]["signature"] = \
        _ed_sign(seed, _signed_range_bytes(env)).hex()
    validate_envelope(env)
    return env


def envelope_bytes(env: dict) -> bytes:
    validate_envelope(env)
    data = motg_l2._canonical_json_bytes(env)
    if len(data) > MAX_L3_BYTES:
        _refuse(f"envelope: over L3 limit ({len(data)} bytes)")
    return data


def validate_envelope(env) -> dict:
    """Structural + manifest + signature verification, in that
    order (cheap refusals before hashing, hashing before the
    signature check). On success: readable + intact + authentic.
    Any failure: no claim at all. Refuses, never repairs."""
    motg._check_no_floats_nulls(env, "envelope")
    motg._exact_keys(env, _ENVELOPE_KEYS, set(), "envelope")
    if env["motg"] != motg.MOTG:
        _refuse('envelope.motg: must be "MOTG-001"')
    if env["format"] != motg.FORMAT or isinstance(env["format"], bool):
        _refuse("envelope.format: must be 1")
    level = env["declared_level"]
    if isinstance(level, bool) or not isinstance(level, int):
        _refuse("envelope.declared_level: must be an integer")
    if level != DECLARED_LEVEL:
        _refuse(f"envelope.declared_level: {level} refused by L3 "
                "reader (higher files are never partially read "
                "or re-saved)")

    auth = env["authenticity"]
    motg._exact_keys(auth, _AUTH_REQUIRED, _AUTH_OPTIONAL, "authenticity")
    if auth["algorithm"] != ALGORITHM:
        _refuse(f'authenticity.algorithm: must be "{ALGORITHM}" '
                "(the one locked L3 algorithm; no ML-DSA, no agility)")
    if not isinstance(auth["public_key"], str) or \
            not _HEX64_RE.match(auth["public_key"]):
        _refuse("authenticity.public_key: must be lowercase hex-64 "
                "(32-byte Ed25519 public key)")
    if not isinstance(auth["signature"], str) or \
            not _HEX128_RE.match(auth["signature"]):
        _refuse("authenticity.signature: must be lowercase hex-128 "
                "(64-byte Ed25519 signature)")
    if "signer_label" in auth:
        _check_signer_label(auth["signer_label"])

    # Readable + intact: the unchanged L2 envelope view must pass
    # every L2 rule (inner L1 package, BLAKE3 manifest).
    l2_view = {
        "declared_level": 2,
        "format": env["format"],
        "integrity": env["integrity"],
        "motg": env["motg"],
        "package": env["package"],
    }
    motg_l2.validate_envelope(l2_view)

    public = bytes.fromhex(auth["public_key"])
    signature = bytes.fromhex(auth["signature"])
    if not _ed_verify(public, _signed_range_bytes(env), signature):
        _refuse("authenticity.signature: Ed25519 verification "
                "failed — not authentic, refusing")
    return env


def parse_envelope(data: bytes) -> dict:
    """Parse stored envelope bytes. Non-canonical bytes refused
    before any hashing or signature work."""
    if not isinstance(data, (bytes, bytearray)):
        _refuse("envelope bytes required")
    data = bytes(data)
    if len(data) > MAX_L3_BYTES:
        _refuse(f"envelope: over L3 limit ({len(data)} bytes)")
    if data.startswith(b"\xef\xbb\xbf"):
        _refuse("envelope: BOM is not canonical")
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        _refuse("envelope: not valid UTF-8")
    try:
        env = json.loads(
            text,
            object_pairs_hook=motg._no_duplicate_keys,
            parse_constant=lambda c: _refuse(f"envelope: {c} is not allowed"),
        )
    except MotgRefusal:
        raise
    except RecursionError:
        _refuse("envelope: nesting too deep to read safely")
    except (json.JSONDecodeError, ValueError) as exc:
        _refuse(f"envelope: invalid JSON ({exc})")
    if motg_l2._canonical_json_bytes(env) != data:
        _refuse("envelope: not in Canonical JSON Encoding v1 stored form")
    validate_envelope(env)
    return env


def read_any(path) -> tuple[dict, bytes, int]:
    """L3 reader: accepts L3, L2, and L1 files (additive).
    Returns (object, raw_bytes, level). Declared level 4 (and
    anything else) is refused — a lower reader must refuse a
    higher file, never ignore protection and re-save."""
    data = motg._read_bounded(path, MAX_L3_BYTES, "package")
    try:
        probe = json.loads(data.decode("utf-8"),
                           object_pairs_hook=motg._no_duplicate_keys)
    except Exception:
        _refuse("package: invalid JSON or duplicate keys")
    if not isinstance(probe, dict):
        _refuse("package: must be a JSON object")
    level = probe.get("declared_level")
    if isinstance(level, bool) or not isinstance(level, int):
        _refuse("package.declared_level: must be an integer")
    if level == 1:
        return motg.parse_package(data), data, 1
    if level == 2:
        return motg_l2.parse_envelope(data), data, 2
    if level == 3:
        return parse_envelope(data), data, 3
    _refuse(f"package.declared_level: {level} refused by L3 reader "
            "(a lower reader must refuse a higher file; L4 is "
            "named and unbuilt)")


def summary(obj: dict, level: int) -> dict:
    if isinstance(level, bool) or not isinstance(level, int) or \
            level not in (1, 2, 3):
        _refuse(f"summary: level {level!r} refused by L3 reader "
                "(no claim is earned for a higher file here)")
    if level == 1:
        return motg.summary(obj)  # readable only
    if level == 2:
        return motg_l2.summary(obj, 2)  # readable + intact
    validate_envelope(obj)
    pkg = obj["package"]
    manifest = obj["integrity"]["manifest"]
    auth = obj["authenticity"]
    public = bytes.fromhex(auth["public_key"])
    out = {
        "motg": obj["motg"],
        "format": obj["format"],
        "declared_level": 3,
        "package_id": pkg["package_id"],
        "records": len(pkg["records"]),
        "current_records": len(motg.current_records(pkg)),
        "claim": ["readable", "intact", "authentic"],
        "not_claimed": ["confidential"],
        "package_blake3": manifest["package_blake3"],
        "public_key": auth["public_key"],
        "public_key_fingerprint_blake3": fingerprint(public),
        "authentic_against": "Ed25519 signature verified under "
                             "public_key in this file; compare "
                             "public_key (or its fingerprint) with "
                             "a trusted copy — a re-signed edit "
                             "under a different key also verifies, "
                             "under that key",
    }
    if "signer_label" in auth:
        out["signer_label"] = auth["signer_label"]
        out["authentic_against"] += "; signer_label is signed but "
        out["authentic_against"] += "self-asserted"
    if "previous_package_blake3" in manifest:
        out["previous_package_blake3"] = \
            manifest["previous_package_blake3"]
    return out


def append_records(env: dict, new_records, seed: bytes,
                   updated_at: str | None = None) -> dict:
    """Append via L1/L2 history rules, re-seal, re-sign. The seed
    must match the envelope's public key: a different signer
    cannot silently continue someone else's signed history."""
    validate_envelope(env)
    seed = _check_key_bytes(seed, "seed")
    if public_key_from_seed(seed).hex() != \
            env["authenticity"]["public_key"]:
        _refuse("append: key does not match envelope public_key — "
                "a different signer cannot continue this history")
    l2_view = {
        "declared_level": 2,
        "format": env["format"],
        "integrity": env["integrity"],
        "motg": env["motg"],
        "package": env["package"],
    }
    new_l2 = motg_l2.append_records(l2_view, new_records,
                                    updated_at=updated_at)
    return sign_envelope(new_l2, seed,
                         signer_label=env["authenticity"].get("signer_label"))


def save_envelope(path, env: dict, create_only: bool = False) -> str:
    """Write under history rule. Symlink destinations refused; new
    files 0600 created O_EXCL; identical = no-op; growth must be
    append-only, strictly more records, updated_at not backwards,
    previous-hash linked, and signed by the SAME public key as the
    existing file (signer change over history is refused).
    create_only refuses any existing destination (seal --out)."""
    data = envelope_bytes(env)
    path = motg._check_path(path, "save")
    # OP-D-20261229-17: same save lock as L1/L2 -- check and
    # replace are atomic against a concurrent save; the loser
    # refuses instead of acking a lost append.
    with motg._save_lock(path):
        if path.is_symlink():
            _refuse("save: destination is a symlink; refusing to write through it")
        if create_only or not path.exists():
            return _write_new_file(path, data)
        old_obj, old_data, old_level = read_any(path)
        if old_data == data:
            return "no-op"
        if old_level != 3:
            _refuse(f"save: existing file is L{old_level}; signing it "
                    "is the explicit `seal` act, not an overwrite")
        if env["authenticity"]["public_key"] != \
                old_obj["authenticity"]["public_key"]:
            _refuse("save: signer public_key differs from existing "
                    "file — signer change over signed history refused")
        motg._check_append_only(old_obj["package"], env["package"])
        if len(env["package"]["records"]) <= len(old_obj["package"]["records"]):
            _refuse("save: no record growth — a metadata-only re-sign "
                    "does not overwrite history")
        if motg_l2._parse_timestamp(env["package"]["updated_at"],
                                    "package.updated_at") < \
                motg_l2._parse_timestamp(old_obj["package"]["updated_at"],
                                         "package.updated_at"):
            _refuse("save: updated_at moves backwards — refusing")
        prev = env["integrity"]["manifest"].get("previous_package_blake3")
        if prev != old_obj["integrity"]["manifest"]["package_blake3"]:
            _refuse("save: previous_package_blake3 does not link the "
                    "existing package hash — conflict, refusing")
        mode = stat.S_IMODE(path.stat().st_mode)
        motg._atomic_write(path, data, mode)
        return "written"


def transfer(src, dest) -> str:
    """Byte-for-byte copy of an L1/L2/L3 file; refuse overwrite of
    different bytes and symlinked destinations (as L1/L2)."""
    dest = motg._check_path(dest, "transfer")
    _obj, data, _level = read_any(src)
    if dest.is_symlink():
        _refuse("transfer: destination is a symlink; refusing")
    if dest.is_dir() or not dest.name.endswith(".motg.json"):
        dest.mkdir(parents=True, exist_ok=True)
        dest = dest / motg._check_path(src, "transfer").name
        if dest.is_symlink():
            _refuse("transfer: destination is a symlink; refusing")
    if dest.exists():
        if motg._read_bounded(dest, MAX_L3_BYTES,
                              "transfer destination") == data:
            return "no-op"
        _refuse(f"transfer: {str(dest)!r} already exists with different bytes")
    dest.parent.mkdir(parents=True, exist_ok=True)
    fd = os.open(dest, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    try:
        with os.fdopen(fd, "wb") as fh:
            fh.write(data)
            fh.flush()
            os.fsync(fh.fileno())
    except BaseException:
        try:
            dest.unlink()
        except OSError:
            pass
        raise
    motg._fsync_dir(dest.parent)
    if motg._read_bounded(dest, MAX_L3_BYTES,
                          "transfer destination") != data:
        _refuse("transfer: destination bytes do not match source bytes")
    return "written"


def extract_l2(env: dict) -> bytes:
    """Explicit downgrade: the L2 envelope bytes. The result may
    claim readable + intact only; authenticity is left behind, so
    this is a named act, never a silent save."""
    validate_envelope(env)
    l2_view = {
        "declared_level": 2,
        "format": env["format"],
        "integrity": env["integrity"],
        "motg": env["motg"],
        "package": env["package"],
    }
    return motg_l2.envelope_bytes(l2_view)


def extract_l1(env: dict) -> bytes:
    """Explicit downgrade: inner L1 canonical bytes, readable only."""
    validate_envelope(env)
    return motg.canonical_bytes(env["package"])


# ------------------------------------------------------------------------ CLI

def main(argv=None) -> int:
    parser = argparse.ArgumentParser(prog="motg_l3", description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)

    p = sub.add_parser("keygen", help="create a private seed file (0600)")
    p.add_argument("--out", required=True)

    p = sub.add_parser("pubkey", help="print public key for a seed file")
    p.add_argument("--key", required=True)

    p = sub.add_parser("seal", help="sign an L1 or L2 file into L3")
    p.add_argument("file")
    p.add_argument("--key", required=True)
    p.add_argument("--out", required=True)
    p.add_argument("--signer-label")

    p = sub.add_parser("validate", help="accept/refuse L1, L2, or L3 file")
    p.add_argument("file")

    p = sub.add_parser("summary", help="claims the file has earned")
    p.add_argument("file")

    p = sub.add_parser("append", help="append records to an L3 envelope")
    p.add_argument("file")
    p.add_argument("--records", required=True)
    p.add_argument("--key", required=True)
    p.add_argument("--updated-at")

    p = sub.add_parser("transfer", help="copy byte-for-byte to dest")
    p.add_argument("src")
    p.add_argument("dest")

    p = sub.add_parser("extract-l2",
                       help="explicit downgrade to L2 envelope bytes")
    p.add_argument("file")
    p.add_argument("--out", required=True)

    p = sub.add_parser("extract-l1",
                       help="explicit downgrade to inner L1 bytes")
    p.add_argument("file")
    p.add_argument("--out", required=True)

    args = parser.parse_args(argv)
    try:
        if args.cmd == "keygen":
            public_hex = write_key_file(args.out, generate_seed())
            print(json.dumps({
                "public_key": public_hex,
                "public_key_fingerprint_blake3":
                    fingerprint(bytes.fromhex(public_hex)),
                "warning": "private seed file is the signing "
                           "authority; keep it secret, backed up, "
                           "and never inside a package",
            }, indent=2, sort_keys=True))
        elif args.cmd == "pubkey":
            public_hex = public_key_hex(load_seed(args.key))
            print(json.dumps({
                "public_key": public_hex,
                "public_key_fingerprint_blake3":
                    fingerprint(bytes.fromhex(public_hex)),
            }, indent=2, sort_keys=True))
        elif args.cmd == "seal":
            seed = load_seed(args.key)
            obj, _data, level = read_any(args.file)
            if level == 3:
                _refuse("seal: file is already L3")
            if level == 1:
                env = sign_package(obj, seed,
                                   signer_label=args.signer_label)
            else:
                env = sign_envelope(obj, seed,
                                    signer_label=args.signer_label)
            print(save_envelope(args.out, env, create_only=True))
        elif args.cmd in ("validate", "summary"):
            obj, _, level = read_any(args.file)
            print(json.dumps(summary(obj, level),
                             indent=2 if args.cmd == "summary" else None,
                             sort_keys=True))
        elif args.cmd == "append":
            obj, _, level = read_any(args.file)
            if level != 3:
                _refuse("append: file is not L3; seal it first "
                        "(explicit act)")
            new_env = append_records(
                obj, motg._load_records_file(args.records),
                load_seed(args.key), updated_at=args.updated_at)
            print(save_envelope(args.file, new_env))
        elif args.cmd == "transfer":
            print(transfer(args.src, args.dest))
        elif args.cmd in ("extract-l2", "extract-l1"):
            obj, _, level = read_any(args.file)
            if level != 3:
                _refuse(f"{args.cmd}: file is not L3")
            dropped = "authenticity" if args.cmd == "extract-l2" \
                else "authenticity and integrity"
            print(f"warning: extracted file drops {dropped} "
                  "protection", file=sys.stderr)
            data = extract_l2(obj) if args.cmd == "extract-l2" \
                else extract_l1(obj)
            print(_write_new_file(args.out, data))
    except MotgRefusal as exc:
        print(f"REFUSED: {exc}", file=sys.stderr)
        return 3
    except OSError as exc:
        print(f"REFUSED: {exc}", file=sys.stderr)
        return 3
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
