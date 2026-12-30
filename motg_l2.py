#!/usr/bin/env python3
"""Memory on the Go (MOTG-001) — L2 Integrity, sandbox v0.1 proposed.

L2 = L1 plus tamper detection. The L1 package is carried unchanged
inside an envelope; the manifest names its exact canonical bytes with
unkeyed BLAKE3-256 (package hash + per-record hashes). Spec:
MOTG-001-L2.md. L1 spec (MOTG-001-L1.md) is frozen and untouched;
this module imports the L1 reader/writer rather than redefining it.

Claims discipline (locks):
- "Intact" is allowed only after BLAKE3-256 over the inner package's
  canonical bytes (and each record's canonical bytes) matches the
  manifest. Then the holder may also claim "readable" (L1 rules
  accepted the inner package). Never authentic, never confidential.
- A hash is not a signature. BLAKE3 here is unkeyed: anyone who can
  edit the file can recompute the manifest. "Intact" therefore means
  intact *against this manifest*; it detects tampering only for a
  holder who already holds the package hash (or manifest) from a
  trusted source. summary() prints package_blake3 for that compare.
- declared_level is the writer's statement, not a result. This L2
  reader also reads L1 files (additive capability in the higher
  reader) but claims only "readable" for them. It refuses
  declared_level 3/4 outright — a lower reader must refuse a higher
  file, never ignore protection and re-save plaintext.
- The L1 reader refuses this envelope (level 2 / unknown keys), so
  history's protection cannot be stripped by an L1 tool.
- No boolean signed/verified/encrypted/trusted fields anywhere.
- L2 is plaintext, readable by anyone who has the drive. That is the
  level, not a defect. No keys, signatures, nonces, or ciphertext.

Proposed sandbox. Not published, not frozen, not a product claim.
Standard library only, no network code.
"""

from __future__ import annotations

import argparse
import copy
import json
import os
import re
import stat
import sys

import motg
from motg import MotgRefusal, _refuse
from motg_blake3 import blake3_256_hex

DECLARED_LEVEL = 2
ALGORITHM = "blake3-256"
# Inner package stays capped at L1's 5 MiB; the manifest adds at most
# ~140 bytes per record x 10,000 records, so 8 MiB bounds the envelope.
MAX_L2_BYTES = 8 * 1024 * 1024

_HEX64_RE = re.compile(r"^[0-9a-f]{64}\Z")
_ENVELOPE_KEYS = {"declared_level", "format", "integrity", "motg", "package"}
_INTEGRITY_KEYS = {"algorithm", "manifest"}
_MANIFEST_REQUIRED = {"package_blake3", "package_bytes", "records"}
_MANIFEST_OPTIONAL = {"previous_package_blake3"}
_MANIFEST_RECORD_KEYS = {"blake3", "record_id"}


def _canonical_json_bytes(obj) -> bytes:
    """Canonical JSON Encoding v1 bytes for any JSON value."""
    try:
        text = json.dumps(obj, ensure_ascii=False, sort_keys=True, indent=2,
                          separators=(",", ": "), allow_nan=False)
        return (text + "\n").encode("utf-8")
    except (RecursionError, UnicodeEncodeError, ValueError) as exc:
        _refuse(f"not canonical-encodable ({type(exc).__name__})")


def _record_canonical_bytes(record) -> bytes:
    return _canonical_json_bytes(record)


def _parse_timestamp(value, path: str):
    """Exact ordering key for an RFC 3339 UTC Z timestamp (writer
    claim, but its ordering across appends must still cohere).
    OP-D-20261228-31: full fractional precision, never truncated
    to microseconds — 100 ns backwards still orders backwards.
    Keys are only compared with each other, never used as dates."""
    return motg._timestamp_key(value, path)


def build_manifest(pkg: dict, previous_package_blake3: str | None = None) -> dict:
    if previous_package_blake3 is not None:
        _check_hex64(previous_package_blake3, "previous_package_blake3")
    inner = motg.canonical_bytes(pkg)  # validates L1 rules + 5 MiB cap
    package_hash = blake3_256_hex(inner)
    if previous_package_blake3 == package_hash:
        _refuse("previous_package_blake3: self-link — a version cannot "
                "have grown from itself")
    manifest = {
        "package_blake3": package_hash,
        "package_bytes": len(inner),
        "records": [
            {"blake3": blake3_256_hex(_record_canonical_bytes(r)),
             "record_id": r["record_id"]}
            for r in pkg["records"]
        ],
    }
    if previous_package_blake3 is not None:
        manifest["previous_package_blake3"] = previous_package_blake3
    return manifest


def seal_package(pkg: dict,
                 previous_package_blake3: str | None = None) -> dict:
    """Wrap a valid L1 package dict in an L2 envelope (dict form)."""
    return {
        "declared_level": DECLARED_LEVEL,
        "format": motg.FORMAT,
        "integrity": {
            "algorithm": ALGORITHM,
            "manifest": build_manifest(pkg, previous_package_blake3),
        },
        "motg": motg.MOTG,
        "package": copy.deepcopy(pkg),
    }


def envelope_bytes(env: dict) -> bytes:
    validate_envelope(env)
    data = _canonical_json_bytes(env)
    if len(data) > MAX_L2_BYTES:
        _refuse(f"envelope: over 8 MiB limit ({len(data)} bytes)")
    return data


def _check_hex64(value, path: str) -> None:
    if not isinstance(value, str) or not _HEX64_RE.match(value):
        _refuse(f"{path}: must be lowercase hex-64 (BLAKE3-256)")


def validate_envelope(env) -> dict:
    """Structural + manifest verification. Refuses, never repairs.

    On success the holder may claim readable + intact (against this
    manifest). Any mismatch means no claim at all: fail closed.
    """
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
        _refuse(f"envelope.declared_level: {level} refused by L2 reader "
                "(higher files are never partially read or re-saved)")

    integrity = env["integrity"]
    motg._exact_keys(integrity, _INTEGRITY_KEYS, set(), "integrity")
    if integrity["algorithm"] != ALGORITHM:
        _refuse(f'integrity.algorithm: must be "{ALGORITHM}" '
                "(the one locked L2 hash; no algorithm agility)")
    manifest = integrity["manifest"]
    motg._exact_keys(manifest, _MANIFEST_REQUIRED, _MANIFEST_OPTIONAL,
                     "integrity.manifest")
    _check_hex64(manifest["package_blake3"], "manifest.package_blake3")
    if "previous_package_blake3" in manifest:
        _check_hex64(manifest["previous_package_blake3"],
                     "manifest.previous_package_blake3")
        if manifest["previous_package_blake3"] == manifest["package_blake3"]:
            _refuse("manifest.previous_package_blake3: self-link — a "
                    "version cannot have grown from itself")
    if isinstance(manifest["package_bytes"], bool) or \
            not isinstance(manifest["package_bytes"], int) or \
            manifest["package_bytes"] < 0 or \
            manifest["package_bytes"] > motg.MAX_PACKAGE_BYTES:
        _refuse("manifest.package_bytes: must be an integer within "
                "the 5 MiB inner-package limit")
    if not isinstance(manifest["records"], list):
        _refuse("manifest.records: must be an array")
    if len(manifest["records"]) > motg.MAX_RECORDS:
        _refuse("manifest.records: over the 10,000 record limit")

    pkg = env["package"]
    # Cheap structural checks before any hashing (pure-Python BLAKE3
    # is seconds per MiB; a malformed manifest must refuse fast, not
    # after hashing the whole package). Inner package must pass every
    # frozen L1 structural rule first.
    motg._validate_structural(pkg)
    entries = manifest["records"]
    if len(entries) != len(pkg["records"]):
        _refuse("manifest.records: count does not match package records")
    for i, (entry, record) in enumerate(zip(entries, pkg["records"])):
        motg._exact_keys(entry, _MANIFEST_RECORD_KEYS, set(),
                         f"manifest.records[{i}]")
        _check_hex64(entry["blake3"], f"manifest.records[{i}].blake3")
        if not isinstance(entry["record_id"], str) or \
                entry["record_id"] != record["record_id"]:
            _refuse(f"manifest.records[{i}].record_id: out of order or "
                    "does not match package record — refusing")

    # motg.canonical_bytes gives the exact bytes the manifest must name.
    inner = motg.canonical_bytes(pkg)
    if manifest["package_bytes"] != len(inner):
        _refuse("manifest.package_bytes: does not match inner package "
                "canonical bytes — not intact, refusing")
    if blake3_256_hex(inner) != manifest["package_blake3"]:
        _refuse("manifest.package_blake3: BLAKE3-256 mismatch — "
                "package bytes changed since sealing, not intact, refusing")
    for i, (entry, record) in enumerate(zip(entries, pkg["records"])):
        if blake3_256_hex(_record_canonical_bytes(record)) != entry["blake3"]:
            _refuse(f"manifest.records[{i}]: record bytes changed since "
                    "sealing — not intact, refusing")
    return env


def parse_envelope(data: bytes) -> dict:
    """Parse stored envelope bytes. Non-canonical bytes refused."""
    if not isinstance(data, (bytes, bytearray)):
        _refuse("envelope bytes required")
    data = bytes(data)
    if len(data) > MAX_L2_BYTES:
        _refuse(f"envelope: over 8 MiB limit ({len(data)} bytes)")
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
    # Canonical stored form first (cheap): a non-canonical file
    # refuses before any BLAKE3 work is spent on it.
    if _canonical_json_bytes(env) != data:
        _refuse("envelope: not in Canonical JSON Encoding v1 stored form")
    validate_envelope(env)
    return env


def read_any(path) -> tuple[dict, bytes, int]:
    """L2 reader: accepts L2 envelopes and L1 packages (additive).

    Returns (object, raw_bytes, level). L1 files get no integrity
    claim. Declared levels 3/4 (and anything else) are refused.
    """
    data = motg._read_bounded(path, MAX_L2_BYTES, "package")
    # Peek at declared_level without trusting it: it only routes the
    # file to the right strict reader, which then decides.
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
        pkg = motg.parse_package(data)  # full frozen L1 rules, 5 MiB cap
        return pkg, data, 1
    if level == 2:
        return parse_envelope(data), data, 2
    _refuse(f"package.declared_level: {level} refused by L2 reader "
            "(a lower reader must refuse a higher file)")


def summary(obj: dict, level: int) -> dict:
    if isinstance(level, bool) or not isinstance(level, int) or \
            level not in (1, 2):
        _refuse(f"summary: level {level!r} refused by L2 reader "
                "(no claim is earned for a higher file here)")
    if level == 1:
        return motg.summary(obj)  # readable only, not intact
    validate_envelope(obj)
    pkg = obj["package"]
    manifest = obj["integrity"]["manifest"]
    out = {
        "motg": obj["motg"],
        "format": obj["format"],
        "declared_level": 2,
        "package_id": pkg["package_id"],
        "records": len(pkg["records"]),
        "current_records": len(motg.current_records(pkg)),
        "claim": ["readable", "intact"],
        "not_claimed": ["authentic", "confidential"],
        "package_blake3": manifest["package_blake3"],
        "intact_against": "manifest in this file; compare "
                          "package_blake3 with a trusted copy to detect "
                          "a re-sealed edit (hash is unkeyed)",
    }
    if "previous_package_blake3" in manifest:
        # Expose the append link so the holder can compare it with
        # the trusted prior package hash; hidden, it proved nothing.
        out["previous_package_blake3"] = \
            manifest["previous_package_blake3"]
        out["intact_against"] += "; compare previous_package_blake3 "
        out["intact_against"] += "with the trusted prior package hash"
    return out


def append_records(env: dict, new_records,
                   updated_at: str | None = None) -> dict:
    """Append via L1 history rule, re-seal, link previous package hash."""
    validate_envelope(env)
    if not isinstance(new_records, (list, tuple)) or not new_records:
        _refuse("append: at least one new record is required "
                "(a zero-record re-seal is not growth)")
    old_hash = env["integrity"]["manifest"]["package_blake3"]
    new_pkg = motg.append_records(env["package"], list(new_records),
                                  updated_at=updated_at)
    if _parse_timestamp(new_pkg["updated_at"], "package.updated_at") < \
            _parse_timestamp(env["package"]["updated_at"],
                             "package.updated_at"):
        _refuse("append: updated_at moves backwards — refusing")
    return seal_package(new_pkg, previous_package_blake3=old_hash)


def write_new_file(path, data: bytes) -> str:
    """Create a new file O_EXCL, 0600, fsync, readback-compare.

    Refuses symlinks and any existing path. This is the write for
    explicit new-file acts (seal --out, extract-l1 --out): a file
    that appears after a caller's existence check is never
    overwritten unseen (no check-then-save race)."""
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
    if motg._read_bounded(path, MAX_L2_BYTES, "written file") != data:
        _refuse("write: destination bytes do not match bytes written")
    return "written"


def save_envelope(path, env: dict, create_only: bool = False) -> str:
    """Write under history rule. Symlink destinations refused; new
    files 0600 (plaintext) created O_EXCL, existing mode kept;
    identical = no-op; growth must be append-only, strictly more
    records, updated_at not backwards, and link the previous hash.
    create_only refuses any existing destination (seal --out)."""
    data = envelope_bytes(env)
    path = motg._check_path(path, "save")
    # OP-D-20261229-17: same save lock as L1 -- check and
    # replace are atomic against a concurrent save; the loser
    # refuses instead of acking a lost append.
    with motg._save_lock(path):
        if path.is_symlink():
            _refuse("save: destination is a symlink; refusing to write through it")
        if create_only:
            return write_new_file(path, data)
        if not path.exists():
            return write_new_file(path, data)
        old_obj, old_data, old_level = read_any(path)
        if old_data == data:
            return "no-op"
        if old_level != 2:
            _refuse("save: existing file is L1; sealing it is the "
                    "explicit `seal` act, not an overwrite")
        motg._check_append_only(old_obj["package"], env["package"])
        if len(env["package"]["records"]) <= len(old_obj["package"]["records"]):
            _refuse("save: no record growth — a metadata-only re-seal "
                    "does not overwrite history")
        if _parse_timestamp(env["package"]["updated_at"],
                            "package.updated_at") < \
                _parse_timestamp(old_obj["package"]["updated_at"],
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
    """Byte-for-byte copy of an L1 or L2 file; refuse overwrite of
    different bytes and symlinked destinations (as L1 transfer)."""
    dest = motg._check_path(dest, "transfer")
    obj, data, level = read_any(src)
    if dest.is_symlink():
        _refuse("transfer: destination is a symlink; refusing")
    if dest.is_dir() or not dest.name.endswith(".motg.json"):
        dest.mkdir(parents=True, exist_ok=True)
        dest = dest / motg._check_path(src, "transfer").name
        if dest.is_symlink():
            _refuse("transfer: destination is a symlink; refusing")
    if dest.exists():
        if motg._read_bounded(dest, MAX_L2_BYTES, "transfer destination") == data:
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
    if motg._read_bounded(dest, MAX_L2_BYTES, "transfer destination") != data:
        _refuse("transfer: destination bytes do not match source bytes")
    return "written"


def extract_l1(env: dict) -> bytes:
    """Explicit downgrade: inner L1 canonical bytes. The result may
    claim readable only; integrity protection is left behind, so this
    is a named act, never a silent save."""
    validate_envelope(env)
    return motg.canonical_bytes(env["package"])


# ------------------------------------------------------------------------ CLI

def main(argv=None) -> int:
    parser = argparse.ArgumentParser(prog="motg_l2", description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)

    p = sub.add_parser("seal", help="seal an L1 package into an L2 envelope")
    p.add_argument("file")
    p.add_argument("--out", required=True)

    p = sub.add_parser("validate", help="accept/refuse L1 or L2 file")
    p.add_argument("file")

    p = sub.add_parser("summary", help="claims the file has earned")
    p.add_argument("file")

    p = sub.add_parser("append", help="append records to an L2 envelope")
    p.add_argument("file")
    p.add_argument("--records", required=True)
    p.add_argument("--updated-at")

    p = sub.add_parser("transfer", help="copy byte-for-byte to dest")
    p.add_argument("src")
    p.add_argument("dest")

    p = sub.add_parser("extract-l1",
                       help="explicit downgrade to inner L1 bytes")
    p.add_argument("file")
    p.add_argument("--out", required=True)

    args = parser.parse_args(argv)
    try:
        if args.cmd == "seal":
            pkg, _ = motg.read_package(args.file)
            print(save_envelope(args.out, seal_package(pkg),
                                create_only=True))
        elif args.cmd in ("validate", "summary"):
            obj, _, level = read_any(args.file)
            print(json.dumps(summary(obj, level),
                             indent=2 if args.cmd == "summary" else None,
                             sort_keys=True))
        elif args.cmd == "append":
            obj, _, level = read_any(args.file)
            if level != 2:
                _refuse("append: file is L1; seal it first (explicit act)")
            new_env = append_records(
                obj, motg._load_records_file(args.records),
                updated_at=args.updated_at)
            print(save_envelope(args.file, new_env))
        elif args.cmd == "transfer":
            print(transfer(args.src, args.dest))
        elif args.cmd == "extract-l1":
            obj, _, level = read_any(args.file)
            if level != 2:
                _refuse("extract-l1: file is already L1")
            print("warning: extracted L1 claims readable only; "
                  "integrity protection left behind", file=sys.stderr)
            print(write_new_file(args.out, extract_l1(obj)))
    except MotgRefusal as exc:
        print(f"REFUSED: {exc}", file=sys.stderr)
        return 3
    except OSError as exc:
        print(f"REFUSED: {exc}", file=sys.stderr)
        return 3
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
