#!/usr/bin/env python3
"""Memory on the Go (MOTG-001) — L1 Portable package, sandbox v0.1.

Reconciled to the Dec 28, 2026 locks. L1 ONLY: one UTF-8 file,
``name.motg.json``, Canonical JSON Encoding v1, no account, no network,
no model, no second file.

Claims discipline (locks):
- ``declared_level`` is the writer's statement of construction, not a
  result. This L1 reader accepts only ``declared_level == 1``; a higher
  file is refused, never partially read or re-saved (a lower reader that
  ignored a signature would strip history's protection).
- "Readable" is allowed only after these L1 rules accept the file.
  Intact (L2, BLAKE3-256), Authentic (L3, Ed25519), and Confidential
  (L4, XChaCha20-Poly1305 — the one locked AEAD; AES-256-GCM is a
  possible later named profile, not v0.1) are NOT claimed here and no
  field may say signed/verified/encrypted/trusted as a boolean.
- L1 is plaintext: readable by anyone who has the drive. That is the
  level, not a defect. No hashes, signatures, public keys, nonces,
  ciphertext, private/encryption keys, or cloud account ids in the file.

History: existing records' canonical bytes never change. A change is a
new record appended at the end (array order is append order), normally
``supersedes``-ing the old one, which stays. Saving over an existing
package is allowed only when every previous record is still present
byte-identical with new records only at the end; same ``package_id``
with different old-record bytes is a conflict — refuse, do not merge,
do not repair. Importing identical bytes twice is a no-op.

Proposed sandbox. Not published, not a product claim. Standard library
only, no network code, no cryptographic code.
"""

from __future__ import annotations

import argparse
import contextlib
import copy
import json
import os
import re
import stat
import tempfile
import sys
import time
import unicodedata
import uuid
from datetime import datetime, timezone
from pathlib import Path

MOTG = "MOTG-001"
FORMAT = 1
DECLARED_LEVEL = 1

MAX_PACKAGE_BYTES = 5 * 1024 * 1024          # 5 MiB
MAX_RECORDS = 10_000
MAX_TEXT_BYTES = 64 * 1024                   # 64 KiB of content.text (UTF-8)

REGISTERED_KINDS = {"fact", "preference", "decision", "episode", "note", "correction"}

_UUID4_RE = re.compile(
    r"^[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}\Z")
_KIND_RE = re.compile(r"^[a-z][a-z0-9_]{0,31}\Z")
_TS_RE = re.compile(
    r"^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(\.[0-9]+)?Z\Z")

_TOP_REQUIRED = {"created_at", "declared_level", "format", "motg",
                 "package_id", "records", "updated_at"}
_TOP_OPTIONAL = {"owner_label"}
_RECORD_REQUIRED = {"content", "kind", "provenance", "record_id", "recorded_at"}
_RECORD_OPTIONAL = {"supersedes"}
_CONTENT_REQUIRED = {"text"}
_CONTENT_OPTIONAL = {"data"}
_PROVENANCE_REQUIRED = {"by"}
_PROVENANCE_OPTIONAL = {"label", "provider"}

# No field may say these as a boolean (locks). Checked recursively,
# including inside content.data. OP-D-20261229-12: the key match is
# case-insensitive (casefold) -- {"Verified": true} is the same
# forbidden claim as {"verified": true}, in any nesting.
_FORBIDDEN_BOOL_KEYS = {"signed", "verified", "encrypted", "trusted"}


class MotgRefusal(ValueError):
    """Fail-closed refusal: the package is not readable / not writable."""


def _refuse(msg: str) -> None:
    raise MotgRefusal(msg)


# ---------------------------------------------------------------- validation

def _check_no_floats_nulls(value, path: str) -> None:
    """Canonical v1: integers only, no floats, no nulls. Absent is absent.

    Iterative (explicit stack): adversarial nesting in content.data must
    refuse cleanly, never crash the reader with RecursionError.
    """
    stack = [(value, path)]
    while stack:
        value, path = stack.pop()
        if value is None:
            _refuse(f"{path}: null is not allowed (absent means absent)")
        if isinstance(value, bool):
            continue
        if isinstance(value, float):
            _refuse(f"{path}: floats are not allowed (integers only)")
        if isinstance(value, dict):
            for k, v in value.items():
                if not isinstance(k, str):
                    _refuse(f"{path}: object keys must be strings")
                try:
                    k.encode("utf-8")
                except UnicodeEncodeError:
                    _refuse(f"{path}: object key is not encodable as UTF-8")
                if k.casefold() in _FORBIDDEN_BOOL_KEYS and isinstance(v, bool):
                    _refuse(f"{path}.{k}: boolean claim fields are forbidden")
                stack.append((v, f"{path}.{k}"))
        elif isinstance(value, list):
            for i, v in enumerate(value):
                stack.append((v, f"{path}[{i}]"))
        elif isinstance(value, (str, int)):
            if isinstance(value, str):
                try:
                    value.encode("utf-8")
                except UnicodeEncodeError:
                    _refuse(f"{path}: string is not encodable as UTF-8")
        else:
            _refuse(f"{path}: unsupported type {type(value).__name__}")


def _exact_keys(obj, required: set, optional: set, path: str) -> None:
    if not isinstance(obj, dict):
        _refuse(f"{path}: must be an object")
    keys = set(obj)
    missing = required - keys
    extra = keys - required - optional
    if missing:
        _refuse(f"{path}: missing keys {sorted(missing)}")
    if extra:
        _refuse(f"{path}: unknown keys {sorted(extra)}")


def _check_timestamp(value, path: str) -> None:
    if not isinstance(value, str) or not _TS_RE.match(value):
        _refuse(f"{path}: must be RFC 3339 UTC with Z")
    body = value[:-1]
    if "." in body:  # RFC 3339 allows any fractional digits; strptime 1-6
        head, frac = body.split(".", 1)
        body = head + "." + frac[:6]
    fmt = "%Y-%m-%dT%H:%M:%S.%f" if "." in body else "%Y-%m-%dT%H:%M:%S"
    try:
        datetime.strptime(body, fmt)
    except ValueError:
        _refuse(f"{path}: not a real date/time")


def _timestamp_key(value, path: str):
    """Exact ordering key for an RFC 3339 UTC Z timestamp.

    OP-D-20261228-31: fractional seconds are compared at full
    precision, never truncated to microseconds — a 100 ns step
    backwards (.0000001 -> .0000000) must still order backwards.
    The trimmed fraction compares lexicographically as a decimal
    fraction (first differing digit decides; a trimmed prefix is
    smaller because the longer form's extra digits are not all
    zero), so arbitrary fractional digits stay exact."""
    _check_timestamp(value, path)
    body = value[:-1]
    head, dot, frac = body.partition(".")
    second = datetime.strptime(head, "%Y-%m-%dT%H:%M:%S")
    return (second, frac.rstrip("0") if dot else "")


def _check_path(value, what: str) -> Path:
    """OP-D-20261228-34: a wrong-typed path is a MotgRefusal,
    never a TypeError crash from Path()/os.open()."""
    if isinstance(value, (str, bytes, os.PathLike)):
        try:
            return Path(os.fsdecode(value))
        except (TypeError, ValueError):
            pass
    _refuse(f"{what}: path must be a string or path-like")


def _check_records_arg(value, what: str, allow_empty: bool) -> list:
    """OP-D-20261228-34: records arguments are a list/tuple of
    record objects; anything else refuses, never TypeErrors."""
    if not isinstance(value, (list, tuple)):
        _refuse(f"{what}: records must be a list of record objects")
    if not allow_empty and not value:
        _refuse(f"{what}: at least one new record is required "
                "(a zero-record append is not growth)")
    return list(value)


def _check_uuid4(value, path: str) -> None:
    if not isinstance(value, str) or not _UUID4_RE.match(value):
        _refuse(f"{path}: must be a lowercase UUID version-4 string")


def _check_string(value, path: str) -> None:
    if not isinstance(value, str):
        _refuse(f"{path}: must be a string")


MAX_LABEL = 128
_HEX_RUN_RE = re.compile(r"[0-9a-fA-F]{64,}")


def _check_label(value, path: str) -> None:
    """OP-D-20261228-59: a human label (owner_label here,
    signer_label at L3, and OP-D-20261229-04 provenance
    by/label/provider) is never key material and never carries
    text-hiding characters. Refuse empty/overlong labels,
    control/format characters (Cc covers C0/DEL/C1 incl. U+0085
    NEL; Cf covers bidi controls U+202E/U+2066-U+2069/U+200E/
    U+200F/U+061C; Zl/Zp are line/paragraph separators), and
    seed-shaped hex: a 64+ hex run, or a label made only of hex
    digits and separators carrying 64+ hex digits (separator-
    split seed shape). Screening at L1 validation means no
    level (readable/intact/authentic) is earned with such a
    label, whoever signed it."""
    if not isinstance(value, str) or not value or \
            len(value) > MAX_LABEL or \
            any(unicodedata.category(c) in ("Cc", "Cf", "Zl", "Zp")
                for c in value) or _HEX_RUN_RE.search(value):
        _refuse(f"{path}: must be a non-empty string of at most "
                f"{MAX_LABEL} chars, no control/format "
                "characters, and never seed-shaped hex (a label "
                "is not key material)")
    squashed = re.sub(r"[^0-9a-fA-F]", "", value)
    if len(squashed) >= 64 and \
            re.fullmatch(r"[0-9a-fA-F][0-9a-fA-F .:_-]*", value):
        _refuse(f"{path}: separator-split seed-shaped hex "
                "refused (a label is not key material)")


def validate_record(record, path: str = "record") -> None:
    _exact_keys(record, _RECORD_REQUIRED, _RECORD_OPTIONAL, path)
    _check_uuid4(record["record_id"], f"{path}.record_id")
    _check_timestamp(record["recorded_at"], f"{path}.recorded_at")
    kind = record["kind"]
    if not isinstance(kind, str) or not _KIND_RE.match(kind):
        _refuse(f"{path}.kind: must match [a-z][a-z0-9_]{{0,31}}")
    # Unknown kinds are carried; the reader shows content.text. Only the
    # shape is enforced here, not membership in REGISTERED_KINDS.
    if "supersedes" in record:
        _check_uuid4(record["supersedes"], f"{path}.supersedes")
    if kind == "correction" and "supersedes" not in record:
        _refuse(f"{path}: a correction must supersede something")

    content = record["content"]
    _exact_keys(content, _CONTENT_REQUIRED, _CONTENT_OPTIONAL, f"{path}.content")
    _check_string(content["text"], f"{path}.content.text")
    if len(content["text"].encode("utf-8")) > MAX_TEXT_BYTES:
        _refuse(f"{path}.content.text: over 64 KiB limit")
    if "data" in content and not isinstance(content["data"], dict):
        _refuse(f"{path}.content.data: must be a JSON object")

    prov = record["provenance"]
    _exact_keys(prov, _PROVENANCE_REQUIRED, _PROVENANCE_OPTIONAL,
                f"{path}.provenance")
    # OP-D-20261229-04: provenance by/label/provider are human
    # labels, screened exactly like owner_label (non-empty,
    # <=128 chars, no control/format/bidi, never seed-shaped
    # hex). Screening here, at L1 validation, means no level
    # (readable/intact/authentic) is earned with a bidi or
    # seed-shaped provenance field, whoever signed it; the
    # signer refuses it too because signing validates first.
    # provenance.provider may name a vendor; never fetched, and
    # an unknown provider must not make the file unreadable --
    # so no allow-list, only the label screen.
    _check_label(prov["by"], f"{path}.provenance.by")
    for opt in ("label", "provider"):
        if opt in prov:
            _check_label(prov[opt], f"{path}.provenance.{opt}")


def _validate_structural(pkg) -> dict:
    _check_no_floats_nulls(pkg, "package")
    _exact_keys(pkg, _TOP_REQUIRED, _TOP_OPTIONAL, "package")
    if pkg["motg"] != MOTG:
        _refuse('package.motg: must be "MOTG-001"')
    if pkg["format"] != FORMAT or isinstance(pkg["format"], bool):
        _refuse("package.format: must be 1")
    level = pkg["declared_level"]
    if isinstance(level, bool) or not isinstance(level, int):
        _refuse("package.declared_level: must be an integer")
    if level != DECLARED_LEVEL:
        # A lower reader must refuse a higher file. Also refuse level < 1.
        _refuse(f"package.declared_level: {level} refused by L1 reader "
                "(only 1 is readable here; higher files are never "
                "partially read or re-saved)")
    _check_uuid4(pkg["package_id"], "package.package_id")
    if _timestamp_key(pkg["updated_at"], "package.updated_at") < \
            _timestamp_key(pkg["created_at"], "package.created_at"):
        # OP-D-20261228-30: writer claims, but they must cohere —
        # a package cannot have been updated before it was created.
        _refuse("package.updated_at: earlier than created_at — "
                "refusing (timestamps must cohere)")
    if "owner_label" in pkg:
        _check_label(pkg["owner_label"], "package.owner_label")

    records = pkg["records"]
    if not isinstance(records, list):
        _refuse("package.records: must be an array")
    if len(records) > MAX_RECORDS:
        _refuse(f"package.records: over {MAX_RECORDS} record limit")

    # OP-D-20261228-58: record chronology is bound to the package
    # chronology. Writer claims must cohere: every recorded_at
    # lies within [created_at, updated_at] and recorded_at never
    # moves backwards in array (append) order — a 2026 package
    # carrying 2020-then-2019 records is not readable at any
    # level. Full fractional precision via _timestamp_key.
    created_key = _timestamp_key(pkg["created_at"],
                                 "package.created_at")
    updated_key = _timestamp_key(pkg["updated_at"],
                                 "package.updated_at")
    seen: dict[str, int] = {}
    prev_recorded_key = None
    for i, record in enumerate(records):
        validate_record(record, f"records[{i}]")
        recorded_key = _timestamp_key(record["recorded_at"],
                                      f"records[{i}].recorded_at")
        if recorded_key < created_key:
            _refuse(f"records[{i}].recorded_at: earlier than "
                    "package created_at — refusing (record "
                    "chronology must cohere)")
        if recorded_key > updated_key:
            _refuse(f"records[{i}].recorded_at: later than "
                    "package updated_at — refusing (record "
                    "chronology must cohere)")
        if prev_recorded_key is not None and \
                recorded_key < prev_recorded_key:
            _refuse(f"records[{i}].recorded_at: earlier than "
                    "the previous record — refusing (array order "
                    "is append order; chronology never moves "
                    "backwards)")
        prev_recorded_key = recorded_key
        rid = record["record_id"]
        if rid in seen:
            _refuse(f"records[{i}]: duplicate record_id {rid}")
        if "supersedes" in record:
            target = record["supersedes"]
            if target not in seen:
                # Missing target, forward reference, self-reference, and
                # cycles all land here: supersedes must name an *earlier*
                # record in the same file.
                _refuse(f"records[{i}].supersedes: {target} is not an "
                        "earlier record in this package")
        seen[rid] = i
    return pkg


def validate_package(pkg) -> dict:
    """Structural validation plus canonical-encodability.

    A package that validates but cannot be encoded (adversarial nesting
    depth, over-digit-limit integers) must never be called readable,
    so encodability is part of acceptance. Refuses, never crashes.
    """
    _validate_structural(pkg)
    try:
        json.dumps(pkg, ensure_ascii=False, sort_keys=True, indent=2,
                   separators=(",", ": "), allow_nan=False)
    except (RecursionError, UnicodeEncodeError, ValueError) as exc:
        _refuse(f"package: not canonical-encodable ({type(exc).__name__})")
    return pkg

# ------------------------------------------------------------------ canonical

def canonical_bytes(pkg) -> bytes:
    """Canonical JSON Encoding v1 bytes for a structurally valid package.

    Keys sorted by Unicode code point (Python str order), arrays keep
    their order, two-space indent, LF only, no BOM, exactly one trailing
    newline, controls escaped, solidus not escaped, non-ASCII as UTF-8.
    """
    _validate_structural(pkg)
    try:
        text = json.dumps(pkg, ensure_ascii=False, sort_keys=True, indent=2,
                          separators=(",", ": "), allow_nan=False)
        data = (text + "\n").encode("utf-8")
    except (RecursionError, UnicodeEncodeError, ValueError) as exc:
        # Deep nesting / unencodable / over-digit-limit integers refuse
        # closed; the reader never crashes on adversarial input.
        _refuse(f"package: not canonical-encodable ({type(exc).__name__})")
    if len(data) > MAX_PACKAGE_BYTES:
        _refuse(f"package: over 5 MiB limit ({len(data)} bytes)")
    return data


def _no_duplicate_keys(pairs):
    obj = {}
    for k, v in pairs:
        if k in obj:
            _refuse(f"duplicate JSON key {k!r}")
        obj[k] = v
    return obj


def parse_package(data: bytes) -> dict:
    """Parse stored bytes. Fail closed: non-canonical bytes are refused,
    never normalized back into the same package. No partial import."""
    if not isinstance(data, (bytes, bytearray)):
        _refuse("package bytes required")
    data = bytes(data)
    if len(data) > MAX_PACKAGE_BYTES:
        _refuse(f"package: over 5 MiB limit ({len(data)} bytes)")
    if data.startswith(b"\xef\xbb\xbf"):
        _refuse("package: BOM is not canonical")
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        _refuse("package: not valid UTF-8")
    try:
        pkg = json.loads(
            text,
            object_pairs_hook=_no_duplicate_keys,
            parse_constant=lambda c: _refuse(f"package: {c} is not allowed"),
        )
    except MotgRefusal:
        raise
    except RecursionError:
        _refuse("package: nesting too deep to read safely")
    except (json.JSONDecodeError, ValueError) as exc:
        _refuse(f"package: invalid JSON ({exc})")
    validate_package(pkg)
    if canonical_bytes(pkg) != data:
        _refuse("package: not in Canonical JSON Encoding v1 stored form "
                "(readers reject non-canonical files; normalization, if "
                "it ever exists, writes a new package_id explicitly)")
    return pkg


def _read_bounded(path, limit: int, what: str) -> bytes:
    """Read a regular file, at most limit+1 bytes.

    Refuses FIFOs/devices/directories before reading (a FIFO would hang
    the reader) and never loads an unbounded file into memory.
    """
    path = _check_path(path, what)
    fd = os.open(path, os.O_RDONLY | getattr(os, "O_NONBLOCK", 0))
    try:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            _refuse(f"{what}: not a regular file")
        chunks, total = [], 0
        while total <= limit:
            chunk = os.read(fd, min(1024 * 1024, limit + 1 - total))
            if not chunk:
                break
            chunks.append(chunk)
            total += len(chunk)
        if total > limit:
            _refuse(f"{what}: over {limit} byte limit")
        return b"".join(chunks)
    finally:
        os.close(fd)


def read_package(path) -> tuple[dict, bytes]:
    data = _read_bounded(path, MAX_PACKAGE_BYTES, "package")
    return parse_package(data), data


# --------------------------------------------------------------------- writer

def _now_z() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _prepare_record(record, recorded_at: str | None) -> dict:
    if not isinstance(record, dict):
        _refuse("record: must be an object")
    try:
        record = copy.deepcopy(record)
    except Exception:
        # OP-D-20261228-34: uncopyable values (locks etc.) refuse
        # cleanly; validation would reject the type anyway.
        _refuse("record: values must be plain JSON types")
    record.setdefault("record_id", str(uuid.uuid4()))
    record.setdefault("recorded_at",
                      recorded_at if recorded_at is not None else _now_z())
    return record


def create_package(records, owner_label: str | None = None,
                   package_id: str | None = None,
                   created_at: str | None = None) -> dict:
    """Build a new L1 package dict (validate via canonical_bytes).

    OP-D-20261228-58: updated_at advances to the latest
    recorded_at when records were recorded after created_at, so
    the writer never emits a package its own reader refuses.
    Records recorded before created_at still refuse: set
    created_at at or before the earliest record."""
    records = _check_records_arg(records, "create", allow_empty=True)
    ts = created_at if created_at is not None else _now_z()
    prepared = [_prepare_record(r, ts) for r in records]
    updated = ts
    for record in prepared:
        if isinstance(record, dict) and \
                isinstance(record.get("recorded_at"), str) and \
                _timestamp_key(record["recorded_at"],
                               "record.recorded_at") > \
                _timestamp_key(updated, "package.updated_at"):
            updated = record["recorded_at"]
    pkg = {
        "created_at": ts,
        "declared_level": DECLARED_LEVEL,
        "format": FORMAT,
        "motg": MOTG,
        "package_id": package_id if package_id is not None
        else str(uuid.uuid4()),
        "records": prepared,
        "updated_at": updated,
    }
    if owner_label is not None:
        pkg["owner_label"] = owner_label
    validate_package(pkg)
    return pkg


def append_records(pkg: dict, new_records,
                   updated_at: str | None = None) -> dict:
    """Return a new package with records appended at the end only.

    Existing records are carried byte-identical (deep-copied, unmodified);
    array order stays append order.
    """
    validate_package(pkg)
    new_records = _check_records_arg(new_records, "append",
                                     allow_empty=False)
    ts = updated_at if updated_at is not None else _now_z()
    if _timestamp_key(ts, "package.updated_at") < \
            _timestamp_key(pkg["updated_at"], "package.updated_at"):
        # OP-D-20261228-30: L1 append mirrors the L2/L3 controls.
        _refuse("append: updated_at moves backwards — refusing")
    out = copy.deepcopy(pkg)
    prepared = [_prepare_record(r, ts) for r in new_records]
    out["records"] = list(pkg["records"]) + prepared
    # OP-D-20261228-58: updated_at advances to the latest new
    # recorded_at (never backwards past ts, checked above), so
    # the writer never emits a chronology its reader refuses.
    updated = ts
    for record in prepared:
        if isinstance(record, dict) and \
                isinstance(record.get("recorded_at"), str) and \
                _timestamp_key(record["recorded_at"],
                               "record.recorded_at") > \
                _timestamp_key(updated, "package.updated_at"):
            updated = record["recorded_at"]
    out["updated_at"] = updated
    validate_package(out)
    return out


def current_records(pkg: dict) -> list:
    """Derived current memory: records no later record supersedes.

    There is no stored 'current' pointer, because that pointer can drift
    while the words stay put.
    """
    validate_package(pkg)
    superseded = {r["supersedes"] for r in pkg["records"] if "supersedes" in r}
    return [r for r in pkg["records"] if r["record_id"] not in superseded]


def _record_bytes(record) -> bytes:
    return json.dumps(record, ensure_ascii=False, sort_keys=True, indent=2,
                      separators=(",", ": "), allow_nan=False).encode("utf-8")


def _check_append_only(old: dict, new: dict) -> None:
    """Saving over an existing package: previous records present and
    byte-identical, new records only at the end, identity fields fixed."""
    if new["package_id"] != old["package_id"]:
        _refuse("save: different package_id over an existing package "
                "(a new package is an explicit act, not an overwrite)")
    for field in ("motg", "format", "declared_level", "created_at",
                  "owner_label"):
        if new.get(field) != old.get(field):
            _refuse(f"save: {field} changed for existing package_id — "
                    "conflict, refusing (no merge, no repair)")
    old_records, new_records = old["records"], new["records"]
    if len(new_records) < len(old_records):
        _refuse("save: records were removed — history is append-only")
    if len(new_records) == len(old_records):
        # OP-D-20261228-30: zero-growth overwrite (metadata-only
        # change over existing history) is not growth; identical
        # bytes are the no-op, handled before this check.
        _refuse("save: no record growth — a metadata-only change "
                "does not overwrite history")
    if _timestamp_key(new["updated_at"], "package.updated_at") < \
            _timestamp_key(old["updated_at"], "package.updated_at"):
        _refuse("save: updated_at moves backwards — refusing")
    for i, old_rec in enumerate(old_records):
        if _record_bytes(new_records[i]) != _record_bytes(old_rec):
            _refuse(f"save: records[{i}] bytes changed for existing "
                    "package_id — conflict, refusing (no merge, no repair)")



def _fsync_dir(path: Path) -> None:
    """Best-effort directory fsync (durability); unsupported on some
    filesystems (e.g. FAT USB), where it is skipped, never fatal."""
    try:
        fd = os.open(path, os.O_RDONLY)
    except OSError:
        return
    try:
        os.fsync(fd)
    except OSError:
        pass
    finally:
        os.close(fd)


def _atomic_write(path: Path, data: bytes, mode: int) -> None:
    """Write via an O_EXCL temp file in the same directory, then replace.

    The temp name is unpredictable and created O_EXCL (mkstemp), so a
    pre-planted symlink at a guessed ``.tmp`` name can never redirect
    the write onto a victim file.
    """
    fd, tmp_name = tempfile.mkstemp(dir=str(path.parent),
                                    prefix="." + path.name + ".",
                                    suffix=".tmp")
    tmp = Path(tmp_name)
    try:
        try:
            os.fchmod(fd, mode)
        except OSError:
            pass  # e.g. FAT USB: no POSIX modes; not a format claim
        with os.fdopen(fd, "wb") as fh:
            fh.write(data)
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp, path)
    except BaseException:
        try:
            tmp.unlink()
        except OSError:
            pass
        raise
    _fsync_dir(path.parent)


@contextlib.contextmanager
def _save_lock(path: Path):
    """OP-D-20261229-17: serialize the check-then-replace save.

    Two concurrent saves from the same base both used to ack
    "written" while one append was silently lost (each checked
    against the old file, then replaced it). The whole
    read-check-write now runs under an exclusive lock, and the
    append-only check re-runs against the file as it stands
    inside the lock: the loser refuses, never acks a lost
    append. Primary lock is flock on the destination directory
    (no sidecar file; released by the OS if the holder dies).
    Where flock is unavailable or unsupported (e.g. some
    removable filesystems), fall back to an O_EXCL sidecar
    lock file: a contender that cannot take it refuses
    fail-closed instead of racing. A stale sidecar left by a
    crash on such a filesystem blocks saves until removed by
    hand -- named limit, fail-closed side. Lock wait is
    bounded; on timeout the save refuses, never acks."""
    parent = path.parent if str(path.parent) else Path(".")
    try:
        dir_fd = os.open(parent, os.O_RDONLY)
    except OSError as exc:
        _refuse(f"save: destination directory is not accessible "
                f"({exc.strerror or exc})")
    lock_file = None
    flocked = False
    try:
        try:
            import fcntl
        except ImportError:
            fcntl = None
        if fcntl is not None:
            deadline = time.monotonic() + 60
            while True:
                try:
                    fcntl.flock(dir_fd,
                                fcntl.LOCK_EX | fcntl.LOCK_NB)
                    flocked = True
                    break
                except BlockingIOError:
                    if time.monotonic() >= deadline:
                        _refuse("save: another save is in progress "
                                "and did not finish; refusing "
                                "rather than racing it (retry "
                                "from the current file)")
                    time.sleep(0.01)
                except OSError:
                    break  # flock unsupported here: sidecar below
        if not flocked:
            lock_path = parent / ("." + path.name + ".lock")
            try:
                fd = os.open(lock_path,
                             os.O_WRONLY | os.O_CREAT | os.O_EXCL,
                             0o600)
            except FileExistsError:
                _refuse("save: another save is in progress "
                        "(lock file present); refusing rather "
                        "than racing it (retry from the "
                        "current file)")
            except OSError as exc:
                _refuse(f"save: cannot take save lock "
                        f"({exc.strerror or exc}); refusing "
                        "rather than racing")
            lock_file = (fd, lock_path)
        yield
    finally:
        if lock_file is not None:
            fd, lock_path = lock_file
            try:
                os.close(fd)
            finally:
                try:
                    lock_path.unlink()
                except OSError:
                    pass
        if flocked:
            try:
                import fcntl
                fcntl.flock(dir_fd, fcntl.LOCK_UN)
            except (ImportError, OSError):
                pass
        os.close(dir_fd)


def save_package(path, pkg: dict) -> str:
    """Write pkg to path under the history rule. Returns 'written'/'no-op'.

    Refuses a symlinked destination (never write through a link).
    New packages are created 0600 (plaintext memory; do not widen by
    default); an existing package keeps its current mode.
    """
    data = canonical_bytes(pkg)
    path = _check_path(path, "save")
    # OP-D-20261229-17: symlink/existence/append checks and the
    # replace all run inside the save lock, against the file
    # as it stands now -- not as it stood before a concurrent
    # save landed.
    with _save_lock(path):
        if path.is_symlink():
            _refuse("save: destination is a symlink; refusing to write through it")
        mode = 0o600
        if path.exists():
            old_pkg, old_data = read_package(path)
            if old_data == data:
                return "no-op"
            _check_append_only(old_pkg, pkg)
            mode = stat.S_IMODE(path.stat().st_mode)
        _atomic_write(path, data, mode)
        return "written"


def import_package(existing: bytes, incoming: bytes) -> bytes:
    """Import incoming over existing held bytes.

    Identical bytes: no-op. Same package_id, append-only growth: the
    incoming bytes win. Anything else: conflict, refuse.
    """
    if existing == incoming:
        parse_package(existing)
        return existing
    old = parse_package(existing)
    new = parse_package(incoming)
    _check_append_only(old, new)
    return incoming


def transfer_package(src, dest) -> str:
    """Copy a package byte-for-byte (USB / local device the user controls).

    Refuses to overwrite different bytes and refuses symlinked
    destinations (including dangling links, which a plain open would
    write through to the link target); identical destination is a
    no-op. The byte comparison proves the copy matches the bytes
    read — at L1 that is not an integrity claim about the package.
    """
    dest = _check_path(dest, "transfer")
    pkg, data = read_package(src)
    if dest.is_symlink():
        _refuse("transfer: destination is a symlink; refusing")
    if dest.is_dir() or not dest.name.endswith(".motg.json"):
        # A destination that is not a package filename is a directory
        # (e.g. a USB mount); create it and keep the source name.
        dest.mkdir(parents=True, exist_ok=True)
        dest = dest / _check_path(src, "transfer").name
        if dest.is_symlink():
            _refuse("transfer: destination is a symlink; refusing")
    if dest.exists():
        if _read_bounded(dest, MAX_PACKAGE_BYTES, "transfer destination") == data:
            return "no-op"
        _refuse(f"transfer: {str(dest)!r} already exists with different bytes")
    dest.parent.mkdir(parents=True, exist_ok=True)
    # Create the destination O_EXCL (never follow a link planted after
    # the checks above); on failure remove only the partial file we made.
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
    _fsync_dir(dest.parent)
    if _read_bounded(dest, MAX_PACKAGE_BYTES, "transfer destination") != data:
        _refuse("transfer: destination bytes do not match source bytes")
    return "written"


def summary(pkg: dict) -> dict:
    """What an L1 reader may say: readable, and nothing stronger."""
    validate_package(pkg)
    return {
        "motg": pkg["motg"],
        "format": pkg["format"],
        "declared_level": pkg["declared_level"],
        "package_id": pkg["package_id"],
        "records": len(pkg["records"]),
        "current_records": len(current_records(pkg)),
        "claim": "readable",
        "not_claimed": ["intact", "authentic", "confidential"],
    }


# ------------------------------------------------------------------------ CLI

def _load_records_file(path) -> list:
    # CLI input bound: records that can fit a 5 MiB package, with room
    # for input formatting. Refuses non-regular/unbounded input.
    raw = _read_bounded(path, MAX_PACKAGE_BYTES * 2, "records file")
    try:
        records = json.loads(raw.decode("utf-8"),
                             object_pairs_hook=_no_duplicate_keys,
                             parse_constant=lambda c: _refuse(f"{c} not allowed"))
    except MotgRefusal:
        raise
    except RecursionError:
        _refuse("records file: nesting too deep to read safely")
    except (UnicodeDecodeError, json.JSONDecodeError, ValueError) as exc:
        _refuse(f"records file: invalid JSON ({exc})")
    if not isinstance(records, list):
        _refuse("records file: must be a JSON array of record objects")
    return records


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(prog="motg", description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)

    p = sub.add_parser("create", help="create a new L1 package")
    p.add_argument("--records", required=True)
    p.add_argument("--out", required=True)
    p.add_argument("--owner-label")
    p.add_argument("--package-id")
    p.add_argument("--created-at")

    p = sub.add_parser("validate", help="accept or refuse a package file")
    p.add_argument("file")

    p = sub.add_parser("summary", help="readable-only summary")
    p.add_argument("file")

    p = sub.add_parser("append", help="append records (history rule enforced)")
    p.add_argument("file")
    p.add_argument("--records", required=True)
    p.add_argument("--updated-at")

    p = sub.add_parser("import", help="import incoming over existing, in place")
    p.add_argument("existing")
    p.add_argument("incoming")

    p = sub.add_parser("transfer", help="copy byte-for-byte to dest file/dir")
    p.add_argument("src")
    p.add_argument("dest")

    args = parser.parse_args(argv)
    try:
        if args.cmd == "create":
            pkg = create_package(_load_records_file(args.records),
                                 owner_label=args.owner_label,
                                 package_id=args.package_id,
                                 created_at=args.created_at)
            if os.path.lexists(args.out):
                _refuse(f"create: {args.out!r} already exists")
            print(save_package(args.out, pkg))
        elif args.cmd == "validate":
            pkg, _ = read_package(args.file)
            print(json.dumps(summary(pkg), sort_keys=True))
        elif args.cmd == "summary":
            pkg, _ = read_package(args.file)
            print(json.dumps(summary(pkg), indent=2, sort_keys=True))
        elif args.cmd == "append":
            pkg, _ = read_package(args.file)
            new_pkg = append_records(pkg, _load_records_file(args.records),
                                     updated_at=args.updated_at)
            print(save_package(args.file, new_pkg))
        elif args.cmd == "import":
            existing = _read_bounded(args.existing, MAX_PACKAGE_BYTES, "package")
            incoming = _read_bounded(args.incoming, MAX_PACKAGE_BYTES, "package")
            result = import_package(existing, incoming)
            if result == existing:
                print("no-op")
            else:
                print(save_package(args.existing, parse_package(result)))
        elif args.cmd == "transfer":
            print(transfer_package(args.src, args.dest))
    except MotgRefusal as exc:
        print(f"REFUSED: {exc}", file=sys.stderr)
        return 3
    except OSError as exc:
        print(f"REFUSED: {exc}", file=sys.stderr)
        return 3
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
