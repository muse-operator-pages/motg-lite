# MOTG Lite — runtime only

Memory on the Go (MOTG-001) runtime copy. Full version kept separately
with specs, hardening notes, examples, and tests; this lite copy is
code only and must match the full runtime byte-for-byte.

- L1 readable, L2 readable+intact, L3 readable+intact+authentic.
- Never confidential. L4 named, not built, waits.
- Authentic is not identified: a signature under the key inside the
  file does not prove that key is trusted.
- Proposed v0.1, proprietary, not sold. License: see LICENSE.
- No specs/tests/examples here by design — proof stays in full.
