# Cryptographic Timestamp Proof — paper_static_correlators_mazur_superfluidity (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_static_correlators_mazur_superfluidity (v2)`
- **Proof Package Generated:** `2026-12-24 05:54:23 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `eaf2560217441da0c7672ea59593675743d09819cf4b44052e8a88c011200500`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 05:54:18 UTC** (signed by DigiCert, serial `0x617D2A200660B6ED1363DD4591A442AF`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 05:54 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `static_correlators_mazur_superfluidity_v2.pdf` | 958,094 | `8c4a940783d84e7db74dfa8c9c47592c62d6add44a9e4a89d27376e559872dd8` |
| `static_correlators_mazur_superfluidity_v2.tex` | 116,542 | `438a38950f16b53e1a166c0448911ed66c7126989187ef28b132789c7c8865d2` |
| `static_correlators_mazur_superfluidity_v2_source.zip` | 209,501 | `0390955b4280c96edfed798ecce1a61341d7edaa4599d5e65c2cc7fcd1879de1` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `eaf2560217441da0c7672ea59593675743d09819cf4b44052e8a88c011200500`) at **`2026-12-24 05:54:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `static_correlators_mazur_superfluidity_v2.pdf.tsr` certifies `static_correlators_mazur_superfluidity_v2.pdf` (SHA-256 `8c4a940783d84e7db74dfa8c9c47592c62d6add44a9e4a89d27376e559872dd8`) at **`2026-12-24 05:54:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `eaf2560217441da0c7672ea59593675743d09819cf4b44052e8a88c011200500`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `static_correlators_mazur_superfluidity_v2.pdf.ots` certifies `static_correlators_mazur_superfluidity_v2.pdf` (SHA-256 `8c4a940783d84e7db74dfa8c9c47592c62d6add44a9e4a89d27376e559872dd8`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25567470
- **GitHub:** https://github.com/david44hello/paper_static_correlators_mazur_superfluidity/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25567470`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_static_correlators_mazur_superfluidity/tree/v2`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_static_correlators_mazur_superfluidity`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `static_correlators_mazur_superfluidity_v2.pdf` and `static_correlators_mazur_superfluidity_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
