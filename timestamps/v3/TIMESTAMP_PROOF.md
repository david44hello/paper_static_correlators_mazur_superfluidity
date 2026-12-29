# Cryptographic Timestamp Proof — paper_static_correlators_mazur_superfluidity (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_static_correlators_mazur_superfluidity (v3)`
- **Proof Package Generated:** `2026-12-29 23:44:09 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `6e41147637e642a5bcf958a6026cc02035329c40a7fd91813617eeab17abb74b`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-29 23:44:07 UTC** (signed by DigiCert, serial `0x2A8312183E5F1A2195EF003B6461DC67`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-29 23:44 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `static_correlators_mazur_superfluidity_v3.pdf` | 879,174 | `151dcde475c8436377b85ed3e831a56c0a6d16d55f7c49e63f4f640785247b15` |
| `static_correlators_mazur_superfluidity_v3.tex` | 129,553 | `bc0cadc51171e70c4f86e47d0a094438d1ae7b08234644aac851ff57ebfd2bb0` |
| `static_correlators_mazur_superfluidity_v3_source.zip` | 192,693 | `f79b36b49e7f8dafbb4a4684623cdbdca9321274b5660d2941d3540fa5d24c80` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `6e41147637e642a5bcf958a6026cc02035329c40a7fd91813617eeab17abb74b`) at **`2026-12-29 23:44:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `static_correlators_mazur_superfluidity_v3.pdf.tsr` certifies `static_correlators_mazur_superfluidity_v3.pdf` (SHA-256 `151dcde475c8436377b85ed3e831a56c0a6d16d55f7c49e63f4f640785247b15`) at **`2026-12-29 23:44:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `6e41147637e642a5bcf958a6026cc02035329c40a7fd91813617eeab17abb74b`) — **Pending Bitcoin confirmation — submitted 2026-12-29 23:44 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `static_correlators_mazur_superfluidity_v3.pdf.ots` certifies `static_correlators_mazur_superfluidity_v3.pdf` (SHA-256 `151dcde475c8436377b85ed3e831a56c0a6d16d55f7c49e63f4f640785247b15`) — **Pending Bitcoin confirmation — submitted 2026-12-29 23:44 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25772504
- **GitHub:** https://github.com/david44hello/paper_static_correlators_mazur_superfluidity/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25772504`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_static_correlators_mazur_superfluidity/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_static_correlators_mazur_superfluidity`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_static_correlators_mazur_superfluidity (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `static_correlators_mazur_superfluidity_v3.pdf` and `static_correlators_mazur_superfluidity_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
