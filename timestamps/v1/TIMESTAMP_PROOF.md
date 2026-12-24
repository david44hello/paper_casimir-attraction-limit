# Cryptographic Timestamp Proof — paper_casimir-attraction-limit (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_casimir-attraction-limit (v1)`
- **Proof Package Generated:** `2026-12-24 11:30:23 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `13c0b3989e19d96ed1822ef7ede02d1fc814143ce85355de89a96a3fdde3e73f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 11:30:17 UTC** (signed by DigiCert, serial `0x030904DE8724778F911FC9425D5E18DC`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 11:30 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `casimir_attraction_limit_v1.pdf` | 476,776 | `34ef8c396d74cf17eb043b0e10dafb8360a12c35cca60a886847157dbd2e8d79` |
| `casimir_attraction_limit_v1.tex` | 69,977 | `06d42c59507d8f2413bdab895b095b68235e6758f44f32bdacf7c9716db896d9` |
| `casimir_attraction_limit_v1_source.zip` | 49,996 | `38a70937935c670d4d74411d09142f7d1ee1e49a7f8c121bb6deb831fc450293` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `13c0b3989e19d96ed1822ef7ede02d1fc814143ce85355de89a96a3fdde3e73f`) at **`2026-12-24 11:30:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `casimir_attraction_limit_v1.pdf.tsr` certifies `casimir_attraction_limit_v1.pdf` (SHA-256 `34ef8c396d74cf17eb043b0e10dafb8360a12c35cca60a886847157dbd2e8d79`) at **`2026-12-24 11:30:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `13c0b3989e19d96ed1822ef7ede02d1fc814143ce85355de89a96a3fdde3e73f`) — **Pending Bitcoin confirmation — submitted 2026-12-24 11:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `casimir_attraction_limit_v1.pdf.ots` certifies `casimir_attraction_limit_v1.pdf` (SHA-256 `34ef8c396d74cf17eb043b0e10dafb8360a12c35cca60a886847157dbd2e8d79`) — **Pending Bitcoin confirmation — submitted 2026-12-24 11:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25598014
- **GitHub:** https://github.com/david44hello/paper_casimir-attraction-limit/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25598014`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_casimir-attraction-limit/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_casimir-attraction-limit`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_casimir-attraction-limit (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `casimir_attraction_limit_v1.pdf` and `casimir_attraction_limit_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
