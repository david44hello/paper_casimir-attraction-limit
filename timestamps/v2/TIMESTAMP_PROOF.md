# Cryptographic Timestamp Proof — paper_casimir-attraction-limit (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_casimir-attraction-limit (v2)`
- **Proof Package Generated:** `2026-12-24 15:45:30 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `83d41b69122b5c71cc89b78bff59c25977364c7c8fbc05d2466d25bea6c87018`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 15:45:23 UTC** (signed by DigiCert, serial `0x9994D689AD44C152F0DBD7CFB01A4B63`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 15:45 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `casimir_attraction_limit_v2.pdf` | 499,210 | `167b0344ff52d147813266f8284b8316fd23e2a28f0b7b88c368784f6a70d914` |
| `casimir_attraction_limit_v2.tex` | 70,327 | `05252325ad5fc6ab70d8b01e0e0257c6c666433a6446b37ca572f1a74f737919` |
| `casimir_attraction_limit_v2_source.zip` | 50,067 | `950ea2ee27678eefec5624b9fb5fbdd7e9a45ad87f5863055897b26c0e41349d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `83d41b69122b5c71cc89b78bff59c25977364c7c8fbc05d2466d25bea6c87018`) at **`2026-12-24 15:45:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `casimir_attraction_limit_v2.pdf.tsr` certifies `casimir_attraction_limit_v2.pdf` (SHA-256 `167b0344ff52d147813266f8284b8316fd23e2a28f0b7b88c368784f6a70d914`) at **`2026-12-24 15:45:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `83d41b69122b5c71cc89b78bff59c25977364c7c8fbc05d2466d25bea6c87018`) — **Pending Bitcoin confirmation — submitted 2026-12-24 15:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `casimir_attraction_limit_v2.pdf.ots` certifies `casimir_attraction_limit_v2.pdf` (SHA-256 `167b0344ff52d147813266f8284b8316fd23e2a28f0b7b88c368784f6a70d914`) — **Pending Bitcoin confirmation — submitted 2026-12-24 15:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25605258
- **GitHub:** https://github.com/david44hello/paper_casimir-attraction-limit/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25605258`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_casimir-attraction-limit/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_casimir-attraction-limit`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_casimir-attraction-limit (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `casimir_attraction_limit_v2.pdf` and `casimir_attraction_limit_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
