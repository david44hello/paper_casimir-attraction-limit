# Cryptographic Timestamp Proof — paper_casimir-attraction-limit (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_casimir-attraction-limit (v3)`
- **Proof Package Generated:** `2026-12-28 23:10:32 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `0ff2046878ab2595f701281998375f4450998bb7854626b7b15951ac20b5266d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-28 23:10:25 UTC** (signed by DigiCert, serial `0x9EFECF7C5A69515891D6F93307ED7C83`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #982077 at 2026-12-28 23:47:30 UTC** (block hash `00000000000000000001861820ef1aedcccc8c56db5ae4c04837f18f60e4fecc`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `casimir_attraction_limit_v3.pdf` | 549,667 | `568c2ca387e69b1cc90c98375b3de6a1a2b97ce4951d653e7c873eca098fd1f7` |
| `casimir_attraction_limit_v3.tex` | 82,772 | `7bef8912ec825291823224bc9bb1b60afc768a824af646236bcd641bb8bb7662` |
| `casimir_attraction_limit_v3_source.zip` | 144,867 | `9311d0e39feb716f0dcfb59c671bb9de5219907c6746f4d59157c69083011922` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `0ff2046878ab2595f701281998375f4450998bb7854626b7b15951ac20b5266d`) at **`2026-12-28 23:10:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `casimir_attraction_limit_v3.pdf.tsr` certifies `casimir_attraction_limit_v3.pdf` (SHA-256 `568c2ca387e69b1cc90c98375b3de6a1a2b97ce4951d653e7c873eca098fd1f7`) at **`2026-12-28 23:10:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `0ff2046878ab2595f701281998375f4450998bb7854626b7b15951ac20b5266d`) — **Confirmed in Bitcoin block #982077 at `2026-12-28 23:47:30 UTC`** (block `00000000000000000001861820ef1aedcccc8c56db5ae4c04837f18f60e4fecc`).
- **OpenTimestamps (`.ots`):** `casimir_attraction_limit_v3.pdf.ots` certifies `casimir_attraction_limit_v3.pdf` (SHA-256 `568c2ca387e69b1cc90c98375b3de6a1a2b97ce4951d653e7c873eca098fd1f7`) — **Confirmed in Bitcoin block #982077 at `2026-12-28 23:47:30 UTC`** (block `00000000000000000001861820ef1aedcccc8c56db5ae4c04837f18f60e4fecc`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25732030
- **GitHub:** https://github.com/david44hello/paper_casimir-attraction-limit/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25732030`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_casimir-attraction-limit/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_casimir-attraction-limit`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_casimir-attraction-limit (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `casimir_attraction_limit_v3.pdf` and `casimir_attraction_limit_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
