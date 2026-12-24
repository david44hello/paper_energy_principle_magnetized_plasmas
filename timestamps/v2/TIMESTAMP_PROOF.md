# Cryptographic Timestamp Proof — paper_energy_principle_magnetized_plasmas (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_energy_principle_magnetized_plasmas (v2)`
- **Proof Package Generated:** `2026-12-24 04:54:29 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `65aeb557b6d8fc50fc16d3ccbcedd5751238f3c6ea5227e6047848a0f4661a2a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 04:54:23 UTC** (signed by DigiCert, serial `0x59516D5DA5AAE0E3056712332CB0200B`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981394 at 2026-12-24 04:56:01 UTC** (block hash `00000000000000000001f2cb93f06db41198bf63f5c566388cdc0786e625f829`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `energy_principle_magnetized_plasmas_v2.pdf` | 828,546 | `59a4aa95dba8e0d99244648e3a4435fb44abb9f00bb6e35d0b6a1501c7afd083` |
| `energy_principle_magnetized_plasmas_v2.tex` | 109,284 | `1513f25bf6e29fd51b52a5443a5318e5d33e508bac21d7e25f2a208aa8a194ed` |
| `energy_principle_magnetized_plasmas_v2_source.zip` | 116,643 | `370838a39a151974243725f442e820530358c4654e6c912a00616db9106f153b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `65aeb557b6d8fc50fc16d3ccbcedd5751238f3c6ea5227e6047848a0f4661a2a`) at **`2026-12-24 04:54:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `energy_principle_magnetized_plasmas_v2.pdf.tsr` certifies `energy_principle_magnetized_plasmas_v2.pdf` (SHA-256 `59a4aa95dba8e0d99244648e3a4435fb44abb9f00bb6e35d0b6a1501c7afd083`) at **`2026-12-24 04:54:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `65aeb557b6d8fc50fc16d3ccbcedd5751238f3c6ea5227e6047848a0f4661a2a`) — **Confirmed in Bitcoin block #981394 at `2026-12-24 04:56:01 UTC`** (block `00000000000000000001f2cb93f06db41198bf63f5c566388cdc0786e625f829`).
- **OpenTimestamps (`.ots`):** `energy_principle_magnetized_plasmas_v2.pdf.ots` certifies `energy_principle_magnetized_plasmas_v2.pdf` (SHA-256 `59a4aa95dba8e0d99244648e3a4435fb44abb9f00bb6e35d0b6a1501c7afd083`) — **Confirmed in Bitcoin block #981394 at `2026-12-24 04:56:01 UTC`** (block `00000000000000000001f2cb93f06db41198bf63f5c566388cdc0786e625f829`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25567467
- **GitHub:** https://github.com/david44hello/paper_energy_principle_magnetized_plasmas/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25567467`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_energy_principle_magnetized_plasmas/tree/v2`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_energy_principle_magnetized_plasmas`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_energy_principle_magnetized_plasmas (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `energy_principle_magnetized_plasmas_v2.pdf` and `energy_principle_magnetized_plasmas_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
