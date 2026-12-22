# Cryptographic Timestamp Proof — paper_energy_principle_magnetized_plasmas (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_energy_principle_magnetized_plasmas (v1)`
- **Proof Package Generated:** `2026-12-22 18:41:35 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `8299fa25cbe3047acaae21742b0e0c84694b86cd4de55eeb19ce6fdfb19c66c4`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 18:41:29 UTC** (signed by DigiCert, serial `0xD8402536DB46A95C867838BEAA92561C`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 18:41 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `energy_principle_magnetized_plasmas_v1.pdf` | 797,356 | `989b6cd5a1521f06ce65a77b83efc6e5721849bebaf9916980c5a5175df7b996` |
| `energy_principle_magnetized_plasmas.tex` | 108,551 | `8aaeb858b0ab35b966b33a8d8c6997ae681b788db25aee3d0d478ecaf4856916` |
| `energy_principle_magnetized_plasmas_v1_source.zip` | 116,451 | `32f2ec6e21680bda90fa7b04aeabed679203341f30d1fdfb818772d6501e7627` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `8299fa25cbe3047acaae21742b0e0c84694b86cd4de55eeb19ce6fdfb19c66c4`) at **`2026-12-22 18:41:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `energy_principle_magnetized_plasmas_v1.pdf.tsr` certifies `energy_principle_magnetized_plasmas_v1.pdf` (SHA-256 `989b6cd5a1521f06ce65a77b83efc6e5721849bebaf9916980c5a5175df7b996`) at **`2026-12-22 18:41:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `8299fa25cbe3047acaae21742b0e0c84694b86cd4de55eeb19ce6fdfb19c66c4`) — **Pending Bitcoin confirmation — submitted 2026-12-22 18:41 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `energy_principle_magnetized_plasmas_v1.pdf.ots` certifies `energy_principle_magnetized_plasmas_v1.pdf` (SHA-256 `989b6cd5a1521f06ce65a77b83efc6e5721849bebaf9916980c5a5175df7b996`) — **Pending Bitcoin confirmation — submitted 2026-12-22 18:41 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25539583
- **GitHub:** https://github.com/david44hello/paper_energy_principle_magnetized_plasmas/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25539583`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_energy_principle_magnetized_plasmas/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_energy_principle_magnetized_plasmas`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_energy_principle_magnetized_plasmas (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `energy_principle_magnetized_plasmas_v1.pdf` and `energy_principle_magnetized_plasmas_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
