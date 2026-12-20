# Cryptographic Timestamp Proof — paper_3d-ising-nontrivial-scattering (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-ising-nontrivial-scattering (v1)`
- **Proof Package Generated:** `2026-12-20 10:04:05 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `4e31b7efdf83ef9c8c468d4163c8a2fb3db7938a29aba9dc68ae3e69bdbfe676`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 10:03:55 UTC** (signed by DigiCert, serial `0x07385972B8B68B5564DB2A3317787EC2`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 10:04 UTC** (3 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_ising_nontrivial_scattering_v1.pdf` | 454,168 | `d9b3f7ee9be22da3c7666502648554c04401d37b859636c5ae9304e7bd24b05d` |
| `3d_ising_nontrivial_scattering_v1_source.zip` | 23,098 | `dbf8a21aa311ed0571a70f3b2f6de99f4a9f2aa3ab0296d90b27de6b61959038` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `4e31b7efdf83ef9c8c468d4163c8a2fb3db7938a29aba9dc68ae3e69bdbfe676`) at **`2026-12-20 10:03:55 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_ising_nontrivial_scattering_v1.pdf.tsr` certifies `3d_ising_nontrivial_scattering_v1.pdf` (SHA-256 `d9b3f7ee9be22da3c7666502648554c04401d37b859636c5ae9304e7bd24b05d`) at **`2026-12-20 10:03:55 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `4e31b7efdf83ef9c8c468d4163c8a2fb3db7938a29aba9dc68ae3e69bdbfe676`) — **Pending Bitcoin confirmation — submitted 2026-12-20 10:04 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_ising_nontrivial_scattering_v1.pdf.ots` certifies `3d_ising_nontrivial_scattering_v1.pdf` (SHA-256 `d9b3f7ee9be22da3c7666502648554c04401d37b859636c5ae9304e7bd24b05d`) — **Pending Bitcoin confirmation — submitted 2026-12-20 10:04 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25446360
- **GitHub:** https://github.com/david44hello/paper_3d-ising-nontrivial-scattering/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25446360`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-ising-nontrivial-scattering/tree/v1`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-ising-nontrivial-scattering`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_3d-ising-nontrivial-scattering (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_ising_nontrivial_scattering_v1.pdf` and `3d_ising_nontrivial_scattering_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
