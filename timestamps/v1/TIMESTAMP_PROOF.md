# Cryptographic Timestamp Proof — paper_3d-ising-nontrivial-scattering (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-ising-nontrivial-scattering (v1)`
- **Proof Package Generated:** `2026-12-20 09:54:19 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `8003d2e3e6bbcfff98640412affb72de6422e14b106a91d02b0502c575b73600`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 09:54:13 UTC** (signed by DigiCert, serial `0xE6A2E71BF932ED335CED1DFFEBFE8BCB`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 09:54 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `SHA256SUMS` | 375 | `e40cb6e9a37c0ba6a7d84cc59bd2db7945c265791637466b5d864342d7663f41` |
| `3d_ising_nontrivial_scattering_v1.pdf` | 454,168 | `d9b3f7ee9be22da3c7666502648554c04401d37b859636c5ae9304e7bd24b05d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `8003d2e3e6bbcfff98640412affb72de6422e14b106a91d02b0502c575b73600`) at **`2026-12-20 09:54:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_ising_nontrivial_scattering_v1.pdf.tsr` certifies `3d_ising_nontrivial_scattering_v1.pdf` (SHA-256 `d9b3f7ee9be22da3c7666502648554c04401d37b859636c5ae9304e7bd24b05d`) at **`2026-12-20 09:54:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `8003d2e3e6bbcfff98640412affb72de6422e14b106a91d02b0502c575b73600`) — **Pending Bitcoin confirmation — submitted 2026-12-20 09:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_ising_nontrivial_scattering_v1.pdf.ots` certifies `3d_ising_nontrivial_scattering_v1.pdf` (SHA-256 `d9b3f7ee9be22da3c7666502648554c04401d37b859636c5ae9304e7bd24b05d`) — **Pending Bitcoin confirmation — submitted 2026-12-20 09:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **GitHub:** https://github.com/david44hello/paper_3d-ising-nontrivial-scattering
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-ising-nontrivial-scattering`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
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
