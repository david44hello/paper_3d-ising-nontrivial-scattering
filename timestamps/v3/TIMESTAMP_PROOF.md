# Cryptographic Timestamp Proof — paper_3d-ising-nontrivial-scattering (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-ising-nontrivial-scattering (v3)`
- **Proof Package Generated:** `2026-12-24 05:54:23 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `017e1aaf23e8e4fdda8a1e21c5b3588d13a9e02cc6b1791adbd1a7ecd75977a4`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 05:54:17 UTC** (signed by DigiCert, serial `0x75239D5DE0DD8DC909BBCD5E1EE7B7A9`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 05:54 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_ising_nontrivial_scattering_v3.pdf` | 632,703 | `3d03674c8b7ec152d9bdba3501e326e5311b61b3fa396aeea5e991c18a583c55` |
| `3d_ising_nontrivial_scattering_v3.tex` | 109,391 | `0457df710fcee10ba80b7c597ba36e00895ba370eba675725627954fb7e06628` |
| `3d_ising_nontrivial_scattering_v3_source.zip` | 39,084 | `c1dcaef67b6cdf1bfcc4419775b05ed1eb49055030de80ca831d3cbc3f12d07b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `017e1aaf23e8e4fdda8a1e21c5b3588d13a9e02cc6b1791adbd1a7ecd75977a4`) at **`2026-12-24 05:54:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_ising_nontrivial_scattering_v3.pdf.tsr` certifies `3d_ising_nontrivial_scattering_v3.pdf` (SHA-256 `3d03674c8b7ec152d9bdba3501e326e5311b61b3fa396aeea5e991c18a583c55`) at **`2026-12-24 05:54:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `017e1aaf23e8e4fdda8a1e21c5b3588d13a9e02cc6b1791adbd1a7ecd75977a4`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_ising_nontrivial_scattering_v3.pdf.ots` certifies `3d_ising_nontrivial_scattering_v3.pdf` (SHA-256 `3d03674c8b7ec152d9bdba3501e326e5311b61b3fa396aeea5e991c18a583c55`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25548885
- **GitHub:** https://github.com/david44hello/paper_3d-ising-nontrivial-scattering/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25548885`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-ising-nontrivial-scattering/tree/v3`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-ising-nontrivial-scattering`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_3d-ising-nontrivial-scattering (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_ising_nontrivial_scattering_v3.pdf` and `3d_ising_nontrivial_scattering_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
