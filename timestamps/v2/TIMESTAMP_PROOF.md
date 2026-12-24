# Cryptographic Timestamp Proof — paper_nagata-higman-index-n2-minus-2 (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_nagata-higman-index-n2-minus-2 (v2)`
- **Proof Package Generated:** `2026-12-24 08:46:21 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5f1b4416accee1e629a0f269d78e1ef33088d81640d402981e06c13a84c1a96e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 08:46:15 UTC** (signed by DigiCert, serial `0xB1F9C7903F2590869F61CA7A3D7E8715`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 08:46 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Razmyslov_bound_Nagata_Higman_index_v2.pdf` | 439,013 | `d42e3924393a666909295dbae90328d121c8047f22ec93563fe02e960b1fe54e` |
| `Goel_Razmyslov_bound_Nagata_Higman_index_v2.tex` | 55,778 | `0ca60b0af9e149348a8d617295a05e4e57c11ea16dbfd81ed24dde8415b02418` |
| `Goel_Razmyslov_bound_Nagata_Higman_index_v2_source.zip` | 19,775 | `98f04cddb17af48e27978ad158dfacd54d427188475ed6c300bc0581d0f4d66a` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5f1b4416accee1e629a0f269d78e1ef33088d81640d402981e06c13a84c1a96e`) at **`2026-12-24 08:46:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Razmyslov_bound_Nagata_Higman_index_v2.pdf.tsr` certifies `Goel_Razmyslov_bound_Nagata_Higman_index_v2.pdf` (SHA-256 `d42e3924393a666909295dbae90328d121c8047f22ec93563fe02e960b1fe54e`) at **`2026-12-24 08:46:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5f1b4416accee1e629a0f269d78e1ef33088d81640d402981e06c13a84c1a96e`) — **Pending Bitcoin confirmation — submitted 2026-12-24 08:46 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Razmyslov_bound_Nagata_Higman_index_v2.pdf.ots` certifies `Goel_Razmyslov_bound_Nagata_Higman_index_v2.pdf` (SHA-256 `d42e3924393a666909295dbae90328d121c8047f22ec93563fe02e960b1fe54e`) — **Pending Bitcoin confirmation — submitted 2026-12-24 08:46 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25593787
- **GitHub:** https://github.com/david44hello/paper_nagata-higman-index-n2-minus-2/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25593787`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_nagata-higman-index-n2-minus-2/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_nagata-higman-index-n2-minus-2`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_nagata-higman-index-n2-minus-2 (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Razmyslov_bound_Nagata_Higman_index_v2.pdf` and `Goel_Razmyslov_bound_Nagata_Higman_index_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
