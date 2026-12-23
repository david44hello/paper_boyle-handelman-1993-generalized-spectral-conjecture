# Cryptographic Timestamp Proof — paper_boyle-handelman-1993-generalized-spectral-conjecture (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_boyle-handelman-1993-generalized-spectral-conjecture (v3)`
- **Proof Package Generated:** `2026-12-23 03:36:41 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `6cc7d55b981b4512996016c862b3f9a359bdf529364008b5e0a27005740a8fb7`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:36:40 UTC** (signed by DigiCert, serial `0xCD0B32789360B8C783B3B6B4DAA0F6ED`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:36 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Boyle_Handelman_1993_Generalized_Spectral_Conjecture_v3_frozen.pdf` | 802,682 | `14b5f7996e79f903ff15df20e55dacb8915b7de7f1856fd17f081ea12a3470f7` |
| `Goel_Boyle_Handelman_1993_Generalized_Spectral_Conjecture_v3.tex` | 127,348 | `e6e25084881f64bb39c25263217b026d7db0a12a8be609c30fc92cda3292481d` |
| `Goel_Boyle_Handelman_1993_Generalized_Spectral_Conjecture_v3_source.zip` | 46,492 | `a415cf8737eab6ca89961ba77df49f39910ca37c334d49985232b9e5454910db` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `6cc7d55b981b4512996016c862b3f9a359bdf529364008b5e0a27005740a8fb7`) at **`2026-12-23 03:36:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Boyle_Handelman_1993_Generalized_Spectral_Conjecture_v3_frozen.pdf.tsr` certifies `Goel_Boyle_Handelman_1993_Generalized_Spectral_Conjecture_v3_frozen.pdf` (SHA-256 `14b5f7996e79f903ff15df20e55dacb8915b7de7f1856fd17f081ea12a3470f7`) at **`2026-12-23 03:36:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `6cc7d55b981b4512996016c862b3f9a359bdf529364008b5e0a27005740a8fb7`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Boyle_Handelman_1993_Generalized_Spectral_Conjecture_v3_frozen.pdf.ots` certifies `Goel_Boyle_Handelman_1993_Generalized_Spectral_Conjecture_v3_frozen.pdf` (SHA-256 `14b5f7996e79f903ff15df20e55dacb8915b7de7f1856fd17f081ea12a3470f7`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550724
- **GitHub:** https://github.com/david44hello/paper_boyle-handelman-1993-generalized-spectral-conjecture/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550724`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_boyle-handelman-1993-generalized-spectral-conjecture/tree/v3`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_boyle-handelman-1993-generalized-spectral-conjecture`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_boyle-handelman-1993-generalized-spectral-conjecture (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Boyle_Handelman_1993_Generalized_Spectral_Conjecture_v3_frozen.pdf` and `Goel_Boyle_Handelman_1993_Generalized_Spectral_Conjecture_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
