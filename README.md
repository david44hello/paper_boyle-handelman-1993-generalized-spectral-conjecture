# The Boyle–Handelman (1993) generalized spectral conjecture holds over subfields for repeated non-real and negative-real Jordan blocks

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/QBLNR.MIBRN  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25550724  
**Hexagon Math:** https://hexagonmath.org/2612.00797  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.24970312  
**Cryptographic Timestamps:** https://github.com/david44hello/paper_boyle-handelman-1993-generalized-spectral-conjecture/tree/main/timestamps

## Overview

This repository accompanies the preprint *The Boyle–Handelman (1993) generalized spectral conjecture holds over subfields for repeated non-real and negative-real Jordan blocks* (v3), Paper 2 of 2 alongside the companion preprint *The Boyle–Handelman (1991) Spectral Conjecture Is True, and Its Trace Scaling Exponent Equals 1*.

- Resolves the Boyle–Handelman (1993) Generalized Spectral Conjecture over every real subfield K of R whenever every eigenvalue with multiple Jordan blocks is negative real or non-real complex (Theorem 2).
- Resolves both the Weak and Strong Generalized Spectral Conjecture for every matrix with cyclic shift-equivalence module over every dense unital subring R != Z of the real numbers (Theorem 1).
- Establishes primitive vertex replacement and pre-peeled realizations reaching sharp complex trace boundaries and large-Perron repeated positive real Jordan blocks (Theorem 3, Section 4), alongside a proved rotationally symmetric lag-1 barrier.
- Establishes graded coefficient necessity e_m(Lambda) in R^m over non-unital subrings (1 not in R), full characterizations for discrete and principal scaled subrings, and explicit primitive realizations over the non-principal Dedekind ideal (2, sqrt(10)) in Z[sqrt(10)] (Theorem 4, Section 5).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_boyle-handelman-1993-generalized-spectral-conjecture/tree/v2.03/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-11-000063` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-11-000063&version=1 registers 6 selected statements, covering Theorems 1–3, Corollary 4.6, and parts (2)–(3) of Theorem 4, on tag https://github.com/david44hello/paper_boyle-handelman-1993-generalized-spectral-conjecture/tree/v2.03/lean ). All 25 checked statements (Theorem 1 on shift equivalence and cyclic Laurent cokernel over dense unital subrings and strong shift equivalence and similarity of nonsingular parts over subfields, Theorems 2 and 3, parts (1)–(3) of Theorem 4 with discrete reduction and necessity in (1), Lemmas 3.1–3.2, 4.1, 5.2, and A.1, Propositions 4.3, 4.7, and 5.1, Corollaries 4.4–4.6, Remarks 3.3, 4.2, 4.6, and 4.8, and Examples 5.3 and 6.1–6.2) are proved unconditionally using only Lean's three standard axioms. The Boyle–Schmieding nonfield lift and Dedekind-domain coincidence in Theorem 1, integer sufficiency in Theorem 4(1), the nonprincipality and Dedekind status of the ideal in Example 5.3, Open Problem 7.1, and Conjecture 7.2 are not formalized in Lean.

## Contents

- `paper/Goel_Boyle_Handelman_1993_Generalized_Spectral_Conjecture.pdf` — Preprint (v3, 28 pages, 4 figures).
- `paper/tex/main.tex` and `paper/tex/figures/` — LaTeX source and TikZ figures.
- `supplementary/` — Exact rational matrices and standalone exact-arithmetic verifier for Examples 6.1 and 6.2 (unchanged from v1.13):
  - `supplementary/verify_examples_6_1_6_2.py`
  - `supplementary/example_6_1_laffey_meehan.json`
  - `supplementary/example_6_2_complex_derogatory.json`
  - `supplementary/README.txt`
- `SHA256SUMS` — SHA-256 checksums of all release files on this commit.

## How to Verify Examples 6.1 and 6.2

Requires Python 3 (standard library only; pure exact `fractions.Fraction` arithmetic, no floating point):

```bash
python3 supplementary/verify_examples_6_1_6_2.py
```

## Rights

Copyright (C) Dave Goel 2026. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (65 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 19:36:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980976** (`2026-12-20 20:06:08 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:36:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
