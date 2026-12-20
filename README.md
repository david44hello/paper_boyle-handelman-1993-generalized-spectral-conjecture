# The Boyle–Handelman (1993) generalized spectral conjecture holds over subfields for repeated non-real and negative-real Jordan blocks

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Current Version:** v2 (December 20, 2026; mathematics and companion supplementary files unchanged from v1.13)  
**First Version:** v1.13 (December 7, 2026 ET / December 8, 2026, 10:10 UTC)  
**Preprint (Zenodo, latest version):** [https://doi.org/10.5281/zenodo.24970312](https://doi.org/10.5281/zenodo.24970312)  
**Preprint (Zenodo, v2):** [https://doi.org/10.5281/zenodo.25460811](https://doi.org/10.5281/zenodo.25460811)  
**Preprint (Zenodo, v1.13):** [https://doi.org/10.5281/zenodo.24970313](https://doi.org/10.5281/zenodo.24970313)  
**Lean 4 Formalization (tag `v2.03`):** [https://github.com/david44hello/paper_boyle-handelman-1993-generalized-spectral-conjecture/tree/v2.03/lean](https://github.com/david44hello/paper_boyle-handelman-1993-generalized-spectral-conjecture/tree/v2.03/lean)  
**Palomar Registration (6 selected targets on `v2.03`):** [https://palomar-registry.org/entry?id=PALOMAR-2026-12-11-000063&version=1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-11-000063&version=1)  
**Cryptographic Timestamps:** [https://github.com/david44hello/paper_boyle-handelman-1993-generalized-spectral-conjecture/tree/main/timestamps](https://github.com/david44hello/paper_boyle-handelman-1993-generalized-spectral-conjecture/tree/main/timestamps)

## Overview

This repository accompanies the preprint *The Boyle–Handelman (1993) generalized spectral conjecture holds over subfields for repeated non-real and negative-real Jordan blocks* (v2, December 20, 2026; mathematics unchanged from v1.13), Paper 2 of 2 alongside the companion preprint *The Boyle–Handelman (1991) Spectral Conjecture Is True, and Its Trace Scaling Exponent Equals 1*.

- Resolves the Boyle–Handelman (1993) Generalized Spectral Conjecture over every real subfield K of R whenever every eigenvalue with multiple Jordan blocks is negative real or non-real complex (Theorem 2).
- Resolves both the Weak and Strong Generalized Spectral Conjecture for every matrix with cyclic shift-equivalence module over every dense unital subring R != Z of the real numbers (Theorem 1).
- Establishes primitive vertex replacement and pre-peeled realizations reaching sharp complex trace boundaries and large-Perron repeated positive real Jordan blocks (Theorem 3, Section 4), alongside a proved rotationally symmetric lag-1 barrier.
- Establishes graded coefficient necessity e_m(Lambda) in R^m over non-unital subrings (1 not in R), full characterizations for discrete and principal scaled subrings, and explicit primitive realizations over the non-principal Dedekind ideal (2, sqrt(10)) in Z[sqrt(10)] (Theorem 4, Section 5).

## Lean 4 Formalization

These results are verified in Lean 4 using only Lean's three standard axioms, checked with `lake comparator` using `nanoda 0.4.32`, and registered on Palomar at [PALOMAR-2026-12-11-000063 (v1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-11-000063&version=1) (covering 6 selected targets on tag `v2.03`: Theorems 1–3, Corollary 4.6, and Theorem 4(2)–(3)).

- **Lean source (tag `v2.03`):** [tree/v2.03/lean](https://github.com/david44hello/paper_boyle-handelman-1993-generalized-spectral-conjecture/tree/v2.03/lean)
- **Scope details:** All 25 mapped declarations on tag `v2.03` (including the discrete case of Theorem 4(1), Proposition 5.1, Example 5.3, and the exact rational matrix certificates of Examples 6.1–6.2) were checked with `lake comparator` using standalone `nanoda 0.4.32` and proved unconditionally from Lean's three standard axioms with zero custom axioms. In Theorem 1, shift equivalence and the cyclic Laurent cokernel result are proved over dense unital subrings, while strong shift equivalence to the same matrix and similarity of nonsingular parts are proved over subfields; the Boyle–Schmieding nonfield lift to some primitive matrix and the Dedekind-domain coincidence are cited consequences from the literature rather than proved in Lean. In Theorem 4(1), the reduction to scaled integer realization and necessary conditions are proved in Lean, while integer sufficiency is cited separately from Kim–Ormes–Roush (2000). Open Problem 7.1 and Conjecture 7.2 remain open.

## Contents

- `paper/Goel_Boyle_Handelman_1993_Generalized_Spectral_Conjecture.pdf` — Preprint (v2, 28 pages, 4 figures; mathematics unchanged from v1.13).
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

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
