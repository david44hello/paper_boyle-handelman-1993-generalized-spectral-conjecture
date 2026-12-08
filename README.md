# The Boyle–Handelman (1993) generalized spectral conjecture holds over subfields for repeated non-real and negative-real Jordan blocks

**Author:** Dave Goel  
**Rights:** All rights reserved.

## Overview

This repository accompanies the preprint *The Boyle–Handelman (1993) generalized spectral conjecture holds over subfields for repeated non-real and negative-real Jordan blocks* (version 1.13, December 8, 2026), Paper 2 of 2 alongside the companion preprint *The Boyle–Handelman (1991) Spectral Conjecture Is True, and Its Trace Scaling Exponent Equals 1*.

- Resolves the Boyle–Handelman (1993) Generalized Spectral Conjecture over every real subfield $K \subseteq \mathbb{R}$ whenever every eigenvalue with multiple Jordan blocks is negative real or non-real complex (Theorem 2).
- Resolves both the Weak and Strong Generalized Spectral Conjecture for every matrix with cyclic shift-equivalence module over every dense unital subring $\mathcal{R} \neq \mathbb{Z}$ of $\mathbb{R}$ (Theorem 1).
- Establishes primitive vertex replacement and pre-peeled realizations reaching sharp complex trace boundaries and large-Perron repeated positive real Jordan blocks (Theorem 3, Section 4), alongside a proved rotationally symmetric lag-1 barrier.
- Establishes graded coefficient necessity $e_m(\Lambda) \in \mathcal{R}^m$ over non-unital subrings $1 \notin \mathcal{R}$, full characterizations for discrete and principal scaled subrings, and explicit primitive realizations over the non-principal Dedekind ideal $(2, \sqrt{10}) \trianglelefteq \mathbb{Z}[\sqrt{10}]$ (Theorem 4, Section 5).

## Contents

- `paper/Goel_Boyle_Handelman_1993_Generalized_Spectral_Conjecture.pdf` — Preprint (version 1.13, 27 pages, 4 figures).
- `paper/tex/` — Clean LaTeX source and TikZ figures.
- `supplementary/` — Exact rational matrices and standalone exact-arithmetic verifier for Examples 6.1 and 6.2.

## How to verify Examples 6.1 and 6.2

Requires Python 3 (standard library only; pure exact `fractions.Fraction` arithmetic, no floating point):

```bash
python3 supplementary/verify_examples_6_1_6_2.py
```
