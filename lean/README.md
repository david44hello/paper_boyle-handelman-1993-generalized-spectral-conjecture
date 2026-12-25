<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-11-000063](https://palomar-registry.org/entry?id=PALOMAR-2026-12-11-000063&version=1).**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 11, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_boyle-handelman-1993-generalized-spectral-conjecture/
<!-- LIVE-LINKS-END -->

# The Boyle–Handelman (1993) generalized spectral conjecture holds over subfields for repeated non-real and negative-real Jordan blocks

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_boyle-handelman-1993-generalized-spectral-conjecture).

This directory provides a Lean 4 (`v4.35.0`) formalization of all 25 mapped claims of the paper (`25` distinct declarations in `BoyleHandelmanGSC.Paper.Statements`), with zero custom Lean axioms, zero external mathematical hypotheses, zero `native_decide`, zero `maxHeartbeats` overrides, and zero `sorry` placeholders anywhere in `BoyleHandelmanGSC/` or `RegistrySolution.lean`. Every mapped declaration depends solely on Lean's three standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **All 25 of 25 mapped declarations** are proved unconditionally — covering Theorem 1 (cyclic-cokernel Weak GSC over every dense unital subring $R \subset \mathbb{R}$, $R \ne \mathbb{Z}$, and when $R$ is a subfield $K \subseteq \mathbb{R}$ and the input matrix is over $K$, Strong GSC and $K$-similarity of nonsingular parts; general non-field $\mathrm{SE}$-$R$ to $\mathrm{SSE}$-$R$ lifting via Boyle–Schmieding 2016 Thm. 1.1 and Dedekind-domain $\mathrm{SE}$-$R = \mathrm{SSE}$-$R$ via Boyle–Handelman 1993 Prop. 2.4 are external-literature deductions in the paper, not axioms here), Lemmas 3.1–3.2 (Poincaré positivity and primitive positive polynomial multiples), Appendix A Lemma A.1 (uniform-in-$M$ inductive peeling), Theorem 2 and Remark 3.3 (Derogatory Generalized Spectral Theorem over every subfield $K \subseteq \mathbb{R}$ for repeated non-real and negative-real Jordan blocks, both nonsingular and singular), Lemma 4.1, $m = 1$ sharpness, and Remark 4.2 (primitive Šmigoc–Soto vertex replacement), Proposition 4.3, Theorem 3, and Corollaries 4.4–4.6 (pre-peeled realizations, sharp complex boundary $\lambda_1 > 2$, constructive trace-zero Laffey–Meehan over $\mathbb{Z}[1/2, \gamma]_{\ge 0}$, and universal large-Perron derogatory theorem), Section 4 asymmetric $6 \times 6$ lag-1 example, Proposition 4.7 (rotationally symmetric lag-1 barrier $\lambda_1 \ge 4$), Remark 4.8 (uncovered frontier prototypes), Proposition 5.1, Lemma 5.2, Theorem 4(1)–(3), and Example 5.3 (non-unital subrings, graded necessity, discrete subring classification and scaling reduction to $\mathbb{Z}$ where $\mathbb{Z}$-sufficiency cites Kim–Ormes–Roush 2000 as external literature, principal scaled characterizations, dense non-unital realizations, and explicit realizations over the non-principal Dedekind ideal $(2, \sqrt{10}) \trianglelefteq \mathbb{Z}[\sqrt{10}]$), and Section 6 exact rational matrix certificates Examples 6.1 ($D = 247$, $\mathrm{nnz} = 457$, $k_0 = 233$, $\operatorname{rank}_{\mathbb{Q}}(A + 2I) = 244$) and 6.2 ($D = 204$, $\mathrm{nnz} = 723$, $k_0 = 97$, $\operatorname{rank}_{\mathbb{Q}}(A^2 + I) = 200$) via pure kernel arithmetic.
- `RegistryChallenge.lean` is statement-side Comparator scaffolding (self-contained Mathlib-only, `432` lines, `module` mode, pure term-mode definitions, zero tactic proof blocks, `6` deliberate `sorry` placeholders) comparing 6 flagship 100%-unconditional main theorems (`theorem_1_cyclic_cokernel_gsc`, `theorem_2_derogatory_subfield_gsc`, `theorem_3_prepeeled_derogatory_gsc`, `corollary_4_6_large_perron_derogatory`, `theorem_4_2_principal_scaled_nonunital`, `theorem_4_3_dense_nonunital_realization`) against `RegistrySolution.lean`.

The [guide](WHAT_TO_READ.md) documents every proved result, proof architecture, and how the release was checked.

## How to verify

Install elan, Git, Bash and Python 3 (a full single-threaded `-j1` cold build peaks at ~4 GB RAM on x86_64 Linux). From this directory run

```sh
bash scripts/check.sh
```

On success the last line reads

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
