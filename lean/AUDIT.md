# Kernel axiom audit

Lean reported dependencies for 25 distinct declarations in 25 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BoyleHandelmanGSC.corollary_4_4_sharp_complex` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.corollary_4_5_laffey_meehan` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.corollary_4_6_large_perron_derogatory` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.example_5_3_dedekind_ideal` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.example_6_1_laffey_meehan_cert` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.example_6_2_complex_cert` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.lemma_3_1_poincare` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.lemma_3_2_prim_mult` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.lemma_4_1_m_eq_one_sharpness` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.lemma_4_1_vertex_replacement` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.lemma_5_2_posprod` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.lemma_A_1_inductive_peeling` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.proposition_4_3_prepeel` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.proposition_4_7_lag1_barrier` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.proposition_5_1_graded_necessity` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.remark_3_3_singular_derog` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.remark_4_2_subring_vertex` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.remark_4_6_asymmetric_lag1` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.remark_4_8_uncovered_frontier` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.theorem_1_cyclic_cokernel_gsc` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.theorem_2_derogatory_subfield_gsc` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.theorem_3_prepeeled_derogatory_gsc` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.theorem_4_1_discrete_subrings` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.theorem_4_2_principal_scaled_nonunital` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelmanGSC.theorem_4_3_dense_nonunital_realization` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
