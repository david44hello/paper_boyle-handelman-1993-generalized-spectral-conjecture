Supplementary Data for:
  Dave Goel, "The Boyle--Handelman (1993) generalized spectral conjecture holds
  over subfields for repeated non-real and negative-real Jordan blocks" (2026)

All rights reserved.

Files:
  - example_6_1_laffey_meehan.json
      Exact rational sparse matrix A (247 x 247, 457 nonzero entries in Z[1/2, 1/10]_{>=0})
      realizing the trace-zero Laffey--Meehan spectrum diag(31/10, 29/10, -2, -2, -2)
      with three 1 x 1 Jordan blocks at -2 (rank_Q(A + 2I) = 244, exact k_0 = 233).
  - example_6_2_complex_derogatory.json
      Exact rational sparse matrix A (204 x 204, 723 nonzero entries in Q_{>=0})
      realizing diag(21/10, R_{pi/2}, R_{pi/2}) below the symmetric lag-1 barrier 4
      with two 1 x 1 Jordan blocks at each of +/- i (rank_Q(A^2 + I) = 200, exact k_0 = 97).
  - verify_examples_6_1_6_2.py
      Standalone exact-arithmetic verifier (Python 3 standard library only; no floating point).

How to verify:
  python3 verify_examples_6_1_6_2.py
