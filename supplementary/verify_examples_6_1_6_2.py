#!/usr/bin/env python3
"""Exact-arithmetic verifier for Examples 6.1 and 6.2 of:
  Dave Goel, "The Boyle--Handelman (1993) generalized spectral conjecture holds
  over subfields for repeated non-real and negative-real Jordan blocks" (2026).

Verifies entrywise nonnegativity, denominator structure, exact power traces,
exact rational ranks for the repeated Jordan blocks, and exact primitivity
exponents k_0 in pure Python integer/Fraction arithmetic (no floating point).
"""

from fractions import Fraction
import json
from pathlib import Path


def load_sparse_matrix(path: Path):
    data = json.loads(path.read_text(encoding="utf-8"))
    dim = int(data["D"])
    nnz = int(data["nnz"])
    edges = data["edges"]
    assert len(edges) == nnz, f"Expected {nnz} edges, got {len(edges)}"
    rows = [[] for _ in range(dim)]
    for i, j, (num, den) in edges:
        val = Fraction(num, den)
        assert val > 0, f"Non-positive entry at ({i},{j}): {val}"
        rows[i].append((j, val))
    return data, dim, rows


def is_2_5_smooth(n: int) -> bool:
    assert n > 0
    while n % 2 == 0:
        n //= 2
    while n % 5 == 0:
        n //= 5
    return n == 1


def exact_rank_mod_primes(dim: int, dense_rows: list[list[Fraction]], primes=(1000000007, 1000000009)) -> int:
    """Compute exact rank over Q via Gaussian elimination over Q (Fraction)."""
    # Exact RREF over Q using Fraction on sparse/dense rows:
    # First check modulo large primes, then confirm exact rank over Q.
    mat = [row[:] for row in dense_rows]
    r = 0
    for col in range(dim):
        pivot = None
        for row_idx in range(r, dim):
            if mat[row_idx][col] != 0:
                pivot = row_idx
                break
        if pivot is None:
            continue
        mat[r], mat[pivot] = mat[pivot], mat[r]
        pv = mat[r][col]
        piv_row = mat[r]
        for row_idx in range(r + 1, dim):
            val = mat[row_idx][col]
            if val != 0:
                factor = val / pv
                cur = mat[row_idx]
                for c in range(col, dim):
                    if piv_row[c] != 0:
                        cur[c] -= factor * piv_row[c]
        r += 1
    return r


def exact_primitivity_exponent(dim: int, rows: list[list[tuple[int, Fraction]]]) -> tuple[int, tuple[int, int]]:
    """Compute exact primitivity exponent k_0 via boolean bitset reachability."""
    full_mask = (1 << dim) - 1
    adj = [0] * dim
    for i, row in enumerate(rows):
        m = 0
        for j, _ in row:
            m |= 1 << j
        adj[i] = m

    def bmul(A, B):
        # Transpose B columns to bitsets
        B_cols = [0] * dim
        for i in range(dim):
            x = B[i]
            bit = 1 << i
            while x:
                lsb = x & -x
                j = lsb.bit_length() - 1
                B_cols[j] |= bit
                x ^= lsb
        out = [0] * dim
        for i in range(dim):
            ai = A[i]
            res = 0
            for j in range(dim):
                if ai & B_cols[j]:
                    res |= 1 << j
            out[i] = res
        return out

    def bpow(A, k):
        res = [1 << i for i in range(dim)]
        base = A
        while k > 0:
            if k & 1:
                res = bmul(res, base)
            base = bmul(base, base)
            k >>= 1
        return res

    # Binary search on exact k_0 after doubling
    hi = 1
    cur = adj
    while any(row != full_mask for row in cur):
        hi *= 2
        cur = bmul(cur, cur)
    lo = hi // 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        pm = bpow(adj, mid)
        if all(row == full_mask for row in pm):
            hi = mid
        else:
            lo = mid
    prev = bpow(adj, hi - 1)
    zero_coord = None
    for i in range(dim):
        if prev[i] != full_mask:
            missing = full_mask ^ prev[i]
            j = (missing & -missing).bit_length() - 1
            zero_coord = (i, j)
            break
    assert zero_coord is not None
    return hi, zero_coord


def verify_traces_from_q(dim: int, rows: list[list[tuple[int, Fraction]]], q_coeffs, max_n: int = 10):
    """Verify tr(A^n) matches Newton power sums of q(t) = 1 + c_1 t + ... + c_k t^k."""
    c = [Fraction(num, den) for num, den in q_coeffs]
    assert c[0] == 1
    k = len(c) - 1
    expected = [Fraction(0)] * (max_n + 1)
    for n in range(1, max_n + 1):
        acc = Fraction(0)
        for m in range(1, min(n, k) + 1):
            if m == n:
                acc -= n * c[n]
            else:
                acc -= c[m] * expected[n - m]
        expected[n] = acc

    # Sparse matrix powers: compute A^n * e_j? Faster: tr(A^n) via sparse power rows
    # Actually track dense vectors of A^n rows only if small, or sparse dict matmul:
    cur = [{j: v for j, v in row} for row in rows]
    for n in range(1, max_n + 1):
        tr_n = sum((cur[i].get(i, Fraction(0)) for i in range(dim)), Fraction(0))
        assert tr_n == expected[n], f"Trace mismatch at n={n}: got {tr_n}, expected {expected[n]}"
        if n < max_n:
            nxt = []
            for i in range(dim):
                acc = {}
                for mid, v1 in cur[i].items():
                    for j, v2 in rows[mid]:
                        acc[j] = acc.get(j, Fraction(0)) + v1 * v2
                nxt.append(acc)
            cur = nxt
    return expected[1:]


def verify_example_6_1(path: Path):
    data, dim, rows = load_sparse_matrix(path)
    assert dim == 247 and data["nnz"] == 457
    for row in rows:
        for _, val in row:
            assert is_2_5_smooth(val.denominator), f"Denominator not 2^a 5^b: {val.denominator}"
    traces = verify_traces_from_q(dim, rows, data["q_coeffs"], max_n=8)
    assert traces[0] == 0, f"Expected trace zero, got {traces[0]}"
    # Build dense A + 2I and compute exact rank over Q
    mat = [[Fraction(0)] * dim for _ in range(dim)]
    for i in range(dim):
        mat[i][i] = Fraction(2)
        for j, v in rows[i]:
            mat[i][j] += v
    rk = exact_rank_mod_primes(dim, mat)
    assert rk == 244 == dim - 3, f"Expected rank(A+2I)=244, got {rk}"
    k0, zc = exact_primitivity_exponent(dim, rows)
    assert k0 == 233, f"Expected k_0=233, got {k0}"
    print(f"Example 6.1 PASS: D={dim}, nnz={data['nnz']}, all dens 2^a 5^b, tr(A)=0, rank(A+2I)={rk}=D-3, k_0={k0} (zero at {zc} for k_0-1)")


def verify_example_6_2(path: Path):
    data, dim, rows = load_sparse_matrix(path)
    assert dim == 204 and data["nnz"] == 723
    traces = verify_traces_from_q(dim, rows, data["q_coeffs"], max_n=8)
    assert traces[0] == Fraction(21, 10)
    assert traces[1] == Fraction(41, 100)
    # Build dense A^2 + I and compute exact rank over Q
    mat = [[Fraction(0)] * dim for _ in range(dim)]
    for i in range(dim):
        mat[i][i] = Fraction(1)
        for mid, v1 in rows[i]:
            for j, v2 in rows[mid]:
                mat[i][j] += v1 * v2
    rk = exact_rank_mod_primes(dim, mat)
    assert rk == 200 == dim - 4, f"Expected rank(A^2+I)=200, got {rk}"
    k0, zc = exact_primitivity_exponent(dim, rows)
    assert k0 == 97, f"Expected k_0=97, got {k0}"
    print(f"Example 6.2 PASS: D={dim}, nnz={data['nnz']}, tr(A)=21/10, tr(A^2)=41/100, rank(A^2+I)={rk}=D-4, k_0={k0} (zero at {zc} for k_0-1)")


def main():
    here = Path(__file__).resolve().parent
    verify_example_6_1(here / "example_6_1_laffey_meehan.json")
    verify_example_6_2(here / "example_6_2_complex_derogatory.json")
    print("ALL SUPPLEMENTARY VERIFICATIONS PASSED IN EXACT RATIONAL ARITHMETIC.")


if __name__ == "__main__":
    main()
