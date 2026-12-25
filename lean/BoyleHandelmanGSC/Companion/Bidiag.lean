/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
public import BoyleHandelmanGSC.Defs.Construction
public import BoyleHandelmanGSC.Companion.DenseRing
public import BoyleHandelmanGSC.Companion.CyclePeeling
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace BoyleHandelmanGSC.Companion

open BoyleHandelmanGSC

/-! ### Part 1: Generalized upper-bidiagonal determinant & Section 6 cyclic cokernel -/

/-- Generalized `(n + 1) \times (n + 1)` upper-bidiagonal matrix with column `0` entries `c`,
diagonal entries `d` (with `(0, 0)` = `d 0`), and superdiagonal entries `u`. -/
@[expose] def genBidiag {α : Type*} [Zero α] {n : ℕ}
    (c d : Fin (n + 1) → α) (u : Fin n → α) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) α :=
  fun i j =>
    if i.val = 0 then
      if j.val = 0 then d 0
      else if j.val = 1 then
        if h0 : 0 < n then u ⟨0, h0⟩ else 0
      else 0
    else
      if j.val = 0 then c i
      else if j.val = i.val then d i
      else if j.val = i.val + 1 then
        if hi : i.val < n then u ⟨i.val, hi⟩ else 0
      else 0

/-- Deleting the last row and first column of `genBidiag c d u` yields a lower-triangular
`n \times n` matrix with diagonal entries `u 0, \dots, u (n - 1)`, so its determinant is
`\prod_{i : Fin n} u i`. -/
lemma det_genBidiag_submatrix_last_zero {α : Type*} [CommRing α] {n : ℕ}
    (c d : Fin (n + 1) → α) (u : Fin n → α) :
    ((genBidiag c d u).submatrix Fin.castSucc Fin.succ).det = ∏ i : Fin n, u i := by
  have hlt : ((genBidiag c d u).submatrix Fin.castSucc Fin.succ).IsLowerTriangular := by
    intro i j hij
    change genBidiag c d u i.castSucc j.succ = 0
    unfold genBidiag
    simp only [Fin.val_castSucc, Fin.val_succ]
    have hij_val : i.val < j.val := hij
    by_cases hi0 : i.val = 0
    · simp only [hi0, ite_true]
      have hj0' : j.val ≠ 0 := by omega
      simp [hj0']
    · simp only [hi0, ite_false]
      have hji : j.val + 1 ≠ i.val := by omega
      have hji' : j.val ≠ i.val := by omega
      simp [hji, hji']
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  refine Finset.prod_congr rfl fun i _ => ?_
  change genBidiag c d u i.castSucc i.succ = u i
  unfold genBidiag
  simp only [Fin.val_castSucc, Fin.val_succ]
  by_cases hi0 : i.val = 0
  · have hpos : 0 < n := by omega
    have hi_eq : i = ⟨0, hpos⟩ := Fin.ext hi0
    simp [hpos, hi_eq]
  · simp [hi0, i.isLt]

/-- One-step last-row Laplace recurrence for `genBidiag`. -/
lemma det_genBidiag_succ {α : Type*} [CommRing α] {n : ℕ}
    (c d : Fin (n + 2) → α) (u : Fin (n + 1) → α) :
    (genBidiag c d u).det =
      d (Fin.last (n + 1)) *
        (genBidiag (fun i => c i.castSucc) (fun i => d i.castSucc) (fun i => u i.castSucc)).det +
      (-1 : α) ^ (n + 1) * c (Fin.last (n + 1)) * ∏ i : Fin (n + 1), u i := by
  rw [Matrix.det_succ_row (genBidiag c d u) (Fin.last (n + 1))]
  have hrow : ∀ j : Fin (n + 2),
      genBidiag c d u (Fin.last (n + 1)) j =
        if j = 0 then c (Fin.last (n + 1))
        else if j = Fin.last (n + 1) then d (Fin.last (n + 1))
        else 0 := by
    intro j
    unfold genBidiag
    simp only [Fin.val_last, Nat.succ_ne_zero, ite_false]
    by_cases hj0 : j.val = 0
    · have hjeq : j = 0 := Fin.ext hj0
      simp [hjeq]
    · have hjne0 : j ≠ 0 := fun h => hj0 (congrArg Fin.val h)
      simp only [hj0, hjne0, ite_false]
      by_cases hjlast : j.val = n + 1
      · have hjeq : j = Fin.last (n + 1) := Fin.ext hjlast
        simp [hjeq]
      · have hjnelast : j ≠ Fin.last (n + 1) := fun h => hjlast (congrArg Fin.val h)
        simp [hjlast, hjnelast]
  have hsum : ∑ j : Fin (n + 2),
      (-1 : α) ^ ((Fin.last (n + 1) : Fin (n + 2)).val + j.val) *
        genBidiag c d u (Fin.last (n + 1)) j *
        ((genBidiag c d u).submatrix (Fin.last (n + 1)).succAbove j.succAbove).det =
      (-1 : α) ^ (n + 1 + 0) * c (Fin.last (n + 1)) *
        ((genBidiag c d u).submatrix (Fin.last (n + 1)).succAbove (0 : Fin (n + 2)).succAbove).det +
      (-1 : α) ^ (n + 1 + (n + 1)) * d (Fin.last (n + 1)) *
        ((genBidiag c d u).submatrix (Fin.last (n + 1)).succAbove (Fin.last (n + 1)).succAbove).det := by
    have hne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [← Finset.sum_subset (s₁ := {0, Fin.last (n + 1)}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
      simp [hrow, hne.symm]
    · intro j _ hjnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
      rw [hrow j]
      simp [hjnot.1, hjnot.2]
  rw [hsum]
  -- Simplify signs and submatrices.
  have hsign1 : (-1 : α) ^ (n + 1 + 0) = (-1 : α) ^ (n + 1) := by simp
  have hsign2 : (-1 : α) ^ (n + 1 + (n + 1)) = 1 := by
    rw [← two_mul, pow_mul]; norm_num
  have hsub0 : (genBidiag c d u).submatrix (Fin.last (n + 1)).succAbove (0 : Fin (n + 2)).succAbove =
      (genBidiag c d u).submatrix Fin.castSucc Fin.succ := by
    ext i j
    simp [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero]
  have hsublast :
      (genBidiag c d u).submatrix (Fin.last (n + 1)).succAbove (Fin.last (n + 1)).succAbove =
      genBidiag (fun i => c i.castSucc) (fun i => d i.castSucc) (fun i => u i.castSucc) := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last]
    unfold genBidiag
    simp only [Fin.val_castSucc]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ite_true]
      by_cases hj0 : j.val = 0
      · simp [hj0]
      · simp only [hj0, ite_false]
        by_cases hj1 : j.val = 1
        · simp only [hj1]
          by_cases hn0 : 0 < n
          · have hn1 : 0 < n + 1 := by omega
            simp [hn0, hn1]
          · have hjlt : j.val < n + 1 := j.isLt
            omega
        · simp [hj1]
    · simp only [hi0, ite_false]
      by_cases hj0 : j.val = 0
      · simp [hj0]
      · simp only [hj0, ite_false]
        by_cases hji : j.val = i.val
        · simp [hji]
        · simp only [hji, ite_false]
          by_cases hji1 : j.val = i.val + 1
          · simp only [hji1]
            have hilt : i.val < n := by have := j.isLt; omega
            have hilt1 : i.val < n + 1 := by omega
            simp [hilt, hilt1]
          · simp [hji1]
  rw [hsign1, hsign2, one_mul, hsub0, hsublast, det_genBidiag_submatrix_last_zero]
  ring

/-- `bidiagIB` equals `genBidiag` with the explicit column-0, diagonal, and superdiagonal data. -/
lemma bidiagIB_eq_genBidiag {r : ℕ} (L : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ)
    (a : Polynomial ℝ) (vs : Fin r → Polynomial ℝ) (v0 d0 : Polynomial ℝ) :
    bidiagIB L ks ws a vs v0 d0 =
      genBidiag
        (fun i : Fin (r + 2) =>
          if hi0 : i.val = 0 then 0
          else if hiR : i.val = r + 1 then -(Polynomial.X * v0)
          else -(Polynomial.X * vs ⟨i.val - 1, by omega⟩))
        (fun i : Fin (r + 2) =>
          if hi0 : i.val = 0 then 1 - a
          else if hiR : i.val = r + 1 then 1 - d0
          else 1 - Polynomial.C (ws ⟨i.val - 1, by omega⟩) *
            Polynomial.X ^ (ks ⟨i.val - 1, by omega⟩))
        (fun i : Fin (r + 1) =>
          if hi0 : i.val = 0 then -Polynomial.X ^ (L - 1)
          else -Polynomial.X ^ (ks ⟨i.val - 1, by omega⟩)) := by
  ext i j
  unfold bidiagIB genBidiag
  by_cases hi0 : i.val = 0
  · simp only [hi0, dite_true, ite_true]
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · simp only [hj0, ite_false]
      by_cases hj1 : j.val = 1
      · simp [hj1]
      · simp [hj1]
  · simp only [hi0, dite_false, ite_false]
    by_cases hiR : i.val = r + 1
    · simp only [hiR, dite_true]
      by_cases hj0 : j.val = 0
      · simp [hj0]
      · simp only [hj0, ite_false]
        by_cases hjR : j.val = r + 1
        · simp [hjR]
        · simp [hjR]
    · simp only [hiR, dite_false]
      by_cases hj0 : j.val = 0
      · simp [hj0]
      · simp only [hj0, ite_false]
        by_cases hji : j.val = i.val
        · simp [hji]
        · simp only [hji, ite_false]
          by_cases hji1 : j.val = i.val + 1
          · have hilt : i.val < r + 1 := by omega
            simp [hji1, hilt]
          · simp [hji1]

/-- Section 6 cyclic Laurent cokernel submatrix determinant identity (`C27`):
deleting the bottom row and first column of `I - B(t)` yields determinant
`(-1)^{r + 1} t^{L - 1 + S_r}`. -/
theorem section_6_cyclic_cokernel_submatrix_det_proved
    {r : ℕ} (L : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ)
    (a : Polynomial ℝ) (vs : Fin r → Polynomial ℝ) (v0 d0 : Polynomial ℝ) :
    (deleteLastRowFirstCol (bidiagIB L ks ws a vs v0 d0)).det =
      (-1 : Polynomial ℝ) ^ (r + 1) * Polynomial.X ^ (L - 1 + ∑ j : Fin r, ks j) := by
  have hsub : deleteLastRowFirstCol (bidiagIB L ks ws a vs v0 d0) =
      (bidiagIB L ks ws a vs v0 d0).submatrix Fin.castSucc Fin.succ := rfl
  rw [hsub, bidiagIB_eq_genBidiag, det_genBidiag_submatrix_last_zero]
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
  have hprod : ∏ x : Fin r, (-Polynomial.X ^ (ks x) : Polynomial ℝ) =
      (-1 : Polynomial ℝ) ^ r * Polynomial.X ^ (∑ x : Fin r, ks x) := by
    have h1 : ∀ x : Fin r, (-Polynomial.X ^ (ks x) : Polynomial ℝ) =
        (-1 : Polynomial ℝ) * Polynomial.X ^ (ks x) := fun x => by ring
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  have hneg : (-Polynomial.X ^ (L - 1) : Polynomial ℝ) =
      (-1 : Polynomial ℝ) * Polynomial.X ^ (L - 1) := by ring
  rw [hneg, pow_succ', pow_add]
  ring

/-- Closed-form determinant of `genBidiag` (used for Lemma 2.5 and Section 5 certificates). -/
lemma det_genBidiag_formula {α : Type*} [CommRing α] :
    ∀ (n : ℕ) (c d : Fin (n + 1) → α) (u : Fin n → α),
    (genBidiag c d u).det =
      (∏ i : Fin (n + 1), d i) +
      ∑ k : Fin n,
        (-1 : α) ^ (k.val + 1) * c k.succ *
        (∏ j : Fin n, if j.val ≤ k.val then u j else 1) *
        (∏ j : Fin n, if k.val < j.val then d j.succ else 1) := by
  intro n
  induction n with
  | zero =>
    intro c d u
    have h1 : (genBidiag c d u).det = genBidiag c d u 0 0 := Matrix.det_fin_one _
    rw [h1]
    simp [genBidiag]
  | succ n ih =>
    intro c d u
    rw [det_genBidiag_succ, ih]
    rw [Fin.prod_univ_castSucc (n := n + 1)]
    rw [Fin.sum_univ_castSucc (n := n)]
    rw [mul_add, Finset.mul_sum]
    have h1 : d (Fin.last (n + 1)) * ∏ i : Fin (n + 1), d i.castSucc =
        (∏ i : Fin (n + 1), d i.castSucc) * d (Fin.last (n + 1)) := mul_comm _ _
    rw [h1, add_assoc]
    congr 1
    congr 1
    · -- k = k'.castSucc terms
      refine Finset.sum_congr rfl fun k _ => ?_
      have hprod_u : (∏ j : Fin (n + 1), if j.val ≤ k.castSucc.val then u j else 1) =
          ∏ j : Fin n, if j.val ≤ k.val then u j.castSucc else 1 := by
        rw [Fin.prod_univ_castSucc]
        simp
      have hprod_d : (∏ j : Fin (n + 1), if k.castSucc.val < j.val then d j.succ else 1) =
          (∏ j : Fin n, if k.val < j.val then d j.succ.castSucc else 1) * d (Fin.last (n + 1)) := by
        rw [Fin.prod_univ_castSucc]
        have hlast : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp [Fin.val_last]
        have hcs_j : ∀ j : Fin n, j.castSucc.succ = j.succ.castSucc := fun j => by ext; simp
        simp only [Fin.val_last, Fin.val_castSucc, k.isLt, ite_true, hlast, hcs_j]
      have hcs : k.castSucc.succ = k.succ.castSucc := by ext; simp
      rw [hprod_u, hprod_d, hcs]
      simp only [Fin.val_castSucc]
      ring
    · -- k = Fin.last n term
      have hprod_u : (∏ j : Fin (n + 1), if j.val ≤ (Fin.last n).val then u j else 1) =
          ∏ j : Fin (n + 1), u j := by
        refine Finset.prod_congr rfl fun j _ => ?_
        have hle : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
        simp [Fin.val_last, hle]
      have hprod_d : (∏ j : Fin (n + 1), if (Fin.last n).val < j.val then d j.succ else 1) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        have hnot : ¬ (n < j.val) := by have := j.isLt; omega
        simp [Fin.val_last, hnot]
      have hlast_succ : (Fin.last n).succ = Fin.last (n + 1) := by
        ext; simp [Fin.val_last]
      rw [hprod_u, hprod_d, mul_one, hlast_succ]
      simp [Fin.val_last]

/-- Explicit determinant formula for `bidiagIB` (Lemma 2.5 Step 4 & Section 5):
`\det(I - B(t)) = (1 - a) P (1 - d_0) - \sum_{j=0}^{r-1} t^{L + S_j} v_j (\prod_{s > j} (1 - w_s t^{k_s})) (1 - d_0) - t^{L + S_r} v_0`. -/
theorem det_bidiagIB_eq {r : ℕ} (L : ℕ) (hL : 1 ≤ L) (ks : Fin r → ℕ) (ws : Fin r → ℝ)
    (a : Polynomial ℝ) (vs : Fin r → Polynomial ℝ) (v0 d0 : Polynomial ℝ) :
    (bidiagIB L ks ws a vs v0 d0).det =
      (1 - a) * cyclePoly ks ws * (1 - d0) -
      (∑ j : Fin r,
        Polynomial.X ^ (L + ∑ s : Fin r, if s.val < j.val then ks s else 0) * vs j *
        (∏ s : Fin r, if j.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
        (1 - d0)) -
      Polynomial.X ^ (L + ∑ s : Fin r, ks s) * v0 := by
  rw [bidiagIB_eq_genBidiag, det_genBidiag_formula]
  -- Evaluate the diagonal product ∏ i : Fin (r + 2), d i = (1 - a) * cyclePoly ks ws * (1 - d0).
  have hdiag : (∏ i : Fin (r + 2),
      (if hi0 : i.val = 0 then (1 - a : Polynomial ℝ)
       else if hiR : i.val = r + 1 then 1 - d0
       else 1 - Polynomial.C (ws ⟨i.val - 1, by omega⟩) *
         Polynomial.X ^ (ks ⟨i.val - 1, by omega⟩))) =
      (1 - a) * cyclePoly ks ws * (1 - d0) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
      Nat.succ_ne_zero, Nat.add_sub_cancel]
    have hmid : (∏ x : Fin r,
        if h : x.val + 1 = r + 1 then (1 - d0 : Polynomial ℝ)
        else 1 - Polynomial.C (ws ⟨x.val, by omega⟩) * Polynomial.X ^ (ks ⟨x.val, by omega⟩)) =
        cyclePoly ks ws := by
      unfold cyclePoly
      refine Finset.prod_congr rfl fun x _ => ?_
      have hne : x.val ≠ r := by omega
      simp [hne]
    rw [hmid]
    ring
  rw [hdiag]
  -- Split the sum over k : Fin (r + 1) into k = Fin.last r (the v0 term) and k = j.castSucc (the v_j terms).
  rw [Fin.sum_univ_castSucc]
  -- Simplify the Fin.last r term to -X^(L + S_r) * v0.
  have hlast_term :
      (-1 : Polynomial ℝ) ^ ((Fin.last r).val + 1) *
      (if h0 : (Fin.last r).succ.val = 0 then (0 : Polynomial ℝ)
       else if hR : (Fin.last r).succ.val = r + 1 then -(Polynomial.X * v0)
       else -(Polynomial.X * vs ⟨(Fin.last r).succ.val - 1, by omega⟩)) *
      (∏ j : Fin (r + 1), if j.val ≤ (Fin.last r).val then
        (if hj0 : j.val = 0 then -Polynomial.X ^ (L - 1)
         else -Polynomial.X ^ (ks ⟨j.val - 1, by omega⟩)) else 1) *
      (∏ j : Fin (r + 1), if (Fin.last r).val < j.val then
        (if hj0 : j.succ.val = 0 then 1 - a
         else if hjR : j.succ.val = r + 1 then 1 - d0
         else 1 - Polynomial.C (ws ⟨j.succ.val - 1, by omega⟩) *
           Polynomial.X ^ (ks ⟨j.succ.val - 1, by omega⟩)) else 1) =
      -(Polynomial.X ^ (L + ∑ s : Fin r, ks s) * v0) := by
    have h1 : (Fin.last r).val = r := Fin.val_last r
    have h2 : (Fin.last r).succ.val = r + 1 := by simp [Fin.val_last]
    have hprod_u : (∏ j : Fin (r + 1), if j.val ≤ r then
        (if hj0 : j.val = 0 then (-Polynomial.X ^ (L - 1) : Polynomial ℝ)
         else -Polynomial.X ^ (ks ⟨j.val - 1, by omega⟩)) else 1) =
        (-1 : Polynomial ℝ) ^ (r + 1) * Polynomial.X ^ (L - 1 + ∑ s : Fin r, ks s) := by
      have hall : ∀ j : Fin (r + 1), j.val ≤ r := fun j => Nat.lt_succ_iff.mp j.isLt
      simp only [hall, ite_true]
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
      have hpr : ∏ x : Fin r, (-Polynomial.X ^ (ks x) : Polynomial ℝ) =
          (-1 : Polynomial ℝ) ^ r * Polynomial.X ^ (∑ x : Fin r, ks x) := by
        have hstep : ∀ x : Fin r, (-Polynomial.X ^ (ks x) : Polynomial ℝ) =
            (-1 : Polynomial ℝ) * Polynomial.X ^ (ks x) := fun x => by ring
        simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum]
      rw [hpr]
      have hneg : (-Polynomial.X ^ (L - 1) : Polynomial ℝ) =
          (-1 : Polynomial ℝ) * Polynomial.X ^ (L - 1) := by ring
      rw [hneg, pow_succ', pow_add]
      ring
    have hprod_d : (∏ j : Fin (r + 1), if r < j.val then
        (if hj0 : j.succ.val = 0 then (1 - a : Polynomial ℝ)
         else if hjR : j.succ.val = r + 1 then 1 - d0
         else 1 - Polynomial.C (ws ⟨j.succ.val - 1, by omega⟩) *
           Polynomial.X ^ (ks ⟨j.succ.val - 1, by omega⟩)) else 1) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      have : ¬ (r < j.val) := by have := j.isLt; omega
      simp [this]
    have hc_last : (if h0 : (Fin.last r).succ.val = 0 then (0 : Polynomial ℝ)
        else if hR : (Fin.last r).succ.val = r + 1 then -(Polynomial.X * v0)
        else -(Polynomial.X * vs ⟨(Fin.last r).succ.val - 1, by omega⟩)) =
        -(Polynomial.X * v0) := by
      simp [Fin.val_last]
    rw [hc_last]
    simp only [Fin.val_last]
    rw [hprod_u, hprod_d, mul_one]
    have hsign : (-1 : Polynomial ℝ) ^ (r + 1) * (-1 : Polynomial ℝ) ^ (r + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hexp : (Polynomial.X : Polynomial ℝ) *
        (Polynomial.X : Polynomial ℝ) ^ (L - 1 + ∑ s : Fin r, ks s) =
        (Polynomial.X : Polynomial ℝ) ^ (L + ∑ s : Fin r, ks s) := by
      rw [← pow_succ']
      congr 1; omega
    calc (-1 : Polynomial ℝ) ^ (r + 1) * -(Polynomial.X * v0) *
            ((-1 : Polynomial ℝ) ^ (r + 1) * Polynomial.X ^ (L - 1 + ∑ s : Fin r, ks s))
        = -(((-1 : Polynomial ℝ) ^ (r + 1) * (-1 : Polynomial ℝ) ^ (r + 1)) *
            (Polynomial.X * Polynomial.X ^ (L - 1 + ∑ s : Fin r, ks s)) * v0) := by ring
      _ = -(Polynomial.X ^ (L + ∑ s : Fin r, ks s) * v0) := by rw [hsign, hexp, one_mul]
  -- Simplify each j : Fin r term to -(X^(L + S_j) * vs j * ∏_{s > j} (1 - ws s X^{ks s}) * (1 - d0)).
  have hmid_terms : ∀ j : Fin r,
      (-1 : Polynomial ℝ) ^ (j.castSucc.val + 1) *
      (if h0 : j.castSucc.succ.val = 0 then (0 : Polynomial ℝ)
       else if hR : j.castSucc.succ.val = r + 1 then -(Polynomial.X * v0)
       else -(Polynomial.X * vs ⟨j.castSucc.succ.val - 1, by omega⟩)) *
      (∏ i : Fin (r + 1), if i.val ≤ j.castSucc.val then
        (if hi0 : i.val = 0 then -Polynomial.X ^ (L - 1)
         else -Polynomial.X ^ (ks ⟨i.val - 1, by omega⟩)) else 1) *
      (∏ i : Fin (r + 1), if j.castSucc.val < i.val then
        (if hi0 : i.succ.val = 0 then 1 - a
         else if hiR : i.succ.val = r + 1 then 1 - d0
         else 1 - Polynomial.C (ws ⟨i.succ.val - 1, by omega⟩) *
           Polynomial.X ^ (ks ⟨i.succ.val - 1, by omega⟩)) else 1) =
      -(Polynomial.X ^ (L + ∑ s : Fin r, if s.val < j.val then ks s else 0) * vs j *
        (∏ s : Fin r, if j.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
        (1 - d0)) := by
    intro j
    have hj_ne : j.val ≠ r := by omega
    have hc_val : (if h0 : j.castSucc.succ.val = 0 then (0 : Polynomial ℝ)
        else if hR : j.castSucc.succ.val = r + 1 then -(Polynomial.X * v0)
        else -(Polynomial.X * vs ⟨j.castSucc.succ.val - 1, by omega⟩)) =
        -(Polynomial.X * vs j) := by
      simp [hj_ne]
    have hprod_u : (∏ i : Fin (r + 1), if i.val ≤ j.val then
        (if hi0 : i.val = 0 then (-Polynomial.X ^ (L - 1) : Polynomial ℝ)
         else -Polynomial.X ^ (ks ⟨i.val - 1, by omega⟩)) else 1) =
        (-1 : Polynomial ℝ) ^ (j.val + 1) *
        Polynomial.X ^ (L - 1 + ∑ s : Fin r, if s.val < j.val then ks s else 0) := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, Nat.zero_le, ite_true, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero,
        Nat.add_sub_cancel]
      have hstep : ∀ s : Fin r,
          (if s.val + 1 ≤ j.val then (-Polynomial.X ^ (ks s) : Polynomial ℝ) else 1) =
          (if s.val < j.val then (-1 : Polynomial ℝ) else 1) *
          Polynomial.X ^ (if s.val < j.val then ks s else 0) := by
        intro s
        by_cases hlt : s.val < j.val
        · have hle : s.val + 1 ≤ j.val := by omega
          simp [hlt, hle]
        · have hnle : ¬ (s.val + 1 ≤ j.val) := by omega
          simp [hlt, hnle]
      simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hcard_lt : (Finset.univ.filter (fun s : Fin r => s.val < j.val)).card = j.val := by
        have hbij : Finset.univ.filter (fun s : Fin r => s.val < j.val) =
            (Finset.range j.val).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · intro hs; exact ⟨s.val, Finset.mem_range.mpr hs, Fin.ext rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact Finset.mem_range.mp ha
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro x y h; apply Subtype.ext; exact congrArg Fin.val h
      have hsign_prod : (∏ s : Fin r, if s.val < j.val then (-1 : Polynomial ℝ) else 1) =
          (-1 : Polynomial ℝ) ^ j.val := by
        rw [← Finset.prod_filter, Finset.prod_const, hcard_lt]
      rw [hsign_prod]
      have hneg : (-Polynomial.X ^ (L - 1) : Polynomial ℝ) =
          (-1 : Polynomial ℝ) * Polynomial.X ^ (L - 1) := by ring
      rw [hneg, pow_succ', pow_add]
      ring
    have hprod_d : (∏ i : Fin (r + 1), if j.val < i.val then
        (if hi0 : i.succ.val = 0 then (1 - a : Polynomial ℝ)
         else if hiR : i.succ.val = r + 1 then 1 - d0
         else 1 - Polynomial.C (ws ⟨i.succ.val - 1, by omega⟩) *
           Polynomial.X ^ (ks ⟨i.succ.val - 1, by omega⟩)) else 1) =
        (∏ s : Fin r, if j.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
        (1 - d0) := by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.succ_ne_zero, Fin.val_last, ↓reduceDIte,
        j.isLt, ite_true]
      congr 1
      refine Finset.prod_congr rfl fun s _ => ?_
      have hsne : s.val ≠ r := by omega
      simp [hsne]
    simp only [Fin.val_castSucc]
    rw [hc_val, hprod_u, hprod_d]
    have hsign : (-1 : Polynomial ℝ) ^ (j.val + 1) * (-1 : Polynomial ℝ) ^ (j.val + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hexp : (Polynomial.X : Polynomial ℝ) *
        (Polynomial.X : Polynomial ℝ) ^ (L - 1 + ∑ s : Fin r, if s.val < j.val then ks s else 0) =
        (Polynomial.X : Polynomial ℝ) ^ (L + ∑ s : Fin r, if s.val < j.val then ks s else 0) := by
      rw [← pow_succ']
      congr 1; omega
    calc (-1 : Polynomial ℝ) ^ (j.val + 1) * -(Polynomial.X * vs j) *
            ((-1 : Polynomial ℝ) ^ (j.val + 1) *
              Polynomial.X ^ (L - 1 + ∑ s : Fin r, if s.val < j.val then ks s else 0)) *
            ((∏ s : Fin r, if j.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
              (1 - d0))
        = -(((-1 : Polynomial ℝ) ^ (j.val + 1) * (-1 : Polynomial ℝ) ^ (j.val + 1)) *
            (Polynomial.X * Polynomial.X ^ (L - 1 + ∑ s : Fin r, if s.val < j.val then ks s else 0)) *
            vs j *
            (∏ s : Fin r, if j.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
            (1 - d0)) := by ring
      _ = -(Polynomial.X ^ (L + ∑ s : Fin r, if s.val < j.val then ks s else 0) * vs j *
            (∏ s : Fin r, if j.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
            (1 - d0)) := by rw [hsign, hexp, one_mul]
  rw [hlast_term, Finset.sum_congr rfl fun j _ => hmid_terms j, Finset.sum_neg_distrib]
  ring

/-! ### Part 2: Purely algebraic single-pole asymptotics & Lemma 2.5 -/

/-- Purely algebraic coefficient bound for rational power series `H * \prod (1 - \beta_i t) = r`
over `\mathbb{C}` when every `\|\beta_i\| < \theta'` (`0 < \theta'`). -/
private lemma rational_series_coeff_bound (θ' : ℝ) (hθ' : 0 < θ') :
    ∀ (l : List ℂ), (∀ β ∈ l, ‖β‖ < θ') →
    ∀ (r_poly : Polynomial ℂ) (H : PowerSeries ℂ),
    H * ((l.map fun β => (1 - Polynomial.C β * Polynomial.X : Polynomial ℂ)).prod : PowerSeries ℂ) =
      (r_poly : PowerSeries ℂ) →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖PowerSeries.coeff n H‖ ≤ B * θ' ^ n := by
  intro l
  induction l with
  | nil =>
    intro _ r_poly H hH
    simp only [List.map_nil, List.prod_nil, Polynomial.coe_one, mul_one] at hH
    let B : ℝ := ∑ k ∈ Finset.range (r_poly.natDegree + 1), ‖r_poly.coeff k‖ * θ'⁻¹ ^ k
    refine ⟨B, Finset.sum_nonneg fun k _ => by positivity, fun n => ?_⟩
    rw [hH, Polynomial.coeff_coe]
    by_cases hn : n ≤ r_poly.natDegree
    · have hmem : n ∈ Finset.range (r_poly.natDegree + 1) := Finset.mem_range.mpr (by omega)
      have hterm : ‖r_poly.coeff n‖ * θ'⁻¹ ^ n ≤ B :=
        Finset.single_le_sum (f := fun k => ‖r_poly.coeff k‖ * θ'⁻¹ ^ k)
          (fun k _ => by positivity) hmem
      have hmul := mul_le_mul_of_nonneg_right hterm (pow_nonneg hθ'.le n)
      calc ‖r_poly.coeff n‖ = ‖r_poly.coeff n‖ * (θ'⁻¹ ^ n * θ' ^ n) := by
              rw [← mul_pow, inv_mul_cancel₀ hθ'.ne', one_pow, mul_one]
        _ = (‖r_poly.coeff n‖ * θ'⁻¹ ^ n) * θ' ^ n := by ring
        _ ≤ B * θ' ^ n := hmul
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
      exact mul_nonneg (Finset.sum_nonneg fun k _ => by positivity) (pow_nonneg hθ'.le n)
  | cons β t ih =>
    intro hlt r_poly H hH
    have hβ : ‖β‖ < θ' := hlt β List.mem_cons_self
    have ht : ∀ γ ∈ t, ‖γ‖ < θ' := fun γ hγ => hlt γ (List.mem_cons_of_mem β hγ)
    set H₁ : PowerSeries ℂ := H * ((1 - Polynomial.C β * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ)
    have hH₁ : H₁ * ((t.map fun γ => (1 - Polynomial.C γ * Polynomial.X : Polynomial ℂ)).prod : PowerSeries ℂ) =
        (r_poly : PowerSeries ℂ) := by
      dsimp [H₁]
      rw [mul_assoc]
      simpa [List.map_cons, List.prod_cons, Polynomial.coe_mul] using hH
    rcases ih ht r_poly H₁ hH₁ with ⟨B₁, hB₁, hH₁_bd⟩
    -- Express H = H₁ * (1 - β X)⁻¹ = H₁ * ∑ β^m X^m.
    set geom : PowerSeries ℂ := PowerSeries.mk fun m => β ^ m
    have hgeom_mul : ((1 - Polynomial.C β * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) * geom = 1 := by
      ext m
      have hcoe : ((1 - Polynomial.C β * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) =
          1 - PowerSeries.C β * PowerSeries.X := by
        simp [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
      rw [hcoe, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
      cases m with
      | zero => simp [geom]
      | succ k =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
          PowerSeries.coeff_one]
        simp [pow_succ']
    have hH_eq : H = H₁ * geom := by
      dsimp [H₁]
      rw [mul_assoc, hgeom_mul, mul_one]
    set q : ℝ := ‖β‖ / θ'
    have hq_nonneg : 0 ≤ q := div_nonneg (norm_nonneg β) hθ'.le
    have hq_lt1 : q < 1 := (div_lt_one hθ').mpr hβ
    have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
    refine ⟨B₁ / (1 - q), div_nonneg hB₁ h1q_pos.le, fun n => ?_⟩
    rw [hH_eq, PowerSeries.coeff_mul]
    have hsum_bd : ‖∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 H₁ * PowerSeries.coeff p.2 geom‖ ≤
        ∑ p ∈ Finset.antidiagonal n, B₁ * θ' ^ p.1 * ‖β‖ ^ p.2 := by
      calc ‖∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 H₁ * PowerSeries.coeff p.2 geom‖
          ≤ ∑ p ∈ Finset.antidiagonal n, ‖PowerSeries.coeff p.1 H₁ * PowerSeries.coeff p.2 geom‖ :=
            norm_sum_le _ _
        _ = ∑ p ∈ Finset.antidiagonal n, ‖PowerSeries.coeff p.1 H₁‖ * ‖β‖ ^ p.2 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [norm_mul, PowerSeries.coeff_mk, norm_pow]
        _ ≤ ∑ p ∈ Finset.antidiagonal n, B₁ * θ' ^ p.1 * ‖β‖ ^ p.2 := by
            refine Finset.sum_le_sum fun p _ => ?_
            exact mul_le_mul_of_nonneg_right (hH₁_bd p.1) (pow_nonneg (norm_nonneg β) p.2)
    have hsum_geom : ∑ p ∈ Finset.antidiagonal n, B₁ * θ' ^ p.1 * ‖β‖ ^ p.2 =
        B₁ * θ' ^ n * ∑ k ∈ Finset.range (n + 1), q ^ k := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => B₁ * θ' ^ i * ‖β‖ ^ j)]
      rw [Finset.mul_sum]
      rw [← Finset.sum_range_reflect (fun k => B₁ * θ' ^ n * q ^ k) (n + 1)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : n + 1 - 1 - k = n - k := by omega
      rw [hsub]
      dsimp [q]
      rw [div_pow]
      have hpow : θ' ^ n = θ' ^ k * θ' ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk_le]
      rw [hpow]
      have hne : θ' ^ (n - k) ≠ 0 := pow_ne_zero _ hθ'.ne'
      field_simp [hne]
    have hgeom_le : ∑ k ∈ Finset.range (n + 1), q ^ k ≤ (1 - q)⁻¹ := by
      have h1 : (∑ k ∈ Finset.range (n + 1), q ^ k) * (1 - q) = 1 - q ^ (n + 1) :=
        geom_sum_mul_neg q (n + 1)
      have h2 : 1 - q ^ (n + 1) ≤ 1 := by
        have : 0 ≤ q ^ (n + 1) := pow_nonneg hq_nonneg _; linarith
      rw [← one_div, le_div_iff₀ h1q_pos]
      linarith
    calc ‖∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 H₁ * PowerSeries.coeff p.2 geom‖
        ≤ B₁ * θ' ^ n * ∑ k ∈ Finset.range (n + 1), q ^ k := by rw [← hsum_geom]; exact hsum_bd
      _ ≤ B₁ * θ' ^ n * (1 - q)⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom_le (mul_nonneg hB₁ (pow_nonneg hθ'.le n))
      _ = (B₁ / (1 - q)) * θ' ^ n := by ring

/-- Factor any complex polynomial `Q \in \mathbb{C}[X]` with `Q(0) = 1` into linear factors
`\prod_{β \in l} (1 - β X)` whose reciprocals `β⁻¹` are the roots of `Q`. -/
private lemma complex_poly_factor_one_sub (Q : Polynomial ℂ) (hQ0 : Q.eval 0 = 1) :
    ∃ l : List ℂ,
      Q = (l.map fun β => (1 - Polynomial.C β * Polynomial.X : Polynomial ℂ)).prod ∧
      ∀ β ∈ l, β ≠ 0 ∧ Q.eval β⁻¹ = 0 := by
  have hQ_ne : Q ≠ 0 := fun h => by rw [h, Polynomial.eval_zero] at hQ0; exact zero_ne_one hQ0
  have hsplit : Q.Splits := IsAlgClosed.splits Q
  have hfact := hsplit.eq_prod_roots
  -- Every root r of Q is nonzero (since Q(0) = 1).
  have hroots_nz : ∀ ξ ∈ Q.roots, ξ ≠ 0 := by
    intro ξ hξ h0
    subst h0
    have := (Polynomial.mem_roots hQ_ne).mp hξ
    rw [Polynomial.IsRoot, hQ0] at this
    exact one_ne_zero this
  -- Convert Q.roots (Multiset ℂ) to List ℂ via Quotient.out.
  rcases Quotient.exists_rep Q.roots with ⟨rs, hrs⟩
  have hQ_eq_rs : Q = Polynomial.C Q.leadingCoeff * (rs.map fun ξ => Polynomial.X - Polynomial.C ξ).prod := by
    conv_lhs => rw [hfact, ← hrs]
    rfl
  have hrs_nz : ∀ ξ ∈ rs, ξ ≠ 0 := fun ξ hξ => hroots_nz ξ (by rw [← hrs]; exact Multiset.mem_coe.mpr hξ)
  -- Evaluate at 0: 1 = Q.leadingCoeff * ∏ (-ξ), so Q.leadingCoeff * ∏ (X - ξ) = ∏ (1 - ξ⁻¹ X).
  have h0_eval : Q.leadingCoeff * (rs.map fun ξ => -ξ).prod = 1 := by
    have h := congrArg (Polynomial.eval 0) hQ_eq_rs
    rw [hQ0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_list_prod] at h
    simpa [List.map_map, Function.comp_def] using h.symm
  refine ⟨rs.map (·⁻¹), ?_, ?_⟩
  · -- Show Q = ∏_{ξ ∈ rs} (1 - ξ⁻¹ X).
    have hprod_rel : (rs.map fun ξ => Polynomial.X - Polynomial.C ξ).prod =
        Polynomial.C ((rs.map fun ξ => -ξ).prod) *
          ((rs.map (·⁻¹)).map fun β => (1 - Polynomial.C β * Polynomial.X : Polynomial ℂ)).prod := by
      clear hQ_eq_rs h0_eval hfact hsplit hrs
      induction rs with
      | nil => simp
      | cons ξ t ih =>
        have hξ : ξ ≠ 0 := hrs_nz ξ List.mem_cons_self
        have ht : ∀ γ ∈ t, γ ≠ 0 := fun γ hγ => hrs_nz γ (List.mem_cons_of_mem ξ hγ)
        simp only [List.map_cons, List.prod_cons, map_mul]
        rw [ih ht]
        have hfac : Polynomial.X - Polynomial.C ξ =
            Polynomial.C (-ξ) * (1 - Polynomial.C ξ⁻¹ * Polynomial.X) := by
          rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul, mul_inv_cancel₀ hξ]
          simp [sub_eq_add_neg, add_comm]
        rw [hfac]; ring
    rw [hQ_eq_rs, hprod_rel, ← mul_assoc, ← map_mul, h0_eval, map_one, one_mul]
  · intro β hβ
    rw [List.mem_map] at hβ
    rcases hβ with ⟨ξ, hξ, rfl⟩
    have hξnz : ξ ≠ 0 := hrs_nz ξ hξ
    refine ⟨inv_ne_zero hξnz, ?_⟩
    rw [inv_inv]
    exact (Polynomial.mem_roots hQ_ne).mp (by rw [← hrs]; exact Multiset.mem_coe.mpr hξ)

/-- Purely algebraic single-pole asymptotics for Lemma 2.5 Step 1:
`\alpha_n = C \mu^n + O(\theta'^n)` with `C > 0` and `0 < \theta' < \mu`. -/
lemma bidiag_asymptotics
    (q : Polynomial ℝ) (r : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ)
    (hks : ∀ j : Fin r, 1 ≤ ks j) (hws_pos : ∀ j : Fin r, 0 < ws j)
    (dStar : ℕ) (hdStar : 2 ≤ dStar) (d0 : Polynomial ℝ)
    (hd0_0 : d0.coeff 0 = 0) (hd0_deg : d0.natDegree = dStar)
    (hd0_nonneg : ∀ m : ℕ, 0 ≤ d0.coeff m) (hd0_top : 0 < d0.coeff dStar)
    (μ : ℝ) (hμ_pos : 0 < μ) (hd0_root : d0.eval μ⁻¹ = 1)
    (_hd0_simple : (Polynomial.derivative d0).eval μ⁻¹ ≠ 0)
    (hd0_uniq : ∀ z : ℂ, (1 - d0.map Complex.ofRealHom).eval z = 0 → z ≠ (μ⁻¹ : ℂ) → μ⁻¹ < ‖z‖)
    (hq_neg : q.eval μ⁻¹ < 0)
    (hws_lt : ∀ j : Fin r, ws j < μ ^ (ks j))
    (F : PowerSeries ℝ)
    (hF_mul : F * (cyclePoly ks ws : PowerSeries ℝ) * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) =
      (q : PowerSeries ℝ)) :
    ∃ (C θ' B : ℝ), 0 < C ∧ 0 < θ' ∧ θ' < μ ∧ 0 ≤ B ∧
      ∀ n : ℕ, |(-PowerSeries.coeff n F) - C * μ ^ n| ≤ B * θ' ^ n := by
  -- 1. Factor 1 - d0 = (1 - μ X) * D₁ in Polynomial ℝ.
  have h1d0_root : (1 - d0).eval μ⁻¹ = 0 := by simp [hd0_root]
  have hdvd : (Polynomial.X - Polynomial.C μ⁻¹) ∣ (1 - d0) :=
    Polynomial.dvd_iff_isRoot.mpr h1d0_root
  rcases hdvd with ⟨D0, hD0⟩
  set D₁ : Polynomial ℝ := Polynomial.C (-μ⁻¹) * D0
  have h1d0_fac : 1 - d0 = (1 - Polynomial.C μ * Polynomial.X) * D₁ := by
    dsimp [D₁]
    have hlin : (1 - Polynomial.C μ * Polynomial.X) * Polynomial.C (-μ⁻¹) =
        Polynomial.X - Polynomial.C μ⁻¹ := by
      rw [sub_mul, one_mul, mul_assoc, mul_comm Polynomial.X, ← mul_assoc, ← map_mul,
        mul_neg, mul_inv_cancel₀ hμ_pos.ne']
      simp [sub_eq_add_neg, add_comm]
    rw [← mul_assoc, hlin, ← hD0]
  -- Evaluate D₁ at 0 and at μ⁻¹.
  have hD₁_0 : D₁.eval 0 = 1 := by
    have h := congrArg (Polynomial.eval 0) h1d0_fac
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_zero, sub_zero, one_mul] at h
    rw [← Polynomial.coeff_zero_eq_eval_zero, hd0_0, sub_zero] at h
    exact h.symm
  have hd0'_pos : 0 < (Polynomial.derivative d0).eval μ⁻¹ := by
    rw [Polynomial.eval_eq_sum_range' (n := dStar)]
    · have hterm_nonneg : ∀ i ∈ Finset.range dStar, 0 ≤ (Polynomial.derivative d0).coeff i * μ⁻¹ ^ i := by
        intro i _
        rw [Polynomial.coeff_derivative]
        have := hd0_nonneg (i + 1)
        positivity
      have htop_mem : dStar - 1 ∈ Finset.range dStar := Finset.mem_range.mpr (by omega)
      have htop_pos : 0 < (Polynomial.derivative d0).coeff (dStar - 1) * μ⁻¹ ^ (dStar - 1) := by
        rw [Polynomial.coeff_derivative]
        have hsub : dStar - 1 + 1 = dStar := by omega
        rw [hsub]
        have : (0 : ℝ) < (dStar : ℝ) := by positivity
        positivity
      exact lt_of_lt_of_le htop_pos (Finset.single_le_sum hterm_nonneg htop_mem)
    · have h1 := Polynomial.natDegree_derivative_le d0
      omega
  have hD₁_root : D₁.eval μ⁻¹ = μ⁻¹ * (Polynomial.derivative d0).eval μ⁻¹ := by
    have hderiv := congrArg Polynomial.derivative h1d0_fac
    rw [Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub,
      Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      zero_sub, Polynomial.derivative_C_mul_X] at hderiv
    have hev := congrArg (Polynomial.eval μ⁻¹) hderiv
    simp only [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, mul_inv_cancel₀ hμ_pos.ne',
      sub_self, zero_mul, add_zero] at hev
    have h1 : μ * D₁.eval μ⁻¹ = (Polynomial.derivative d0).eval μ⁻¹ := by linarith
    calc D₁.eval μ⁻¹ = μ⁻¹ * (μ * D₁.eval μ⁻¹) := by field_simp [hμ_pos.ne']
      _ = μ⁻¹ * (Polynomial.derivative d0).eval μ⁻¹ := by rw [h1]
  have hD₁_pos : 0 < D₁.eval μ⁻¹ := by rw [hD₁_root]; positivity
  -- 2. Set Q = P * D₁, C = -q(1/μ) / Q(1/μ) > 0, and factor q + C * Q = (1 - μ X) * r_poly.
  set Q : Polynomial ℝ := cyclePoly ks ws * D₁
  have hP_pos : 0 < (cyclePoly ks ws).eval μ⁻¹ := by
    unfold cyclePoly
    rw [Polynomial.eval_prod]
    refine Finset.prod_pos fun j _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have h1 : ws j * μ⁻¹ ^ (ks j) < 1 := by
      rw [inv_pow, ← div_eq_mul_inv, div_lt_one (pow_pos hμ_pos _)]
      exact hws_lt j
    linarith
  have hQ_pos : 0 < Q.eval μ⁻¹ := by
    dsimp [Q]; rw [Polynomial.eval_mul]; exact mul_pos hP_pos hD₁_pos
  have hQ_0 : Q.eval 0 = 1 := by
    dsimp [Q]; rw [Polynomial.eval_mul, ← Polynomial.coeff_zero_eq_eval_zero,
      cyclePoly_coeff_zero ks ws hks, hD₁_0, one_mul]
  set C : ℝ := -q.eval μ⁻¹ / Q.eval μ⁻¹
  have hC_pos : 0 < C := div_pos (by linarith) hQ_pos
  have hrem_root : (q + Polynomial.C C * Q).eval μ⁻¹ = 0 := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    dsimp [C]; field_simp [hQ_pos.ne']; ring
  rcases Polynomial.dvd_iff_isRoot.mpr hrem_root with ⟨r0, hr0⟩
  set r_poly : Polynomial ℝ := Polynomial.C (-μ⁻¹) * r0
  have hrem_fac : q + Polynomial.C C * Q = (1 - Polynomial.C μ * Polynomial.X) * r_poly := by
    dsimp [r_poly]
    have hlin : (1 - Polynomial.C μ * Polynomial.X) * Polynomial.C (-μ⁻¹) =
        Polynomial.X - Polynomial.C μ⁻¹ := by
      rw [sub_mul, one_mul, mul_assoc, mul_comm Polynomial.X, ← mul_assoc, ← map_mul,
        mul_neg, mul_inv_cancel₀ hμ_pos.ne']
      simp [sub_eq_add_neg, add_comm]
    calc q + Polynomial.C C * Q = (Polynomial.X - Polynomial.C μ⁻¹) * r0 := hr0
      _ = ((1 - Polynomial.C μ * Polynomial.X) * Polynomial.C (-μ⁻¹)) * r0 := by rw [hlin]
      _ = (1 - Polynomial.C μ * Polynomial.X) * (Polynomial.C (-μ⁻¹) * r0) := by rw [mul_assoc]
  -- 3. Power series identity: G * Q = r_poly where G = F + C / (1 - μ X).
  set geomμ : PowerSeries ℝ := PowerSeries.mk fun n => μ ^ n
  have hgeomμ : ((1 - Polynomial.C μ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) * geomμ = 1 := by
    ext n
    have hcoe : ((1 - Polynomial.C μ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) =
        1 - PowerSeries.C μ * PowerSeries.X := by
      simp [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    rw [hcoe, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
    cases n with
    | zero => simp [geomμ]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_one]
      simp [pow_succ']
  set G : PowerSeries ℝ := F + PowerSeries.C C * geomμ
  have hGQ : G * (Q : PowerSeries ℝ) = (r_poly : PowerSeries ℝ) := by
    have hunit : IsUnit ((1 - Polynomial.C μ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        Polynomial.coeff_coe]
      simp
    rcases hunit with ⟨u, hu⟩
    have h1 : ((1 - Polynomial.C μ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) *
        (G * (Q : PowerSeries ℝ)) =
        ((1 - Polynomial.C μ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) *
        (r_poly : PowerSeries ℝ) := by
      calc ((1 - Polynomial.C μ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) *
              (G * (Q : PowerSeries ℝ))
          = F * (cyclePoly ks ws : PowerSeries ℝ) *
              (((1 - Polynomial.C μ * Polynomial.X) * D₁ : Polynomial ℝ) : PowerSeries ℝ) +
            PowerSeries.C C *
              ((((1 - Polynomial.C μ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) * geomμ) *
                (Q : PowerSeries ℝ)) := by
              dsimp [G, Q]; simp only [Polynomial.coe_mul]; ring
        _ = (q : PowerSeries ℝ) + PowerSeries.C C * (Q : PowerSeries ℝ) := by
              rw [← h1d0_fac, hF_mul, hgeomμ, one_mul]
        _ = ((q + Polynomial.C C * Q : Polynomial ℝ) : PowerSeries ℝ) := by
              simp [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C]
        _ = ((1 - Polynomial.C μ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) *
              (r_poly : PowerSeries ℝ) := by
              rw [hrem_fac, Polynomial.coe_mul]
    have h2 : (↑u⁻¹ : PowerSeries ℝ) *
        (((1 - Polynomial.C μ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) *
          (G * (Q : PowerSeries ℝ))) =
        (↑u⁻¹ : PowerSeries ℝ) *
        (((1 - Polynomial.C μ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) *
          (r_poly : PowerSeries ℝ)) :=
      congrArg (fun S => (↑u⁻¹ : PowerSeries ℝ) * S) h1
    simp only [← hu, ← mul_assoc, Units.inv_mul, one_mul] at h2
    exact h2
  -- 4. Factor Q.map ofRealHom over ℂ; every reciprocal root β satisfies ‖β‖ < μ!
  set Qc : Polynomial ℂ := Q.map Complex.ofRealHom
  have hQc0 : Qc.eval 0 = 1 := by
    dsimp [Qc]; rw [Polynomial.eval_map, Polynomial.eval₂_at_zero,
      Polynomial.coeff_zero_eq_eval_zero, hQ_0, map_one]
  rcases complex_poly_factor_one_sub Qc hQc0 with ⟨l, hl_eq, hl_roots⟩
  have hl_lt : ∀ β ∈ l, ‖β‖ < μ := by
    intro β hβ
    rcases hl_roots β hβ with ⟨hβnz, hQc_ev⟩
    have hξ_gt : μ⁻¹ < ‖β⁻¹‖ := by
      have hQev : ((cyclePoly ks ws).map Complex.ofRealHom).eval β⁻¹ = 0 ∨
          (D₁.map Complex.ofRealHom).eval β⁻¹ = 0 := by
        dsimp [Qc, Q] at hQc_ev
        rw [Polynomial.map_mul, Polynomial.eval_mul] at hQc_ev
        exact mul_eq_zero.mp hQc_ev
      rcases hQev with hP0 | hD10
      · -- Root of cyclePoly ks ws: 1 - w_j ξ^{k_j} = 0 ⇒ ‖ξ‖^{k_j} = w_j⁻¹ > μ^{-k_j}.
        unfold cyclePoly at hP0
        rw [Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hP0
        rcases hP0 with ⟨j, _, hj0⟩
        simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          Complex.ofRealHom_eq_coe, sub_eq_zero] at hj0
        have hnorm := congrArg norm hj0
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hws_pos j).le, norm_pow] at hnorm
        have hpow_gt : (μ⁻¹) ^ (ks j) < ‖β⁻¹‖ ^ (ks j) := by
          have h1 : ws j * ‖β⁻¹‖ ^ (ks j) = 1 := hnorm.symm
          have h2 : ws j * (μ⁻¹) ^ (ks j) < 1 := by
            rw [inv_pow, ← div_eq_mul_inv, div_lt_one (pow_pos hμ_pos _)]; exact hws_lt j
          nlinarith [hws_pos j]
        by_contra hle; push Not at hle
        have := pow_le_pow_left₀ (norm_nonneg _) hle (ks j)
        linarith
      · -- Root of D₁: also a root of 1 - d0, and ≠ μ⁻¹ since D₁(μ⁻¹) > 0!
        have h1d0_ev : (1 - d0.map Complex.ofRealHom).eval β⁻¹ = 0 := by
          have hmap := congrArg (Polynomial.map Complex.ofRealHom) h1d0_fac
          rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul] at hmap
          rw [hmap, Polynomial.eval_mul, hD10, mul_zero]
        have hne : β⁻¹ ≠ (μ⁻¹ : ℂ) := by
          intro heq
          rw [heq] at hD10
          have hcast : ((μ⁻¹ : ℝ) : ℂ) = Complex.ofRealHom μ⁻¹ := rfl
          have hinv : (↑μ : ℂ)⁻¹ = ((μ⁻¹ : ℝ) : ℂ) := by push_cast; rfl
          rw [hinv, hcast, Polynomial.eval_map_apply] at hD10
          have : D₁.eval μ⁻¹ = 0 := Complex.ofReal_injective (by simpa using hD10)
          linarith
        exact hd0_uniq β⁻¹ h1d0_ev hne
    rw [norm_inv] at hξ_gt
    exact (inv_lt_inv₀ hμ_pos (norm_pos_iff.mpr hβnz)).mp hξ_gt
  -- Pick θ' ∈ (max_{β ∈ l} ‖β‖, μ) with 0 < θ' < μ.
  set m_max : ℝ := l.foldr (fun β acc => max ‖β‖ acc) 0
  have hm_nonneg : 0 ≤ m_max := by
    dsimp [m_max]
    clear hl_lt hl_roots hl_eq
    induction l with
    | nil => exact le_rfl
    | cons β t ih => exact le_trans ih (le_max_right _ _)
  have hm_ge : ∀ β ∈ l, ‖β‖ ≤ m_max := by
    dsimp [m_max]
    clear hl_lt hl_roots hl_eq hm_nonneg
    induction l with
    | nil => intro β h; cases h
    | cons β t ih =>
      intro γ hγ
      rcases List.mem_cons.mp hγ with rfl | ht
      · exact le_max_left _ _
      · exact le_trans (ih γ ht) (le_max_right _ _)
  have hm_lt : m_max < μ := by
    dsimp [m_max]
    clear hl_roots hl_eq hm_nonneg hm_ge
    induction l with
    | nil => exact hμ_pos
    | cons β t ih =>
      exact max_lt (hl_lt β List.mem_cons_self)
        (ih fun γ hγ => hl_lt γ (List.mem_cons_of_mem β hγ))
  set θ' : ℝ := (m_max + μ) / 2
  have hθ'_pos : 0 < θ' := by dsimp [θ']; linarith
  have hθ'_lt : θ' < μ := by dsimp [θ']; linarith
  have hl_lt_θ' : ∀ β ∈ l, ‖β‖ < θ' := fun β hβ => by
    have := hm_ge β hβ; dsimp [θ']; linarith
  -- Apply rational_series_coeff_bound to G.map ofRealHom.
  set Gc : PowerSeries ℂ := PowerSeries.map Complex.ofRealHom G
  have hGc_mul : Gc * ((l.map fun β => (1 - Polynomial.C β * Polynomial.X : Polynomial ℂ)).prod : PowerSeries ℂ) =
      ((r_poly.map Complex.ofRealHom : Polynomial ℂ) : PowerSeries ℂ) := by
    rw [← hl_eq]
    have hmap := congrArg (PowerSeries.map Complex.ofRealHom) hGQ
    rw [map_mul] at hmap
    have hpoly_map : ∀ P : Polynomial ℝ,
        PowerSeries.map Complex.ofRealHom (P : PowerSeries ℝ) =
        ((P.map Complex.ofRealHom : Polynomial ℂ) : PowerSeries ℂ) := fun P => by
      ext n; simp [PowerSeries.coeff_map, Polynomial.coeff_coe]
    rwa [hpoly_map Q, hpoly_map r_poly] at hmap
  rcases rational_series_coeff_bound θ' hθ'_pos l hl_lt_θ' (r_poly.map Complex.ofRealHom) Gc hGc_mul with
    ⟨B, hB, hGc_bd⟩
  refine ⟨C, θ', B, hC_pos, hθ'_pos, hθ'_lt, hB, fun n => ?_⟩
  have hGn : PowerSeries.coeff n G = PowerSeries.coeff n F + C * μ ^ n := by
    dsimp [G, geomμ]
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  have hnorm_G : |(-PowerSeries.coeff n F) - C * μ ^ n| = ‖PowerSeries.coeff n Gc‖ := by
    have hcoeff_Gc : PowerSeries.coeff n Gc = ((PowerSeries.coeff n G : ℝ) : ℂ) :=
      PowerSeries.coeff_map Complex.ofRealHom n G
    rw [hcoeff_Gc, Complex.norm_real, Real.norm_eq_abs, hGn]
    rw [← abs_neg]; congr 1; ring
  rw [hnorm_G]
  exact hGc_bd n

/-- Lemma 2.5 (Explicit `(R + 2) \times (R + 2)` upper-bidiagonal realization matrix, `C08`). -/
theorem lemma_2_5_bidiag_proved (R : Subring ℝ)
    (q : Polynomial ℝ) (_hq0 : q.coeff 0 = 1) (_hqR : ∀ n : ℕ, q.coeff n ∈ R)
    (r : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ)
    (hks : ∀ j : Fin r, 1 ≤ ks j) (hws : ∀ j : Fin r, RPos R (ws j))
    (dStar : ℕ) (hdStar : 2 ≤ dStar) (d0 : Polynomial ℝ)
    (hd0_0 : d0.coeff 0 = 0) (hd0_deg : d0.natDegree = dStar)
    (hd0_R : ∀ m : ℕ, RNonneg R (d0.coeff m))
    (hd0_top : 0 < d0.coeff dStar)
    (μ : ℝ) (hμ_pos : 0 < μ) (hd0_root : d0.eval μ⁻¹ = 1)
    (_hd0_simple : (Polynomial.derivative d0).eval μ⁻¹ ≠ 0)
    (hd0_uniq : ∀ z : ℂ, (1 - d0.map Complex.ofRealHom).eval z = 0 → z ≠ (μ⁻¹ : ℂ) → μ⁻¹ < ‖z‖)
    (hq_neg : q.eval μ⁻¹ < 0)
    (hws_lt : ∀ j : Fin r, ws j < μ ^ (ks j))
    (F : PowerSeries ℝ)
    (hF_mul : F * (cyclePoly ks ws : PowerSeries ℝ) * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) =
      (q : PowerSeries ℝ))
    (hF_0 : PowerSeries.coeff 0 F = 1)
    (hF_nonneg : ∀ n : ℕ, 1 ≤ n → RNonneg R (-PowerSeries.coeff n F)) :
    ∃ L₀ : ℕ, max 2 (q.natDegree + 1) ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L →
        let a : Polynomial ℝ :=
          ∑ n ∈ Finset.Icc 1 (L - 1), Polynomial.C (-PowerSeries.coeff n F) * Polynomial.X ^ n
        ∃ (vs : Fin r → Polynomial ℝ) (v0 : Polynomial ℝ),
          0 < -PowerSeries.coeff (L - 1) F ∧
          (∀ j : Fin r, (vs j).natDegree = ks j - 1 ∧
            (∀ m : ℕ, m < ks j → RPos R ((vs j).coeff m)) ∧
            (∀ m : ℕ, ks j ≤ m → (vs j).coeff m = 0)) ∧
          v0.natDegree = dStar - 1 ∧
          (∀ m : ℕ, m < dStar → RPos R (v0.coeff m)) ∧
          (∀ m : ℕ, dStar ≤ m → v0.coeff m = 0) ∧
          (∀ i j : Fin (r + 2),
            (bidiagB L ks ws a vs v0 d0 i j).coeff 0 = 0 ∧
            ∀ m : ℕ, RNonneg R ((bidiagB L ks ws a vs v0 d0 i j).coeff m)) ∧
          (bidiagIB L ks ws a vs v0 d0).det = q := by
  -- Prefix products P_j and degree sums S_j.
  let prefP : ℕ → Polynomial ℝ := fun j =>
    ∏ s : Fin r, if s.val < j then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1
  let prefS : ℕ → ℕ := fun j =>
    ∑ s : Fin r, if s.val < j then ks s else 0
  have hprefP_R : ∀ j m : ℕ, (prefP j).coeff m ∈ R := by
    intro j
    have hmem : ∀ (S : Finset (Fin r)),
        ∀ m : ℕ, (∏ s ∈ S, if s.val < j then
          (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1).coeff m ∈ R := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro m; simp only [Finset.prod_empty, Polynomial.coeff_one]
        split_ifs
        · exact R.one_mem
        · exact R.zero_mem
      | insert x S hx ih =>
        intro m
        rw [Finset.prod_insert hx, Polynomial.coeff_mul]
        refine R.sum_mem fun p _ => R.mul_mem ?_ (ih p.2)
        split_ifs
        · rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          refine R.sub_mem (by split_ifs; exact R.one_mem; exact R.zero_mem)
            (R.mul_mem (hws x).1 (by split_ifs; exact R.one_mem; exact R.zero_mem))
        · rw [Polynomial.coeff_one]; split_ifs; exact R.one_mem; exact R.zero_mem
    exact hmem Finset.univ
  have hprefP_deg : ∀ j : ℕ, (prefP j).natDegree ≤ prefS j := by
    intro j
    have hdeg : ∀ (S : Finset (Fin r)),
        (∏ s ∈ S, if s.val < j then
          (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1).natDegree ≤
          ∑ s ∈ S, if s.val < j then ks s else 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert x S hx ih =>
        rw [Finset.prod_insert hx, Finset.sum_insert hx]
        refine le_trans Polynomial.natDegree_mul_le (Nat.add_le_add ?_ ih)
        split_ifs
        · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
          exact le_trans Polynomial.natDegree_mul_le (by simp)
        · simp
    exact hdeg Finset.univ
  have hprefP_eval_pos : ∀ j : ℕ, 0 < (prefP j).eval μ⁻¹ := by
    intro j
    dsimp [prefP]
    rw [Polynomial.eval_prod]
    refine Finset.prod_pos fun s _ => ?_
    split_ifs
    · simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have h1 : ws s * μ⁻¹ ^ (ks s) < 1 := by
        rw [inv_pow, ← div_eq_mul_inv, div_lt_one (pow_pos hμ_pos _)]
        exact hws_lt s
      linarith
    · simp
  have hprefP_r : prefP r = cyclePoly ks ws := by
    dsimp [prefP, cyclePoly]
    refine Finset.prod_congr rfl fun s _ => by simp [s.isLt]
  have hprefS_r : prefS r = ∑ s : Fin r, ks s := by
    dsimp [prefS]
    refine Finset.sum_congr rfl fun s _ => by simp [s.isLt]
  -- Step 1: Single-pole asymptotics α_n = C μ^n + O(θ'^n).
  rcases bidiag_asymptotics q r ks ws hks (fun j => (hws j).2) dStar hdStar d0
      hd0_0 hd0_deg (fun m => (hd0_R m).2) hd0_top μ hμ_pos hd0_root _hd0_simple
      hd0_uniq hq_neg hws_lt F hF_mul with
    ⟨C, θ', B, hC_pos, hθ'_pos, hθ'_lt, hB_nonneg, h_asymp⟩
  -- Define Aser := 1 - F = ∑_{n ≥ 1} α_n X^n.
  set Aser : PowerSeries ℝ := 1 - F
  have hAser_coeff : ∀ n : ℕ, PowerSeries.coeff n Aser = if n = 0 then 0 else -PowerSeries.coeff n F := by
    intro n
    dsimp [Aser]
    rw [map_sub, PowerSeries.coeff_one]
    cases n with
    | zero => simp [hF_0]
    | succ m => simp
  have hAser_R : ∀ n : ℕ, PowerSeries.coeff n Aser ∈ R := by
    intro n
    rw [hAser_coeff]
    split_ifs
    · exact R.zero_mem
    · exact (hF_nonneg n (by omega)).1
  -- Asymptotic bound for [t^n](prefP j * Aser) when n ≥ prefS j + 1:
  -- [t^n](prefP j * Aser) = C * (prefP j).eval μ⁻¹ * μ^n + err, with |err| ≤ B_j * θ'^n.
  have hPA_asymp : ∀ j : ℕ, ∃ Bj : ℝ, 0 ≤ Bj ∧
      ∀ n : ℕ, prefS j + 1 ≤ n →
        |PowerSeries.coeff n ((prefP j : PowerSeries ℝ) * Aser) -
          C * (prefP j).eval μ⁻¹ * μ ^ n| ≤ Bj * θ' ^ n := by
    intro j
    let Bj : ℝ := B * ∑ u ∈ Finset.range (prefS j + 1), |(prefP j).coeff u| * θ'⁻¹ ^ u
    refine ⟨Bj, mul_nonneg hB_nonneg (Finset.sum_nonneg fun u _ => by positivity), fun n hn => ?_⟩
    have hcoeff_eq : PowerSeries.coeff n ((prefP j : PowerSeries ℝ) * Aser) =
        ∑ u ∈ Finset.range (prefS j + 1), (prefP j).coeff u * (-PowerSeries.coeff (n - u) F) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun u v => PowerSeries.coeff u (prefP j : PowerSeries ℝ) * PowerSeries.coeff v Aser)]
      have hsub_range : Finset.range (prefS j + 1) ⊆ Finset.range (n + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub_range]
      · refine Finset.sum_congr rfl fun u hu => ?_
        have hu_le : u ≤ prefS j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        have hnu : n - u ≠ 0 := by omega
        rw [Polynomial.coeff_coe, hAser_coeff]
        simp [hnu]
      · intro u _ hunot
        have hu_gt : prefS j < u := by
          rw [Finset.mem_range] at hunot; omega
        rw [Polynomial.coeff_coe,
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hprefP_deg j) hu_gt), zero_mul]
    have hmain_eq : C * (prefP j).eval μ⁻¹ * μ ^ n =
        ∑ u ∈ Finset.range (prefS j + 1), (prefP j).coeff u * (C * μ ^ (n - u)) := by
      rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (hprefP_deg j) (Nat.lt_succ_self _))]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu_le : u ≤ prefS j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hpow : μ ^ n = μ ^ u * μ ^ (n - u) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hpow, inv_pow]
      have hne : μ ^ u ≠ 0 := pow_ne_zero u hμ_pos.ne'
      field_simp [hne]
    rw [hcoeff_eq, hmain_eq, ← Finset.sum_sub_distrib]
    calc |∑ u ∈ Finset.range (prefS j + 1),
            ((prefP j).coeff u * (-PowerSeries.coeff (n - u) F) -
              (prefP j).coeff u * (C * μ ^ (n - u)))|
        ≤ ∑ u ∈ Finset.range (prefS j + 1),
            |(prefP j).coeff u * ((-PowerSeries.coeff (n - u) F) - C * μ ^ (n - u))| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun u _ => ?_)
          rw [mul_sub]
      _ ≤ ∑ u ∈ Finset.range (prefS j + 1), |(prefP j).coeff u| * (B * θ' ^ (n - u)) := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (h_asymp (n - u)) (abs_nonneg _)
      _ = Bj * θ' ^ n := by
          dsimp [Bj]
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u hu => ?_
          have hu_le : u ≤ prefS j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
          have hpow : θ' ^ n = θ' ^ u * θ' ^ (n - u) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          rw [hpow, inv_pow]
          have hne : θ' ^ u ≠ 0 := pow_ne_zero u hθ'_pos.ne'
          field_simp [hne]
  -- Choose uniform error constant M_err and positive floor m_min across j ≤ r and v0 terms.
  choose B_pref hB_pref_nonneg hB_pref_bd using hPA_asymp
  let M_err : ℝ := max B (max (∑ j ∈ Finset.range (r + 1), B_pref j)
      (B_pref r * (1 + ∑ s ∈ Finset.range (dStar + 1), d0.coeff s * θ'⁻¹ ^ s)))
  have hM_nonneg : 0 ≤ M_err := le_trans hB_nonneg (le_max_left _ _)
  let d0_floor : ℝ := d0.coeff dStar * μ⁻¹ ^ dStar
  have hd0_floor_pos : 0 < d0_floor := by positivity
  have hP_min : ∃ Pmin : ℝ, 0 < Pmin ∧ ∀ j : ℕ, j ≤ r → Pmin ≤ (prefP j).eval μ⁻¹ := by
    let S := Finset.range (r + 1)
    have hne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩
    refine ⟨S.inf' hne (fun j => (prefP j).eval μ⁻¹), ?_, fun j hj => ?_⟩
    · rw [Finset.lt_inf'_iff]; intro j _; exact hprefP_eval_pos j
    · exact Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
  rcases hP_min with ⟨Pmin, hPmin_pos, hPmin_le⟩
  let m_min : ℝ := min C (min (C * Pmin) (C * Pmin * d0_floor))
  have hm_min_pos : 0 < m_min :=
    lt_min hC_pos (lt_min (mul_pos hC_pos hPmin_pos) (mul_pos (mul_pos hC_pos hPmin_pos) hd0_floor_pos))
  -- Choose L₁ such that M_err * (θ'/μ)^(L₁ - 1) < m_min.
  have hratio_lt1 : θ' / μ < 1 := (div_lt_one hμ_pos).mpr hθ'_lt
  have hratio_nonneg : 0 ≤ θ' / μ := div_nonneg hθ'_pos.le hμ_pos.le
  have htend : Filter.Tendsto (fun n : ℕ => (θ' / μ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt1
  have hε_pos : 0 < m_min / (M_err + 1) := div_pos hm_min_pos (by linarith)
  rcases (Metric.tendsto_atTop.mp htend) (m_min / (M_err + 1)) hε_pos with ⟨N_asymp, hN_asymp⟩
  let L₀ : ℕ := max (max 2 (q.natDegree + 1)) (max (dStar + 1) (N_asymp + 2))
  refine ⟨L₀, le_max_left _ _, fun L hL => ?_⟩
  have hL2 : 2 ≤ L := le_trans (le_trans (le_max_left 2 _) (le_max_left _ _)) hL
  have hLq : q.natDegree + 1 ≤ L := le_trans (le_trans (le_max_right 2 _) (le_max_left _ _)) hL
  have hLd : dStar + 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLN : N_asymp + 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hratio_small : ∀ n : ℕ, L - 1 ≤ n → M_err * θ' ^ n < m_min * μ ^ n := by
    intro n hn
    have hdist := hN_asymp n (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hratio_nonneg n)] at hdist
    have h1 : M_err * (θ' / μ) ^ n < m_min := by
      calc M_err * (θ' / μ) ^ n
          ≤ (M_err + 1) * (θ' / μ) ^ n :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hratio_nonneg n)
        _ < (M_err + 1) * (m_min / (M_err + 1)) :=
            mul_lt_mul_of_pos_left hdist (by linarith)
        _ = m_min := by field_simp [show M_err + 1 ≠ 0 by linarith]
    have hmul := mul_lt_mul_of_pos_right h1 (pow_pos hμ_pos n)
    rwa [mul_assoc, div_pow, div_mul_cancel₀ _ (pow_ne_zero n hμ_pos.ne')] at hmul
  -- Construct R_j, v_j, and v0 using the zero-subtraction formula R_j(m) = [t^{L + S_j + m}](P_j * Aser)!
  let Rser : ℕ → PowerSeries ℝ := fun j =>
    PowerSeries.mk fun m => PowerSeries.coeff (L + prefS j + m) ((prefP j : PowerSeries ℝ) * Aser)
  let vs : Fin r → Polynomial ℝ := fun j =>
    ∑ m ∈ Finset.range (ks j), Polynomial.C (PowerSeries.coeff m (Rser j.val)) * Polynomial.X ^ m
  let v0ser : PowerSeries ℝ := ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) * Rser r
  let v0 : Polynomial ℝ :=
    ∑ m ∈ Finset.range dStar, Polynomial.C (PowerSeries.coeff m v0ser) * Polynomial.X ^ m
  -- Check α_{L-1} > 0.
  have hα_L1_pos : 0 < -PowerSeries.coeff (L - 1) F := by
    have h1 := h_asymp (L - 1)
    have h2 := hratio_small (L - 1) le_rfl
    have hB_le : B ≤ M_err := le_max_left _ _
    have hm_le : m_min ≤ C := min_le_left _ _
    have h3 : B * θ' ^ (L - 1) < C * μ ^ (L - 1) := by
      calc B * θ' ^ (L - 1) ≤ M_err * θ' ^ (L - 1) :=
              mul_le_mul_of_nonneg_right hB_le (pow_nonneg hθ'_pos.le _)
        _ < m_min * μ ^ (L - 1) := h2
        _ ≤ C * μ ^ (L - 1) := mul_le_mul_of_nonneg_right hm_le (pow_nonneg hμ_pos.le _)
    have h4 := (abs_le.mp h1).1
    linarith
  -- Check vs j properties: coeff m ∈ R_+ for m < ks j, 0 for m ≥ ks j, natDegree = ks j - 1.
  have hvs_coeff : ∀ (j : Fin r) (m : ℕ),
      (vs j).coeff m = if m < ks j then PowerSeries.coeff m (Rser j.val) else 0 := by
    intro j m
    dsimp [vs]
    rw [Polynomial.finsetSum_coeff]
    by_cases hm : m < ks j
    · rw [Finset.sum_eq_single m]
      · simp [hm]
      · intro b _ hbm; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hbm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
    · rw [Finset.sum_eq_zero]
      · simp [hm]
      · intro b hb
        have hbm : b ≠ m := by have := Finset.mem_range.mp hb; omega
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hbm]
  have hRser_R : ∀ j m : ℕ, PowerSeries.coeff m (Rser j) ∈ R := by
    intro j m
    dsimp [Rser]
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    refine R.sum_mem fun p _ => R.mul_mem ?_ (hAser_R p.2)
    rw [Polynomial.coeff_coe]
    exact hprefP_R j p.1
  have hRser_pos : ∀ j : ℕ, j ≤ r → ∀ m : ℕ, 0 < PowerSeries.coeff m (Rser j) := by
    intro j hj m
    dsimp [Rser]
    rw [PowerSeries.coeff_mk]
    have hn : prefS j + 1 ≤ L + prefS j + m := by omega
    have h1 := hB_pref_bd j (L + prefS j + m) hn
    have h2 := hratio_small (L + prefS j + m) (by omega)
    have hBj_le : B_pref j ≤ M_err := by
      have hmem : j ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
      have hsum : B_pref j ≤ ∑ i ∈ Finset.range (r + 1), B_pref i :=
        Finset.single_le_sum (fun i _ => hB_pref_nonneg i) hmem
      have h1 : (∑ i ∈ Finset.range (r + 1), B_pref i) ≤
          max (∑ i ∈ Finset.range (r + 1), B_pref i)
            (B_pref r * (1 + ∑ s ∈ Finset.range (dStar + 1), d0.coeff s * θ'⁻¹ ^ s)) :=
        le_max_left _ _
      have h2 : max (∑ i ∈ Finset.range (r + 1), B_pref i)
            (B_pref r * (1 + ∑ s ∈ Finset.range (dStar + 1), d0.coeff s * θ'⁻¹ ^ s)) ≤ M_err :=
        le_max_right _ _
      exact le_trans hsum (le_trans h1 h2)
    have hm_le : m_min ≤ C * (prefP j).eval μ⁻¹ := by
      have hm1 : m_min ≤ C * Pmin := le_trans (min_le_right _ _) (min_le_left _ _)
      exact le_trans hm1 (mul_le_mul_of_nonneg_left (hPmin_le j hj) hC_pos.le)
    have h3 : B_pref j * θ' ^ (L + prefS j + m) < C * (prefP j).eval μ⁻¹ * μ ^ (L + prefS j + m) :=
      calc B_pref j * θ' ^ (L + prefS j + m)
          ≤ M_err * θ' ^ (L + prefS j + m) :=
            mul_le_mul_of_nonneg_right hBj_le (pow_nonneg hθ'_pos.le _)
        _ < m_min * μ ^ (L + prefS j + m) := h2
        _ ≤ C * (prefP j).eval μ⁻¹ * μ ^ (L + prefS j + m) :=
            mul_le_mul_of_nonneg_right hm_le (pow_nonneg hμ_pos.le _)
    have h4 := (abs_le.mp h1).1
    linarith
  have hvs_props : ∀ j : Fin r, (vs j).natDegree = ks j - 1 ∧
      (∀ m : ℕ, m < ks j → RPos R ((vs j).coeff m)) ∧
      (∀ m : ℕ, ks j ≤ m → (vs j).coeff m = 0) := by
    intro j
    have hpos : ∀ m : ℕ, m < ks j → RPos R ((vs j).coeff m) := fun m hm => by
      rw [hvs_coeff]; simp [hm]
      exact ⟨hRser_R j.val m, hRser_pos j.val (by omega) m⟩
    have hzero : ∀ m : ℕ, ks j ≤ m → (vs j).coeff m = 0 := fun m hm => by
      rw [hvs_coeff]; simp [show ¬ m < ks j by omega]
    refine ⟨?_, hpos, hzero⟩
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm; exact hzero m (by have := hks j; omega)
    · apply Polynomial.le_natDegree_of_ne_zero
      exact (hpos (ks j - 1) (by have := hks j; omega)).2.ne'
  -- Check v0ser vanishes for m ≥ dStar!
  have hv0ser_van : ∀ m : ℕ, dStar ≤ m → PowerSeries.coeff m v0ser = 0 := by
    intro m hm
    have hcoeff_1d0 : ∀ s : ℕ, dStar < s →
        PowerSeries.coeff s ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) = 0 := by
      intro s hs
      rw [Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [show s ≠ 0 by omega]
    have h_eq : PowerSeries.coeff m v0ser =
        PowerSeries.coeff (L + prefS r + m)
          (((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) * ((prefP r : PowerSeries ℝ) * Aser)) := by
      dsimp [v0ser, Rser]
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun u v => PowerSeries.coeff u ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) *
              PowerSeries.coeff v (Rser r)),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun u v => PowerSeries.coeff u ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) *
              PowerSeries.coeff v ((prefP r : PowerSeries ℝ) * Aser))]
      have hsub1 : Finset.range (dStar + 1) ⊆ Finset.range (m + 1) := Finset.range_mono (by omega)
      have hsub2 : Finset.range (dStar + 1) ⊆ Finset.range (L + prefS r + m + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub1, ← Finset.sum_subset hsub2]
      · refine Finset.sum_congr rfl fun s hs => ?_
        have hs_le : s ≤ dStar := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        dsimp [Rser]
        rw [PowerSeries.coeff_mk]
        have hidx : L + prefS r + (m - s) = L + prefS r + m - s := by omega
        rw [hidx]
      · intro s _ hsnot
        rw [Finset.mem_range] at hsnot
        rw [hcoeff_1d0 s (by omega), zero_mul]
      · intro s _ hsnot
        rw [Finset.mem_range] at hsnot
        rw [hcoeff_1d0 s (by omega), zero_mul]
    rw [h_eq]
    have hpoly_eq : ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) * ((prefP r : PowerSeries ℝ) * Aser) =
        (((1 - d0) * cyclePoly ks ws - q : Polynomial ℝ) : PowerSeries ℝ) := by
      rw [hprefP_r]
      dsimp [Aser]
      calc ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) * ((cyclePoly ks ws : PowerSeries ℝ) * (1 - F))
          = ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) * (cyclePoly ks ws : PowerSeries ℝ) -
            F * (cyclePoly ks ws : PowerSeries ℝ) * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) := by ring
        _ = ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) * (cyclePoly ks ws : PowerSeries ℝ) -
            (q : PowerSeries ℝ) := by rw [hF_mul]
        _ = (((1 - d0) * cyclePoly ks ws - q : Polynomial ℝ) : PowerSeries ℝ) := by
            simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_one]
    rw [hpoly_eq, Polynomial.coeff_coe]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hdeg1 : ((1 - d0) * cyclePoly ks ws).natDegree ≤ dStar + prefS r := by
      refine le_trans Polynomial.natDegree_mul_le (Nat.add_le_add ?_ ?_)
      · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by omega))
      · rw [← hprefP_r]; exact hprefP_deg r
    have hdeg2 : ((1 - d0) * cyclePoly ks ws - q).natDegree ≤ max (dStar + prefS r) q.natDegree :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le_max hdeg1 le_rfl)
    omega
  -- Check v0ser coeff m ∈ R_+ for 0 ≤ m < dStar!
  have hv0ser_R : ∀ m : ℕ, PowerSeries.coeff m v0ser ∈ R := by
    intro m
    dsimp [v0ser]
    rw [PowerSeries.coeff_mul]
    refine R.sum_mem fun p _ => R.mul_mem ?_ (hRser_R r p.2)
    rw [Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_one]
    exact R.sub_mem (by split_ifs; exact R.one_mem; exact R.zero_mem) (hd0_R p.1).1
  have hv0ser_pos : ∀ m : ℕ, m < dStar → 0 < PowerSeries.coeff m v0ser := by
    intro m hm
    have hexpand : PowerSeries.coeff m v0ser =
        PowerSeries.coeff m (Rser r) -
          ∑ s ∈ Finset.range (m + 1), d0.coeff s * PowerSeries.coeff (m - s) (Rser r) := by
      dsimp [v0ser]
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun s v => PowerSeries.coeff s ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) *
          PowerSeries.coeff v (Rser r))]
      have h1 : ∀ s ∈ Finset.range (m + 1),
          PowerSeries.coeff s ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) * PowerSeries.coeff (m - s) (Rser r) =
          (if s = 0 then PowerSeries.coeff m (Rser r) else 0) -
            d0.coeff s * PowerSeries.coeff (m - s) (Rser r) := by
        intro s _
        rw [Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_one]
        split_ifs with hs0
        · subst hs0; simp [sub_mul]
        · simp
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single 0]
      · simp
      · intro s _ hs0; simp [hs0]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) hnot
    -- Bound tail sum: 1 - ∑_{s=0}^m d0_s μ^{-s} ≥ d0_floor = d0_{dStar} μ^{-dStar}.
    have htail_ge : d0_floor ≤ 1 - ∑ s ∈ Finset.range (m + 1), d0.coeff s * μ⁻¹ ^ s := by
      have hd0_sum : ∑ s ∈ Finset.range (dStar + 1), d0.coeff s * μ⁻¹ ^ s = 1 := by
        rw [← Polynomial.eval_eq_sum_range' (by omega : d0.natDegree < dStar + 1), hd0_root]
      have hsub : Finset.range (m + 1) ⊆ Finset.range (dStar + 1) := Finset.range_mono (by omega)
      have hdiff : 1 - ∑ s ∈ Finset.range (m + 1), d0.coeff s * μ⁻¹ ^ s =
          ∑ s ∈ Finset.range (dStar + 1) \ Finset.range (m + 1), d0.coeff s * μ⁻¹ ^ s := by
        rw [← hd0_sum, Finset.sum_sdiff_eq_sub hsub]
      rw [hdiff]
      have hmem : dStar ∈ Finset.range (dStar + 1) \ Finset.range (m + 1) := by
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range]; omega
      exact Finset.single_le_sum (fun s _ => mul_nonneg (hd0_R s).2 (pow_nonneg (inv_nonneg.mpr hμ_pos.le) s)) hmem
    -- Compare main term vs error term!
    set Pr_val : ℝ := (prefP r).eval μ⁻¹
    have hPr_pos : 0 < Pr_val := hprefP_eval_pos r
    have hmain_ge : m_min * μ ^ (L + prefS r + m) ≤
        C * Pr_val * μ ^ (L + prefS r + m) * (1 - ∑ s ∈ Finset.range (m + 1), d0.coeff s * μ⁻¹ ^ s) := by
      have hm_le : m_min ≤ C * Pr_val * d0_floor := by
        have h1 : m_min ≤ C * Pmin * d0_floor := le_trans (min_le_right _ _) (min_le_right _ _)
        exact le_trans h1 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hPmin_le r le_rfl) hC_pos.le) hd0_floor_pos.le)
      calc m_min * μ ^ (L + prefS r + m)
          ≤ (C * Pr_val * d0_floor) * μ ^ (L + prefS r + m) :=
            mul_le_mul_of_nonneg_right hm_le (pow_nonneg hμ_pos.le _)
        _ = C * Pr_val * μ ^ (L + prefS r + m) * d0_floor := by ring
        _ ≤ C * Pr_val * μ ^ (L + prefS r + m) *
              (1 - ∑ s ∈ Finset.range (m + 1), d0.coeff s * μ⁻¹ ^ s) :=
            mul_le_mul_of_nonneg_left htail_ge (by positivity)
    -- Bound error: |coeff m v0ser - main| ≤ B_pref r * (1 + ∑_{s=0}^{dStar} d0_s θ'^{-s}) * θ'^{L+S_r+m} ≤ M_err * θ'^{L+S_r+m}.
    have herr_bd : |PowerSeries.coeff m v0ser -
        C * Pr_val * μ ^ (L + prefS r + m) * (1 - ∑ s ∈ Finset.range (m + 1), d0.coeff s * μ⁻¹ ^ s)| ≤
        M_err * θ' ^ (L + prefS r + m) := by
      have hdecomp : PowerSeries.coeff m v0ser -
          C * Pr_val * μ ^ (L + prefS r + m) * (1 - ∑ s ∈ Finset.range (m + 1), d0.coeff s * μ⁻¹ ^ s) =
          (PowerSeries.coeff m (Rser r) - C * Pr_val * μ ^ (L + prefS r + m)) -
          ∑ s ∈ Finset.range (m + 1),
            d0.coeff s * (PowerSeries.coeff (m - s) (Rser r) - C * Pr_val * μ ^ (L + prefS r + (m - s))) := by
        rw [hexpand]
        have hsum_main : C * Pr_val * μ ^ (L + prefS r + m) *
            ∑ s ∈ Finset.range (m + 1), d0.coeff s * μ⁻¹ ^ s =
            ∑ s ∈ Finset.range (m + 1), d0.coeff s * (C * Pr_val * μ ^ (L + prefS r + (m - s))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hs_le : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          have hpow : μ ^ (L + prefS r + m) = μ ^ (L + prefS r + (m - s)) * μ ^ s := by
            rw [← pow_add]; congr 1; omega
          rw [hpow, inv_pow]
          have hne : μ ^ s ≠ 0 := pow_ne_zero s hμ_pos.ne'
          field_simp [hne]
        rw [mul_sub, mul_one, hsum_main]
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      rw [hdecomp]
      have h0_err : |PowerSeries.coeff m (Rser r) - C * Pr_val * μ ^ (L + prefS r + m)| ≤
          B_pref r * θ' ^ (L + prefS r + m) := by
        dsimp [Rser]; rw [PowerSeries.coeff_mk]
        exact hB_pref_bd r (L + prefS r + m) (by omega)
      have hsum_err : |∑ s ∈ Finset.range (m + 1),
          d0.coeff s * (PowerSeries.coeff (m - s) (Rser r) - C * Pr_val * μ ^ (L + prefS r + (m - s)))| ≤
          B_pref r * (∑ s ∈ Finset.range (dStar + 1), d0.coeff s * θ'⁻¹ ^ s) * θ' ^ (L + prefS r + m) := by
        calc |∑ s ∈ Finset.range (m + 1),
                d0.coeff s * (PowerSeries.coeff (m - s) (Rser r) - C * Pr_val * μ ^ (L + prefS r + (m - s)))|
            ≤ ∑ s ∈ Finset.range (m + 1),
                |d0.coeff s * (PowerSeries.coeff (m - s) (Rser r) - C * Pr_val * μ ^ (L + prefS r + (m - s)))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s ∈ Finset.range (m + 1),
                d0.coeff s * (B_pref r * θ' ^ (L + prefS r + (m - s))) := by
              refine Finset.sum_le_sum fun s _ => ?_
              rw [abs_mul, abs_of_nonneg (hd0_R s).2]
              apply mul_le_mul_of_nonneg_left _ (hd0_R s).2
              dsimp [Rser]; rw [PowerSeries.coeff_mk]
              exact hB_pref_bd r (L + prefS r + (m - s)) (by omega)
          _ = B_pref r * (∑ s ∈ Finset.range (m + 1), d0.coeff s * θ'⁻¹ ^ s) * θ' ^ (L + prefS r + m) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun s hs => ?_
              have hs_le : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
              have hpow : θ' ^ (L + prefS r + m) = θ' ^ (L + prefS r + (m - s)) * θ' ^ s := by
                rw [← pow_add]; congr 1; omega
              rw [hpow, inv_pow]
              have hne : θ' ^ s ≠ 0 := pow_ne_zero s hθ'_pos.ne'
              field_simp [hne]
          _ ≤ B_pref r * (∑ s ∈ Finset.range (dStar + 1), d0.coeff s * θ'⁻¹ ^ s) * θ' ^ (L + prefS r + m) := by
              apply mul_le_mul_of_nonneg_right _ (pow_nonneg hθ'_pos.le _)
              apply mul_le_mul_of_nonneg_left _ (hB_pref_nonneg r)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                (fun s _ _ => mul_nonneg (hd0_R s).2 (pow_nonneg (inv_nonneg.mpr hθ'_pos.le) s))
      have hM_ge : B_pref r * (1 + ∑ s ∈ Finset.range (dStar + 1), d0.coeff s * θ'⁻¹ ^ s) ≤ M_err :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      calc |(PowerSeries.coeff m (Rser r) - C * Pr_val * μ ^ (L + prefS r + m)) -
              ∑ s ∈ Finset.range (m + 1),
                d0.coeff s * (PowerSeries.coeff (m - s) (Rser r) - C * Pr_val * μ ^ (L + prefS r + (m - s)))|
          ≤ |PowerSeries.coeff m (Rser r) - C * Pr_val * μ ^ (L + prefS r + m)| +
            |∑ s ∈ Finset.range (m + 1),
              d0.coeff s * (PowerSeries.coeff (m - s) (Rser r) - C * Pr_val * μ ^ (L + prefS r + (m - s)))| :=
            abs_sub _ _
        _ ≤ B_pref r * θ' ^ (L + prefS r + m) +
            B_pref r * (∑ s ∈ Finset.range (dStar + 1), d0.coeff s * θ'⁻¹ ^ s) * θ' ^ (L + prefS r + m) :=
            add_le_add h0_err hsum_err
        _ = (B_pref r * (1 + ∑ s ∈ Finset.range (dStar + 1), d0.coeff s * θ'⁻¹ ^ s)) * θ' ^ (L + prefS r + m) := by
            ring
        _ ≤ M_err * θ' ^ (L + prefS r + m) :=
            mul_le_mul_of_nonneg_right hM_ge (pow_nonneg hθ'_pos.le _)
    have hsmall := hratio_small (L + prefS r + m) (by omega)
    have h4 := (abs_le.mp herr_bd).1
    linarith
  have hv0_coeff : ∀ m : ℕ, v0.coeff m = if m < dStar then PowerSeries.coeff m v0ser else 0 := by
    intro m
    dsimp [v0]
    rw [Polynomial.finsetSum_coeff]
    by_cases hm : m < dStar
    · rw [Finset.sum_eq_single m]
      · simp [hm]
      · intro b _ hbm; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hbm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
    · rw [Finset.sum_eq_zero]
      · simp [hm]
      · intro b hb
        have hbm : b ≠ m := by have := Finset.mem_range.mp hb; omega
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hbm]
  have hv0_eq_ser : (v0 : PowerSeries ℝ) = v0ser := by
    ext m
    rw [Polynomial.coeff_coe, hv0_coeff]
    split_ifs with hm
    · rfl
    · exact (hv0ser_van m (by omega)).symm
  -- Telescoping peeling identity: (1 - w_j X^{k_j}) * Rser j = vs j + X^{k_j} * Rser (j + 1).
  have hprefP_step : ∀ j : Fin r,
      prefP (j.val + 1) = (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) * prefP j.val := by
    intro j
    dsimp [prefP]
    have hsplit : ∀ s : Fin r,
        (if s.val < j.val + 1 then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) =
        (if s = j then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
        (if s.val < j.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) := by
      intro s
      by_cases hsj : s = j
      · subst hsj; simp
      · have hne : s.val ≠ j.val := fun h => hsj (Fin.ext h)
        have hiff : (s.val < j.val + 1) ↔ (s.val < j.val) := by omega
        simp [hsj, hiff]
    simp_rw [hsplit, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single j]
    · simp
    · intro s _ hsj; simp [hsj]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hprefS_step : ∀ j : Fin r, prefS (j.val + 1) = prefS j.val + ks j := by
    intro j
    dsimp [prefS]
    have hsplit : ∀ s : Fin r,
        (if s.val < j.val + 1 then ks s else 0) =
        (if s.val < j.val then ks s else 0) + (if s = j then ks s else 0) := by
      intro s
      by_cases hsj : s = j
      · subst hsj; simp
      · have hne : s.val ≠ j.val := fun h => hsj (Fin.ext h)
        have hiff : (s.val < j.val + 1) ↔ (s.val < j.val) := by omega
        simp [hsj, hiff]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro s _ hsj; simp [hsj]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hpeel_step : ∀ j : Fin r,
      ((1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j) : Polynomial ℝ) : PowerSeries ℝ) * Rser j.val =
        (vs j : PowerSeries ℝ) + PowerSeries.X ^ (ks j) * Rser (j.val + 1) := by
    intro j
    ext m
    have hcoe : ((1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j) : Polynomial ℝ) : PowerSeries ℝ) =
        1 - PowerSeries.C (ws j) * PowerSeries.X ^ (ks j) := by
      simp [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_X]
    rw [hcoe, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', map_add, Polynomial.coeff_coe, hvs_coeff,
      PowerSeries.coeff_X_pow_mul']
    by_cases hm : m < ks j
    · have hnot : ¬ (ks j ≤ m) := by omega
      simp [hm, hnot]
    · have hle : ks j ≤ m := by omega
      simp only [hm, hle, ite_true, ite_false, zero_add]
      dsimp [Rser]
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hprefP_step j,
        hprefS_step j, Polynomial.coe_mul, mul_assoc, hcoe, sub_mul, one_mul, map_sub, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      have hle2 : ks j ≤ L + (prefS j.val + ks j) + (m - ks j) := by omega
      simp only [hle2, ite_true]
      have heq1 : L + (prefS j.val + ks j) + (m - ks j) = L + prefS j.val + m := by omega
      have heq2 : L + (prefS j.val + ks j) + (m - ks j) - ks j = L + prefS j.val + (m - ks j) := by omega
      rw [heq2, heq1]
  -- Telescope across j = 0 .. r - 1:
  -- P * Rser 0 = ∑_{j : Fin r} X^{prefS j} * vs j * (∏_{s > j} (1 - ws s X^{ks s})) + X^{prefS r} * Rser r.
  let suffP : ℕ → Polynomial ℝ := fun i =>
    ∏ s : Fin r, if i ≤ s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1
  have hsuffP_0 : suffP 0 = cyclePoly ks ws := by
    simp [suffP, cyclePoly]
  have hsuffP_r : suffP r = 1 := by
    dsimp [suffP]; refine Finset.prod_eq_one fun s _ => by have := s.isLt; simp [show ¬ r ≤ s.val by omega]
  have hsuffP_step : ∀ j : Fin r,
      suffP j.val = (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) * suffP (j.val + 1) := by
    intro j
    dsimp [suffP]
    have hsplit : ∀ s : Fin r,
        (if j.val ≤ s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) =
        (if s = j then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
        (if j.val + 1 ≤ s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) := by
      intro s
      by_cases hsj : s = j
      · subst hsj; simp
      · have hne : s.val ≠ j.val := fun h => hsj (Fin.ext h)
        have hiff : (j.val ≤ s.val) ↔ (j.val + 1 ≤ s.val) := by omega
        simp [hsj, hiff]
    simp_rw [hsplit, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single j]
    · simp
    · intro s _ hsj; simp [hsj]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have htelescope : (cyclePoly ks ws : PowerSeries ℝ) * Rser 0 =
      (∑ j : Fin r, PowerSeries.X ^ (prefS j.val) * (vs j : PowerSeries ℝ) *
        (suffP (j.val + 1) : PowerSeries ℝ)) +
      PowerSeries.X ^ (prefS r) * Rser r := by
    -- Prove by induction on m ≤ r that:
    -- (cyclePoly ks ws) * Rser 0 = (∑_{j < m} ...) + X^{prefS m} * suffP m * Rser m.
    have h_ind : ∀ m : ℕ, m ≤ r →
        (cyclePoly ks ws : PowerSeries ℝ) * Rser 0 =
        (∑ j : Fin r, if j.val < m then
          PowerSeries.X ^ (prefS j.val) * (vs j : PowerSeries ℝ) *
            (suffP (j.val + 1) : PowerSeries ℝ) else 0) +
        PowerSeries.X ^ (prefS m) * (suffP m : PowerSeries ℝ) * Rser m := by
      intro m
      induction m with
      | zero =>
        intro _
        have hpref0 : prefS 0 = 0 := by dsimp [prefS]; simp
        simp [hpref0, hsuffP_0]
      | succ m ih =>
        intro hm
        rw [ih (by omega)]
        let j : Fin r := ⟨m, hm⟩
        have hstep_term : PowerSeries.X ^ (prefS m) * (suffP m : PowerSeries ℝ) * Rser m =
            PowerSeries.X ^ (prefS j.val) * (vs j : PowerSeries ℝ) *
              (suffP (j.val + 1) : PowerSeries ℝ) +
            PowerSeries.X ^ (prefS (m + 1)) * (suffP (m + 1) : PowerSeries ℝ) * Rser (m + 1) := by
          have hjval : j.val = m := rfl
          rw [← hjval, hsuffP_step j, Polynomial.coe_mul]
          calc PowerSeries.X ^ (prefS j.val) *
                  (((1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j) : Polynomial ℝ) : PowerSeries ℝ) *
                    (suffP (j.val + 1) : PowerSeries ℝ)) * Rser j.val
              = PowerSeries.X ^ (prefS j.val) * (suffP (j.val + 1) : PowerSeries ℝ) *
                  (((1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j) : Polynomial ℝ) : PowerSeries ℝ) *
                    Rser j.val) := by ring
            _ = PowerSeries.X ^ (prefS j.val) * (suffP (j.val + 1) : PowerSeries ℝ) *
                  ((vs j : PowerSeries ℝ) + PowerSeries.X ^ (ks j) * Rser (j.val + 1)) := by
                  rw [hpeel_step j]
            _ = PowerSeries.X ^ (prefS j.val) * (vs j : PowerSeries ℝ) *
                  (suffP (j.val + 1) : PowerSeries ℝ) +
                PowerSeries.X ^ (prefS j.val + ks j) * (suffP (j.val + 1) : PowerSeries ℝ) *
                  Rser (j.val + 1) := by rw [pow_add]; ring
            _ = PowerSeries.X ^ (prefS j.val) * (vs j : PowerSeries ℝ) *
                  (suffP (j.val + 1) : PowerSeries ℝ) +
                PowerSeries.X ^ (prefS (j.val + 1)) * (suffP (j.val + 1) : PowerSeries ℝ) *
                  Rser (j.val + 1) := by rw [hprefS_step j]
        rw [hstep_term, ← add_assoc]
        congr 1
        have hsum_step : ∀ s : Fin r,
            (if s.val < m + 1 then PowerSeries.X ^ (prefS s.val) * (vs s : PowerSeries ℝ) *
                (suffP (s.val + 1) : PowerSeries ℝ) else 0) =
            (if s.val < m then PowerSeries.X ^ (prefS s.val) * (vs s : PowerSeries ℝ) *
                (suffP (s.val + 1) : PowerSeries ℝ) else 0) +
            (if s = j then PowerSeries.X ^ (prefS s.val) * (vs s : PowerSeries ℝ) *
                (suffP (s.val + 1) : PowerSeries ℝ) else 0) := by
          intro s
          by_cases hsj : s = j
          · subst hsj; simp [j]
          · have hne : s.val ≠ m := fun h => hsj (Fin.ext h)
            have hiff : (s.val < m + 1) ↔ (s.val < m) := by omega
            simp [hsj, hiff]
        simp_rw [hsum_step, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single j]
        · simp
        · intro s _ hsj; simp [hsj]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
    have hfinal := h_ind r le_rfl
    rw [hsuffP_r, Polynomial.coe_one, mul_one] at hfinal
    rw [hfinal]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
  -- Now prove the determinant identity det(bidiagIB) = q!
  let a : Polynomial ℝ :=
    ∑ n ∈ Finset.Icc 1 (L - 1), Polynomial.C (-PowerSeries.coeff n F) * Polynomial.X ^ n
  have ha_coeff : ∀ m : ℕ, a.coeff m = if 1 ≤ m ∧ m ≤ L - 1 then -PowerSeries.coeff m F else 0 := by
    intro m
    dsimp [a]
    rw [Polynomial.finsetSum_coeff]
    by_cases hm : 1 ≤ m ∧ m ≤ L - 1
    · rw [Finset.sum_eq_single m]
      · simp [hm]
      · intro b _ hbm; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hbm]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr hm) hnot
    · rw [Finset.sum_eq_zero]
      · simp [hm]
      · intro b hb
        have hbm : b ≠ m := by
          intro heq; subst heq; exact hm (Finset.mem_Icc.mp hb)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hbm]
  have hXL_R0 : PowerSeries.X ^ L * Rser 0 = Aser - (a : PowerSeries ℝ) := by
    ext m
    rw [PowerSeries.coeff_X_pow_mul', map_sub, Polynomial.coeff_coe, ha_coeff, hAser_coeff]
    by_cases hm : L ≤ m
    · simp only [hm, ite_true]
      have hm0 : m ≠ 0 := by omega
      have hnot : ¬ (1 ≤ m ∧ m ≤ L - 1) := by omega
      simp only [hm0, hnot, ite_false, sub_zero]
      dsimp [Rser, prefP, prefS]
      rw [PowerSeries.coeff_mk]
      simp [Nat.add_sub_of_le hm, hAser_coeff, hm0]
    · simp only [hm, ite_false]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hle : 1 ≤ m ∧ m ≤ L - 1 := by omega
        simp [hm0, hle]
  have hdet_eq : (bidiagIB L ks ws a vs v0 d0).det = q := by
    -- Show the equality in PowerSeries ℝ, then inject back to Polynomial ℝ!
    apply Polynomial.coe_injective
    rw [det_bidiagIB_eq L (by omega)]
    -- Multiply htelescope by X^L * (1 - d0)!
    have hmul := congrArg (fun S => PowerSeries.X ^ L * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) * S) htelescope
    have hlhs_tel : PowerSeries.X ^ L * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) *
        ((cyclePoly ks ws : PowerSeries ℝ) * Rser 0) =
        ((1 - a : Polynomial ℝ) : PowerSeries ℝ) * (cyclePoly ks ws : PowerSeries ℝ) *
          ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) - (q : PowerSeries ℝ) := by
      calc PowerSeries.X ^ L * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) *
              ((cyclePoly ks ws : PowerSeries ℝ) * Rser 0)
          = (PowerSeries.X ^ L * Rser 0) * (cyclePoly ks ws : PowerSeries ℝ) *
              ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) := by ring
        _ = (Aser - (a : PowerSeries ℝ)) * (cyclePoly ks ws : PowerSeries ℝ) *
              ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) := by rw [hXL_R0]
        _ = ((1 - (a : PowerSeries ℝ)) * (cyclePoly ks ws : PowerSeries ℝ) *
              ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ)) -
            (F * (cyclePoly ks ws : PowerSeries ℝ) * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ)) := by
              dsimp [Aser]; ring
        _ = ((1 - a : Polynomial ℝ) : PowerSeries ℝ) * (cyclePoly ks ws : PowerSeries ℝ) *
              ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) - (q : PowerSeries ℝ) := by
              rw [hF_mul]
              simp only [Polynomial.coe_sub, Polynomial.coe_one]
    rw [hlhs_tel, mul_add, Finset.mul_sum] at hmul
    have hrhs_match :
        ((∑ j : Fin r,
          Polynomial.X ^ (L + ∑ s : Fin r, if s.val < j.val then ks s else 0) * vs j *
          (∏ s : Fin r, if j.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
          (1 - d0) : Polynomial ℝ) : PowerSeries ℝ) =
        ∑ j : Fin r, PowerSeries.X ^ L * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) *
          (PowerSeries.X ^ (prefS j.val) * (vs j : PowerSeries ℝ) * (suffP (j.val + 1) : PowerSeries ℝ)) := by
      change Polynomial.coeToPowerSeries.ringHom _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsuff_eq : suffP (j.val + 1) =
          ∏ s : Fin r, if j.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1 := by
        dsimp [suffP]
        refine Finset.prod_congr rfl fun s _ => ?_
        have : (j.val + 1 ≤ s.val) ↔ (j.val < s.val) := by omega
        simp [this]
      rw [hsuff_eq, map_mul, map_mul, map_mul, map_pow]
      simp only [Polynomial.coeToPowerSeries.ringHom, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, Polynomial.coe_X]
      dsimp [prefS]
      rw [pow_add]
      ring
    have hv0_term :
        PowerSeries.X ^ L * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) *
          (PowerSeries.X ^ (prefS r) * Rser r) =
        ((Polynomial.X ^ (L + ∑ s : Fin r, ks s) * v0 : Polynomial ℝ) : PowerSeries ℝ) := by
      rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, hv0_eq_ser, ← hprefS_r, pow_add]
      dsimp [v0ser]; ring
    rw [hv0_term, ← hrhs_match] at hmul
    rw [Polynomial.coe_sub, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul]
    linear_combination hmul
  -- Finally assemble all clauses of Lemma 2.5!
  refine ⟨vs, v0, hα_L1_pos, hvs_props, ?_, ?_, ?_, ?_, hdet_eq⟩
  · -- v0.natDegree = dStar - 1
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm; rw [hv0_coeff]; simp [show ¬ m < dStar by omega]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hv0_coeff]; simp [show dStar - 1 < dStar by omega]
      exact (hv0ser_pos (dStar - 1) (by omega)).ne'
  · -- ∀ m < dStar, RPos R (v0.coeff m)
    intro m hm
    rw [hv0_coeff]; simp [hm]
    exact ⟨hv0ser_R m, hv0ser_pos m hm⟩
  · -- ∀ m ≥ dStar, v0.coeff m = 0
    intro m hm
    rw [hv0_coeff]; simp [show ¬ m < dStar by omega]
  · -- B(t) ∈ t M_{r+2}(R_{\ge 0}[t])
    intro i j
    unfold bidiagB
    simp only [Matrix.sub_apply, Matrix.one_apply]
    unfold bidiagIB
    by_cases hi0 : i.val = 0
    · simp only [hi0, dite_true]
      by_cases hj0 : j.val = 0
      · have hij : i = j := Fin.ext (by omega)
        simp only [hj0, hij, ite_true, sub_sub_cancel]
        refine ⟨by rw [ha_coeff]; simp, fun m => ?_⟩
        rw [ha_coeff]
        split_ifs with hm
        · exact hF_nonneg m hm.1
        · exact ⟨R.zero_mem, le_rfl⟩
      · have hij : i ≠ j := fun h => hj0 (by have := congrArg Fin.val h; omega)
        simp only [hj0, hij, ite_false]
        by_cases hj1 : j.val = 1
        · simp only [hj1, ite_true, zero_sub, neg_neg]
          refine ⟨by rw [Polynomial.coeff_X_pow]; simp [show (0 : ℕ) ≠ L - 1 by omega], fun m => ?_⟩
          rw [Polynomial.coeff_X_pow]
          split_ifs
          · exact ⟨R.one_mem, by norm_num⟩
          · exact ⟨R.zero_mem, le_rfl⟩
        · simp only [hj1, ite_false, sub_zero]
          exact ⟨by simp, fun _ => ⟨R.zero_mem, le_rfl⟩⟩
    · simp only [hi0, dite_false]
      by_cases hiR : i.val = r + 1
      · simp only [hiR, dite_true]
        by_cases hj0 : j.val = 0
        · have hij : i ≠ j := fun h => hi0 (by have := congrArg Fin.val h; omega)
          simp only [hj0, hij, ite_true, ite_false, zero_sub, neg_neg]
          refine ⟨by simp, fun m => ?_⟩
          cases m with
          | zero => simp; exact ⟨R.zero_mem, le_rfl⟩
          | succ k =>
            rw [Polynomial.coeff_X_mul, hv0_coeff]
            split_ifs with hk
            · exact ⟨hv0ser_R k, (hv0ser_pos k hk).le⟩
            · exact ⟨R.zero_mem, le_rfl⟩
        · simp only [hj0, ite_false]
          by_cases hjR : j.val = r + 1
          · have hij : i = j := Fin.ext (by omega)
            simp only [hjR, hij, ite_true, sub_sub_cancel]
            exact ⟨hd0_0, hd0_R⟩
          · have hij : i ≠ j := fun h => hjR (by have := congrArg Fin.val h; omega)
            simp only [hjR, hij, ite_false, sub_zero]
            exact ⟨by simp, fun _ => ⟨R.zero_mem, le_rfl⟩⟩
      · simp only [hiR, dite_false]
        let idx : Fin r := ⟨i.val - 1, Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero hi0)
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hiR)⟩
        by_cases hj0 : j.val = 0
        · have hij : i ≠ j := fun h => hi0 (by have := congrArg Fin.val h; omega)
          simp only [hj0, hij, ite_true, ite_false, zero_sub, neg_neg]
          refine ⟨by simp, fun m => ?_⟩
          cases m with
          | zero => simp; exact ⟨R.zero_mem, le_rfl⟩
          | succ k =>
            rw [Polynomial.coeff_X_mul]
            by_cases hk : k < ks idx
            · have hp := (hvs_props idx).2.1 k hk
              exact ⟨hp.1, hp.2.le⟩
            · rw [(hvs_props idx).2.2 k (by omega)]
              exact ⟨R.zero_mem, le_rfl⟩
        · simp only [hj0, ite_false]
          by_cases hji : j.val = i.val
          · have hij : i = j := Fin.ext hji.symm
            simp only [hji, hij, ite_true, sub_sub_cancel]
            refine ⟨?_, fun m => ?_⟩
            · have hk1 : 1 ≤ ks idx := hks idx
              rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
              have hne : (0 : ℕ) ≠ ks ⟨i.val - 1, Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero hi0)
                  (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hiR)⟩ := by
                change (0 : ℕ) ≠ ks idx; omega
              simp [hne]
            · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
              split_ifs
              · simp only [mul_one]; exact ⟨(hws idx).1, (hws idx).2.le⟩
              · simp only [mul_zero]; exact ⟨R.zero_mem, le_rfl⟩
          · have hij : i ≠ j := fun h => hji (congrArg Fin.val h.symm)
            simp only [hji, hij, ite_false]
            by_cases hji1 : j.val = i.val + 1
            · simp only [hji1, ite_true, zero_sub, neg_neg]
              refine ⟨?_, fun m => ?_⟩
              · have hk1 : 1 ≤ ks idx := hks idx
                rw [Polynomial.coeff_X_pow]
                have hne : (0 : ℕ) ≠ ks ⟨i.val - 1, Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero hi0)
                    (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hiR)⟩ := by
                  change (0 : ℕ) ≠ ks idx; omega
                simp [hne]
              · rw [Polynomial.coeff_X_pow]
                split_ifs
                · exact ⟨R.one_mem, by norm_num⟩
                · exact ⟨R.zero_mem, le_rfl⟩
            · simp only [hji1, ite_false, sub_zero]
              exact ⟨by simp, fun _ => ⟨R.zero_mem, le_rfl⟩⟩

end BoyleHandelmanGSC.Companion
