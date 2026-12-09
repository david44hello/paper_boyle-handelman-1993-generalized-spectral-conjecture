/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
public import BoyleHandelmanGSC.Defs.Construction
public import BoyleHandelmanGSC.Companion.PerronFrobenius
public import Mathlib.Algebra.Polynomial.Eval.Subring
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section

namespace BoyleHandelmanGSC

open BoyleHandelmanGSC.Companion

/-! ### Helper lemmas for matrix similarity, reindexing, and primitivity -/

lemma matrixSimilar_refl {α : Type*} [CommRing α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) :
    MatrixSimilar A A :=
  ⟨1, by simp, by simp⟩

lemma matrixSimilar_symm {α : Type*} [CommRing α] {n : ℕ} {A B : Matrix (Fin n) (Fin n) α}
    (h : MatrixSimilar A B) : MatrixSimilar B A := by
  rcases h with ⟨P, hP, hAP⟩
  refine ⟨P⁻¹, ?_, ?_⟩
  · have hmul : P⁻¹.det * P.det = 1 := by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul P hP, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨P.det, hmul⟩
  · calc B * P⁻¹ = P⁻¹ * (P * B) * P⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP, Matrix.one_mul]
      _ = P⁻¹ * (A * P) * P⁻¹ := by rw [← hAP]
      _ = P⁻¹ * A * (P * P⁻¹) := by simp [Matrix.mul_assoc]
      _ = P⁻¹ * A := by rw [Matrix.mul_nonsing_inv P hP, Matrix.mul_one]

lemma matrixSimilar_trans {α : Type*} [CommRing α] {n : ℕ} {A B C : Matrix (Fin n) (Fin n) α}
    (h₁ : MatrixSimilar A B) (h₂ : MatrixSimilar B C) : MatrixSimilar A C := by
  rcases h₁ with ⟨P, hP, hAP⟩
  rcases h₂ with ⟨Q, hQ, hBQ⟩
  refine ⟨P * Q, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact hP.mul hQ
  · calc A * (P * Q) = (A * P) * Q := by rw [Matrix.mul_assoc]
      _ = (P * B) * Q := by rw [hAP]
      _ = P * (B * Q) := by rw [Matrix.mul_assoc]
      _ = P * (Q * C) := by rw [hBQ]
      _ = (P * Q) * C := by rw [Matrix.mul_assoc]

lemma reindex_pow_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {α : Type*} [Semiring α] (e : ι ≃ κ) (M : Matrix ι ι α) :
    ∀ k : ℕ, (M.reindex e e) ^ k = (M ^ k).reindex e e
  | 0 => by
    refine Matrix.ext fun i j => ?_
    simp [Matrix.one_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  | k + 1 => by
    rw [pow_succ, pow_succ, reindex_pow_eq e M k]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Equiv.sum_comp e.symm (fun x => (M ^ k) (e.symm i) x * M x (e.symm j)))

lemma matrix_pow_nonneg_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hnn : ∀ i j, 0 ≤ M i j) :
    ∀ k : ℕ, ∀ i j, 0 ≤ (M ^ k) i j
  | 0, i, j => by
    by_cases h : i = j <;> simp [h]
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (matrix_pow_nonneg_gen M hnn k i t) (hnn t j)

lemma matrix_pow_succ_pos_of_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hnn : ∀ i j, 0 ≤ M i j) {k : ℕ} {i t j : ι}
    (h1 : 0 < (M ^ k) i t) (h2 : 0 < M t j) : 0 < (M ^ (k + 1)) i j := by
  rw [pow_succ, Matrix.mul_apply]
  have hterm : 0 < (M ^ k) i t * M t j := mul_pos h1 h2
  have hle : (M ^ k) i t * M t j ≤ ∑ w : ι, (M ^ k) i w * M w j :=
    Finset.single_le_sum (f := fun w => (M ^ k) i w * M w j)
      (fun w _ => mul_nonneg (matrix_pow_nonneg_gen M hnn k i w) (hnn w j)) (Finset.mem_univ t)
  exact lt_of_lt_of_le hterm hle

lemma exists_incoming_offdiag_pos {m : ℕ} (hm : 2 ≤ m)
    (A : Matrix (Fin m) (Fin m) ℝ) (hnn : ∀ i j, 0 ≤ A i j) :
    ∀ k : ℕ, 1 ≤ k → ∀ x j : Fin m, x ≠ j → 0 < (A ^ k) x j →
      ∃ t : Fin m, t ≠ j ∧ 0 < A t j
  | 0, hk, _, _, _, _ => by omega
  | 1, _, x, j, hne, hpos => by
    rw [pow_one] at hpos
    exact ⟨x, hne, hpos⟩
  | k + 2, _, x, j, hne, hpos => by
    rw [pow_succ, Matrix.mul_apply] at hpos
    have hex : ∃ w ∈ (Finset.univ : Finset (Fin m)), 0 < (A ^ (k + 1)) x w * A w j := by
      by_contra hall
      push Not at hall
      have hle : ∑ w : Fin m, (A ^ (k + 1)) x w * A w j ≤ 0 :=
        Finset.sum_nonpos fun w hw => hall w hw
      linarith
    rcases hex with ⟨w, _, hw⟩
    have h1 : 0 ≤ (A ^ (k + 1)) x w := matrix_pow_nonneg_gen A hnn (k + 1) x w
    have h2 : 0 ≤ A w j := hnn w j
    have h1' : 0 < (A ^ (k + 1)) x w :=
      lt_of_le_of_ne h1 (fun he => by rw [← he, zero_mul] at hw; exact lt_irrefl 0 hw)
    have h2' : 0 < A w j :=
      lt_of_le_of_ne h2 (fun he => by rw [← he, mul_zero] at hw; exact lt_irrefl 0 hw)
    by_cases hwj : w = j
    · subst hwj
      exact exists_incoming_offdiag_pos hm A hnn (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) x w hne h1'
    · exact ⟨w, hwj, h2'⟩

/-! ### C07b — Lemma 4.1 (`m = 1` sharpness) -/

theorem lemma_4_1_m_eq_one_sharpness_proved :
    let A₀ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    IsPrimitive A₀ ∧ IsIrreducible A₁ ∧ ¬ IsPrimitive A₁ := by
  dsimp only
  set A₀ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  set A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hA₁_nn : ∀ i j : Fin 2, 0 ≤ A₁ i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [A₁]
  have hA₁_sq : A₁ ^ 2 = 1 := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [A₁, sq, Matrix.mul_apply]
  have hA₁_even : ∀ k : ℕ, A₁ ^ (2 * k) = 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, pow_add, ih, Matrix.one_mul, hA₁_sq]
  have hA₁_odd : ∀ k : ℕ, A₁ ^ (2 * k + 1) = A₁ := by
    intro k
    rw [pow_succ, hA₁_even k, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by norm_num, fun i j => by fin_cases i; fin_cases j; simp [A₀], 1, le_rfl, ?_⟩
    intro i j
    fin_cases i; fin_cases j
    simp [A₀]
  · refine ⟨by norm_num, hA₁_nn, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j
    · refine ⟨2, by omega, ?_⟩; rw [hA₁_sq]; simp
    · refine ⟨1, le_rfl, ?_⟩; simp [A₁]
    · refine ⟨1, le_rfl, ?_⟩; simp [A₁]
    · refine ⟨2, by omega, ?_⟩; rw [hA₁_sq]; simp
  · rintro ⟨_, _, m, _, hm⟩
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h01 := hm 0 1
      have : k + k = 2 * k := by omega
      rw [this, hA₁_even k] at h01
      simp at h01
    · have h00 := hm 0 0
      rw [hA₁_odd k] at h00
      simp [A₁] at h00

/-! ### Core Construction for Lemma 4.1 (C07) and Remark 4.2 (C08) -/

section VertexCore

variable {K : Subfield ℝ} {m r : ℕ}

/-- Extended block dimension function on `Fin m`: `ns i` for `i < r`, `1` for `r ≤ i`. -/
def vExtDim (ns : Fin r → ℕ) (i : Fin m) : ℕ :=
  if h : i.val < r then ns ⟨i.val, h⟩ else 1

/-- Extended diagonal block on `Fin m`. -/
noncomputable def vExtBlock (A₀ : Matrix (Fin m) (Fin m) K) (ns : Fin r → ℕ)
    (As : (i : Fin r) → Matrix (Fin (ns i)) (Fin (ns i)) K) (i : Fin m)
    (a b : Fin (vExtDim ns i)) : K :=
  if h : i.val < r then
    As ⟨i.val, h⟩ (a.cast (by simp [vExtDim, h])) (b.cast (by simp [vExtDim, h]))
  else
    A₀ i i

/-- Extended right Perron eigenvector on `Fin m`. -/
noncomputable def vExtU (ns : Fin r → ℕ) (us : (i : Fin r) → Fin (ns i) → K) (i : Fin m)
    (a : Fin (vExtDim ns i)) : K :=
  if h : i.val < r then
    us ⟨i.val, h⟩ (a.cast (by simp [vExtDim, h]))
  else
    1

/-- Extended normalized left Perron eigenvector on `Fin m`. -/
noncomputable def vExtV (ns : Fin r → ℕ) (vs : (i : Fin r) → Fin (ns i) → K) (i : Fin m)
    (a : Fin (vExtDim ns i)) : K :=
  if h : i.val < r then
    vs ⟨i.val, h⟩ (a.cast (by simp [vExtDim, h]))
  else
    1

/-- Vertex-replaced block matrix on `Σ i : Fin m, Fin (vExtDim ns i)`. -/
noncomputable def vertexMatSigma (A₀ : Matrix (Fin m) (Fin m) K) (ns : Fin r → ℕ)
    (As : (i : Fin r) → Matrix (Fin (ns i)) (Fin (ns i)) K)
    (us vs : (i : Fin r) → Fin (ns i) → K) :
    Matrix (Σ i : Fin m, Fin (vExtDim ns i)) (Σ i : Fin m, Fin (vExtDim ns i)) K :=
  fun x y =>
    if h : x.1 = y.1 then
      vExtBlock A₀ ns As x.1 x.2 (h ▸ y.2)
    else
      A₀ x.1 y.1 * vExtU ns us x.1 x.2 * vExtV ns vs y.1 y.2

lemma vExtDim_pos {ns : Fin r → ℕ} (hpos : ∀ i : Fin r, 0 < ns i) (i : Fin m) :
    0 < vExtDim ns i := by
  unfold vExtDim
  split_ifs with h
  · exact hpos ⟨i.val, h⟩
  · exact Nat.one_pos

lemma vExtU_pos {ns : Fin r → ℕ} {us : (i : Fin r) → Fin (ns i) → K}
    (hus : ∀ i j, 0 < ((us i j : K) : ℝ)) (i : Fin m) (a : Fin (vExtDim ns i)) :
    0 < ((vExtU ns us i a : K) : ℝ) := by
  unfold vExtU
  split_ifs with h
  · exact hus ⟨i.val, h⟩ _
  · simp

lemma vExtV_pos {ns : Fin r → ℕ} {vs : (i : Fin r) → Fin (ns i) → K}
    (hvs : ∀ i j, 0 < ((vs i j : K) : ℝ)) (i : Fin m) (a : Fin (vExtDim ns i)) :
    0 < ((vExtV ns vs i a : K) : ℝ) := by
  unfold vExtV
  split_ifs with h
  · exact hvs ⟨i.val, h⟩ _
  · simp

lemma vExt_right {hrm : r ≤ m} {A₀ : Matrix (Fin m) (Fin m) K}
    {β : Fin r → K}
    (hA₀_diag : ∀ i : Fin r,
      A₀ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrm⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrm⟩ = β i)
    {ns : Fin r → ℕ}
    {As : (i : Fin r) → Matrix (Fin (ns i)) (Fin (ns i)) K}
    {us : (i : Fin r) → Fin (ns i) → K}
    (hright : ∀ i j, ∑ t, As i j t * us i t = β i * us i j)
    (i : Fin m) (a : Fin (vExtDim ns i)) :
    ∑ t : Fin (vExtDim ns i), vExtBlock A₀ ns As i a t * vExtU ns us i t =
      A₀ i i * vExtU ns us i a := by
  by_cases h : i.val < r
  · have hsum := hright ⟨i.val, h⟩ (a.cast (by simp [vExtDim, h]))
    have hdiag : A₀ i i = β ⟨i.val, h⟩ := by convert hA₀_diag ⟨i.val, h⟩ using 1
    rw [hdiag]
    let e : Fin (vExtDim ns i) ≃ Fin (ns ⟨i.val, h⟩) := finCongr (by simp [vExtDim, h])
    rw [← Equiv.sum_comp e.symm]
    simp only [vExtBlock, vExtU, h, ↓reduceDIte]
    convert hsum using 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have hcast : (e.symm t).cast (by simp [vExtDim, h]) = t := by apply Fin.ext; simp [e]
    rw [hcast]
  · have hdim : vExtDim ns i = 1 := by simp [vExtDim, h]
    let e : Fin (vExtDim ns i) ≃ Fin 1 := finCongr hdim
    rw [← Equiv.sum_comp e.symm]
    simp [vExtBlock, vExtU, h]

lemma vExt_norm {ns : Fin r → ℕ} {us vs : (i : Fin r) → Fin (ns i) → K}
    (hnorm : ∀ i, ∑ t, vs i t * us i t = 1) (i : Fin m) :
    ∑ t : Fin (vExtDim ns i), vExtV ns vs i t * vExtU ns us i t = 1 := by
  by_cases h : i.val < r
  · let e : Fin (vExtDim ns i) ≃ Fin (ns ⟨i.val, h⟩) := finCongr (by simp [vExtDim, h])
    rw [← Equiv.sum_comp e.symm]
    simp only [vExtV, vExtU, h, ↓reduceDIte]
    convert hnorm ⟨i.val, h⟩ using 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have hcast : (e.symm t).cast (by simp [vExtDim, h]) = t := by apply Fin.ext; simp [e]
    rw [hcast]
  · have hdim : vExtDim ns i = 1 := by simp [vExtDim, h]
    let e : Fin (vExtDim ns i) ≃ Fin 1 := finCongr hdim
    rw [← Equiv.sum_comp e.symm]
    simp [vExtV, vExtU, h]

lemma vertexMatSigma_nonneg {A₀ : Matrix (Fin m) (Fin m) K}
    (hA₀_nn : ∀ i j, 0 ≤ ((A₀ i j : K) : ℝ))
    {ns : Fin r → ℕ}
    {As : (i : Fin r) → Matrix (Fin (ns i)) (Fin (ns i)) K}
    (hAs_nn : ∀ i a b, 0 ≤ ((As i a b : K) : ℝ))
    {us vs : (i : Fin r) → Fin (ns i) → K}
    (hus : ∀ i j, 0 < ((us i j : K) : ℝ))
    (hvs : ∀ i j, 0 < ((vs i j : K) : ℝ)) :
    ∀ x y, 0 ≤ ((vertexMatSigma A₀ ns As us vs x y : K) : ℝ) := by
  intro x y
  unfold vertexMatSigma
  split_ifs with h
  · unfold vExtBlock
    split_ifs with hr
    · exact hAs_nn ⟨x.1.val, hr⟩ _ _
    · exact hA₀_nn x.1 x.1
  · exact mul_nonneg (mul_nonneg (hA₀_nn x.1 y.1) (le_of_lt (vExtU_pos hus x.1 x.2)))
      (le_of_lt (vExtV_pos hvs y.1 y.2))

lemma vertexMatSigma_primitive (hm : 2 ≤ m) (hrm : r ≤ m)
    {A₀ : Matrix (Fin m) (Fin m) K}
    (hA₀_prim : IsPrimitive (A₀.map (algebraMap K ℝ)))
    {β : Fin r → K}
    (hA₀_diag : ∀ i : Fin r,
      A₀ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrm⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrm⟩ = β i)
    {ns : Fin r → ℕ}
    {As : (i : Fin r) → Matrix (Fin (ns i)) (Fin (ns i)) K}
    (hAs_irr : ∀ i : Fin r, IsIrreducible ((As i).map (algebraMap K ℝ)))
    {us vs : (i : Fin r) → Fin (ns i) → K}
    (hus : ∀ i j, 0 < ((us i j : K) : ℝ))
    (hvs : ∀ i j, 0 < ((vs i j : K) : ℝ))
    (hright : ∀ i j, ∑ t, As i j t * us i t = β i * us i j) :
    let M : Matrix (Σ i : Fin m, Fin (vExtDim ns i)) (Σ i : Fin m, Fin (vExtDim ns i)) ℝ :=
      (vertexMatSigma A₀ ns As us vs).map (algebraMap K ℝ)
    ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ x y, 0 < (M ^ k₁) x y := by
  intro M
  rcases hA₀_prim with ⟨_, hA₀_nn, k₀, hk₀, hA₀_k₀⟩
  have hns_pos : ∀ i : Fin r, 0 < ns i := fun i => (hAs_irr i).1
  have hAs_nn : ∀ i a b, 0 ≤ ((As i a b : K) : ℝ) := fun i a b => (hAs_irr i).2.1 a b
  have hM_nn : ∀ x y, 0 ≤ M x y := fun x y => by
    change 0 ≤ ((vertexMatSigma A₀ ns As us vs x y : K) : ℝ)
    exact vertexMatSigma_nonneg hA₀_nn hAs_nn hus hvs x y
  have hstep : ∀ i j : Fin m, 0 < ((A₀ i j : K) : ℝ) →
      ∀ a : Fin (vExtDim ns i), ∃ b : Fin (vExtDim ns j), 0 < M ⟨i, a⟩ ⟨j, b⟩ := by
    intro i j hij a
    by_cases heq : i = j
    · subst heq
      have hsum : ∑ t : Fin (vExtDim ns i),
          ((vExtBlock A₀ ns As i a t : K) : ℝ) * ((vExtU ns us i t : K) : ℝ) =
          ((A₀ i i : K) : ℝ) * ((vExtU ns us i a : K) : ℝ) := by
        have h := congrArg (fun z : K => (z : ℝ)) (vExt_right (hrm := hrm) hA₀_diag hright i a)
        simpa [AddSubmonoidClass.coe_finsetSum] using h
      have hpos_rhs : 0 < ((A₀ i i : K) : ℝ) * ((vExtU ns us i a : K) : ℝ) :=
        mul_pos hij (vExtU_pos hus i a)
      have hex : ∃ t ∈ (Finset.univ : Finset (Fin (vExtDim ns i))),
          0 < ((vExtBlock A₀ ns As i a t : K) : ℝ) * ((vExtU ns us i t : K) : ℝ) := by
        by_contra hall
        push Not at hall
        have hle : ∑ t : Fin (vExtDim ns i),
            ((vExtBlock A₀ ns As i a t : K) : ℝ) * ((vExtU ns us i t : K) : ℝ) ≤ 0 :=
          Finset.sum_nonpos fun t ht => hall t ht
        linarith
      rcases hex with ⟨t, _, ht⟩
      have hbt : 0 < ((vExtBlock A₀ ns As i a t : K) : ℝ) :=
        pos_of_mul_pos_left ht (le_of_lt (vExtU_pos hus i t))
      refine ⟨t, ?_⟩
      change 0 < ((vertexMatSigma A₀ ns As us vs ⟨i, a⟩ ⟨i, t⟩ : K) : ℝ)
      simp [vertexMatSigma, hbt]
    · refine ⟨⟨0, vExtDim_pos hns_pos j⟩, ?_⟩
      change 0 < ((vertexMatSigma A₀ ns As us vs ⟨i, a⟩ ⟨j, ⟨0, vExtDim_pos hns_pos j⟩⟩ : K) : ℝ)
      simp only [vertexMatSigma, heq, ↓reduceDIte]
      exact mul_pos (mul_pos hij (vExtU_pos hus i a)) (vExtV_pos hvs j _)
  have hwalk : ∀ k : ℕ, 1 ≤ k → ∀ i j : Fin m, 0 < ((A₀.map (algebraMap K ℝ)) ^ k) i j →
      ∀ a : Fin (vExtDim ns i), ∃ b : Fin (vExtDim ns j), 0 < (M ^ k) ⟨i, a⟩ ⟨j, b⟩ := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _ i j hpos a
      cases k with
      | zero =>
        rw [pow_one] at hpos ⊢
        exact hstep i j hpos a
      | succ k' =>
        rw [pow_succ, Matrix.mul_apply] at hpos
        have hex : ∃ t ∈ (Finset.univ : Finset (Fin m)),
            0 < ((A₀.map (algebraMap K ℝ)) ^ (k' + 1)) i t * (A₀.map (algebraMap K ℝ)) t j := by
          by_contra hall
          push Not at hall
          have hle := Finset.sum_nonpos (fun t ht => hall t ht)
          linarith
        rcases hex with ⟨t, _, ht⟩
        have ht1_nn : 0 ≤ ((A₀.map (algebraMap K ℝ)) ^ (k' + 1)) i t :=
          matrix_pow_nonneg_gen _ hA₀_nn (k' + 1) i t
        have ht2_nn : 0 ≤ (A₀.map (algebraMap K ℝ)) t j := hA₀_nn t j
        have ht1 : 0 < ((A₀.map (algebraMap K ℝ)) ^ (k' + 1)) i t :=
          lt_of_le_of_ne ht1_nn (fun he => by rw [← he, zero_mul] at ht; exact lt_irrefl 0 ht)
        have ht2 : 0 < (A₀.map (algebraMap K ℝ)) t j :=
          lt_of_le_of_ne ht2_nn (fun he => by rw [← he, mul_zero] at ht; exact lt_irrefl 0 ht)
        rcases ih (Nat.succ_le_succ (Nat.zero_le k')) i t ht1 a with ⟨c, hc⟩
        rcases hstep t j ht2 c with ⟨b, hb⟩
        exact ⟨b, matrix_pow_succ_pos_of_step M hM_nn hc hb⟩
  refine ⟨k₀ + 1, Nat.succ_le_succ (Nat.zero_le k₀), ?_⟩
  intro x y
  have hex_other : ∃ z : Fin m, z ≠ y.1 := by
    by_cases h0 : y.1 = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro heq; rw [h0] at heq; have h10 : (1 : ℕ) = 0 := congrArg Fin.val heq; omega
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  rcases hex_other with ⟨z, hz⟩
  rcases exists_incoming_offdiag_pos hm (A₀.map (algebraMap K ℝ)) hA₀_nn k₀ hk₀ z y.1 hz
      (hA₀_k₀ z y.1) with ⟨t, hty, ht_pos⟩
  rcases hwalk k₀ hk₀ x.1 t (hA₀_k₀ x.1 t) x.2 with ⟨c, hc⟩
  have hstep_ty : 0 < M ⟨t, c⟩ y := by
    change 0 < ((vertexMatSigma A₀ ns As us vs ⟨t, c⟩ y : K) : ℝ)
    simp only [vertexMatSigma, hty, ↓reduceDIte]
    exact mul_pos (mul_pos ht_pos (vExtU_pos hus t c)) (vExtV_pos hvs y.1 y.2)
  exact matrix_pow_succ_pos_of_step M hM_nn hc hstep_ty

/-- Replace the last column of `Pi` by `u`, yielding an invertible `Qi` with `v^T col_j(Qi) = 0`
for `j < n - 1`, `col_last(Qi) = u`, and `A * Qi = Qi * blockDiag(C, β)`. -/
lemma build_block_basis {n : ℕ} (hm' : (n - 1) + 1 = n)
    (A : Matrix (Fin n) (Fin n) K) (β : K) (u v : Fin n → K)
    (hright : ∀ j, ∑ t, A j t * u t = β * u j)
    (hnorm : ∑ t, v t * u t = 1)
    (C : Matrix (Fin (n - 1)) (Fin (n - 1)) K)
    (Pi : Matrix (Fin n) (Fin n) K) (hPi : IsUnit Pi.det)
    (hker : ∀ j : Fin (n - 1), ∑ t, v t * Pi t (Fin.cast hm' j.castSucc) = 0)
    (hsim : A * Pi = Pi * blockDiagMat hm' C (fun _ _ => β)) :
    ∃ Qi : Matrix (Fin n) (Fin n) K,
      IsUnit Qi.det ∧
      (∀ j : Fin (n - 1), ∑ t, v t * Qi t (Fin.cast hm' j.castSucc) = 0) ∧
      (∀ t : Fin n, Qi t (Fin.cast hm' (Fin.last (n - 1))) = u t) ∧
      A * Qi = Qi * blockDiagMat hm' C (fun _ _ => β) := by
  let lastIdx : Fin n := Fin.cast hm' (Fin.last (n - 1))
  let Qi : Matrix (Fin n) (Fin n) K :=
    fun t j => if j = lastIdx then u t else Pi t j
  have hQ_col_lt : ∀ (t : Fin n) (j : Fin (n - 1)),
      Qi t (Fin.cast hm' j.castSucc) = Pi t (Fin.cast hm' j.castSucc) := by
    intro t j
    have hne : Fin.cast hm' j.castSucc ≠ lastIdx := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_last, lastIdx] at hv
      exact Nat.ne_of_lt j.isLt hv
    simp [Qi, hne]
  have hQ_last : ∀ t : Fin n, Qi t lastIdx = u t := fun t => by simp [Qi]
  have hQ_ker : ∀ j : Fin (n - 1), ∑ t, v t * Qi t (Fin.cast hm' j.castSucc) = 0 := fun j => by
    simpa [hQ_col_lt] using hker j
  have hQ_det : IsUnit Qi.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro w₁ w₂ hEq
    have hw : Qi.mulVec (w₁ - w₂) = 0 := by
      rw [Matrix.mulVec_sub, hEq, sub_self]
    set w := w₁ - w₂
    have hdot : ∑ t : Fin n, v t * (Qi.mulVec w) t = 0 := by simp [hw]
    have hdot_expand : ∑ t : Fin n, v t * (Qi.mulVec w) t = w lastIdx := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin n, ∑ t : Fin n, v t * (Qi t j * w j) =
          if j = lastIdx then w lastIdx else 0 := by
        intro j
        have hpull : ∑ t : Fin n, v t * (Qi t j * w j) = (∑ t : Fin n, v t * Qi t j) * w j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [hpull]
        by_cases hj : j = lastIdx
        · subst hj
          simp [hQ_last, hnorm]
        · have hjlt : j.val < n - 1 := by
            have hjle : j.val ≤ n - 1 := by omega
            refine Nat.lt_of_le_of_ne hjle ?_
            intro heq
            exact hj (Fin.ext (by simp [lastIdx, heq]))
          have hj_eq : j = Fin.cast hm' (⟨j.val, hjlt⟩ : Fin (n - 1)).castSucc := by
            apply Fin.ext; rfl
          rw [hj_eq, hQ_ker ⟨j.val, hjlt⟩, zero_mul]
          simp [hj]
      simp [hterm]
    have hw_last : w lastIdx = 0 := by rw [← hdot_expand]; exact hdot
    have hPi_w : Pi.mulVec w = 0 := by
      funext t
      have hrow : (Pi.mulVec w) t = (Qi.mulVec w) t := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = lastIdx
        · subst hj; simp [hw_last]
        · simp [Qi, hj]
      rw [hrow, hw]
    have hPi_inj : Function.Injective Pi.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det Pi).mpr hPi)
    have hw0 : w = 0 := hPi_inj (by rw [hPi_w, Matrix.mulVec_zero])
    exact sub_eq_zero.mp hw0
  have hQ_sim : A * Qi = Qi * blockDiagMat hm' C (fun _ _ => β) := by
    refine Matrix.ext fun t j => ?_
    by_cases hj : j = lastIdx
    · subst hj
      simp only [Matrix.mul_apply, hQ_last]
      rw [hright t]
      rw [Finset.sum_eq_single lastIdx]
      · simp [blockDiagMat, lastIdx, hQ_last, mul_comm]
      · intro b _ hb
        have hblt : b.val < n - 1 := by
          have : b.val ≤ n - 1 := by omega
          exact Nat.lt_of_le_of_ne this (fun heq => hb (Fin.ext (by simp [lastIdx, heq])))
        simp [blockDiagMat, hblt, lastIdx]
      · intro hmem; exact absurd (Finset.mem_univ lastIdx) hmem
    · have hjlt : j.val < n - 1 := by
        have : j.val ≤ n - 1 := by omega
        exact Nat.lt_of_le_of_ne this (fun heq => hj (Fin.ext (by simp [lastIdx, heq])))
      have hsim_tj := congrFun (congrFun hsim t) j
      simp only [Matrix.mul_apply] at hsim_tj ⊢
      have hlhs : ∑ x : Fin n, A t x * Qi x j = ∑ x : Fin n, A t x * Pi x j := by
        refine Finset.sum_congr rfl fun x _ => by simp [Qi, hj]
      have hrhs : ∑ x : Fin n, Qi t x * blockDiagMat hm' C (fun _ _ => β) x j =
          ∑ x : Fin n, Pi t x * blockDiagMat hm' C (fun _ _ => β) x j := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x = lastIdx
        · subst hx
          simp [blockDiagMat, hjlt, lastIdx]
        · simp [Qi, hx]
      rw [hlhs, hrhs, hsim_tj]
  exact ⟨Qi, hQ_det, hQ_ker, hQ_last, hQ_sim⟩

/-- Core similarity theorem for `vertexMatSigma`: proves `vertexMatSigma ~_K A₀ ⊕ directSumMat Cs`. -/
lemma vertexMatSigma_similar (hrm : r ≤ m)
    {A₀ : Matrix (Fin m) (Fin m) K}
    {β : Fin r → K}
    (hA₀_diag : ∀ i : Fin r,
      A₀ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrm⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrm⟩ = β i)
    {ns : Fin r → ℕ}
    {As : (i : Fin r) → Matrix (Fin (ns i)) (Fin (ns i)) K}
    {us vs : (i : Fin r) → Fin (ns i) → K}
    (hright : ∀ i j, ∑ t, As i j t * us i t = β i * us i j)
    (hnorm : ∀ i, ∑ t, vs i t * us i t = 1)
    (Cs : (i : Fin r) → Matrix (Fin (ns i - 1)) (Fin (ns i - 1)) K)
    (hCs : ∀ i : Fin r, ∃ (hm' : (ns i - 1) + 1 = ns i)
      (Pi : Matrix (Fin (ns i)) (Fin (ns i)) K),
      IsUnit Pi.det ∧
      (∀ j : Fin (ns i - 1), ∑ t, vs i t * Pi t (Fin.cast hm' j.castSucc) = 0) ∧
      As i * Pi = Pi * blockDiagMat hm' (Cs i) (fun _ _ => β i)) :
    let Idx := Σ i : Fin m, Fin (vExtDim ns i)
    let N := Fintype.card Idx
    let eIdx : Idx ≃ Fin N := Fintype.equivFin Idx
    let A_cal : Matrix (Fin N) (Fin N) K := (vertexMatSigma A₀ ns As us vs).reindex eIdx eIdx
    ∃ (d_rem : ℕ) (hd : m + d_rem = N) (C_all : Matrix (Fin d_rem) (Fin d_rem) K),
      SimilarToDirectSum C_all Cs ∧
      MatrixSimilar A_cal (blockDiagMat hd A₀ C_all) := by
  intro Idx N eIdx A_cal
  have hQ_all : ∀ i : Fin r, ∃ (hm' : (ns i - 1) + 1 = ns i)
      (Qi : Matrix (Fin (ns i)) (Fin (ns i)) K),
      IsUnit Qi.det ∧
      (∀ j : Fin (ns i - 1), ∑ t, vs i t * Qi t (Fin.cast hm' j.castSucc) = 0) ∧
      (∀ t : Fin (ns i), Qi t (Fin.cast hm' (Fin.last (ns i - 1))) = us i t) ∧
      As i * Qi = Qi * blockDiagMat hm' (Cs i) (fun _ _ => β i) := by
    intro i
    rcases hCs i with ⟨hm', Pi, hPi, hker, hsim⟩
    rcases build_block_basis hm' (As i) (β i) (us i) (vs i) (hright i) (hnorm i) (Cs i) Pi hPi hker hsim with
      ⟨Qi, hQdet, hQker, hQlast, hQsim⟩
    exact ⟨hm', Qi, hQdet, hQker, hQlast, hQsim⟩
  choose hm' Qi hQdet hQker hQlast hQsim using hQ_all
  let Rem := Σ i : Fin r, Fin (ns i - 1)
  let d_rem := Fintype.card Rem
  let eRem : Rem ≃ Fin d_rem := Fintype.equivFin Rem
  have hcard : m + d_rem = N := by
    simp only [d_rem, N, Idx, Rem, Fintype.card_sigma, Fintype.card_fin]
    have hsplit : ∑ i : Fin m, vExtDim ns i =
        ∑ i : Fin m, (1 + if h : i.val < r then ns ⟨i.val, h⟩ - 1 else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold vExtDim
      split_ifs with h
      · have := hm' ⟨i.val, h⟩; omega
      · omega
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    congr 1
    have hfilt : ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < r),
        (if h : j.val < r then ns ⟨j.val, h⟩ - 1 else 0) =
        ∑ j : Fin m, (if h : j.val < r then ns ⟨j.val, h⟩ - 1 else 0) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      rw [Finset.mem_filter] at hj
      have hnot : ¬ j.val < r := fun h => hj ⟨Finset.mem_univ j, h⟩
      simp [hnot]
    rw [← hfilt]
    refine Finset.sum_bij (fun i _ => (⟨i.val, Nat.lt_of_lt_of_le i.isLt hrm⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro i _
      have hlt : i.val < r := i.isLt
      simp [hlt]
    · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact ⟨⟨j.val, hj.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _
      have hlt : i.val < r := i.isLt
      simp [hlt]
  -- Define C_all := (directSumMat Cs).reindex eRem eRem
  let C_all : Matrix (Fin d_rem) (Fin d_rem) K := (directSumMat Cs).reindex eRem eRem
  -- Build equivalence Fin m ⊕ Rem ≃ Fin N matching blockDiagMat hd A₀ C_all
  let eSum : Fin m ⊕ Rem ≃ Fin N :=
    (Equiv.sumCongr (Equiv.refl (Fin m)) eRem).trans (finSumFinEquiv.trans (finCongr hcard))
  -- Build global change-of-basis matrix Q_glob : Matrix Idx (Fin m ⊕ Rem) K
  let Q_glob : Matrix Idx (Fin m ⊕ Rem) K := fun x y =>
    match y with
    | Sum.inl j => if h : x.1 = j then vExtU ns us x.1 x.2 else 0
    | Sum.inr ⟨j, b⟩ =>
      if h : x.1.val = j.val then
        Qi j (x.2.cast (by simp [vExtDim, h, j.isLt])) (Fin.cast (hm' j) b.castSucc)
      else 0
  -- Define target block matrix on Fin m ⊕ Rem
  let T_sum : Matrix (Fin m ⊕ Rem) (Fin m ⊕ Rem) K := Matrix.fromBlocks A₀ 0 0 (directSumMat Cs)
  -- Verify vertexMatSigma * Q_glob = Q_glob * T_sum
  have hQ_intertwine : vertexMatSigma A₀ ns As us vs * Q_glob = Q_glob * T_sum := by
    refine Matrix.ext fun x y => ?_
    cases y with
    | inl j =>
      change ∑ z : Idx, vertexMatSigma A₀ ns As us vs x z * Q_glob z (Sum.inl j) =
        ∑ w : Fin m ⊕ Rem, Q_glob x w * T_sum w (Sum.inl j)
      rw [Fintype.sum_sigma, Fintype.sum_sum_type]
      have hlhs : ∑ i : Fin m, ∑ t : Fin (vExtDim ns i),
          vertexMatSigma A₀ ns As us vs x ⟨i, t⟩ * Q_glob ⟨i, t⟩ (Sum.inl j) =
          ∑ t : Fin (vExtDim ns j), vertexMatSigma A₀ ns As us vs x ⟨j, t⟩ * vExtU ns us j t := by
        rw [Finset.sum_eq_single j]
        · simp [Q_glob]
        · intro i _ hij; simp [Q_glob, hij]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      have hrhs : (∑ i : Fin m, Q_glob x (Sum.inl i) * T_sum (Sum.inl i) (Sum.inl j)) +
          (∑ z : Rem, Q_glob x (Sum.inr z) * T_sum (Sum.inr z) (Sum.inl j)) =
          vExtU ns us x.1 x.2 * A₀ x.1 j := by
        simp only [T_sum, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
          mul_zero, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single x.1]
        · simp [Q_glob]
        · intro i _ hix; simp [Q_glob, Ne.symm hix]
        · intro hmem; exact absurd (Finset.mem_univ x.1) hmem
      rw [hlhs, hrhs]
      by_cases hxj : x.1 = j
      · subst hxj
        have hM : ∀ t : Fin (vExtDim ns x.1),
            vertexMatSigma A₀ ns As us vs x ⟨x.1, t⟩ = vExtBlock A₀ ns As x.1 x.2 t := by
          intro t; simp [vertexMatSigma]
        simp_rw [hM]
        rw [vExt_right (hrm := hrm) hA₀_diag hright x.1 x.2, mul_comm]
      · have hM : ∀ t : Fin (vExtDim ns j),
            vertexMatSigma A₀ ns As us vs x ⟨j, t⟩ =
              A₀ x.1 j * vExtU ns us x.1 x.2 * vExtV ns vs j t := by
          intro t; simp [vertexMatSigma, hxj]
        simp_rw [hM]
        have hfactor : ∑ t : Fin (vExtDim ns j),
            (A₀ x.1 j * vExtU ns us x.1 x.2 * vExtV ns vs j t) * vExtU ns us j t =
            A₀ x.1 j * vExtU ns us x.1 x.2 * ∑ t : Fin (vExtDim ns j), vExtV ns vs j t * vExtU ns us j t := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [hfactor, vExt_norm hnorm j, mul_one, mul_comm]
    | inr p =>
      rcases p with ⟨j, b⟩
      let jm : Fin m := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hrm⟩
      simp only [Matrix.mul_apply, T_sum, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
        Fintype.sum_sigma, Fintype.sum_sum_type, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
      -- Simplify LHS: only z.1 = jm survives
      have hlhs : ∑ i : Fin m, ∑ t : Fin (vExtDim ns i),
          vertexMatSigma A₀ ns As us vs x ⟨i, t⟩ * Q_glob ⟨i, t⟩ (Sum.inr ⟨j, b⟩) =
          ∑ t : Fin (vExtDim ns jm),
            vertexMatSigma A₀ ns As us vs x ⟨jm, t⟩ *
              Qi j (t.cast (by simp [vExtDim, jm, j.isLt])) (Fin.cast (hm' j) b.castSucc) := by
        rw [Finset.sum_eq_single jm]
        · refine Finset.sum_congr rfl fun t _ => by simp [Q_glob, jm]
        · intro i _ hij
          have hne : i.val ≠ j.val := fun hval => hij (Fin.ext hval)
          simp [Q_glob, hne]
        · intro hmem; exact absurd (Finset.mem_univ jm) hmem
      -- Simplify RHS: only p'.1 = j survives in directSumMat Cs
      have hrhs : ∑ p' : Rem, Q_glob x (Sum.inr p') * directSumMat Cs p' ⟨j, b⟩ =
          if h : x.1.val = j.val then
            ∑ b' : Fin (ns j - 1),
              Qi j (x.2.cast (by simp [vExtDim, h, j.isLt])) (Fin.cast (hm' j) b'.castSucc) * Cs j b' b
          else 0 := by
        rw [Fintype.sum_sigma]
        rw [Finset.sum_eq_single j]
        · by_cases hx : x.1.val = j.val
          · simp only [hx, ↓reduceDIte]
            refine Finset.sum_congr rfl fun b' _ => by simp [Q_glob, directSumMat, hx]
          · simp [Q_glob, hx]
        · intro j' _ hj'
          simp [directSumMat, hj']
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      rw [hlhs, hrhs]
      by_cases hx : x.1 = jm
      · have hxval : x.1.val = j.val := congrArg Fin.val hx
        simp only [hxval, ↓reduceDIte]
        have hdim_jm : vExtDim ns jm = ns j := by simp [vExtDim, jm, j.isLt]
        let eJ : Fin (vExtDim ns jm) ≃ Fin (ns j) := finCongr hdim_jm
        have hlhs2 : ∑ t : Fin (vExtDim ns jm),
            vertexMatSigma A₀ ns As us vs x ⟨jm, t⟩ *
              Qi j (t.cast (by simp [vExtDim, jm, j.isLt])) (Fin.cast (hm' j) b.castSucc) =
            ∑ t : Fin (ns j),
              As j (x.2.cast (by simp [vExtDim, hxval, j.isLt])) t *
                Qi j t (Fin.cast (hm' j) b.castSucc) := by
          rw [← Equiv.sum_comp eJ.symm]
          refine Finset.sum_congr rfl fun t _ => ?_
          have ht_cast : (eJ.symm t).cast (by simp [vExtDim, jm, j.isLt]) = t := by
            apply Fin.ext; simp [eJ]
          rw [ht_cast]
          congr 1
          have hxr : x.1.val < r := by rw [hxval]; exact j.isLt
          have hblock_eq : vertexMatSigma A₀ ns As us vs x ⟨jm, eJ.symm t⟩ =
              As ⟨x.1.val, hxr⟩ (x.2.cast (by simp [vExtDim, hxr]))
                ((hx ▸ eJ.symm t).cast (by simp [vExtDim, hxr])) := by
            simp [vertexMatSigma, hx, vExtBlock, jm, j.isLt]
          rw [hblock_eq]
          have hj_eq : (⟨x.1.val, hxr⟩ : Fin r) = j := Fin.ext hxval
          have hfin_eq : ∀ (r1 r2 : Fin r) (hr : r1 = r2) (a1 : Fin (ns r1)) (b1 : Fin (ns r1))
              (a2 : Fin (ns r2)) (b2 : Fin (ns r2)),
              a1.val = a2.val → b1.val = b2.val → As r1 a1 b1 = As r2 a2 b2 := by
            rintro r1 _ rfl a1 b1 a2 b2 ha hb
            rw [Fin.ext ha, Fin.ext hb]
          have hcast_eq : ∀ {a b : Fin m} (h : a = b) (y : Fin (vExtDim ns b)),
              (h ▸ y : Fin (vExtDim ns a)).val = y.val := by
            rintro _ _ rfl _; rfl
          refine hfin_eq ⟨x.1.val, hxr⟩ j hj_eq _ _ _ _ (by simp) ?_
          simp [hcast_eq hx, eJ]
        rw [hlhs2]
        have hsim_entry := congrFun (congrFun (hQsim j) (x.2.cast (by simp [vExtDim, hxval, j.isLt])))
          (Fin.cast (hm' j) b.castSucc)
        simp only [Matrix.mul_apply] at hsim_entry
        rw [hsim_entry]
        let eSplit : Fin (ns j - 1) ⊕ Fin 1 ≃ Fin (ns j) := finSumFinEquiv.trans (finCongr (hm' j))
        rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
        have hlast0 : ∑ z : Fin 1,
            Qi j (x.2.cast (by simp [vExtDim, hxval, j.isLt])) (eSplit (Sum.inr z)) *
              blockDiagMat (hm' j) (Cs j) (fun _ _ => β j) (eSplit (Sum.inr z)) (Fin.cast (hm' j) b.castSucc) = 0 := by
          refine Finset.sum_eq_zero fun z _ => ?_
          have hge : ¬ (eSplit (Sum.inr z)).val < ns j - 1 := by
            have hv : (eSplit (Sum.inr z)).val = ns j - 1 + z.val := by simp [eSplit]
            omega
          simp [blockDiagMat, hge, b.isLt]
        rw [hlast0, add_zero]
        refine Finset.sum_congr rfl fun b' _ => ?_
        have heq_idx : eSplit (Sum.inl b') = Fin.cast (hm' j) b'.castSucc := by
          apply Fin.ext; simp [eSplit]
        rw [heq_idx]
        congr 1
        simp [blockDiagMat, b'.isLt, b.isLt]
      · have hxval : x.1.val ≠ j.val := fun hv => hx (Fin.ext hv)
        simp only [hxval, ↓reduceDIte]
        have hM : ∀ t : Fin (vExtDim ns jm),
            vertexMatSigma A₀ ns As us vs x ⟨jm, t⟩ =
              A₀ x.1 jm * vExtU ns us x.1 x.2 * vExtV ns vs jm t := by
          intro t; simp [vertexMatSigma, hx]
        simp_rw [hM]
        have hdim_jm : vExtDim ns jm = ns j := by simp [vExtDim, jm, j.isLt]
        let eJ : Fin (vExtDim ns jm) ≃ Fin (ns j) := finCongr hdim_jm
        have hzero : ∑ t : Fin (vExtDim ns jm),
            (A₀ x.1 jm * vExtU ns us x.1 x.2 * vExtV ns vs jm t) *
              Qi j (t.cast (by simp [vExtDim, jm, j.isLt])) (Fin.cast (hm' j) b.castSucc) =
            A₀ x.1 jm * vExtU ns us x.1 x.2 *
              ∑ t : Fin (ns j), vs j t * Qi j t (Fin.cast (hm' j) b.castSucc) := by
          rw [Finset.mul_sum, ← Equiv.sum_comp eJ.symm]
          refine Finset.sum_congr rfl fun t _ => ?_
          have ht_cast : (eJ.symm t).cast (by simp [vExtDim, jm, j.isLt]) = t := by
            apply Fin.ext; simp [eJ]
          have hv_eq : vExtV ns vs jm (eJ.symm t) = vs j t := by
            simp only [vExtV, jm, j.isLt, ↓reduceDIte]
            congr 1
          rw [ht_cast, hv_eq]; ring
        rw [hzero, hQker j b, mul_zero]
  -- Reindex Q_glob to Fin N × Fin N
  let P_mat : Matrix (Fin N) (Fin N) K := Q_glob.reindex eIdx eSum
  -- Check T_sum.reindex eSum eSum = blockDiagMat hcard A₀ C_all
  have hT_eq : T_sum.reindex eSum eSum = blockDiagMat hcard A₀ C_all := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, blockDiagMat]
    by_cases hi : i.val < m
    · have hei : eSum.symm i = Sum.inl ⟨i.val, hi⟩ := by
        apply eSum.injective
        rw [eSum.apply_symm_apply]
        apply Fin.ext; simp [eSum]
      by_cases hj : j.val < m
      · have hej : eSum.symm j = Sum.inl ⟨j.val, hj⟩ := by
          apply eSum.injective
          rw [eSum.apply_symm_apply]
          apply Fin.ext; simp [eSum]
        simp [hi, hj, hei, hej, T_sum]
      · have hj' : j.val - m < d_rem := by omega
        have hej : eSum.symm j = Sum.inr (eRem.symm ⟨j.val - m, hj'⟩) := by
          apply eSum.injective
          rw [eSum.apply_symm_apply]
          apply Fin.ext; simp [eSum]; omega
        simp [hi, hj, hei, hej, T_sum]
    · have hi' : i.val - m < d_rem := by omega
      have hei : eSum.symm i = Sum.inr (eRem.symm ⟨i.val - m, hi'⟩) := by
        apply eSum.injective
        rw [eSum.apply_symm_apply]
        apply Fin.ext; simp [eSum]; omega
      by_cases hj : j.val < m
      · have hej : eSum.symm j = Sum.inl ⟨j.val, hj⟩ := by
          apply eSum.injective
          rw [eSum.apply_symm_apply]
          apply Fin.ext; simp [eSum]
        simp [hi, hj, hei, hej, T_sum]
      · have hj' : j.val - m < d_rem := by omega
        have hej : eSum.symm j = Sum.inr (eRem.symm ⟨j.val - m, hj'⟩) := by
          apply eSum.injective
          rw [eSum.apply_symm_apply]
          apply Fin.ext; simp [eSum]; omega
        simp [hi, hj, hi', hj', hei, hej, T_sum, C_all, Matrix.reindex_apply, Matrix.submatrix_apply]
  -- Prove P_mat is invertible via injectivity of Q_glob.mulVec
  have hP_det : IsUnit P_mat.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro w₁ w₂ hEq
    have hw : P_mat.mulVec (w₁ - w₂) = 0 := by rw [Matrix.mulVec_sub, hEq, sub_self]
    let v : Fin m ⊕ Rem → K := fun y => (w₁ - w₂) (eSum y)
    have hQv : Q_glob.mulVec v = 0 := by
      funext x
      have h1 := congrFun hw (eIdx x)
      simp only [Matrix.mulVec, dotProduct, P_mat, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Pi.zero_apply] at h1 ⊢
      rw [← h1, ← Equiv.sum_comp eSum]
      simp [v]
    have hv0 : v = 0 := by
      funext y
      cases y with
      | inl i =>
        by_cases hir : i.val < r
        · let ir : Fin r := ⟨i.val, hir⟩
          let u_loc : Fin (ns ir) → K := fun col =>
            if hlt : col.val < ns ir - 1 then v (Sum.inr ⟨ir, ⟨col.val, hlt⟩⟩)
            else v (Sum.inl i)
          have hQi_u : (Qi ir).mulVec u_loc = 0 := by
            funext a
            have ha_dim : a.val < vExtDim ns i := by simp [vExtDim, hir, a.isLt, ir]
            have hrow := congrFun hQv ⟨i, ⟨a.val, ha_dim⟩⟩
            simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at hrow ⊢
            have hsum_inl : ∑ j : Fin m, Q_glob ⟨i, ⟨a.val, ha_dim⟩⟩ (Sum.inl j) * v (Sum.inl j) =
                us ir a * v (Sum.inl i) := by
              rw [Finset.sum_eq_single i]
              · simp only [Q_glob, ↓reduceDIte, vExtU, hir]
                congr 1
              · intro j _ hji; simp [Q_glob, Ne.symm hji]
              · intro hmem; exact absurd (Finset.mem_univ i) hmem
            have hsum_inr : ∑ p : Rem, Q_glob ⟨i, ⟨a.val, ha_dim⟩⟩ (Sum.inr p) * v (Sum.inr p) =
                ∑ b : Fin (ns ir - 1), Qi ir a (Fin.cast (hm' ir) b.castSucc) * v (Sum.inr ⟨ir, b⟩) := by
              rw [Fintype.sum_sigma, Finset.sum_eq_single ir]
              · refine Finset.sum_congr rfl fun b _ => by simp [Q_glob, ir]
              · intro j' _ hj'
                have hne : i.val ≠ j'.val := fun hv => hj' (Fin.ext hv.symm)
                simp [Q_glob, hne]
              · intro hmem; exact absurd (Finset.mem_univ ir) hmem
            rw [hsum_inl, hsum_inr] at hrow
            let eSplit : Fin (ns ir - 1) ⊕ Fin 1 ≃ Fin (ns ir) :=
              finSumFinEquiv.trans (finCongr (hm' ir))
            rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
            have hpart1 : ∑ b : Fin (ns ir - 1),
                Qi ir a (eSplit (Sum.inl b)) * u_loc (eSplit (Sum.inl b)) =
                ∑ b : Fin (ns ir - 1), Qi ir a (Fin.cast (hm' ir) b.castSucc) * v (Sum.inr ⟨ir, b⟩) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have heq : eSplit (Sum.inl b) = Fin.cast (hm' ir) b.castSucc := by
                apply Fin.ext; simp [eSplit]
              rw [heq]; simp [u_loc, b.isLt]
            have hpart2 : ∑ z : Fin 1,
                Qi ir a (eSplit (Sum.inr z)) * u_loc (eSplit (Sum.inr z)) =
                us ir a * v (Sum.inl i) := by
              rw [Finset.sum_eq_single 0]
              · have heq : eSplit (Sum.inr 0) = Fin.cast (hm' ir) (Fin.last (ns ir - 1)) := by
                  apply Fin.ext; simp [eSplit]
                rw [heq, hQlast ir a]
                simp [u_loc]
              · intro z _ hz; exact absurd (Subsingleton.elim z 0) hz
              · intro hmem; exact absurd (Finset.mem_univ 0) hmem
            rw [hpart1, hpart2, add_comm]
            exact hrow
          have hu0 : u_loc = 0 :=
            (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det (Qi ir)).mpr (hQdet ir)))
              (by rw [hQi_u, Matrix.mulVec_zero])
          have hlast := congrFun hu0 (Fin.cast (hm' ir) (Fin.last (ns ir - 1)))
          simpa [u_loc] using hlast
        · have hrow := congrFun hQv ⟨i, ⟨0, by simp [vExtDim, hir]⟩⟩
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at hrow
          have hsum_inl : ∑ j : Fin m, Q_glob ⟨i, ⟨0, by simp [vExtDim, hir]⟩⟩ (Sum.inl j) * v (Sum.inl j) =
              v (Sum.inl i) := by
            rw [Finset.sum_eq_single i]
            · simp [Q_glob, vExtU, hir]
            · intro j _ hji; simp [Q_glob, Ne.symm hji]
            · intro hmem; exact absurd (Finset.mem_univ i) hmem
          have hsum_inr : ∑ p : Rem, Q_glob ⟨i, ⟨0, by simp [vExtDim, hir]⟩⟩ (Sum.inr p) * v (Sum.inr p) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            rcases p with ⟨pj, pb⟩
            have hne : i.val ≠ pj.val := by have := pj.isLt; omega
            simp [Q_glob, hne]
          rw [hsum_inl, hsum_inr, add_zero] at hrow
          exact hrow
      | inr p =>
        rcases p with ⟨ir, b⟩
        let i : Fin m := ⟨ir.val, Nat.lt_of_lt_of_le ir.isLt hrm⟩
        have hir : i.val < r := ir.isLt
        let u_loc : Fin (ns ir) → K := fun col =>
          if hlt : col.val < ns ir - 1 then v (Sum.inr ⟨ir, ⟨col.val, hlt⟩⟩)
          else v (Sum.inl i)
        have hQi_u : (Qi ir).mulVec u_loc = 0 := by
          funext a
          have ha_dim : a.val < vExtDim ns i := by simp [vExtDim, hir, a.isLt, i]
          have hrow := congrFun hQv ⟨i, ⟨a.val, ha_dim⟩⟩
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at hrow ⊢
          have hsum_inl : ∑ j : Fin m, Q_glob ⟨i, ⟨a.val, ha_dim⟩⟩ (Sum.inl j) * v (Sum.inl j) =
              us ir a * v (Sum.inl i) := by
            rw [Finset.sum_eq_single i]
            · simp only [Q_glob, ↓reduceDIte, vExtU, hir]
              have hEq : (⟨i.val, hir⟩ : Fin r) = ir := Fin.ext rfl
              congr 1
            · intro j _ hji; simp [Q_glob, Ne.symm hji]
            · intro hmem; exact absurd (Finset.mem_univ i) hmem
          have hsum_inr : ∑ p' : Rem, Q_glob ⟨i, ⟨a.val, ha_dim⟩⟩ (Sum.inr p') * v (Sum.inr p') =
              ∑ b' : Fin (ns ir - 1), Qi ir a (Fin.cast (hm' ir) b'.castSucc) * v (Sum.inr ⟨ir, b'⟩) := by
            rw [Fintype.sum_sigma, Finset.sum_eq_single ir]
            · refine Finset.sum_congr rfl fun b' _ => by simp [Q_glob, i]
            · intro j' _ hj'
              have hne : i.val ≠ j'.val := fun hv => hj' (Fin.ext hv.symm)
              simp [Q_glob, hne]
            · intro hmem; exact absurd (Finset.mem_univ ir) hmem
          rw [hsum_inl, hsum_inr] at hrow
          let eSplit : Fin (ns ir - 1) ⊕ Fin 1 ≃ Fin (ns ir) :=
            finSumFinEquiv.trans (finCongr (hm' ir))
          rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
          have hpart1 : ∑ b' : Fin (ns ir - 1),
              Qi ir a (eSplit (Sum.inl b')) * u_loc (eSplit (Sum.inl b')) =
              ∑ b' : Fin (ns ir - 1), Qi ir a (Fin.cast (hm' ir) b'.castSucc) * v (Sum.inr ⟨ir, b'⟩) := by
            refine Finset.sum_congr rfl fun b' _ => ?_
            have heq : eSplit (Sum.inl b') = Fin.cast (hm' ir) b'.castSucc := by
              apply Fin.ext; simp [eSplit]
            rw [heq]; simp [u_loc, b'.isLt]
          have hpart2 : ∑ z : Fin 1,
              Qi ir a (eSplit (Sum.inr z)) * u_loc (eSplit (Sum.inr z)) =
              us ir a * v (Sum.inl i) := by
            rw [Finset.sum_eq_single 0]
            · have heq : eSplit (Sum.inr 0) = Fin.cast (hm' ir) (Fin.last (ns ir - 1)) := by
                apply Fin.ext; simp [eSplit]
              rw [heq, hQlast ir a]
              simp [u_loc]
            · intro z _ hz; exact absurd (Subsingleton.elim z 0) hz
            · intro hmem; exact absurd (Finset.mem_univ 0) hmem
          rw [hpart1, hpart2, add_comm]
          exact hrow
        have hu0 : u_loc = 0 :=
          (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det (Qi ir)).mpr (hQdet ir)))
            (by rw [hQi_u, Matrix.mulVec_zero])
        have hb := congrFun hu0 (Fin.cast (hm' ir) b.castSucc)
        simpa [u_loc, b.isLt] using hb
    funext k
    have hk := congrFun hv0 (eSum.symm k)
    simp only [v, Equiv.apply_symm_apply, Pi.sub_apply, Pi.zero_apply] at hk
    exact sub_eq_zero.mp hk
  -- Assemble A_cal * P_mat = P_mat * blockDiagMat hcard A₀ C_all
  have hsim_cal : A_cal * P_mat = P_mat * blockDiagMat hcard A₀ C_all := by
    rw [← hT_eq]
    refine Matrix.ext fun i j => ?_
    simp only [A_cal, P_mat, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp eIdx, ← Equiv.sum_comp eSum]
    have h := congrFun (congrFun hQ_intertwine (eIdx.symm i)) (eSum.symm j)
    simpa [Matrix.mul_apply] using h
  refine ⟨d_rem, hcard, C_all, ⟨eRem, matrixSimilar_refl C_all⟩, ⟨P_mat, hP_det, hsim_cal⟩⟩

end VertexCore

/-! ### C07 — Lemma 4.1 (Primitive Šmigoc–Soto vertex-replacement lemma) -/

theorem lemma_4_1_vertex_replacement_proved (K : Subfield ℝ)
    {m r : ℕ} (hm : 2 ≤ m) (_hr : 1 ≤ r) (hrm : r ≤ m)
    (A₀ : Matrix (Fin m) (Fin m) K)
    (hA₀_prim : IsPrimitive (A₀.map (algebraMap K ℝ)))
    (β : Fin r → K) (_hβ_pos : ∀ i : Fin r, 0 < (β i : ℝ))
    (hA₀_diag : ∀ i : Fin r,
      A₀ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrm⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrm⟩ = β i)
    (ns : Fin r → ℕ)
    (As : (i : Fin r) → Matrix (Fin (ns i)) (Fin (ns i)) K)
    (us vs : (i : Fin r) → Fin (ns i) → K)
    (hAs_irr : ∀ i : Fin r, IsIrreducible ((As i).map (algebraMap K ℝ)))
    (hus_pos : ∀ i j, 0 < ((us i j : K) : ℝ))
    (hvs_pos : ∀ i j, 0 < ((vs i j : K) : ℝ))
    (hright : ∀ i j, ∑ t, As i j t * us i t = β i * us i j)
    (_hleft : ∀ i j, ∑ t, vs i t * As i t j = β i * vs i j)
    (hnorm : ∀ i, ∑ t, vs i t * us i t = 1)
    (Cs : (i : Fin r) → Matrix (Fin (ns i - 1)) (Fin (ns i - 1)) K)
    (hCs : ∀ i : Fin r, ∃ (hm' : (ns i - 1) + 1 = ns i)
      (Pi : Matrix (Fin (ns i)) (Fin (ns i)) K),
      IsUnit Pi.det ∧
      (∀ j : Fin (ns i - 1), ∑ t, vs i t * Pi t (Fin.cast hm' j.castSucc) = 0) ∧
      As i * Pi = Pi * blockDiagMat hm' (Cs i) (fun _ _ => β i)) :
    ∃ (N : ℕ) (A_cal : Matrix (Fin N) (Fin N) K),
      MatrixOverRNonneg K.toSubring (A_cal.map (algebraMap K ℝ)) ∧
      IsPrimitive (A_cal.map (algebraMap K ℝ)) ∧
      ∃ (d_rem : ℕ) (hd : m + d_rem = N) (C_all : Matrix (Fin d_rem) (Fin d_rem) K),
        SimilarToDirectSum C_all Cs ∧
        MatrixSimilar A_cal (blockDiagMat hd A₀ C_all) := by
  let Idx := Σ i : Fin m, Fin (vExtDim ns i)
  let N := Fintype.card Idx
  let eIdx : Idx ≃ Fin N := Fintype.equivFin Idx
  let A_cal : Matrix (Fin N) (Fin N) K := (vertexMatSigma A₀ ns As us vs).reindex eIdx eIdx
  have hN_pos : 0 < N := by
    have hns_pos : ∀ i : Fin r, 0 < ns i := fun i => (hAs_irr i).1
    have : Nonempty Idx := ⟨⟨⟨0, by omega⟩, ⟨0, vExtDim_pos hns_pos ⟨0, by omega⟩⟩⟩⟩
    exact Fintype.card_pos
  have hA_cal_nn : ∀ i j : Fin N, 0 ≤ ((A_cal i j : K) : ℝ) := fun i j =>
    vertexMatSigma_nonneg hA₀_prim.2.1 (fun i' a b => (hAs_irr i').2.1 a b) hus_pos hvs_pos
      (eIdx.symm i) (eIdx.symm j)
  refine ⟨N, A_cal, ?_, ?_, ?_⟩
  · intro i j
    exact ⟨(A_cal i j).property, hA_cal_nn i j⟩
  · rcases vertexMatSigma_primitive hm hrm hA₀_prim hA₀_diag hAs_irr hus_pos hvs_pos hright with
      ⟨k₁, hk₁, hpow⟩
    refine ⟨hN_pos, fun i j => hA_cal_nn i j, k₁, hk₁, ?_⟩
    intro i j
    have hmap : A_cal.map (algebraMap K ℝ) =
        ((vertexMatSigma A₀ ns As us vs).map (algebraMap K ℝ)).reindex eIdx eIdx := by
      refine Matrix.ext fun a b => rfl
    rw [hmap, reindex_pow_eq]
    exact hpow (eIdx.symm i) (eIdx.symm j)
  · exact vertexMatSigma_similar hrm hA₀_diag hright hnorm Cs hCs

/-! ### C08 — Remark 4.2 (Subring entry control in Lemma 4.1) -/

theorem remark_4_2_subring_vertex_proved (R : Subring ℝ)
    {m r : ℕ} (hm : 2 ≤ m) (_hr : 1 ≤ r) (hrm : r ≤ m)
    (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (hA₀_R : MatrixOverRNonneg R A₀) (hA₀_prim : IsPrimitive A₀)
    (β : Fin r → ℝ) (hβ_pos : ∀ i : Fin r, RPos R (β i))
    (hA₀_diag : ∀ i : Fin r,
      A₀ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrm⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrm⟩ = β i)
    (ns : Fin r → ℕ)
    (As : (i : Fin r) → Matrix (Fin (ns i)) (Fin (ns i)) ℝ)
    (us vs : (i : Fin r) → Fin (ns i) → ℝ)
    (hAs_R : ∀ i, MatrixOverRNonneg R (As i))
    (hAs_irr : ∀ i, IsIrreducible (As i))
    (hus : ∀ i j, RPos R (us i j))
    (hvs : ∀ i j, RPos R (vs i j))
    (hright : ∀ i j, ∑ t, As i j t * us i t = β i * us i j)
    (_hleft : ∀ i j, ∑ t, vs i t * As i t j = β i * vs i j)
    (hunit : ∀ i, ∃ inv : ℝ, inv ∈ R ∧ (∑ t, vs i t * us i t) * inv = 1) :
    let K : Subfield ℝ := Subfield.closure (R : Set ℝ)
    ∃ (N : ℕ) (A_cal : Matrix (Fin N) (Fin N) K),
      MatrixOverRNonneg R (A_cal.map (algebraMap K ℝ)) ∧
      IsPrimitive (A_cal.map (algebraMap K ℝ)) ∧
      ∀ (A₀_K : Matrix (Fin m) (Fin m) K)
        (Cs : (i : Fin r) → Matrix (Fin (ns i - 1)) (Fin (ns i - 1)) K),
        (∀ a b, (A₀_K a b : ℝ) = A₀ a b) →
        (∀ i : Fin r, ∃ (hm' : (ns i - 1) + 1 = ns i)
          (As_K : Matrix (Fin (ns i)) (Fin (ns i)) K)
          (Pi : Matrix (Fin (ns i)) (Fin (ns i)) K),
          (∀ a b, (As_K a b : ℝ) = As i a b) ∧
          IsUnit Pi.det ∧
          (∀ j : Fin (ns i - 1), ∑ t, vs i t * (Pi t (Fin.cast hm' j.castSucc) : ℝ) = 0) ∧
          As_K * Pi = Pi * blockDiagMat hm' (Cs i) (fun _ _ => ⟨β i, Subfield.subset_closure (hβ_pos i).1⟩)) →
        ∃ (d_rem : ℕ) (hd : m + d_rem = N) (C_all : Matrix (Fin d_rem) (Fin d_rem) K),
          SimilarToDirectSum C_all Cs ∧
          MatrixSimilar A_cal (blockDiagMat hd A₀_K C_all) := by
  intro K
  choose inv hinv_R hinv_eq using hunit
  -- Each inv i is strictly positive because ∑ t, vs i t * us i t > 0
  have hinv_pos : ∀ i : Fin r, 0 < inv i := by
    intro i
    have hns_i : 0 < ns i := (hAs_irr i).1
    have hdot_pos : 0 < ∑ t : Fin (ns i), vs i t * us i t :=
      Finset.sum_pos (fun t _ => mul_pos (hvs i t).2 (hus i t).2)
        ⟨⟨0, hns_i⟩, Finset.mem_univ _⟩
    by_contra hle
    push Not at hle
    have : (∑ t : Fin (ns i), vs i t * us i t) * inv i ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hdot_pos) hle
    linarith [hinv_eq i]
  -- Normalized left eigenvector ṽ_i t = inv i * vs i t ∈ R_+
  let vs_norm_R : (i : Fin r) → Fin (ns i) → ℝ := fun i t => inv i * vs i t
  have hvs_norm_R : ∀ i t, RPos R (vs_norm_R i t) := fun i t =>
    ⟨R.mul_mem (hinv_R i) (hvs i t).1, mul_pos (hinv_pos i) (hvs i t).2⟩
  -- Lift everything into K
  let A₀_lift : Matrix (Fin m) (Fin m) K := fun a b => ⟨A₀ a b, Subfield.subset_closure (hA₀_R a b).1⟩
  let β_lift : Fin r → K := fun i => ⟨β i, Subfield.subset_closure (hβ_pos i).1⟩
  let As_lift : (i : Fin r) → Matrix (Fin (ns i)) (Fin (ns i)) K :=
    fun i a b => ⟨As i a b, Subfield.subset_closure (hAs_R i a b).1⟩
  let us_lift : (i : Fin r) → Fin (ns i) → K := fun i t => ⟨us i t, Subfield.subset_closure (hus i t).1⟩
  let vs_lift : (i : Fin r) → Fin (ns i) → K := fun i t => ⟨vs_norm_R i t, Subfield.subset_closure (hvs_norm_R i t).1⟩
  have hA₀_diag_K : ∀ i : Fin r,
      A₀_lift ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrm⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrm⟩ = β_lift i :=
    fun i => Subtype.ext (hA₀_diag i)
  have hright_K : ∀ i j, ∑ t, As_lift i j t * us_lift i t = β_lift i * us_lift i j := by
    intro i j; apply Subtype.ext
    simpa [As_lift, us_lift, β_lift, AddSubmonoidClass.coe_finsetSum] using hright i j
  have hnorm_K : ∀ i, ∑ t, vs_lift i t * us_lift i t = 1 := by
    intro i; apply Subtype.ext
    have h1 : (∑ t : Fin (ns i), vs_norm_R i t * us i t) = (∑ t : Fin (ns i), vs i t * us i t) * inv i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by simp only [vs_norm_R]; ring
    simpa [vs_lift, us_lift, AddSubmonoidClass.coe_finsetSum, h1] using hinv_eq i
  let Idx := Σ i : Fin m, Fin (vExtDim ns i)
  let N := Fintype.card Idx
  let eIdx : Idx ≃ Fin N := Fintype.equivFin Idx
  let A_cal : Matrix (Fin N) (Fin N) K := (vertexMatSigma A₀_lift ns As_lift us_lift vs_lift).reindex eIdx eIdx
  have hN_pos : 0 < N := by
    have hns_pos : ∀ i : Fin r, 0 < ns i := fun i => (hAs_irr i).1
    have : Nonempty Idx := ⟨⟨⟨0, by omega⟩, ⟨0, vExtDim_pos hns_pos ⟨0, by omega⟩⟩⟩⟩
    exact Fintype.card_pos
  have hA_cal_R : MatrixOverRNonneg R (A_cal.map (algebraMap K ℝ)) := by
    intro a b
    let x := eIdx.symm a
    let y := eIdx.symm b
    change RNonneg R ((vertexMatSigma A₀_lift ns As_lift us_lift vs_lift x y : K) : ℝ)
    unfold vertexMatSigma
    split_ifs with h
    · unfold vExtBlock
      split_ifs with hir
      · exact hAs_R ⟨x.1.val, hir⟩ _ _
      · exact hA₀_R x.1 x.1
    · have h1 : RNonneg R ((A₀_lift x.1 y.1 : K) : ℝ) := hA₀_R x.1 y.1
      have h2 : RNonneg R ((vExtU ns us_lift x.1 x.2 : K) : ℝ) := by
        unfold vExtU; split_ifs with hx
        · exact ⟨(hus ⟨x.1.val, hx⟩ _).1, le_of_lt (hus ⟨x.1.val, hx⟩ _).2⟩
        · exact ⟨R.one_mem, zero_le_one⟩
      have h3 : RNonneg R ((vExtV ns vs_lift y.1 y.2 : K) : ℝ) := by
        unfold vExtV; split_ifs with hy
        · exact ⟨(hvs_norm_R ⟨y.1.val, hy⟩ _).1, le_of_lt (hvs_norm_R ⟨y.1.val, hy⟩ _).2⟩
        · exact ⟨R.one_mem, zero_le_one⟩
      exact ⟨R.mul_mem (R.mul_mem h1.1 h2.1) h3.1, mul_nonneg (mul_nonneg h1.2 h2.2) h3.2⟩
  refine ⟨N, A_cal, hA_cal_R, ?_, ?_⟩
  · have hA₀_prim_K : IsPrimitive (A₀_lift.map (algebraMap K ℝ)) := by
      have hEq : A₀_lift.map (algebraMap K ℝ) = A₀ := Matrix.ext fun _ _ => rfl
      rw [hEq]; exact hA₀_prim
    have hAs_irr_K : ∀ i, IsIrreducible ((As_lift i).map (algebraMap K ℝ)) := fun i => by
      have hEq : (As_lift i).map (algebraMap K ℝ) = As i := Matrix.ext fun _ _ => rfl
      rw [hEq]; exact hAs_irr i
    rcases vertexMatSigma_primitive (K := K) (us := us_lift) (vs := vs_lift) hm hrm hA₀_prim_K
        hA₀_diag_K hAs_irr_K (fun i j => (hus i j).2) (fun i j => (hvs_norm_R i j).2) hright_K with
      ⟨k₁, hk₁, hpow⟩
    refine ⟨hN_pos, fun a b => (hA_cal_R a b).2, k₁, hk₁, ?_⟩
    intro a b
    have hmap : A_cal.map (algebraMap K ℝ) =
        ((vertexMatSigma A₀_lift ns As_lift us_lift vs_lift).map (algebraMap K ℝ)).reindex eIdx eIdx := rfl
    rw [hmap, reindex_pow_eq]
    exact hpow (eIdx.symm a) (eIdx.symm b)
  · intro A₀_K Cs hA₀_K_eq hCs_all
    have hA₀_eq : A₀_K = A₀_lift := Matrix.ext fun a b => Subtype.ext (hA₀_K_eq a b)
    rw [hA₀_eq]
    have hCs_K : ∀ i : Fin r, ∃ (hm' : (ns i - 1) + 1 = ns i)
        (Pi : Matrix (Fin (ns i)) (Fin (ns i)) K),
        IsUnit Pi.det ∧
        (∀ j : Fin (ns i - 1), ∑ t, vs_lift i t * Pi t (Fin.cast hm' j.castSucc) = 0) ∧
        As_lift i * Pi = Pi * blockDiagMat hm' (Cs i) (fun _ _ => β_lift i) := by
      intro i
      rcases hCs_all i with ⟨hm', As_K, Pi, hAs_K_eq, hPi_det, hker, hsim⟩
      have hAs_eq : As_K = As_lift i := Matrix.ext fun a b => Subtype.ext (hAs_K_eq a b)
      rw [hAs_eq] at hsim
      refine ⟨hm', Pi, hPi_det, ?_, hsim⟩
      intro j
      apply Subtype.ext
      have h1 : (∑ t : Fin (ns i), vs_norm_R i t * (Pi t (Fin.cast hm' j.castSucc) : ℝ)) =
          inv i * (∑ t : Fin (ns i), vs i t * (Pi t (Fin.cast hm' j.castSucc) : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by simp only [vs_norm_R]; ring
      simp [vs_lift, AddSubmonoidClass.coe_finsetSum, h1, hker j]
    exact vertexMatSigma_similar hrm hA₀_diag_K hright_K hnorm_K Cs hCs_K

/-! ### C14 — Section 4 Asymmetric Lag-1 Example (`λ₁ = 2√3 < 4`) -/

private noncomputable def asymV (s : ℝ) : Matrix (Fin 5) (Fin 6) ℝ := fun i j =>
  match i.val, j.val with
  | 0, _ => 1 / 3
  | 1, 0 => 1 / 2
  | 1, 1 => -1 / 2
  | 2, 0 => -1 / (2 * s)
  | 2, 1 => -1 / (2 * s)
  | 2, 2 => 1 / s
  | 3, 3 => 1 / 2
  | 3, 4 => -1 / 2
  | 4, 3 => -1 / (2 * s)
  | 4, 4 => -1 / (2 * s)
  | 4, 5 => 1 / s
  | _, _ => 0

private noncomputable def asymW (s : ℝ) : Matrix (Fin 6) (Fin 5) ℝ := fun i j =>
  match i.val, j.val with
  | _, 0 => s
  | 0, 1 => -1 / s
  | 0, 2 => -1
  | 1, 1 => -1 / s
  | 1, 2 => 1
  | 2, 1 => 2 / s
  | 3, 3 => -1 / s
  | 3, 4 => -1
  | 4, 3 => -1 / s
  | 4, 4 => 1
  | 5, 3 => 2 / s
  | _, _ => 0

private noncomputable def asymA (s : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := fun i j =>
  match i.val, j.val with
  | 0, 2 => 0
  | 1, 0 => 0
  | 2, 1 => 0
  | 3, 5 => 0
  | 4, 3 => 0
  | 5, 4 => 0
  | 0, 1 => 2 / s
  | 1, 2 => 2 / s
  | 2, 0 => 2 / s
  | 3, 4 => 2 / s
  | 4, 5 => 2 / s
  | 5, 3 => 2 / s
  | _, _ => 1 / s

private lemma asym_AWV (s : ℝ) (hs_ne : s ≠ 0) (hs_sq : s ^ 2 = 3) :
    asymA s = asymW s * asymV s := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (simp [asymA, asymW, asymV, Matrix.mul_apply, Fin.sum_univ_five];
     field_simp [hs_ne]; nlinarith [hs_sq])

private lemma asym_VW (s : ℝ) (hs_ne : s ≠ 0) (hs_sq : s ^ 2 = 3) :
    asymV s * asymW s = sharpComplexMat (2 * s) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (simp [asymV, asymW, sharpComplexMat, rotBlock4, rotPiHalf, blockDiagMat,
      Matrix.mul_apply, Fin.sum_univ_six];
     try (field_simp [hs_ne]; nlinarith [hs_sq]))

private lemma asym_prim (s : ℝ) (hs_pos : 0 < s) : IsPrimitive (asymA s) := by
  have hnn : ∀ i j : Fin 6, 0 ≤ asymA s i j := by
    intro i j; fin_cases i <;> fin_cases j <;> (simp [asymA]; try positivity)
  have hdiag : ∀ i : Fin 6, 0 < asymA s i i := by
    intro i; fin_cases i <;> (simp [asymA]; positivity)
  have hcross : ∀ i j : Fin 6, (i.val < 3 ↔ ¬ j.val < 3) → 0 < asymA s i j := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp at h <;> (simp [asymA]; positivity)
  refine ⟨by norm_num, hnn, 2, by omega, fun i j => ?_⟩
  rw [sq, Matrix.mul_apply]
  have hpick : ∃ k : Fin 6, 0 < asymA s i k ∧ 0 < asymA s k j := by
    by_cases hi : i.val < 3
    · by_cases hj : j.val < 3
      · exact ⟨3, hcross i 3 (by simp [hi]), hcross 3 j (by simp [hj])⟩
      · exact ⟨j, hcross i j (by simp [hi, hj]), hdiag j⟩
    · by_cases hj : j.val < 3
      · exact ⟨j, hcross i j (by simp [hi, hj]), hdiag j⟩
      · exact ⟨0, hcross i 0 (by simp [hi]), hcross 0 j (by simp [hj])⟩
  rcases hpick with ⟨k, hik, hkj⟩
  exact lt_of_lt_of_le (mul_pos hik hkj)
    (Finset.single_le_sum (fun t _ => mul_nonneg (hnn i t) (hnn t j)) (Finset.mem_univ k))

theorem remark_4_6_asymmetric_lag1_proved :
    ∃ (A : Matrix (Fin 6) (Fin 6) ℝ) (V : Matrix (Fin 5) (Fin 6) ℝ) (W : Matrix (Fin 6) (Fin 5) ℝ),
      IsPrimitive A ∧ A = W * V ∧ V * W = sharpComplexMat (2 * Real.sqrt 3) := by
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  exact ⟨asymA (Real.sqrt 3), asymV (Real.sqrt 3), asymW (Real.sqrt 3),
    asym_prim _ hs_pos, asym_AWV _ (ne_of_gt hs_pos) hs_sq, asym_VW _ (ne_of_gt hs_pos) hs_sq⟩

/-! ### C15 — Proposition 4.7 (Rotationally symmetric lag-1 impossibility barrier) -/

theorem proposition_4_7_lag1_barrier_proved {N : ℕ} (lam₁ : ℝ) :
    (∀ (V : Matrix (Fin 5) (Fin N) ℝ) (W : Matrix (Fin N) (Fin 5) ℝ),
      0 < lam₁ → IsPrimitive (W * V) → V * W = sharpComplexMat lam₁ →
      ∃ (V' : Matrix (Fin 5) (Fin N) ℝ) (W' : Matrix (Fin N) (Fin 5) ℝ),
        (∀ i j : Fin N, 0 ≤ (W' * V') i j) ∧
        V' * W' = sharpComplexMat lam₁ ∧
        (∀ j : Fin N, V' 0 j = 1)) ∧
    (∀ (V : Matrix (Fin 5) (Fin N) ℝ) (W : Matrix (Fin N) (Fin 5) ℝ),
      (∀ i j : Fin N, 0 ≤ (W * V) i j) →
      V * W = sharpComplexMat lam₁ →
      (∀ j : Fin N, V 0 j = 1) →
      (∀ k : Fin N, ∃ j : Fin N, ∀ i : Fin 4,
        V i.succ j = ∑ t : Fin 4, (rotBlock4 (α := ℝ)) i t * V t.succ k) →
      4 ≤ lam₁) := by
  constructor
  · -- Part (1): Sign flip + positive diagonal scaling
    intro V W hlam₁ hprim hVW
    set A : Matrix (Fin N) (Fin N) ℝ := W * V
    have hN : 0 < N := hprim.1
    rcases perron_frobenius_eigenvector A hprim with ⟨lam_pf, u, hlam_pf, hu_pos, hAu, _, _⟩
    -- Prove lam_pf = lam₁ using y = V * u
    set y : Fin 5 → ℝ := V.mulVec u
    have hBy : (sharpComplexMat lam₁).mulVec y = lam_pf • y := by
      have h1 : (V * W).mulVec (V.mulVec u) = V.mulVec (A.mulVec u) := by
        simp [A, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [← hVW, h1, hAu, Matrix.mulVec_smul]
    have hy_ne : y ≠ 0 := by
      intro hy0
      have h0 : A.mulVec u = 0 := by
        calc A.mulVec u = W.mulVec y := by simp [A, y, Matrix.mulVec_mulVec]
          _ = W.mulVec 0 := by rw [hy0]
          _ = 0 := Matrix.mulVec_zero W
      rw [hAu] at h0
      have h00 := congrFun h0 ⟨0, hN⟩
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h00
      linarith [mul_pos hlam_pf (hu_pos ⟨0, hN⟩)]
    have hy_comp : ∀ i : Fin 5, ((sharpComplexMat lam₁).mulVec y) i = lam_pf * y i :=
      fun i => congrFun hBy i
    have hy1 : -y 2 = lam_pf * y 1 := by
      have h := hy_comp 1
      simp [sharpComplexMat, rotBlock4, rotPiHalf, blockDiagMat, Matrix.mulVec, dotProduct,
        Fin.sum_univ_five] at h
      linarith
    have hy2 : y 1 = lam_pf * y 2 := by
      have h := hy_comp 2
      simp [sharpComplexMat, rotBlock4, rotPiHalf, blockDiagMat, Matrix.mulVec, dotProduct,
        Fin.sum_univ_five] at h
      linarith
    have hy3 : -y 4 = lam_pf * y 3 := by
      have h := hy_comp 3
      simp [sharpComplexMat, rotBlock4, rotPiHalf, blockDiagMat, Matrix.mulVec, dotProduct,
        Fin.sum_univ_five] at h
      linarith
    have hy4 : y 3 = lam_pf * y 4 := by
      have h := hy_comp 4
      simp [sharpComplexMat, rotBlock4, rotPiHalf, blockDiagMat, Matrix.mulVec, dotProduct,
        Fin.sum_univ_five] at h
      linarith
    have hy0_eq : lam₁ * y 0 = lam_pf * y 0 := by
      have h := hy_comp 0
      simpa [sharpComplexMat, blockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using h
    have h12 : y 1 = 0 ∧ y 2 = 0 := by
      have hsq : (1 + lam_pf ^ 2) * y 2 = 0 := by nlinarith
      have hpos : 0 < 1 + lam_pf ^ 2 := by positivity
      have hy20 : y 2 = 0 := (mul_eq_zero.mp hsq).resolve_left (ne_of_gt hpos)
      exact ⟨by rw [hy2, hy20, mul_zero], hy20⟩
    have h34 : y 3 = 0 ∧ y 4 = 0 := by
      have hsq : (1 + lam_pf ^ 2) * y 4 = 0 := by nlinarith
      have hpos : 0 < 1 + lam_pf ^ 2 := by positivity
      have hy40 : y 4 = 0 := (mul_eq_zero.mp hsq).resolve_left (ne_of_gt hpos)
      exact ⟨by rw [hy4, hy40, mul_zero], hy40⟩
    have hy0_ne : y 0 ≠ 0 := by
      intro h0
      apply hy_ne
      funext i; fin_cases i <;> simp [h0, h12.1, h12.2, h34.1, h34.2]
    have hlam_eq : lam_pf = lam₁ := mul_right_cancel₀ hy0_ne hy0_eq.symm
    rw [hlam_eq] at hAu
    -- Now let v j := V 0 j; show v^T A = lam₁ v^T and v ≠ 0
    let v : Fin N → ℝ := fun j => V 0 j
    have hvA : ∀ j : Fin N, ∑ i : Fin N, v i * A i j = lam₁ * v j := by
      intro j
      have h1 : ∑ i : Fin N, v i * A i j = ∑ t : Fin 5, (V * W) 0 t * V t j := by
        simp only [v, A, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hVW]
      rw [Finset.sum_eq_single (0 : Fin 5)]
      · simp [sharpComplexMat, blockDiagMat, v]
      · intro t _ ht
        have hpos : ¬ t.val < 1 := by omega
        simp [sharpComplexMat, blockDiagMat, hpos]
      · intro hm; exact absurd (Finset.mem_univ 0) hm
    have hv_ne : ∃ i₀ : Fin N, v i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      dsimp only [v] at hall
      have h00 := congrFun (congrFun hVW 0) 0
      simp only [Matrix.mul_apply, sharpComplexMat, blockDiagMat, Fin.val_zero, Nat.zero_lt_one,
        ↓reduceDIte] at h00
      have hzero : ∑ k : Fin N, V 0 k * W k 0 = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hall k, zero_mul]
      linarith
    -- Prove |v|^T A = lam₁ |v|^T using u > 0 and A u = lam₁ u
    have hA_nn : ∀ i j : Fin N, 0 ≤ A i j := hprim.2.1
    have h_abs_ge : ∀ j : Fin N, lam₁ * |v j| ≤ ∑ i : Fin N, |v i| * A i j := by
      intro j
      have h1 : lam₁ * |v j| = |lam₁ * v j| := by rw [abs_mul, abs_of_pos hlam₁]
      rw [h1, ← hvA j]
      calc |∑ i : Fin N, v i * A i j| ≤ ∑ i : Fin N, |v i * A i j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin N, |v i| * A i j := by
            refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hA_nn i j)]
    have h_diff_sum : ∑ j : Fin N, ((∑ i : Fin N, |v i| * A i j) - lam₁ * |v j|) * u j = 0 := by
      have h1 : ∑ j : Fin N, (∑ i : Fin N, |v i| * A i j) * u j =
          ∑ i : Fin N, |v i| * (A.mulVec u) i := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ j : Fin N, (lam₁ * |v j|) * u j = ∑ i : Fin N, |v i| * (lam₁ * u i) := by
        refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [h1, h2, hAu]
      simp [sub_self]
    have h_abs_eq : ∀ j : Fin N, ∑ i : Fin N, |v i| * A i j = lam₁ * |v j| := by
      intro j
      have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin N)),
          0 ≤ ((∑ i : Fin N, |v i| * A i k) - lam₁ * |v k|) * u k := fun k _ =>
        mul_nonneg (sub_nonneg.mpr (h_abs_ge k)) (le_of_lt (hu_pos k))
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h_diff_sum j (Finset.mem_univ j)
      have hsub := (mul_eq_zero.mp hterm).resolve_right (ne_of_gt (hu_pos j))
      linarith
    -- Propagate v^T A^k = lam₁^k v^T and |v|^T A^k = lam₁^k |v|^T
    have hv_pow : ∀ k : ℕ, ∀ j : Fin N, ∑ i : Fin N, v i * (A ^ k) i j = lam₁ ^ k * v j := by
      intro k; induction k with
      | zero => intro j; simp [Matrix.one_apply]
      | succ k ih =>
        intro j
        rw [pow_succ, pow_succ]
        have h1 : ∑ i : Fin N, v i * (A ^ k * A) i j =
            ∑ t : Fin N, (∑ i : Fin N, v i * (A ^ k) i t) * A t j := by
          simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring
        rw [h1]
        simp_rw [ih, mul_assoc]
        rw [← Finset.mul_sum, hvA j]
    have habs_pow : ∀ k : ℕ, ∀ j : Fin N, ∑ i : Fin N, |v i| * (A ^ k) i j = lam₁ ^ k * |v j| := by
      intro k; induction k with
      | zero => intro j; simp [Matrix.one_apply]
      | succ k ih =>
        intro j
        rw [pow_succ, pow_succ]
        have h1 : ∑ i : Fin N, |v i| * (A ^ k * A) i j =
            ∑ t : Fin N, (∑ i : Fin N, |v i| * (A ^ k) i t) * A t j := by
          simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring
        rw [h1]
        simp_rw [ih, mul_assoc]
        rw [← Finset.mul_sum, h_abs_eq j]
    rcases hprim.2.2 with ⟨m, hm1, hAm_pos⟩
    -- Every |v j| > 0
    have hv_abs_pos : ∀ j : Fin N, 0 < |v j| := by
      intro j
      rcases hv_ne with ⟨i₀, hi₀⟩
      have hterm : 0 < |v i₀| * (A ^ m) i₀ j := mul_pos (abs_pos.mpr hi₀) (hAm_pos i₀ j)
      have hle : |v i₀| * (A ^ m) i₀ j ≤ ∑ i : Fin N, |v i| * (A ^ m) i j :=
        Finset.single_le_sum (fun i _ => mul_nonneg (abs_nonneg _) (le_of_lt (hAm_pos i j)))
          (Finset.mem_univ i₀)
      rw [habs_pow m j] at hle
      exact pos_of_mul_pos_right (lt_of_lt_of_le hterm hle) (le_of_lt (pow_pos hlam₁ m))
    -- All v i have the same strict sign as v ⟨0, hN⟩
    let i0 : Fin N := ⟨0, hN⟩
    let sgn : ℝ := if 0 < v i0 then 1 else -1
    have hsgn_sq : sgn * sgn = 1 := by
      dsimp only [sgn]; split_ifs <;> norm_num
    have hsgn_pos : ∀ i : Fin N, 0 < sgn * v i := by
      have hv0_ne : v i0 ≠ 0 := abs_pos.mp (hv_abs_pos i0)
      by_cases hpos0 : 0 < v i0
      · have hsgn1 : sgn = 1 := by simp [sgn, hpos0]
        rw [hsgn1]; simp only [one_mul]
        have hzero : ∑ i : Fin N, (|v i| - v i) * (A ^ m) i i0 = 0 := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          rw [habs_pow m i0, hv_pow m i0, abs_of_pos hpos0, sub_self]
        intro i
        have hnn : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 ≤ (|v k| - v k) * (A ^ m) k i0 :=
          fun k _ => mul_nonneg (sub_nonneg.mpr (le_abs_self (v k))) (le_of_lt (hAm_pos k i0))
        have ht := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero i (Finset.mem_univ i)
        have heq : |v i| = v i := by linarith [(mul_eq_zero.mp ht).resolve_right (ne_of_gt (hAm_pos i i0))]
        rw [← heq]; exact hv_abs_pos i
      · have hneg0 : v i0 < 0 := lt_of_le_of_ne (not_lt.mp hpos0) hv0_ne
        have hsgnm1 : sgn = -1 := by simp [sgn, hpos0]
        rw [hsgnm1]; simp only [neg_one_mul]
        have hzero : ∑ i : Fin N, (|v i| + v i) * (A ^ m) i i0 = 0 := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          rw [habs_pow m i0, hv_pow m i0, abs_of_neg hneg0]; ring
        intro i
        have hnn : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 ≤ (|v k| + v k) * (A ^ m) k i0 :=
          fun k _ => mul_nonneg (by linarith [neg_le_abs (v k)]) (le_of_lt (hAm_pos k i0))
        have ht := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero i (Finset.mem_univ i)
        have heq : |v i| = -v i := by linarith [(mul_eq_zero.mp ht).resolve_right (ne_of_gt (hAm_pos i i0))]
        rw [← heq]; exact hv_abs_pos i
    -- Build normalized V' and W'
    let d : Fin N → ℝ := fun j => sgn * v j
    let s5 : Fin 5 → ℝ := fun a => if a = 0 then sgn else 1
    let V' : Matrix (Fin 5) (Fin N) ℝ := fun a j => s5 a * V a j * (d j)⁻¹
    let W' : Matrix (Fin N) (Fin 5) ℝ := fun i b => d i * W i b * s5 b
    refine ⟨V', W', ?_, ?_, ?_⟩
    · intro i j
      have hmul : (W' * V') i j = d i * (W * V) i j * (d j)⁻¹ := by
        simp only [Matrix.mul_apply, W', V']
        have hstep : ∀ a : Fin 5, (d i * W i a * s5 a) * (s5 a * V a j * (d j)⁻¹) =
            d i * (W i a * V a j) * (d j)⁻¹ := by
          intro a
          have hsa : s5 a * s5 a = 1 := by
            dsimp only [s5]; split_ifs <;> [exact hsgn_sq; norm_num]
          calc (d i * W i a * s5 a) * (s5 a * V a j * (d j)⁻¹)
              = d i * (W i a * V a j) * (d j)⁻¹ * (s5 a * s5 a) := by ring
            _ = d i * (W i a * V a j) * (d j)⁻¹ := by rw [hsa, mul_one]
        calc ∑ a : Fin 5, (d i * W i a * s5 a) * (s5 a * V a j * (d j)⁻¹)
            = ∑ a : Fin 5, d i * (W i a * V a j) * (d j)⁻¹ := Finset.sum_congr rfl fun a _ => hstep a
          _ = d i * (∑ a : Fin 5, W i a * V a j) * (d j)⁻¹ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hmul]
      exact mul_nonneg (mul_nonneg (le_of_lt (hsgn_pos i)) (hA_nn i j))
        (inv_nonneg.mpr (le_of_lt (hsgn_pos j)))
    · refine Matrix.ext fun a b => ?_
      have hmul : (V' * W') a b = s5 a * (V * W) a b * s5 b := by
        simp only [Matrix.mul_apply, V', W']
        have hstep : ∀ k : Fin N, (s5 a * V a k * (d k)⁻¹) * (d k * W k b * s5 b) =
            s5 a * (V a k * W k b) * s5 b := by
          intro k
          have hdk : (d k)⁻¹ * d k = 1 := inv_mul_cancel₀ (ne_of_gt (hsgn_pos k))
          calc (s5 a * V a k * (d k)⁻¹) * (d k * W k b * s5 b)
              = s5 a * (V a k * W k b) * s5 b * ((d k)⁻¹ * d k) := by ring
            _ = s5 a * (V a k * W k b) * s5 b := by rw [hdk, mul_one]
        calc ∑ k : Fin N, (s5 a * V a k * (d k)⁻¹) * (d k * W k b * s5 b)
            = ∑ k : Fin N, s5 a * (V a k * W k b) * s5 b := Finset.sum_congr rfl fun k _ => hstep k
          _ = s5 a * (∑ k : Fin N, V a k * W k b) * s5 b := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hmul, hVW]
      fin_cases a <;> fin_cases b <;>
        (simp [sharpComplexMat, rotBlock4, rotPiHalf, blockDiagMat, s5];
         try (ring_nf; simp [show sgn ^ 2 = 1 by rw [sq, hsgn_sq]]))
    · intro j
      simp only [V', s5, ↓reduceIte, d, v]
      exact mul_inv_cancel₀ (ne_of_gt (hsgn_pos j))
  · -- Part (2): 3-line geometric barrier 4 ≤ lam₁
    intro V W hA_nn hVW hrow0 hinv
    let Q : Matrix (Fin 4) (Fin 4) ℝ := -rotBlock4 (α := ℝ)
    have hQ_rot : Q * rotBlock4 (α := ℝ) = 1 := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        simp [Q, rotBlock4, rotPiHalf, blockDiagMat, Matrix.mul_apply, Fin.sum_univ_four]
    have htr : ∑ i : Fin 4, (Q * rotBlock4 (α := ℝ)) i i = 4 := by
      rw [hQ_rot]
      simp
    have hsum_c : ∑ k : Fin N, W k 0 = lam₁ := by
      have h00 := congrFun (congrFun hVW 0) 0
      simp only [Matrix.mul_apply, hrow0, one_mul, sharpComplexMat, blockDiagMat] at h00
      exact h00
    have hVW_block : ∀ t i : Fin 4, ∑ k : Fin N, V t.succ k * W k i.succ = rotBlock4 (α := ℝ) t i := by
      intro t i
      have h := congrFun (congrFun hVW t.succ) i.succ
      simp only [Matrix.mul_apply, sharpComplexMat, blockDiagMat] at h
      simpa using h
    have hstep_k : ∀ k : Fin N,
        ∑ i : Fin 4, W k i.succ * (∑ t : Fin 4, Q i t * V t.succ k) ≤ W k 0 := by
      intro k
      rcases hinv k with ⟨j, hj⟩
      have hkj := hA_nn k j
      rw [Matrix.mul_apply, Fin.sum_univ_succ, hrow0, mul_one] at hkj
      have hneg : ∀ i : Fin 4, V i.succ j = -(∑ t : Fin 4, Q i t * V t.succ k) := by
        intro i
        rw [hj i]
        simp [Q, Finset.sum_neg_distrib]
      have hsum_neg : ∑ i : Fin 4, W k i.succ * V i.succ j =
          -(∑ i : Fin 4, W k i.succ * (∑ t : Fin 4, Q i t * V t.succ k)) := by
        simp_rw [hneg, mul_neg, Finset.sum_neg_distrib]
      linarith
    have hsum_all := Finset.sum_le_sum (s := Finset.univ) fun k _ => hstep_k k
    rw [hsum_c] at hsum_all
    have hlhs_eq : ∑ k : Fin N, ∑ i : Fin 4, W k i.succ * (∑ t : Fin 4, Q i t * V t.succ k) = 4 := by
      calc ∑ k : Fin N, ∑ i : Fin 4, W k i.succ * (∑ t : Fin 4, Q i t * V t.succ k)
          = ∑ i : Fin 4, ∑ t : Fin 4, Q i t * (∑ k : Fin N, V t.succ k * W k i.succ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ i : Fin 4, ∑ t : Fin 4, Q i t * rotBlock4 (α := ℝ) t i := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
            rw [hVW_block t i]
        _ = ∑ i : Fin 4, (Q * rotBlock4 (α := ℝ)) i i := by
            refine Finset.sum_congr rfl fun i _ => (Matrix.mul_apply (M := Q) (N := rotBlock4 (α := ℝ))).symm
        _ = 4 := htr
    linarith

/-! ### C16 — Remark 4.8 (Sharp uncovered frontier prototypes `B^(1)` and `B^(2)`) -/

private lemma charpoly_blockDiag_3_2 {α : Type*} [CommRing α]
    (a b c : α) (M : Matrix (Fin 2) (Fin 2) α) :
    Matrix.charpoly (blockDiagMat (rfl : 3 + 2 = 5) (Matrix.diagonal ![a, b, c]) M) =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C c) *
      ((Polynomial.X - Polynomial.C (M 0 0)) * (Polynomial.X - Polynomial.C (M 1 1)) -
        Polynomial.C (M 0 1 * M 1 0)) := by
  let e : Fin 3 ⊕ Fin 2 ≃ Fin 5 := finSumFinEquiv
  let A := blockDiagMat (rfl : 3 + 2 = 5) (Matrix.diagonal ![a, b, c]) M
  have hre : (Matrix.charmatrix A).reindex e.symm e.symm =
      Matrix.fromBlocks (Matrix.charmatrix (Matrix.diagonal ![a, b, c])) 0 0 (Matrix.charmatrix M) := by
    have heL : ∀ i : Fin 3, (e (Sum.inl i)).val = i.val := fun i => by fin_cases i <;> rfl
    have heR : ∀ i : Fin 2, (e (Sum.inr i)).val = 3 + i.val := fun i => by fin_cases i <;> rfl
    refine Matrix.ext fun x y => ?_
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        have hi : (e (Sum.inl i)).val < 3 := by rw [heL]; exact i.isLt
        have hj : (e (Sum.inl j)).val < 3 := by rw [heL]; exact j.isLt
        have hi' : (⟨(e (Sum.inl i)).val, hi⟩ : Fin 3) = i := Fin.ext (heL i)
        have hj' : (⟨(e (Sum.inl j)).val, hj⟩ : Fin 3) = j := Fin.ext (heL j)
        have heq : (e (Sum.inl i) = e (Sum.inl j)) ↔ (i = j) := by
          constructor
          · intro h; exact Sum.inl.inj (e.injective h)
          · intro h; subst h; rfl
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₁₁, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply, A, blockDiagMat,
          hi, hj, ↓reduceDIte, hi', hj', heq]
      | inr j =>
        have hi : (e (Sum.inl i)).val < 3 := by rw [heL]; exact i.isLt
        have hj : ¬ (e (Sum.inr j)).val < 3 := by rw [heR]; omega
        have hne : e (Sum.inl i) ≠ e (Sum.inr j) := fun h => by cases e.injective h
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.charmatrix, Matrix.sub_apply,
          Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
          A, blockDiagMat, hi, hj, hne, ↓reduceDIte, ↓reduceIte, map_zero, sub_zero]
    | inr i =>
      cases y with
      | inl j =>
        have hi : ¬ (e (Sum.inr i)).val < 3 := by rw [heR]; omega
        have hj : (e (Sum.inl j)).val < 3 := by rw [heL]; exact j.isLt
        have hne : e (Sum.inr i) ≠ e (Sum.inl j) := fun h => by cases e.injective h
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.charmatrix, Matrix.sub_apply,
          Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
          A, blockDiagMat, hi, hj, hne, ↓reduceDIte, ↓reduceIte, map_zero, sub_zero]
      | inr j =>
        have hi : ¬ (e (Sum.inr i)).val < 3 := by rw [heR]; omega
        have hj : ¬ (e (Sum.inr j)).val < 3 := by rw [heR]; omega
        have hi2 : (e (Sum.inr i)).val - 3 < 2 := by rw [heR]; omega
        have hj2 : (e (Sum.inr j)).val - 3 < 2 := by rw [heR]; omega
        have hi' : (⟨(e (Sum.inr i)).val - 3, hi2⟩ : Fin 2) = i := Fin.ext (by dsimp only; rw [heR]; omega)
        have hj' : (⟨(e (Sum.inr j)).val - 3, hj2⟩ : Fin 2) = j := Fin.ext (by dsimp only; rw [heR]; omega)
        have heq : (e (Sum.inr i) = e (Sum.inr j)) ↔ (i = j) := by
          constructor
          · intro h; exact Sum.inr.inj (e.injective h)
          · intro h; subst h; rfl
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₂, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply, A, blockDiagMat,
          hi, hj, hi2, hj2, ↓reduceDIte, ↓reduceIte, hi', hj', heq]
  have hdet : Matrix.charpoly A =
      (Matrix.charmatrix (Matrix.diagonal ![a, b, c])).det * (Matrix.charmatrix M).det := by
    rw [Matrix.charpoly, ← Matrix.det_reindex_self e.symm, hre, Matrix.det_fromBlocks_zero₁₂]
  have hd3 : (Matrix.charmatrix (Matrix.diagonal ![a, b, c])).det =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) * (Polynomial.X - Polynomial.C c) := by
    simp [Matrix.charmatrix, Fin.prod_univ_three]
  have hd2 : (Matrix.charmatrix M).det =
      (Polynomial.X - Polynomial.C (M 0 0)) * (Polynomial.X - Polynomial.C (M 1 1)) -
        Polynomial.C (M 0 1 * M 1 0) := by
    simp [Matrix.charmatrix, Matrix.det_fin_two, Polynomial.C_mul]
  rw [hdet, hd3, hd2]

theorem remark_4_8_uncovered_frontier_proved :
    let Λ₁ : Fin 5 → ℂ := ![(5 / 2 : ℂ), 1, 1, 2 * Complex.I, -(2 * Complex.I)]
    let Λ₂ : Fin 5 → ℂ := ![(6 : ℂ), 1, 1, -4 + ((Real.sqrt 2 : ℝ) : ℂ), -4 - ((Real.sqrt 2 : ℝ) : ℂ)]
    (HasNonzeroSpectrum frontierB1 Λ₁ ∧ SatisfiesBH (⊤ : Subring ℝ) Λ₁ ∧
      (∀ β₁ : ℝ, 0 < β₁ → (5 / 2 : ℝ) ^ 2 + 1 ^ 2 - 8 - β₁ ^ 2 < 0) ∧
      (∀ β₁ β₂ : ℝ, 0 < β₁ → 0 < β₂ → (5 / 2 : ℝ) ^ 2 - 8 - β₁ ^ 2 - β₂ ^ 2 < 0) ∧
      (∀ β₁ : ℝ, 0 < β₁ → 0 ≤ β₁ ^ 2 + 1 ^ 2 - 8 → (5 / 2 : ℝ) < β₁) ∧
      (∀ β₁ : ℝ, 0 < β₁ → 0 ≤ β₁ ^ 2 - 8 → (5 / 2 : ℝ) < β₁)) ∧
    (HasNonzeroSpectrum (frontierB2.map (algebraMap ℚ ℝ)) Λ₂ ∧
      SatisfiesBH ((⊥ : Subfield ℝ).toSubring) Λ₂ ∧
      Irreducible (Matrix.charpoly !![(-4 : ℚ), 2; 1, -4]) ∧
      (∀ β₁ : ℝ, 0 < β₁ → (6 : ℝ) + 1 - 8 - β₁ < 0) ∧
      (∀ β₁ : ℝ, 0 < β₁ → 0 ≤ β₁ + 1 - 8 → (6 : ℝ) < β₁) ∧
      (∀ β₁ : ℝ, 0 < β₁ → 0 ≤ β₁ - 8 → (6 : ℝ) < β₁) ∧
      (∀ β₁ : ℝ, 0 < β₁ → 0 ≤ β₁ + 2 - 8 → (6 : ℝ) ≤ β₁)) := by
  dsimp only
  set Λ₁ : Fin 5 → ℂ := ![(5 / 2 : ℂ), 1, 1, 2 * Complex.I, -(2 * Complex.I)]
  set Λ₂ : Fin 5 → ℂ := ![(6 : ℂ), 1, 1, -4 + ((Real.sqrt 2 : ℝ) : ℂ), -4 - ((Real.sqrt 2 : ℝ) : ℂ)]
  have hp1 : pPoly Λ₁ =
      (Polynomial.X - Polynomial.C (5 / 2 : ℂ)) * (Polynomial.X - Polynomial.C (1 : ℂ)) *
      (Polynomial.X - Polynomial.C (1 : ℂ)) * (Polynomial.X ^ 2 + Polynomial.C (4 : ℂ)) := by
    simp only [pPoly, Λ₁, Fin.prod_univ_five, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hI2 : (Polynomial.C Complex.I : Polynomial ℂ) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    have hC4 : (Polynomial.C (4 : ℂ) : Polynomial ℂ) = Polynomial.C (2 : ℂ) * Polynomial.C (2 : ℂ) := by
      rw [← map_mul]; norm_num
    simp only [Polynomial.C_mul, Polynomial.C_neg]
    rw [hC4]
    linear_combination -(Polynomial.X - Polynomial.C (5 / 2 : ℂ)) *
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 1) *
      (Polynomial.C (2 : ℂ)) ^ 2 * hI2
  have hp2 : pPoly Λ₂ =
      (Polynomial.X - Polynomial.C (6 : ℂ)) * (Polynomial.X - Polynomial.C (1 : ℂ)) *
      (Polynomial.X - Polynomial.C (1 : ℂ)) *
      (Polynomial.X ^ 2 + Polynomial.C (8 : ℂ) * Polynomial.X + Polynomial.C (14 : ℂ)) := by
    simp only [pPoly, Λ₂, Fin.prod_univ_five, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hs2 : (Polynomial.C ((Real.sqrt 2 : ℝ) : ℂ) : Polynomial ℂ) ^ 2 = Polynomial.C (2 : ℂ) := by
      rw [← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hC8 : (Polynomial.C (8 : ℂ) : Polynomial ℂ) = 2 * Polynomial.C (4 : ℂ) := by
      rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num
    have hC14 : (Polynomial.C (14 : ℂ) : Polynomial ℂ) =
        Polynomial.C (4 : ℂ) ^ 2 - Polynomial.C (2 : ℂ) := by
      rw [← map_pow, ← map_sub]; norm_num
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_neg]
    rw [hC8, hC14]
    linear_combination -(Polynomial.X - Polynomial.C 6) *
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 1) * hs2
  constructor
  · -- Part 1: B^(1)
    have hnz1 : ∀ j : Fin 5, Λ₁ j ≠ 0 := by
      intro j; fin_cases j <;> simp [Λ₁, Complex.I_ne_zero]
    have hspec1 : HasNonzeroSpectrum frontierB1 Λ₁ := by
      refine ⟨hnz1, le_rfl, ?_⟩
      simp only [Nat.sub_self, pow_zero, one_mul, hp1]
      have hmap : frontierB1.map Complex.ofReal =
          blockDiagMat (rfl : 3 + 2 = 5) (Matrix.diagonal ![(5 / 2 : ℂ), 1, 1])
            !![(0 : ℂ), -2; 2, 0] := by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;>
          simp [frontierB1, rotPiHalf, blockDiagMat, Matrix.diagonal]
      rw [hmap, charpoly_blockDiag_3_2]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h4 : (Polynomial.C (-2 * 2 : ℂ) : Polynomial ℂ) = -Polynomial.C (4 : ℂ) := by
        rw [← map_neg]; norm_num
      have h0 : (Polynomial.C (0 : ℂ) : Polynomial ℂ) = 0 := map_zero _
      rw [h4, h0]; ring
    have hper1 : SatisfiesPerron Λ₁ := by
      refine ⟨0, 5 / 2, by norm_num, by simp [Λ₁], ?_⟩
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · simp [Λ₁]; norm_num
      · simp [Λ₁]; norm_num
      · simp [Λ₁, Complex.norm_I]; norm_num
      · simp [Λ₁, Complex.norm_I]; norm_num
    have hcoeffs1 : SatisfiesCoeffs (⊤ : Subring ℝ) Λ₁ := by
      intro n
      let pR : Polynomial ℝ :=
        (Polynomial.X - Polynomial.C (5 / 2 : ℝ)) * (Polynomial.X - Polynomial.C 1) *
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X ^ 2 + Polynomial.C 4)
      refine ⟨pR.coeff n, trivial, ?_⟩
      have hpm : pPoly Λ₁ = pR.map Complex.ofRealHom := by
        rw [hp1]
        simp [pR, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow]
      rw [hpm, Polynomial.coeff_map]; rfl
    have htr1_pos : ∀ n : ℕ, 1 ≤ n → ∃ s : ℝ, 0 < s ∧ powerTrace Λ₁ n = (s : ℂ) := by
      intro n hn
      have hI_sum : ∀ k : ℕ, (Complex.I ^ k + (-Complex.I) ^ k : ℂ) =
          (((if k % 2 = 1 then (0 : ℝ) else if k % 4 = 0 then 2 else -2) : ℝ) : ℂ) := by
        intro k
        have hmod : Complex.I ^ k = Complex.I ^ (k % 4) := by
          conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
        have hneg : (-Complex.I) ^ k = (-1 : ℂ) ^ k * Complex.I ^ k := by
          rw [neg_eq_neg_one_mul, mul_pow]
        rw [hneg, hmod]
        have h4 : k % 4 < 4 := Nat.mod_lt k (by omega)
        have h2 : k % 2 = (k % 4) % 2 := by omega
        rw [h2]
        interval_cases h : k % 4
        · have hev : Even k := Nat.even_iff.mpr (by omega)
          rw [hev.neg_one_pow]; norm_num
        · have hodd : Odd k := Nat.odd_iff.mpr (by omega)
          rw [hodd.neg_one_pow]; norm_num
        · have hev : Even k := Nat.even_iff.mpr (by omega)
          rw [hev.neg_one_pow, Complex.I_sq]; norm_num
        · have hodd : Odd k := Nat.odd_iff.mpr (by omega)
          rw [hodd.neg_one_pow]; norm_num
      let c : ℝ := if n % 2 = 1 then 0 else if n % 4 = 0 then 2 else -2
      refine ⟨(5 / 2 : ℝ) ^ n + 2 + (2 : ℝ) ^ n * c, ?_, ?_⟩
      · have h54 : ∀ k : ℕ, 4 ≤ k → 2 * (2 : ℝ) ^ k < (5 / 2 : ℝ) ^ k := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
            rw [pow_succ, pow_succ]
            have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            nlinarith
        by_cases h1 : n % 2 = 1
        · have hc : c = 0 := by simp [c, h1]
          rw [hc]; positivity
        · by_cases h4 : n % 4 = 0
          · have hc : c = 2 := by simp [c, h1, h4]
            rw [hc]; positivity
          · have hc : c = -2 := by simp [c, h1, h4]
            rw [hc]
            by_cases hn2 : n = 2
            · subst hn2; norm_num
            · have hn4 : 4 ≤ n := by omega
              linarith [h54 n hn4]
      · simp only [powerTrace, Λ₁, Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, one_pow]
        have h2I : (2 * Complex.I) ^ n + (-(2 * Complex.I)) ^ n =
            (2 : ℂ) ^ n * (Complex.I ^ n + (-Complex.I) ^ n) := by
          have : -(2 * Complex.I) = (2 : ℂ) * (-Complex.I) := by ring
          rw [this, mul_pow, mul_pow, ← mul_add]
        rw [add_assoc, add_assoc, add_assoc, h2I, hI_sum n]
        push_cast; ring
    have htr1 : SatisfiesTrace Λ₁ :=
      ⟨fun n hn => by rcases htr1_pos n hn with ⟨s, hs, h⟩; exact ⟨s, le_of_lt hs, h⟩,
       fun n m hn hm _ => htr1_pos (n * m) (Nat.mul_pos hn hm)⟩
    refine ⟨hspec1, ⟨hnz1, hper1, hcoeffs1, htr1⟩, ?_, ?_, ?_, ?_⟩
    · intro β₁ hβ₁; nlinarith
    · intro β₁ β₂ hβ₁ hβ₂; nlinarith
    · intro β₁ hβ₁ h; nlinarith
    · intro β₁ hβ₁ h; nlinarith
  · -- Part 2: B^(2)
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs2_lt : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
    have hs2_gt : (1 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    have hnz2 : ∀ j : Fin 5, Λ₂ j ≠ 0 := by
      intro j; fin_cases j
      · simp [Λ₂]
      · simp [Λ₂]
      · simp [Λ₂]
      · intro h
        have hr := congrArg Complex.re h
        simp [Λ₂] at hr; linarith
      · intro h
        have hr := congrArg Complex.re h
        simp [Λ₂] at hr; linarith
    have hspec2 : HasNonzeroSpectrum (frontierB2.map (algebraMap ℚ ℝ)) Λ₂ := by
      refine ⟨hnz2, le_rfl, ?_⟩
      simp only [Nat.sub_self, pow_zero, one_mul, hp2]
      have hmap : (frontierB2.map (algebraMap ℚ ℝ)).map Complex.ofReal =
          blockDiagMat (rfl : 3 + 2 = 5) (Matrix.diagonal ![(6 : ℂ), 1, 1])
            !![(-4 : ℂ), 2; 1, -4] := by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;>
          simp [frontierB2, blockDiagMat, Matrix.diagonal]
      rw [hmap, charpoly_blockDiag_3_2]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hC : (Polynomial.C (-4 : ℂ) : Polynomial ℂ) = -Polynomial.C 4 := map_neg _ _
      have hC2 : (Polynomial.C (2 * 1 : ℂ) : Polynomial ℂ) = Polynomial.C 2 := by norm_num
      have hC8 : (Polynomial.C (8 : ℂ) : Polynomial ℂ) = 2 * Polynomial.C 4 := by
        rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num
      have hC14 : (Polynomial.C (14 : ℂ) : Polynomial ℂ) = Polynomial.C 4 * Polynomial.C 4 - Polynomial.C 2 := by
        rw [← map_mul, ← map_sub]; norm_num
      rw [hC, hC2, hC8, hC14]; ring
    have hper2 : SatisfiesPerron Λ₂ := by
      refine ⟨0, 6, by norm_num, by simp [Λ₂], ?_⟩
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · simp [Λ₂]
      · simp [Λ₂]
      · change ‖(-4 : ℂ) + ((Real.sqrt 2 : ℝ) : ℂ)‖ < 6
        have h1 : (-4 : ℂ) + ((Real.sqrt 2 : ℝ) : ℂ) = (((-4 + Real.sqrt 2 : ℝ) : ℂ)) := by push_cast; rfl
        rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
      · change ‖(-4 : ℂ) - ((Real.sqrt 2 : ℝ) : ℂ)‖ < 6
        have h1 : (-4 : ℂ) - ((Real.sqrt 2 : ℝ) : ℂ) = (((-4 - Real.sqrt 2 : ℝ) : ℂ)) := by push_cast; rfl
        rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
    have hcoeffs2 : SatisfiesCoeffs ((⊥ : Subfield ℝ).toSubring) Λ₂ := by
      intro n
      let pQ : Polynomial ℚ :=
        (Polynomial.X - Polynomial.C 6) * (Polynomial.X - Polynomial.C 1) *
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X ^ 2 + Polynomial.C 8 * Polynomial.X + Polynomial.C 14)
      refine ⟨((pQ.coeff n : ℚ) : ℝ), ?_, ?_⟩
      · have hq : ((pQ.coeff n : ℚ) : ℝ) = ((pQ.coeff n).num : ℝ) / ((pQ.coeff n).den : ℝ) :=
          Rat.cast_def (pQ.coeff n)
        rw [hq]
        exact (⊥ : Subfield ℝ).div_mem (intCast_mem (⊥ : Subfield ℝ) _) (natCast_mem (⊥ : Subfield ℝ) _)
      · have hpm : pPoly Λ₂ = pQ.map (algebraMap ℚ ℂ) := by
          rw [hp2]
          simp [pQ, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow]
        rw [hpm, Polynomial.coeff_map]
        simp
    have htr2_val : ∀ n : ℕ, powerTrace Λ₂ n =
        (((6 : ℝ) ^ n + 2 + (-4 + Real.sqrt 2) ^ n + (-4 - Real.sqrt 2) ^ n : ℝ) : ℂ) := by
      intro n
      simp only [powerTrace, Λ₂, Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, one_pow]
      push_cast; ring
    have htr2_pos : ∀ n : ℕ, 2 ≤ n →
        0 < (6 : ℝ) ^ n + 2 + (-4 + Real.sqrt 2) ^ n + (-4 - Real.sqrt 2) ^ n := by
      intro n hn
      have hbound : ∀ k : ℕ, 5 ≤ k → (11 / 2 : ℝ) ^ k + (3 : ℝ) ^ k < (6 : ℝ) ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          rw [pow_succ, pow_succ, pow_succ]
          have h3pos : 0 < (3 : ℝ) ^ k := by positivity
          have h11pos : 0 < (11 / 2 : ℝ) ^ k := by positivity
          nlinarith
      by_cases hn2 : n = 2
      · subst hn2; nlinarith [hsq2]
      by_cases hn3 : n = 3
      · subst hn3
        have h1 : (-4 + Real.sqrt 2) ^ 3 + (-4 - Real.sqrt 2) ^ 3 = -176 := by
          linear_combination (-24 : ℝ) * hsq2
        linarith [show (6 : ℝ) ^ 3 = 216 by norm_num]
      by_cases hn4 : n = 4
      · subst hn4
        have hnn1 : 0 ≤ (-4 + Real.sqrt 2) ^ 4 := by positivity
        have hnn2 : 0 ≤ (-4 - Real.sqrt 2) ^ 4 := by positivity
        linarith [show (6 : ℝ) ^ 4 = 1296 by norm_num]
      have hn5 : 5 ≤ n := by omega
      have h1 : |(-4 + Real.sqrt 2) ^ n| ≤ (3 : ℝ) ^ n := by
        rw [abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ n
        rw [abs_of_neg (by linarith)]; linarith
      have h2 : |(-4 - Real.sqrt 2) ^ n| ≤ (11 / 2 : ℝ) ^ n := by
        rw [abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ n
        rw [abs_of_neg (by linarith)]; linarith
      have h1' : -((3 : ℝ) ^ n) ≤ (-4 + Real.sqrt 2) ^ n := by linarith [neg_abs_le ((-4 + Real.sqrt 2) ^ n)]
      have h2' : -((11 / 2 : ℝ) ^ n) ≤ (-4 - Real.sqrt 2) ^ n := by linarith [neg_abs_le ((-4 - Real.sqrt 2) ^ n)]
      linarith [hbound n hn5]
    have htr2 : SatisfiesTrace Λ₂ := by
      constructor
      · intro n hn
        by_cases h1 : n = 1
        · subst h1
          refine ⟨0, le_rfl, ?_⟩
          rw [htr2_val 1]; push_cast; ring
        · exact ⟨_, le_of_lt (htr2_pos n (by omega)), htr2_val n⟩
      · intro n m hn hm ⟨s, hs, hsn⟩
        have hn2 : 2 ≤ n := by
          by_contra hlt
          have hn1 : n = 1 := by omega
          subst hn1
          rw [htr2_val 1] at hsn
          have hr := congrArg Complex.re hsn
          simp at hr; linarith
        have hnm2 : 2 ≤ n * m := le_trans hn2 (Nat.le_mul_of_pos_right n (by omega))
        exact ⟨_, htr2_pos (n * m) hnm2, htr2_val (n * m)⟩
    have hirr : Irreducible (Matrix.charpoly !![(-4 : ℚ), 2; 1, -4]) := by
      have hcp : Matrix.charpoly !![(-4 : ℚ), 2; 1, -4] =
          Polynomial.X ^ 2 + Polynomial.C 8 * Polynomial.X + Polynomial.C 14 := by
        simp only [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two, Matrix.sub_apply,
          Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
          Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, ↓reduceIte, Fin.reduceEq]
        have h1 : (Polynomial.C (-4 : ℚ) : Polynomial ℚ) = -Polynomial.C 4 := map_neg _ _
        have h8 : (Polynomial.C (8 : ℚ) : Polynomial ℚ) = 2 * Polynomial.C 4 := by
          rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num
        have h14 : (Polynomial.C (14 : ℚ) : Polynomial ℚ) = Polynomial.C 4 * Polynomial.C 4 - Polynomial.C 2 := by
          rw [← map_mul, ← map_sub]; norm_num
        rw [h1, h8, h14, map_one]; ring
      rw [hcp]
      set q : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.C 8 * Polynomial.X + Polynomial.C 14
      have hdeg : q.natDegree = 2 := by
        have h1 : (Polynomial.C (8 : ℚ) * Polynomial.X + Polynomial.C 14).natDegree < (Polynomial.X ^ 2 : Polynomial ℚ).natDegree := by
          rw [Polynomial.natDegree_X_pow]
          refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
          rw [max_lt_iff]
          exact ⟨lt_of_le_of_lt Polynomial.natDegree_mul_le (by simp), by simp⟩
        rw [show q = Polynomial.X ^ 2 + (Polynomial.C 8 * Polynomial.X + Polynomial.C 14) by ring,
          Polynomial.natDegree_add_eq_left_of_natDegree_lt h1]
        simp
      have hne0 : q ≠ 0 := by
        intro h0; rw [h0] at hdeg; simp at hdeg
      refine ⟨?_, ?_⟩
      · intro hu
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      · intro a b hab
        by_contra hnot
        push Not at hnot
        have ha0 : a ≠ 0 := fun h => hne0 (by rw [hab, h, zero_mul])
        have hb0 : b ≠ 0 := fun h => hne0 (by rw [hab, h, mul_zero])
        have ha_deg : 1 ≤ a.natDegree := by
          by_contra h0
          have ha0' : a.natDegree = 0 := by omega
          rw [Polynomial.eq_C_of_natDegree_eq_zero ha0'] at ha0 hnot
          exact hnot.1 (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hc => ha0 (by simp [hc]))))
        have hb_deg : 1 ≤ b.natDegree := by
          by_contra h0
          have hb0' : b.natDegree = 0 := by omega
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb0'] at hb0 hnot
          exact hnot.2 (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hc => hb0 (by simp [hc]))))
        have hsum : a.natDegree + b.natDegree = 2 := by
          rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
        have ha1 : a.natDegree = 1 := by omega
        let r : ℚ := -(a.coeff 0) / (a.coeff 1)
        have ha_lc : a.coeff 1 ≠ 0 := by
          rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
        have ha_eq : a = Polynomial.C (a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) := by
          ext k
          rcases k with _ | _ | k
          · simp
          · simp
          · have hgt : a.natDegree < k + 2 := by omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        have ha_root : a.eval r = 0 := by
          rw [ha_eq]; simp only [r, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          field_simp [ha_lc]; ring
        have hq_root : q.eval r = 0 := by
          rw [hab, Polynomial.eval_mul, ha_root, zero_mul]
        have hr_sq : ((r + 4 : ℚ) : ℝ) ^ 2 = 2 := by
          have hq_ev : r ^ 2 + 8 * r + 14 = 0 := by
            simpa [q] using hq_root
          have hq_sq : (r + 4) ^ 2 = 2 := by linarith
          exact_mod_cast hq_sq
        have hsqrt_eq : Real.sqrt 2 = ((|r + 4| : ℚ) : ℝ) := by
          rw [← hr_sq, Real.sqrt_sq_eq_abs]; push_cast; rfl
        have hirr2 := irrational_sqrt_two
        rw [hsqrt_eq] at hirr2
        exact hirr2 ⟨|r + 4|, rfl⟩
    refine ⟨hspec2, ⟨hnz2, hper2, hcoeffs2, htr2⟩, hirr, ?_, ?_, ?_, ?_⟩
    · intro β₁ hβ₁; linarith
    · intro β₁ hβ₁ h; linarith
    · intro β₁ hβ₁ h; linarith
    · intro β₁ hβ₁ h; linarith

end BoyleHandelmanGSC
