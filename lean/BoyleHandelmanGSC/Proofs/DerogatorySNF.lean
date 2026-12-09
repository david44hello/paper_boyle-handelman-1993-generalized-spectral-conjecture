/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
public import BoyleHandelmanGSC.Defs.Construction
public import BoyleHandelmanGSC.Companion.Bidiag
public import BoyleHandelmanGSC.Companion.Subdivision
public import BoyleHandelmanGSC.Proofs.ShiftEquiv
public import BoyleHandelmanGSC.Proofs.CyclicGSC
public import BoyleHandelmanGSC.Proofs.InductivePeeling
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace BoyleHandelmanGSC.Proofs

open BoyleHandelmanGSC

/-!
# Step 4 of Theorem 2 (`C05`): `SL_2(K[t, t⁻¹])` SNF Reduction & General Path Subdivision

This module proves:
1. `IsLaurentGLEquiv` algebra (elementary row/column operations, permutations, block direct sums);
2. `derogIB_laurent_glEquiv_diagPolyMat`: `GL_{R+r+2}(K[t, t⁻¹])`-equivalence of `derogIB`
   with `diagPolyMat (toLaurent ∘ qs)` via Schur-complement clearing of rows `0..R` and
   `SL_2(K[t, t⁻¹])` induction on `r_derog`;
3. General polynomial-matrix path subdivision `subdiv_poly_matrix` via the nilpotent
   block-Schur-complement identity `(I - t A_AA)⁻¹ = ∑ (t A_AA)^r`, proving `GL(K[t])`-equivalence
   `(I - t A) ~ (I - B(t)) ⊕ I` and primitivity via `Companion.isPrimitive_of_hub`.
-/

/-! ### Part 1: `GL_n(R)`-equivalence toolkit over any `CommRing R` -/

/-- Two `n × n` matrices over a `CommRing R` are `GL_n(R)`-equivalent. -/
@[expose] def IsMatGLEquiv {R : Type*} [CommRing R] {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ U V : Matrix (Fin n) (Fin n) R, IsUnit U.det ∧ IsUnit V.det ∧ U * M₁ * V = M₂

lemma isMatGLEquiv_refl {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    IsMatGLEquiv M M :=
  ⟨1, 1, by simp, by simp, by simp⟩

lemma isMatGLEquiv_trans {R : Type*} [CommRing R] {n : ℕ}
    {M₁ M₂ M₃ : Matrix (Fin n) (Fin n) R}
    (h12 : IsMatGLEquiv M₁ M₂) (h23 : IsMatGLEquiv M₂ M₃) :
    IsMatGLEquiv M₁ M₃ := by
  rcases h12 with ⟨U₁, V₁, hU₁, hV₁, h1⟩
  rcases h23 with ⟨U₂, V₂, hU₂, hV₂, h2⟩
  refine ⟨U₂ * U₁, V₁ * V₂, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul]; exact hU₂.mul hU₁
  · rw [Matrix.det_mul]; exact hV₁.mul hV₂
  · calc (U₂ * U₁) * M₁ * (V₁ * V₂) = U₂ * (U₁ * M₁ * V₁) * V₂ := by simp only [Matrix.mul_assoc]
      _ = U₂ * M₂ * V₂ := by rw [h1]
      _ = M₃ := h2

lemma isMatGLEquiv_symm {R : Type*} [CommRing R] {n : ℕ}
    {M₁ M₂ : Matrix (Fin n) (Fin n) R} (h : IsMatGLEquiv M₁ M₂) :
    IsMatGLEquiv M₂ M₁ := by
  rcases h with ⟨U, V, hU, hV, hEq⟩
  let Uinv : Matrix (Fin n) (Fin n) R := U⁻¹
  let Vinv : Matrix (Fin n) (Fin n) R := V⁻¹
  have hUU : Uinv * U = 1 := Matrix.nonsing_inv_mul U hU
  have hVV : V * Vinv = 1 := Matrix.mul_nonsing_inv V hV
  have hUinv_det : IsUnit Uinv.det := by
    have h1 : Uinv.det * U.det = 1 := by rw [← Matrix.det_mul, hUU, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨U.det, h1⟩
  have hVinv_det : IsUnit Vinv.det := by
    have h1 : V.det * Vinv.det = 1 := by rw [← Matrix.det_mul, hVV, Matrix.det_one]
    exact isUnit_iff_exists_inv'.mpr ⟨V.det, h1⟩
  refine ⟨Uinv, Vinv, hUinv_det, hVinv_det, ?_⟩
  calc Uinv * M₂ * Vinv = Uinv * (U * M₁ * V) * Vinv := by rw [hEq]
    _ = (Uinv * U) * M₁ * (V * Vinv) := by simp only [Matrix.mul_assoc]
    _ = M₁ := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]

/-- Left multiplication by an invertible matrix preserves `IsMatGLEquiv`. -/
lemma isMatGLEquiv_mul_left {R : Type*} [CommRing R] {n : ℕ}
    (U M : Matrix (Fin n) (Fin n) R) (hU : IsUnit U.det) :
    IsMatGLEquiv M (U * M) :=
  ⟨U, 1, hU, by simp, by simp⟩

/-- Right multiplication by an invertible matrix preserves `IsMatGLEquiv`. -/
lemma isMatGLEquiv_mul_right {R : Type*} [CommRing R] {n : ℕ}
    (M V : Matrix (Fin n) (Fin n) R) (hV : IsUnit V.det) :
    IsMatGLEquiv M (M * V) :=
  ⟨1, V, by simp, hV, by simp⟩

/-- Row/column permutation preserves `IsMatGLEquiv`. -/
lemma isMatGLEquiv_submatrix_perm {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (σ τ : Equiv.Perm (Fin n)) :
    IsMatGLEquiv M (M.submatrix σ τ) := by
  let permMat : Equiv.Perm (Fin n) → Matrix (Fin n) (Fin n) R :=
    fun π i j => if π i = j then 1 else 0
  have hperm_mul : ∀ π₁ π₂ : Equiv.Perm (Fin n),
      permMat π₁ * permMat π₂ = permMat (π₁.trans π₂) := by
    intro π₁ π₂; ext i j
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (π₁ i)]
    · by_cases h : π₂ (π₁ i) = j <;> simp [permMat, h]
    · intro k _ hk; simp [permMat, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hperm_one : permMat (Equiv.refl (Fin n)) = 1 := by
    ext i j; by_cases h : i = j <;> simp [permMat, Matrix.one_apply, h]
  have hperm_unit : ∀ π : Equiv.Perm (Fin n), IsUnit (permMat π).det := by
    intro π
    have h1 : permMat π * permMat π⁻¹ = 1 := by
      rw [hperm_mul, Equiv.Perm.inv_def, Equiv.self_trans_symm, hperm_one]
    have hdet : (permMat π).det * (permMat π⁻¹).det = 1 := by
      rw [← Matrix.det_mul, h1, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
  refine ⟨permMat σ, permMat τ⁻¹, hperm_unit σ, hperm_unit τ⁻¹, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.submatrix_apply]
  rw [Finset.sum_eq_single (τ j)]
  · have hτ : permMat τ⁻¹ (τ j) j = 1 := by simp [permMat, Equiv.Perm.inv_def]
    rw [hτ, mul_one, Matrix.mul_apply]
    rw [Finset.sum_eq_single (σ i)]
    · simp [permMat]
    · intro k _ hk; simp [permMat, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    have hne : τ.symm k ≠ j := fun heq => hk (by rw [← heq, Equiv.apply_symm_apply])
    simp [permMat, Equiv.Perm.inv_def, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Elementary row-addition matrix `E_{i, j}(c) = I + c e_{i, j}` (`i ≠ j`) is invertible. -/
def elemTransvection {R : Type*} [CommRing R] {n : ℕ} (i j : Fin n) (c : R) :
    Matrix (Fin n) (Fin n) R :=
  fun a b => (if a = b then 1 else 0) + (if a = i ∧ b = j then c else 0)

lemma elemTransvection_mul_apply {R : Type*} [CommRing R] {n : ℕ}
    (i j : Fin n) (c : R) (M : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    (elemTransvection i j c * M) a b = if a = i then M i b + c * M j b else M a b := by
  rw [Matrix.mul_apply]
  dsimp only [elemTransvection]
  simp_rw [add_mul, Finset.sum_add_distrib]
  have h1 : ∑ k : Fin n, (if a = k then (1 : R) else 0) * M k b = M a b := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka; simp [Ne.symm hka]
    · intro h; exact absurd (Finset.mem_univ a) h
  have h2 : ∑ k : Fin n, (if a = i ∧ k = j then c else 0) * M k b = if a = i then c * M j b else 0 := by
    by_cases ha : a = i
    · rw [Finset.sum_eq_single j]
      · simp [ha]
      · intro k _ hkj; simp [ha, hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    · simp only [ha, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  rw [h1, h2]
  by_cases ha : a = i <;> simp [ha]

lemma mul_elemTransvection_apply {R : Type*} [CommRing R] {n : ℕ}
    (i j : Fin n) (c : R) (M : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    (M * elemTransvection i j c) a b = if b = j then M a j + M a i * c else M a b := by
  rw [Matrix.mul_apply]
  dsimp only [elemTransvection]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 : ∑ k : Fin n, M a k * (if k = b then (1 : R) else 0) = M a b := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hkb; simp [hkb]
    · intro h; exact absurd (Finset.mem_univ b) h
  have h2 : ∑ k : Fin n, M a k * (if k = i ∧ b = j then c else 0) = if b = j then M a i * c else 0 := by
    by_cases hb : b = j
    · rw [Finset.sum_eq_single i]
      · simp [hb]
      · intro k _ hki; simp [hb, hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [hb, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  rw [h1, h2]
  by_cases hb : b = j <;> simp [hb]

lemma elemTransvection_det_unit {R : Type*} [CommRing R] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) (c : R) :
    IsUnit (elemTransvection i j c).det := by
  have hmul : elemTransvection i j c * elemTransvection i j (-c) = 1 := by
    ext a b
    rw [elemTransvection_mul_apply]
    dsimp only [elemTransvection]
    by_cases ha : a = i
    · subst ha
      by_cases hb : b = j
      · subst hb; simp [hij, hij.symm]
      · by_cases hab : a = b
        · subst hab; simp [hb, hij.symm]
        · have hne : j ≠ b := fun h => hb h.symm
          by_cases hjb : j = b
          · exact absurd hjb hne
          · simp [hb, hab, hjb]
    · by_cases hab : a = b
      · subst hab; simp [ha]
      · simp [ha, hab]
  have hdet : (elemTransvection i j c).det * (elemTransvection i j (-c)).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩

/-- Row-scaling matrix `diag(1, ..., u, ..., 1)` with unit `u` at position `i` has unit determinant. -/
def elemRowScale {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) (u : R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal (Function.update (fun _ : Fin n => (1 : R)) i u)

lemma elemRowScale_det_unit {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) {u : R} (hu : IsUnit u) :
    IsUnit (elemRowScale i u).det := by
  dsimp only [elemRowScale]
  rw [Matrix.det_diagonal]
  rw [Finset.prod_eq_single i]
  · simpa using hu
  · intro k _ hki; simp [Function.update_of_ne hki]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma elemRowScale_mul_apply {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin n) (u : R) (M : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    (elemRowScale i u * M) a b = if a = i then u * M a b else M a b := by
  dsimp only [elemRowScale]
  rw [Matrix.diagonal_mul]
  by_cases ha : a = i
  · subst ha; simp
  · simp [ha]

/-- Determinant of `blockDiagMat` equals the product of the block determinants. -/
private lemma det_blockDiagMat {R : Type*} [CommRing R] {a b n : ℕ} (h : a + b = n)
    (X : Matrix (Fin a) (Fin a) R) (Y : Matrix (Fin b) (Fin b) R) :
    (blockDiagMat h X Y).det = X.det * Y.det := by
  let e : Fin a ⊕ Fin b ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  have he_inl : ∀ x : Fin a, e (Sum.inl x) = ⟨x.val, by omega⟩ := fun x =>
    Fin.ext (by dsimp only [e]; simp [finSumFinEquiv_apply_left])
  have he_inr : ∀ y : Fin b, e (Sum.inr y) = ⟨a + y.val, by omega⟩ := fun y =>
    Fin.ext (by dsimp only [e]; simp [finSumFinEquiv_apply_right])
  have hsymm_lt : ∀ (i : Fin n) (hi : i.val < a), e.symm i = Sum.inl ⟨i.val, hi⟩ := by
    intro i hi; apply e.injective; rw [Equiv.apply_symm_apply, he_inl]
  have hsymm_ge : ∀ (i : Fin n) (hi : ¬ (i.val < a)), e.symm i = Sum.inr ⟨i.val - a, by omega⟩ := by
    intro i hi; apply e.injective; rw [Equiv.apply_symm_apply, he_inr]
    exact Fin.ext (by dsimp; omega)
  have hre : blockDiagMat h X Y = (Matrix.fromBlocks X 0 0 Y).reindex e e := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, blockDiagMat]
    by_cases hi : i.val < a <;> by_cases hj : j.val < a
    · simp [hi, hj, hsymm_lt i hi, hsymm_lt j hj]
    · simp [hi, hj, hsymm_lt i hi, hsymm_ge j hj]
    · simp [hi, hj, hsymm_ge i hi, hsymm_lt j hj]
    · have hi' : i.val - a < b := by omega
      have hj' : j.val - a < b := by omega
      simp [hi, hj, hi', hj', hsymm_ge i hi, hsymm_ge j hj]
  rw [hre, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

/-- Block direct sum preserves `IsMatGLEquiv`. -/
lemma isMatGLEquiv_blockDiag {R : Type*} [CommRing R] {a b n : ℕ} (h : a + b = n)
    {A₁ A₂ : Matrix (Fin a) (Fin a) R} {B₁ B₂ : Matrix (Fin b) (Fin b) R}
    (hA : IsMatGLEquiv A₁ A₂) (hB : IsMatGLEquiv B₁ B₂) :
    IsMatGLEquiv (blockDiagMat h A₁ B₁) (blockDiagMat h A₂ B₂) := by
  rcases hA with ⟨UA, VA, hUA, hVA, hEqA⟩
  rcases hB with ⟨UB, VB, hUB, hVB, hEqB⟩
  have hmul_bd : ∀ (X₁ X₂ : Matrix (Fin a) (Fin a) R) (Y₁ Y₂ : Matrix (Fin b) (Fin b) R),
      blockDiagMat h X₁ Y₁ * blockDiagMat h X₂ Y₂ = blockDiagMat h (X₁ * X₂) (Y₁ * Y₂) := by
    intro X₁ X₂ Y₁ Y₂
    ext i j
    simp only [Matrix.mul_apply, blockDiagMat]
    have hsplit : ∑ k : Fin n,
          (blockDiagMat h X₁ Y₁ i k) * (blockDiagMat h X₂ Y₂ k j) =
        (∑ k : Fin a,
          (if hi : i.val < a then X₁ ⟨i.val, hi⟩ k else 0) *
          (if hj : j.val < a then X₂ k ⟨j.val, hj⟩ else 0)) +
        (∑ k : Fin b,
          (if hi : i.val < a then 0 else if hi' : i.val - a < b then Y₁ ⟨i.val - a, hi'⟩ k else 0) *
          (if hj : j.val < a then 0 else if hj' : j.val - a < b then Y₂ k ⟨j.val - a, hj'⟩ else 0)) := by
      have heq : (∑ k : Fin n, blockDiagMat h X₁ Y₁ i k * blockDiagMat h X₂ Y₂ k j) =
          ∑ k : Fin (a + b), blockDiagMat h X₁ Y₁ i (finCongr h k) * blockDiagMat h X₂ Y₂ (finCongr h k) j :=
        (Fintype.sum_equiv (finCongr h) _ _ fun _ => rfl).symm
      rw [heq, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hk : (finCongr h (Fin.castAdd b k)).val < a := by simp
        simp only [blockDiagMat, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
        by_cases hi : i.val < a <;> by_cases hj : j.val < a <;> simp [hi, hj]
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hnot : ¬ ((finCongr h (Fin.natAdd a k)).val < a) := by simp
        have hsub : (finCongr h (Fin.natAdd a k)).val - a = k.val := by simp
        simp only [blockDiagMat, hnot, ↓reduceDIte, hsub, k.isLt]
        by_cases hi : i.val < a <;> by_cases hj : j.val < a <;> simp [hi, hj]
    change ∑ k : Fin n, blockDiagMat h X₁ Y₁ i k * blockDiagMat h X₂ Y₂ k j = _
    rw [hsplit]
    by_cases hi : i.val < a <;> by_cases hj : j.val < a
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
    · have hi' : i.val - a < b := by omega
      have hj' : j.val - a < b := by omega
      simp [hi, hj, hi', hj']
  refine ⟨blockDiagMat h UA UB, blockDiagMat h VA VB, ?_, ?_, ?_⟩
  · rw [det_blockDiagMat]; exact hUA.mul hUB
  · rw [det_blockDiagMat]; exact hVA.mul hVB
  · rw [hmul_bd, hmul_bd, hEqA, hEqB]

/-! ### Part 2: `SL_2(K[t, t⁻¹])` Smith Normal Form induction on `genBidiag` -/

/-- `SL_2`-induction over any `CommRing R` with `[IsDomain R]`:
any `(r + 1) × (r + 1)` `genBidiag` matrix with column-0 entries `g i` (`qs i ∣ g i`),
diagonal entries `F₁` and `qs i * Dtilde i`, superdiagonal entries `qs i * Wtilde i`,
`qs 0 ∣ qs 1 ∣ ... ∣ qs r` (all nonzero), `M.det = u * ∏ qs` (`IsUnit u`),
`IsCoprime (∏_{ℓ ≤ i} Wtilde ℓ) (Dtilde i)`, and `IsCoprime (qs i) (Dtilde j)`
is `GL_{r+1}(R)`-equivalent to `Matrix.diagonal qs`! -/
theorem genBidiag_sl2_snf_equiv {R : Type*} [CommRing R] [IsDomain R] :
    ∀ (r : ℕ) (F₁ : R) (qs : Fin (r + 1) → R) (g Dtilde Wtilde : Fin r → R),
      (∀ i : Fin (r + 1), qs i ≠ 0) →
      (∀ i : Fin r, qs i.castSucc ∣ qs i.succ) →
      (∀ i : Fin r, qs i.castSucc ∣ g i) →
      (∀ i : Fin r, IsCoprime (∏ ℓ : Fin r, if ℓ.val ≤ i.val then Wtilde ℓ else 1) (Dtilde i)) →
      (∀ i j : Fin r, IsCoprime (qs i.castSucc) (Dtilde j)) →
      (∃ u : R, IsUnit u ∧
        (Companion.genBidiag
          (fun i : Fin (r + 1) => if h : i.val = 0 then 0 else g ⟨i.val - 1, by omega⟩)
          (fun i : Fin (r + 1) => if h : i.val = 0 then F₁ else qs ⟨i.val - 1, by omega⟩ * Dtilde ⟨i.val - 1, by omega⟩)
          (fun i : Fin r => qs i.castSucc * Wtilde i)).det = u * ∏ i : Fin (r + 1), qs i) →
      IsMatGLEquiv
        (Companion.genBidiag
          (fun i : Fin (r + 1) => if h : i.val = 0 then 0 else g ⟨i.val - 1, by omega⟩)
          (fun i : Fin (r + 1) => if h : i.val = 0 then F₁ else qs ⟨i.val - 1, by omega⟩ * Dtilde ⟨i.val - 1, by omega⟩)
          (fun i : Fin r => qs i.castSucc * Wtilde i))
        (Matrix.diagonal qs) := by
  intro r
  induction r with
  | zero =>
    intro F₁ qs g Dtilde Wtilde _ _ _ _ _ ⟨u, hu, hdet⟩
    have hF₁ : F₁ = u * qs 0 := by
      have h1 : (Companion.genBidiag
          (fun i : Fin 1 => if h : i.val = 0 then 0 else g ⟨i.val - 1, by omega⟩)
          (fun i : Fin 1 => if h : i.val = 0 then F₁ else qs ⟨i.val - 1, by omega⟩ * Dtilde ⟨i.val - 1, by omega⟩)
          (fun i : Fin 0 => qs i.castSucc * Wtilde i)).det = F₁ := by
        rw [Matrix.det_fin_one]; simp [Companion.genBidiag]
      rw [h1, Fin.prod_univ_one] at hdet; exact hdet
    rcases hu with ⟨u', rfl⟩
    refine ⟨Matrix.diagonal (fun _ => (↑u'⁻¹ : R)), 1, ?_, by simp, ?_⟩
    · rw [Matrix.det_diagonal, Fin.prod_univ_one]; exact Units.isUnit u'⁻¹
    · ext i j; fin_cases i; fin_cases j
      simp [Companion.genBidiag, hF₁, ← mul_assoc]
  | succ r ih =>
    intro F₁ qs g Dtilde Wtilde hqs_nz hqs_div hg_dvd hcop_WD hcop_qD ⟨u, hu, hdet⟩
    let cM : Fin (r + 2) → R := fun i => if h : i.val = 0 then 0 else g ⟨i.val - 1, by omega⟩
    let dM : Fin (r + 2) → R := fun i =>
      if h : i.val = 0 then F₁ else qs ⟨i.val - 1, by omega⟩ * Dtilde ⟨i.val - 1, by omega⟩
    let uM : Fin (r + 1) → R := fun i => qs i.castSucc * Wtilde i
    let M : Matrix (Fin (r + 2)) (Fin (r + 2)) R := Companion.genBidiag cM dM uM
    -- Step 1: Show qs 0 ∣ qs i for all i, and qs 0 ∣ F₁!
    have hqs0_dvd : ∀ i : Fin (r + 2), qs 0 ∣ qs i := by
      intro i
      suffices h : ∀ k : ℕ, ∀ (hk : k < r + 2), qs 0 ∣ qs ⟨k, hk⟩ by exact h i.val i.isLt
      intro k
      induction k with
      | zero => intro _; exact dvd_refl _
      | succ k ihk =>
        intro hk
        exact dvd_trans (ihk (by omega)) (hqs_div ⟨k, by omega⟩)
    have hF1_dvd : qs 0 ∣ F₁ := by
      -- Expand M.det via Companion.det_genBidiag_formula!
      have hexp := Companion.det_genBidiag_formula (r + 1) cM dM uM
      have hdiag_eq : (∏ i : Fin (r + 2), dM i) =
          F₁ * (∏ i : Fin (r + 1), qs i.castSucc) * (∏ i : Fin (r + 1), Dtilde i) := by
        rw [Fin.prod_univ_succ]
        have h0 : dM 0 = F₁ := by simp [dM]
        have hrest : (∏ i : Fin (r + 1), dM i.succ) =
            (∏ i : Fin (r + 1), qs i.castSucc) * (∏ i : Fin (r + 1), Dtilde i) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          simp only [dM, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]; rfl
        rw [h0, hrest]; ring
      let Pq : R := ∏ i : Fin (r + 1), qs i.castSucc
      have hPq_nz : Pq ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hqs_nz i.castSucc
      have hdet_dvd : qs 0 * Pq ∣ M.det := by
        rw [hdet, Fin.prod_univ_castSucc]
        rcases hqs0_dvd (Fin.last (r + 1)) with ⟨q_last, hq_last⟩
        refine ⟨u * q_last, ?_⟩
        dsimp only [Pq]; rw [hq_last]; ring
      have hsum_dvd : qs 0 * Pq ∣
          ∑ k : Fin (r + 1), (-1 : R) ^ (k.val + 1) * cM k.succ *
            (∏ j : Fin (r + 1), if j.val ≤ k.val then uM j else 1) *
            (∏ j : Fin (r + 1), if k.val < j.val then dM j.succ else 1) := by
        refine Finset.dvd_sum fun k _ => ?_
        have hc_dvd : qs 0 ∣ cM k.succ := by
          have hc_eq : cM k.succ = g k := by simp [cM]
          rw [hc_eq]; exact dvd_trans (hqs0_dvd k.castSucc) (hg_dvd k)
        have hPq_dvd : Pq ∣ (∏ j : Fin (r + 1), if j.val ≤ k.val then uM j else 1) *
            (∏ j : Fin (r + 1), if k.val < j.val then dM j.succ else 1) := by
          rw [← Finset.prod_mul_distrib]
          dsimp only [Pq]
          refine Finset.prod_dvd_prod_of_dvd _ _ fun j _ => ?_
          by_cases hjk : j.val ≤ k.val
          · have hnot : ¬ (k.val < j.val) := by omega
            simp only [hjk, hnot, ↓reduceIte, mul_one, uM]
            exact dvd_mul_right _ _
          · have hlt : k.val < j.val := by omega
            simp only [hjk, hlt, ↓reduceIte, one_mul, dM, Fin.val_succ, Nat.succ_ne_zero,
              ↓reduceDIte, Nat.add_sub_cancel]
            exact dvd_mul_right _ _
        rcases hc_dvd with ⟨a₁, ha₁⟩
        rcases hPq_dvd with ⟨a₂, ha₂⟩
        refine ⟨(-1 : R) ^ (k.val + 1) * a₁ * a₂, ?_⟩
        calc (-1 : R) ^ (k.val + 1) * cM k.succ *
              (∏ j : Fin (r + 1), if j.val ≤ k.val then uM j else 1) *
              (∏ j : Fin (r + 1), if k.val < j.val then dM j.succ else 1)
            = (-1 : R) ^ (k.val + 1) * cM k.succ *
              ((∏ j : Fin (r + 1), if j.val ≤ k.val then uM j else 1) *
               (∏ j : Fin (r + 1), if k.val < j.val then dM j.succ else 1)) := by ring
          _ = (-1 : R) ^ (k.val + 1) * (qs 0 * a₁) * (Pq * a₂) := by rw [ha₁, ha₂]
          _ = qs 0 * Pq * ((-1 : R) ^ (k.val + 1) * a₁ * a₂) := by ring
      have hdiag_dvd : qs 0 * Pq ∣ F₁ * Pq * (∏ i : Fin (r + 1), Dtilde i) := by
        have hsub : F₁ * Pq * (∏ i : Fin (r + 1), Dtilde i) =
            M.det - ∑ k : Fin (r + 1), (-1 : R) ^ (k.val + 1) * cM k.succ *
              (∏ j : Fin (r + 1), if j.val ≤ k.val then uM j else 1) *
              (∏ j : Fin (r + 1), if k.val < j.val then dM j.succ else 1) := by
          dsimp only [M, Pq]; linear_combination -hexp - hdiag_eq
        rw [hsub]; exact dvd_sub hdet_dvd hsum_dvd
      have hF1_D_dvd : qs 0 ∣ F₁ * (∏ i : Fin (r + 1), Dtilde i) := by
        rcases hdiag_dvd with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        apply mul_right_cancel₀ hPq_nz
        linear_combination ht
      have hcop_prod : IsCoprime (qs 0) (∏ i : Fin (r + 1), Dtilde i) :=
        IsCoprime.prod_right fun i _ => hcop_qD 0 i
      exact hcop_prod.dvd_of_dvd_mul_right hF1_D_dvd
    -- Step 2: Factor out qs 0 from M: M = qs 0 • M₁
    rcases hF1_dvd with ⟨F₁', hF₁'⟩
    have hqs'_ex : ∀ i : Fin (r + 1), ∃ q' : R, qs i.succ = qs 0 * q' := fun i => hqs0_dvd i.succ
    choose qs' hqs' using hqs'_ex
    have hg'_ex : ∀ i : Fin (r + 1), ∃ g' : R, g i = qs 0 * g' := fun i =>
      dvd_trans (hqs0_dvd i.castSucc) (hg_dvd i)
    choose g' hg' using hg'_ex
    let M₁ : Matrix (Fin (r + 2)) (Fin (r + 2)) R :=
      Companion.genBidiag
        (fun i : Fin (r + 2) => if h : i.val = 0 then 0 else g' ⟨i.val - 1, by omega⟩)
        (fun i : Fin (r + 2) =>
          if h0 : i.val = 0 then F₁'
          else if h1 : i.val = 1 then Dtilde 0
          else qs' ⟨i.val - 2, by omega⟩ * Dtilde ⟨i.val - 1, by omega⟩)
        (fun i : Fin (r + 1) =>
          if h0 : i.val = 0 then Wtilde 0
          else qs' ⟨i.val - 1, by omega⟩ * Wtilde i)
    have hM_eq_smul : M = qs 0 • M₁ := by
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul, M, M₁, Companion.genBidiag]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte, ↓reduceDIte]
        by_cases hj0 : j.val = 0
        · simp [hj0, dM, hF₁']
        · by_cases hj1 : j.val = 1
          · simp [hj1, uM]
          · simp [hj0, hj1]
      · simp only [hi0, ↓reduceIte, ↓reduceDIte]
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceIte, cM, hi0, ↓reduceDIte, hg']
        · simp only [hj0, ↓reduceIte]
          by_cases hji : j.val = i.val
          · simp only [hji, ↓reduceIte]
            by_cases hi1 : i.val = 1
            · have hidx : (⟨i.val - 1, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext (by dsimp; omega)
              have hidx2 : (⟨i.val - 1, by omega⟩ : Fin (r + 2)) = 0 := Fin.ext (by dsimp; omega)
              simp only [hi1, Nat.one_ne_zero, ↓reduceDIte, dM]; rfl
            · have hqeq : qs ⟨i.val - 1, by omega⟩ = qs 0 * qs' ⟨i.val - 2, by omega⟩ := by
                have h2 : (⟨i.val - 2, by omega⟩ : Fin (r + 1)).succ = ⟨i.val - 1, by omega⟩ :=
                  Fin.ext (by simp; omega)
                rw [← h2]; exact hqs' ⟨i.val - 2, by omega⟩
              simp only [hi1, ↓reduceDIte, dM, hi0, hqeq]; ring
          · simp only [hji, ↓reduceIte]
            by_cases hji1 : j.val = i.val + 1
            · simp only [hji1, ↓reduceIte]
              by_cases hilt : i.val < r + 1
              · have hqeq : qs ⟨i.val, by omega⟩ = qs 0 * qs' ⟨i.val - 1, by omega⟩ := by
                  have h2 : (⟨i.val - 1, by omega⟩ : Fin (r + 1)).succ = ⟨i.val, by omega⟩ :=
                    Fin.ext (by simp; omega)
                  rw [← h2]; exact hqs' ⟨i.val - 1, by omega⟩
                simp only [hilt, ↓reduceDIte, uM]
                have hcs : (⟨i.val, hilt⟩ : Fin (r + 1)).castSucc = ⟨i.val, by omega⟩ := Fin.ext rfl
                rw [hcs, hqeq]; ring
              · simp [hilt]
            · simp [hji1]
    -- Step 3: SL_2(R) row operation on rows (0, 1) using IsCoprime (Wtilde 0) (Dtilde 0)
    have hcop0 : IsCoprime (Wtilde 0) (Dtilde 0) := by
      have h := hcop_WD 0
      have hprod : (∏ ℓ : Fin (r + 1), if ℓ.val ≤ (0 : Fin (r + 1)).val then Wtilde ℓ else 1) = Wtilde 0 := by
        rw [Finset.prod_eq_single (0 : Fin (r + 1))]
        · simp
        · intro ℓ _ hℓ0; have : ¬ (ℓ.val ≤ 0) := fun hle => hℓ0 (Fin.ext (Nat.eq_zero_of_le_zero hle)); simp [this]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rwa [hprod] at h
    rcases hcop0 with ⟨α, β, hαβ⟩
    -- Build E := !![α, β; -Dtilde 0, Wtilde 0] ⊕ I_r (det E = 1)
    let E2 : Matrix (Fin 2) (Fin 2) R := !![α, β; -Dtilde 0, Wtilde 0]
    have hE2_det : E2.det = 1 := by
      dsimp only [E2]; rw [Matrix.det_fin_two]; simp; linear_combination hαβ
    let E : Matrix (Fin (r + 2)) (Fin (r + 2)) R := blockDiagMat (by omega : 2 + r = r + 2) E2 1
    have hE_det : IsUnit E.det := by
      dsimp only [E]
      rw [det_blockDiagMat, hE2_det, Matrix.det_one, mul_one]
      exact isUnit_one
    -- After E * M₁, row 0 has (α F₁' + β g' 0, 1, β * (if r ≥ 1 then qs' 0 * Wtilde 1 else 0), 0, ...),
    -- and col 1 is (1, 0, ..., 0)^T!
    -- Clear row 0 using col 1 via Vclear, then swap cols 0 and 1!
    let a0 : R := α * F₁' + β * g' 0
    let a2 : R := if hr : 0 < r then β * (qs' 0 * Wtilde ⟨1, by omega⟩) else 0
    let Vclear : Matrix (Fin (r + 2)) (Fin (r + 2)) R :=
      elemTransvection ⟨1, by omega⟩ ⟨0, by omega⟩ (-a0) *
      (if hr : 0 < r then elemTransvection ⟨1, by omega⟩ ⟨2, by omega⟩ (-a2) else 1)
    have hVclear_det : IsUnit Vclear.det := by
      dsimp only [Vclear]
      rw [Matrix.det_mul]
      refine (elemTransvection_det_unit (by intro h; have := congrArg Fin.val h; simp at this) _).mul ?_
      split_ifs with hr
      · exact elemTransvection_det_unit (by intro h; have := congrArg Fin.val h; simp at this) _
      · rw [Matrix.det_one]; exact isUnit_one
    let τswap : Equiv.Perm (Fin (r + 2)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    let M₂ : Matrix (Fin (r + 2)) (Fin (r + 2)) R := (E * M₁ * Vclear).submatrix (Equiv.refl _) τswap
    have hM1_eq_M2 : IsMatGLEquiv M₁ M₂ :=
      isMatGLEquiv_trans (isMatGLEquiv_mul_left E M₁ hE_det)
        (isMatGLEquiv_trans (isMatGLEquiv_mul_right (E * M₁) Vclear hVclear_det)
          (isMatGLEquiv_submatrix_perm (E * M₁ * Vclear) (Equiv.refl _) τswap))
    -- Define the smaller (r + 1) × (r + 1) genBidiag matrix M'
    let F₁'' : R := -Dtilde 0 * F₁' + Wtilde 0 * g' 0
    let g'' : Fin r → R := fun i => g' i.succ
    let Dtilde'' : Fin r → R := fun i => Dtilde i.succ
    let Wtilde'' : Fin r → R := fun i =>
      if h0 : i.val = 0 then Wtilde 0 * Wtilde i.succ else Wtilde i.succ
    let M' : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
      Companion.genBidiag
        (fun i : Fin (r + 1) => if h : i.val = 0 then 0 else g'' ⟨i.val - 1, by omega⟩)
        (fun i : Fin (r + 1) => if h : i.val = 0 then F₁'' else qs' ⟨i.val - 1, by omega⟩ * Dtilde'' ⟨i.val - 1, by omega⟩)
        (fun i : Fin r => qs' i.castSucc * Wtilde'' i)
    -- Verify M₂ = blockDiagMat (1 ⊕ M')!
    have hM2_eq : M₂ = blockDiagMat (by omega : 1 + (r + 1) = r + 2) (1 : Matrix (Fin 1) (Fin 1) R) M' := by
      -- First compute (E * M₁) entries cleanly!
      have hEM1 : ∀ i j : Fin (r + 2),
          (E * M₁) i j =
            if i.val = 0 then α * M₁ ⟨0, by omega⟩ j + β * M₁ ⟨1, by omega⟩ j
            else if i.val = 1 then -Dtilde 0 * M₁ ⟨0, by omega⟩ j + Wtilde 0 * M₁ ⟨1, by omega⟩ j
            else M₁ i j := by
        intro i j
        rw [Matrix.mul_apply]
        have h01 : (⟨0, by omega⟩ : Fin (r + 2)) ≠ ⟨1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp at this
        by_cases hi0 : i.val = 0
        · rw [← Finset.sum_subset (s₁ := {⟨0, by omega⟩, ⟨1, by omega⟩}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair h01]
            simp [E, blockDiagMat, E2, hi0]
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            have hk_ge2 : ¬ (k.val < 2) := by
              have hne0 : k.val ≠ 0 := fun h => hk.1 (Fin.ext h)
              have hne1 : k.val ≠ 1 := fun h => hk.2 (Fin.ext h)
              omega
            simp [E, blockDiagMat, hi0, hk_ge2]
        · by_cases hi1 : i.val = 1
          · rw [← Finset.sum_subset (s₁ := {⟨0, by omega⟩, ⟨1, by omega⟩}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair h01]
              simp [E, blockDiagMat, E2, hi1]
            · intro k _ hk
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              have hk_ge2 : ¬ (k.val < 2) := by
                have hne0 : k.val ≠ 0 := fun h => hk.1 (Fin.ext h)
                have hne1 : k.val ≠ 1 := fun h => hk.2 (Fin.ext h)
                omega
              simp [E, blockDiagMat, hi1, hk_ge2]
          · rw [Finset.sum_eq_single i]
            · have hi_ge2 : ¬ (i.val < 2) := by omega
              have hi_lt : i.val - 2 < r := by omega
              simp [E, blockDiagMat, hi0, hi1, hi_ge2, hi_lt]
            · intro k _ hki
              have hi_ge2 : ¬ (i.val < 2) := by omega
              by_cases hk2 : k.val < 2
              · simp [E, blockDiagMat, hi_ge2, hk2]
              · have hi_lt : i.val - 2 < r := by omega
                have hk_lt : k.val - 2 < r := by omega
                have hne : (⟨i.val - 2, hi_lt⟩ : Fin r) ≠ ⟨k.val - 2, hk_lt⟩ := fun h =>
                  hki (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                simp [E, blockDiagMat, hi_ge2, hk2, hi_lt, hk_lt, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
      -- Compute (E * M₁) column 1 = (1, 0, ..., 0)^T!
      have hEM1_col1 : ∀ i : Fin (r + 2), (E * M₁) i ⟨1, by omega⟩ = if i.val = 0 then 1 else 0 := by
        intro i
        rw [hEM1 i ⟨1, by omega⟩]
        have hM1_01 : M₁ ⟨0, by omega⟩ ⟨1, by omega⟩ = Wtilde 0 := by simp [M₁, Companion.genBidiag]
        have hM1_11 : M₁ ⟨1, by omega⟩ ⟨1, by omega⟩ = Dtilde 0 := by simp [M₁, Companion.genBidiag]
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte, hM1_01, hM1_11]; exact hαβ
        · by_cases hi1 : i.val = 1
          · simp only [hi1, Nat.one_ne_zero, ↓reduceIte, hM1_01, hM1_11]; ring
          · simp only [hi0, hi1, ↓reduceIte, M₁, Companion.genBidiag]
            have h1 : (1 : ℕ) ≠ 0 := by omega
            have h2 : (1 : ℕ) ≠ i.val := by omega
            have h3 : (1 : ℕ) ≠ i.val + 1 := by omega
            simp only [h1, h2, h3, ↓reduceIte]
      -- Compute (E * M₁ * Vclear) entries:
      have hstep1 : ∀ i k : Fin (r + 2),
          ((E * M₁) * elemTransvection (⟨1, by omega⟩ : Fin (r + 2)) (⟨0, by omega⟩ : Fin (r + 2)) (-a0)) i k =
            if k.val = 0 then (E * M₁) i ⟨0, by omega⟩ + (E * M₁) i ⟨1, by omega⟩ * (-a0)
            else (E * M₁) i k := by
        intro i k
        rw [mul_elemTransvection_apply]
        by_cases hk0 : k.val = 0
        · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
          simp only [hkeq, Fin.val_mk, ↓reduceIte]
        · have hkne : k ≠ ⟨0, by omega⟩ := fun h => hk0 (congrArg Fin.val h)
          simp only [hk0, hkne, ↓reduceIte]
      have hEMV : ∀ i j : Fin (r + 2),
          (E * M₁ * Vclear) i j =
            if i.val = 0 then (if j.val = 1 then 1 else 0)
            else (E * M₁) i j := by
        intro i j
        dsimp only [Vclear]
        rw [← Matrix.mul_assoc]
        by_cases hr0 : 0 < r
        · simp only [hr0, ↓reduceDIte]
          rw [mul_elemTransvection_apply]
          by_cases hj2 : j.val = 2
          · have hjeq : j = ⟨2, by omega⟩ := Fin.ext hj2
            simp only [hjeq, ↓reduceIte]
            rw [hstep1 i ⟨2, by omega⟩, hstep1 i ⟨1, by omega⟩]
            simp only [show (2 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, hEM1_col1 i]
            by_cases hi0 : i.val = 0
            · simp only [hi0, ↓reduceIte, show (2 : ℕ) ≠ 1 by omega, one_mul]
              rw [hEM1 i ⟨2, by omega⟩]; simp only [hi0, ↓reduceIte]
              have h02 : M₁ ⟨0, by omega⟩ ⟨2, by omega⟩ = 0 := by simp [M₁, Companion.genBidiag]
              have h12 : M₁ ⟨1, by omega⟩ ⟨2, by omega⟩ = qs' 0 * Wtilde ⟨1, by omega⟩ := by
                have hlt : 1 < r + 1 := by omega
                simp [M₁, Companion.genBidiag, hlt]
              rw [h02, h12]; dsimp only [a2]; simp only [hr0, ↓reduceDIte]; ring
            · simp only [hi0, ↓reduceIte, zero_mul, add_zero]
          · have hjne : j ≠ ⟨2, by omega⟩ := fun h => hj2 (congrArg Fin.val h)
            simp only [hjne, ↓reduceIte]
            rw [hstep1 i j, hEM1_col1 i]
            by_cases hi0 : i.val = 0
            · simp only [hi0, ↓reduceIte, one_mul]
              by_cases hj0 : j.val = 0
              · simp only [hj0, ↓reduceIte, show (0 : ℕ) ≠ 1 by omega]
                rw [hEM1 i ⟨0, by omega⟩]; simp only [hi0, ↓reduceIte]
                have h00 : M₁ ⟨0, by omega⟩ ⟨0, by omega⟩ = F₁' := by simp [M₁, Companion.genBidiag]
                have h10 : M₁ ⟨1, by omega⟩ ⟨0, by omega⟩ = g' 0 := by simp [M₁, Companion.genBidiag]
                rw [h00, h10]; dsimp only [a0]; ring
              · simp only [hj0, ↓reduceIte]
                by_cases hj1 : j.val = 1
                · have hjeq : j = ⟨1, by omega⟩ := Fin.ext hj1
                  rw [hjeq, hEM1_col1 i]; simp [hi0]
                · simp only [hj1, ↓reduceIte]
                  rw [hEM1 i j]; simp only [hi0, ↓reduceIte]
                  have h0j : M₁ ⟨0, by omega⟩ j = 0 := by simp [M₁, Companion.genBidiag, hj0, hj1]
                  have h1j : M₁ ⟨1, by omega⟩ j = 0 := by simp [M₁, Companion.genBidiag, hj0, hj1, hj2]
                  rw [h0j, h1j]; ring
            · by_cases hj0 : j.val = 0
              · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
                simp only [hi0, ↓reduceIte, zero_mul, add_zero, hjeq]
              · simp [hi0, hj0]
        · simp only [hr0, ↓reduceDIte, Matrix.mul_one]
          rw [hstep1 i j, hEM1_col1 i]
          by_cases hi0 : i.val = 0
          · simp only [hi0, ↓reduceIte, one_mul]
            by_cases hj0 : j.val = 0
            · simp only [hj0, ↓reduceIte, show (0 : ℕ) ≠ 1 by omega]
              rw [hEM1 i ⟨0, by omega⟩]; simp only [hi0, ↓reduceIte]
              have h00 : M₁ ⟨0, by omega⟩ ⟨0, by omega⟩ = F₁' := by simp [M₁, Companion.genBidiag]
              have h10 : M₁ ⟨1, by omega⟩ ⟨0, by omega⟩ = g' 0 := by simp [M₁, Companion.genBidiag]
              rw [h00, h10]; dsimp only [a0]; ring
            · simp only [hj0, ↓reduceIte]
              have hj1 : j.val = 1 := by omega
              have hjeq : j = ⟨1, by omega⟩ := Fin.ext hj1
              rw [hjeq, hEM1_col1 i]; simp [hi0]
          · by_cases hj0 : j.val = 0
            · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
              simp only [hi0, ↓reduceIte, zero_mul, add_zero, hjeq]
            · simp [hi0, hj0]
      ext i j
      simp only [M₂, Matrix.submatrix_apply, Equiv.refl_apply, hEMV, blockDiagMat]
      by_cases hi0 : i.val = 0
      · have hi_lt1 : i.val < 1 := by omega
        simp only [hi0, ↓reduceIte]
        by_cases hj0 : j.val = 0
        · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
          have hj_lt1 : j.val < 1 := by omega
          simp [hjeq, τswap, Matrix.one_apply, hi0]
        · have hj_not1 : ¬ (j.val < 1) := by omega
          have hτ_ne1 : (τswap j).val ≠ 1 := by
            intro h1
            have hjeq : τswap j = ⟨1, by omega⟩ := Fin.ext h1
            have h0 : j = ⟨0, by omega⟩ := τswap.injective (by simpa [τswap] using hjeq)
            exact hj0 (congrArg Fin.val h0)
          simp [hj_not1, hτ_ne1]
      · have hi_not1 : ¬ (i.val < 1) := by omega
        simp only [hi0, hi_not1, ↓reduceIte, ↓reduceDIte]
        by_cases hj0 : j.val = 0
        · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
          have hj_lt1 : j.val < 1 := by omega
          simp only [hjeq, τswap, Equiv.swap_apply_left, hEM1_col1 i, hi0, ↓reduceIte]
          rfl
        · have hj_not1 : ¬ (j.val < 1) := by omega
          have hi_lt' : i.val - 1 < r + 1 := by omega
          have hj_lt' : j.val - 1 < r + 1 := by omega
          simp only [hj_not1, hi_lt', hj_lt', ↓reduceDIte]
          -- Compare (E * M₁) i (τswap j) with M' (i - 1) (j - 1)!
          by_cases hi1 : i.val = 1
          · rw [hEM1 i (τswap j)]; simp only [hi1, ↓reduceIte]
            by_cases hj1 : j.val = 1
            · have hjeq : j = ⟨1, by omega⟩ := Fin.ext hj1
              have hτ : τswap j = ⟨0, by omega⟩ := by simp [τswap, hjeq]
              rw [hτ]
              have h00 : M₁ ⟨0, by omega⟩ ⟨0, by omega⟩ = F₁' := by simp [M₁, Companion.genBidiag]
              have h10 : M₁ ⟨1, by omega⟩ ⟨0, by omega⟩ = g' 0 := by simp [M₁, Companion.genBidiag]
              rw [h00, h10]
              simp [M', Companion.genBidiag, hj1, F₁'']
            · have hτ : τswap j = j := Equiv.swap_apply_of_ne_of_ne
                (fun h => hj0 (congrArg Fin.val h)) (fun h => hj1 (congrArg Fin.val h))
              rw [hτ]
              by_cases hj2 : j.val = 2
              · have h0j : M₁ ⟨0, by omega⟩ j = 0 := by simp [M₁, Companion.genBidiag, hj0, hj1]
                have h1j : M₁ ⟨1, by omega⟩ j = qs' 0 * Wtilde ⟨1, by omega⟩ := by
                  have hlt : 1 < r + 1 := by omega
                  simp [M₁, Companion.genBidiag, hj2, hlt]
                rw [h0j, h1j]
                have hrpos : 0 < r := by omega
                have h1 : (1 : ℕ) - 1 = 0 := rfl
                have h2 : (2 : ℕ) - 1 = 1 := rfl
                have h1eq : (⟨0, hrpos⟩ : Fin r).succ = ⟨1, by omega⟩ := Fin.ext rfl
                have h0eq : (⟨0, hrpos⟩ : Fin r).castSucc = 0 := Fin.ext rfl
                simp only [M', Companion.genBidiag, hj2, h1, h2, hrpos, Nat.one_ne_zero,
                  ↓reduceIte, ↓reduceDIte, Wtilde'', h1eq, h0eq]
                ring
              · have h0j : M₁ ⟨0, by omega⟩ j = 0 := by simp [M₁, Companion.genBidiag, hj0, hj1]
                have h1j : M₁ ⟨1, by omega⟩ j = 0 := by simp [M₁, Companion.genBidiag, hj0, hj1, hj2]
                rw [h0j, h1j]
                have hne0 : j.val - 1 ≠ 0 := by omega
                have hne1 : j.val - 1 ≠ 1 := by omega
                simp [M', Companion.genBidiag, hne0, hne1]
          · -- i.val ≥ 2: (E * M₁) i (τswap j) = M₁ i (τswap j)
            rw [hEM1 i (τswap j)]; simp only [hi0, hi1, ↓reduceIte]
            by_cases hj1 : j.val = 1
            · have hjeq : j = ⟨1, by omega⟩ := Fin.ext hj1
              have hτ : τswap j = ⟨0, by omega⟩ := by simp [τswap, hjeq]
              rw [hτ]
              have hsub0 : i.val - 1 ≠ 0 := by omega
              have hidx : (⟨i.val - 1 - 1, by omega⟩ : Fin r).succ = ⟨i.val - 1, by omega⟩ :=
                Fin.ext (by simp; omega)
              simp only [M₁, M', Companion.genBidiag, hi0, hsub0, hj1, ↓reduceIte, ↓reduceDIte, g'']
              exact congrArg g' hidx.symm
            · have hτ : τswap j = j := Equiv.swap_apply_of_ne_of_ne
                (fun h => hj0 (congrArg Fin.val h)) (fun h => hj1 (congrArg Fin.val h))
              rw [hτ]
              have hi_sub : i.val - 1 ≠ 0 := by omega
              have hj_sub : j.val - 1 ≠ 0 := by omega
              simp only [M₁, M', Companion.genBidiag, hi0, hj0, hi_sub, hj_sub, ↓reduceIte, ↓reduceDIte]
              by_cases hji : j.val = i.val
              · have hji' : j.val - 1 = i.val - 1 := by omega
                have hidx1 : (⟨i.val - 2, by omega⟩ : Fin (r + 1)) = (⟨i.val - 1 - 1, by omega⟩ : Fin r).castSucc :=
                  Fin.ext (by simp; omega)
                have hidx2 : (⟨i.val - 1, by omega⟩ : Fin (r + 1)) = (⟨i.val - 1 - 1, by omega⟩ : Fin r).succ :=
                  Fin.ext (by simp; omega)
                simp only [hji, hi1, ↓reduceIte, ↓reduceDIte, Dtilde'', hidx1, hidx2]
                rfl
              · have hji' : j.val - 1 ≠ i.val - 1 := by omega
                simp only [hji, hji', ↓reduceIte]
                by_cases hji1 : j.val = i.val + 1
                · have hji1' : j.val - 1 = i.val - 1 + 1 := by omega
                  by_cases hilt : i.val < r + 1
                  · have hilt' : i.val - 1 < r := by omega
                    have hne0 : i.val - 1 ≠ 0 := by omega
                    have hidx1 : (⟨i.val - 1, by omega⟩ : Fin (r + 1)) = (⟨i.val - 1, hilt'⟩ : Fin r).castSucc :=
                      Fin.ext rfl
                    have hidx2 : (⟨i.val, hilt⟩ : Fin (r + 1)) = (⟨i.val - 1, hilt'⟩ : Fin r).succ :=
                      Fin.ext (by simp; omega)
                    have hsub1 : i.val + 1 - 1 = i.val - 1 + 1 := by omega
                    simp only [hji1, hilt, hilt', ↓reduceIte, ↓reduceDIte, Wtilde'',
                      hne0, hidx1, hidx2, hsub1]
                  · have hilt' : ¬ (i.val - 1 < r) := by omega
                    simp [hji1, hilt, hilt']
                · have hji1' : j.val - 1 ≠ i.val - 1 + 1 := by omega
                  simp [hji1, hji1']
    -- Step 4: Verify IH hypotheses for M' and qs'!
    have hqs'_nz : ∀ i : Fin (r + 1), qs' i ≠ 0 := fun i h0 =>
      hqs_nz i.succ (by rw [hqs' i, h0, mul_zero])
    have hqs'_div : ∀ i : Fin r, qs' i.castSucc ∣ qs' i.succ := by
      intro i
      rcases hqs_div i.succ with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      apply mul_left_cancel₀ (hqs_nz 0)
      have h1 : qs 0 * qs' i.succ = qs i.succ.succ := (hqs' i.succ).symm
      have h2 : qs 0 * qs' i.castSucc = qs i.succ.castSucc := (hqs' i.castSucc).symm
      rw [h1, ← mul_assoc, h2]; exact ht
    have hg''_dvd : ∀ i : Fin r, qs' i.castSucc ∣ g'' i := by
      intro i
      rcases hg_dvd i.succ with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      apply mul_left_cancel₀ (hqs_nz 0)
      have h1 : qs 0 * g'' i = g i.succ := (hg' i.succ).symm
      have h2 : qs 0 * qs' i.castSucc = qs i.succ.castSucc := (hqs' i.castSucc).symm
      rw [h1, ← mul_assoc, h2]; exact ht
    have hcop_WD'' : ∀ i : Fin r,
        IsCoprime (∏ ℓ : Fin r, if ℓ.val ≤ i.val then Wtilde'' ℓ else 1) (Dtilde'' i) := by
      intro i
      have h := hcop_WD i.succ
      have hprod_eq : (∏ ℓ : Fin (r + 1), if ℓ.val ≤ i.succ.val then Wtilde ℓ else 1) =
          ∏ ℓ : Fin r, if ℓ.val ≤ i.val then Wtilde'' ℓ else 1 := by
        cases r with
        | zero => exact Fin.elim0 i
        | succ r' =>
          rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
          simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, Wtilde'', ↓reduceDIte, mul_assoc]
          congr 1; congr 1
          refine Finset.prod_congr rfl fun ℓ _ => ?_
          have hne : ℓ.val + 1 ≠ 0 := Nat.succ_ne_zero _
          by_cases hle : ℓ.val + 1 ≤ i.val
          · simp only [Fin.val_succ, Nat.add_le_add_iff_right, hle, ↓reduceIte, hne, ↓reduceDIte]
          · simp only [Fin.val_succ, Nat.add_le_add_iff_right, hle, ↓reduceIte]
      rwa [hprod_eq] at h
    have hcop_qD'' : ∀ i j : Fin r, IsCoprime (qs' i.castSucc) (Dtilde'' j) := by
      intro i j
      have h := hcop_qD i.succ j.succ
      have hcs : i.succ.castSucc = i.castSucc.succ := rfl
      rw [hcs, hqs' i.castSucc] at h
      exact h.of_mul_left_right
    have hM'_det : ∃ u' : R, IsUnit u' ∧ M'.det = u' * ∏ i : Fin (r + 1), qs' i := by
      rcases hM1_eq_M2 with ⟨U₁, V₁, hU₁, hV₁, hEq₁⟩
      have hM2_det : M₂.det = M'.det := by
        rw [hM2_eq, det_blockDiagMat, Matrix.det_one, one_mul]
      have hdet1 : M'.det = U₁.det * V₁.det * M₁.det := by
        rw [← hM2_det, ← hEq₁, Matrix.det_mul, Matrix.det_mul]; ring
      have hM_det_smul : M.det = qs 0 ^ (r + 2) * M₁.det := by
        rw [hM_eq_smul, Matrix.det_smul, Fintype.card_fin]
      have hqs_prod : (∏ i : Fin (r + 2), qs i) = qs 0 ^ (r + 2) * ∏ i : Fin (r + 1), qs' i := by
        rw [Fin.prod_univ_succ]
        have hrest : (∏ i : Fin (r + 1), qs i.succ) = qs 0 ^ (r + 1) * ∏ i : Fin (r + 1), qs' i := by
          simp_rw [hqs', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hrest, pow_succ']; ring
      have hM1_det : M₁.det = u * ∏ i : Fin (r + 1), qs' i := by
        have hpow_nz : qs 0 ^ (r + 2) ≠ 0 := pow_ne_zero _ (hqs_nz 0)
        apply mul_left_cancel₀ hpow_nz
        rw [← hM_det_smul, hdet, hqs_prod]; ring
      refine ⟨U₁.det * V₁.det * u, (hU₁.mul hV₁).mul hu, ?_⟩
      rw [hdet1, hM1_det]; ring
    -- Step 5: Apply IH to M' and lift back to M = qs 0 • M₁ ~ qs 0 • (1 ⊕ M') ~ qs 0 • (1 ⊕ diag qs') = diag qs!
    have hIH := ih F₁'' qs' g'' Dtilde'' Wtilde'' hqs'_nz hqs'_div hg''_dvd hcop_WD'' hcop_qD'' hM'_det
    have hM1_diag : IsMatGLEquiv M₁ (Matrix.diagonal (Fin.cons 1 qs')) := by
      have hbd : IsMatGLEquiv (blockDiagMat (by omega : 1 + (r + 1) = r + 2) (1 : Matrix (Fin 1) (Fin 1) R) M')
          (blockDiagMat (by omega : 1 + (r + 1) = r + 2) (1 : Matrix (Fin 1) (Fin 1) R) (Matrix.diagonal qs')) :=
        isMatGLEquiv_blockDiag (by omega) (isMatGLEquiv_refl 1) hIH
      have hdiag_eq : blockDiagMat (by omega : 1 + (r + 1) = r + 2) (1 : Matrix (Fin 1) (Fin 1) R) (Matrix.diagonal qs') =
          Matrix.diagonal (Fin.cons 1 qs') := by
        ext i j
        simp only [blockDiagMat, Matrix.diagonal_apply]
        by_cases hi0 : i.val = 0
        · have hi_lt : i.val < 1 := by omega
          have hieq : i = 0 := Fin.ext hi0
          by_cases hj0 : j.val = 0
          · have hjeq : j = 0 := Fin.ext hj0
            simp [hieq, hjeq, Matrix.one_apply]
          · have hj_not : ¬ (j.val < 1) := by omega
            have hne : i ≠ j := fun h => hj0 (by rw [← h, hi0])
            simp [hi_lt, hj_not, hne]
        · have hi_not : ¬ (i.val < 1) := by omega
          by_cases hj0 : j.val = 0
          · have hj_lt : j.val < 1 := by omega
            have hne : i ≠ j := fun h => hi0 (by rw [h, hj0])
            simp [hi_not, hj_lt, hne]
          · have hj_not : ¬ (j.val < 1) := by omega
            have hi_lt' : i.val - 1 < r + 1 := by omega
            have hj_lt' : j.val - 1 < r + 1 := by omega
            simp only [hi_not, hj_not, hi_lt', hj_lt', ↓reduceDIte]
            by_cases hij : i = j
            · subst hij
              have hisucc : i = (⟨i.val - 1, hi_lt'⟩ : Fin (r + 1)).succ := Fin.ext (by simp; omega)
              simp only [↓reduceIte]
              conv_rhs => rw [hisucc]
              rw [Fin.cons_succ]
            · have hne : (⟨i.val - 1, hi_lt'⟩ : Fin (r + 1)) ≠ ⟨j.val - 1, hj_lt'⟩ := fun h =>
                hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
              simp [hij, hne]
      rw [hdiag_eq] at hbd
      exact isMatGLEquiv_trans (hM2_eq ▸ hM1_eq_M2) hbd
    rcases hM1_diag with ⟨U_f, V_f, hUf, hVf, hEqf⟩
    refine ⟨U_f, V_f, hUf, hVf, ?_⟩
    change U_f * M * V_f = Matrix.diagonal qs
    rw [hM_eq_smul, Matrix.mul_smul, Matrix.smul_mul, hEqf]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      cases i using Fin.cases with
      | zero => simp
      | succ k => simp [hqs' k]
    · simp [hij]

/-! ### Part 3: Clearing rows `0 .. R` of `derogIB` and `diagPolyMat` equivalence over `K[t, t⁻¹]` -/

/-- Clearing the top `R + 1` superdiagonal unit pivots of `genBidiag c d u` over any `CommRing R`
reduces `genBidiag c d u` to `I_{R+1} ⊕ genBidiag c' d' u'` (preserving the bottom `r + 1` rows
and columns except the `(0, 0)` Schur-complement entry `F₁`). -/
lemma genBidiag_clear_top_units {R : Type*} [CommRing R] {m r : ℕ}
    (c d : Fin (m + r + 1) → R) (u : Fin (m + r) → R)
    (hu_unit : ∀ i : Fin m, IsUnit (u ⟨i.val, by omega⟩)) :
    ∃ F₁ : R,
      IsMatGLEquiv (Companion.genBidiag c d u)
        (blockDiagMat (by omega : m + (r + 1) = m + r + 1) (1 : Matrix (Fin m) (Fin m) R)
          (Companion.genBidiag
            (fun i : Fin (r + 1) => if _ : i.val = 0 then 0 else c ⟨m + i.val, by omega⟩)
            (fun i : Fin (r + 1) => if _ : i.val = 0 then F₁ else d ⟨m + i.val, by omega⟩)
            (fun i : Fin r => u ⟨m + i.val, by omega⟩))) := by
  let M₀ : Matrix (Fin (m + r + 1)) (Fin (m + r + 1)) R := Companion.genBidiag c d u
  -- Induct on t ≤ m: after t steps, rows 0..t-1 have 1 at (i, i+1) and 0 elsewhere;
  -- row t has some f_t at (t, 0), 0 at (t, 1..t), and M₀ t j for j > t;
  -- rows > t equal M₀!
  have hloop : ∀ t : ℕ, t ≤ m →
      ∃ (N : Matrix (Fin (m + r + 1)) (Fin (m + r + 1)) R) (f_t : R),
        IsMatGLEquiv M₀ N ∧
        (∀ i j : Fin (m + r + 1),
          N i j =
            if i.val < t then (if j.val = i.val + 1 then 1 else 0)
            else if i.val = t then
              if j.val = 0 then f_t
              else if j.val ≤ t then 0
              else M₀ i j
            else M₀ i j) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨M₀, d 0, isMatGLEquiv_refl M₀, fun i j => ?_⟩
      simp only [Nat.not_lt_zero, ↓reduceIte]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte]
        by_cases hj0 : j.val = 0
        · simp [M₀, Companion.genBidiag, hi0, hj0]
        · have hnot : ¬ (j.val ≤ 0) := by omega
          simp [hj0, hnot]
      · simp [hi0]
    | succ t iht =>
      intro ht
      rcases iht (by omega) with ⟨N, f_t, hMN, hN⟩
      have htm : t < m := by omega
      rcases hu_unit ⟨t, htm⟩ with ⟨ut, hut⟩
      let row_t : Fin (m + r + 1) := ⟨t, by omega⟩
      let col_t1 : Fin (m + r + 1) := ⟨t + 1, by omega⟩
      let row_t1 : Fin (m + r + 1) := ⟨t + 1, by omega⟩
      let col_0 : Fin (m + r + 1) := ⟨0, by omega⟩
      -- Note N row_t col_t1 = M₀ row_t col_t1 = u ⟨t, _⟩ = ut, and N row_t j = 0 for j > t + 1!
      have hN_pivot : N row_t col_t1 = (ut : R) := by
        rw [hN row_t col_t1]
        have h1 : ¬ (row_t.val < t) := by dsimp [row_t]; omega
        have h2 : row_t.val = t := rfl
        have h3 : col_t1.val ≠ 0 := by dsimp [col_t1]; omega
        have h4 : ¬ (col_t1.val ≤ t) := by dsimp [col_t1]; omega
        simp only [h1, h3, h4, ↓reduceIte, M₀, Companion.genBidiag, row_t, col_t1]
        by_cases ht0 : t = 0
        · have hpos : 0 < m + r := by omega
          have hfin : (⟨0, hpos⟩ : Fin (m + r)) = ⟨t, by omega⟩ := Fin.ext ht0.symm
          simp only [ht0, ↓reduceIte, hpos, ↓reduceDIte, hfin]; exact hut.symm
        · have hlt : t < m + r := by omega
          simp only [ht0, ↓reduceIte, hlt, ↓reduceDIte]; simpa using hut.symm
      have hN_row_t : ∀ j : Fin (m + r + 1),
          N row_t j = if j.val = 0 then f_t else if j.val = t + 1 then (ut : R) else 0 := by
        intro j
        by_cases hj0 : j.val = 0
        · rw [hN row_t j]; simp only [row_t, lt_irrefl, hj0, ↓reduceIte]
        · by_cases hjt1 : j.val = t + 1
          · have hjeq : j = col_t1 := Fin.ext hjt1
            rw [hjeq, hN_pivot]; simp only [col_t1, Nat.succ_ne_zero, ↓reduceIte]
          · rw [hN row_t j]
            simp only [row_t, lt_irrefl, ↓reduceIte, hj0]
            by_cases hjle : j.val ≤ t
            · simp only [hjle, hjt1, ↓reduceIte]
            · simp only [hjle, ↓reduceIte, hjt1, M₀, Companion.genBidiag]
              by_cases ht0 : t = 0
              · have hne1 : j.val ≠ 1 := by omega
                simp only [ht0, hj0, hne1, ↓reduceIte]
              · have hne_t : j.val ≠ t := by omega
                simp only [ht0, hj0, hne_t, ↓reduceIte]
      -- Step 1: scale row_t by ut⁻¹
      let N₁ : Matrix (Fin (m + r + 1)) (Fin (m + r + 1)) R := elemRowScale row_t (↑ut⁻¹ : R) * N
      have hN1_eq : ∀ i j : Fin (m + r + 1),
          N₁ i j = if i.val = t then (if j.val = 0 then (↑ut⁻¹ : R) * f_t else if j.val = t + 1 then 1 else 0)
                   else N i j := by
        intro i j
        dsimp only [N₁]
        rw [elemRowScale_mul_apply]
        by_cases hit : i.val = t
        · have hieq : i = row_t := Fin.ext hit
          rw [hieq, hN_row_t j]
          simp only [row_t, ↓reduceIte]
          by_cases hj0 : j.val = 0
          · simp only [hj0, ↓reduceIte]
          · by_cases hjt1 : j.val = t + 1
            · simp only [hjt1, Nat.succ_ne_zero, ↓reduceIte, Units.inv_mul]
            · simp only [hj0, hjt1, ↓reduceIte, mul_zero]
        · have hine : i ≠ row_t := fun h => hit (congrArg Fin.val h)
          simp only [hit, hine, ↓reduceIte]
      -- Step 2: clear (row_t, 0) via col op: add -(ut⁻¹ * f_t) * col (t + 1) to col 0!
      let c_clr : R := -((↑ut⁻¹ : R) * f_t)
      let N₂ : Matrix (Fin (m + r + 1)) (Fin (m + r + 1)) R :=
        N₁ * elemTransvection col_t1 col_0 c_clr
      have hN1_col_t1 : ∀ i : Fin (m + r + 1),
          N₁ i col_t1 = if i.val = t then 1 else if i.val = t + 1 then d row_t1 else 0 := by
        intro i
        rw [hN1_eq i col_t1]
        by_cases hit : i.val = t
        · simp only [hit, col_t1, Nat.succ_ne_zero, ↓reduceIte]
        · simp only [hit, ↓reduceIte, hN i col_t1]
          by_cases hilt : i.val < t
          · have hne : t + 1 ≠ i.val + 1 := by omega
            have hne1 : i.val ≠ t + 1 := by omega
            simp only [hilt, col_t1, hne, hne1, ↓reduceIte]
          · simp only [hilt, ↓reduceIte, M₀, Companion.genBidiag, col_t1]
            have hi0 : i.val ≠ 0 := by omega
            have hne0 : t + 1 ≠ 0 := by omega
            by_cases hit1 : i.val = t + 1
            · have hieq : i = row_t1 := Fin.ext hit1
              simp only [hne0, ↓reduceIte, hieq, row_t1, Fin.val_mk]
            · have hne_eq : t + 1 ≠ i.val := fun h => hit1 h.symm
              have hne_s : t + 1 ≠ i.val + 1 := by omega
              simp only [hi0, hne0, hit1, hne_eq, hne_s, ↓reduceIte]
      -- Step 3: clear (row_t1, col_t1) = d row_t1 via row op: add (-d row_t1) * row_t to row_t1!
      let N₃ : Matrix (Fin (m + r + 1)) (Fin (m + r + 1)) R :=
        elemTransvection row_t1 row_t (-d row_t1) * N₂
      have hN_to_N3 : IsMatGLEquiv N N₃ :=
        isMatGLEquiv_trans (isMatGLEquiv_mul_left _ N (elemRowScale_det_unit row_t (Units.isUnit ut⁻¹)))
          (isMatGLEquiv_trans (isMatGLEquiv_mul_right N₁ _ (elemTransvection_det_unit
            (by intro h; have := congrArg Fin.val h; dsimp [col_t1, col_0] at this; omega) c_clr))
            (isMatGLEquiv_mul_left _ N₂ (elemTransvection_det_unit
              (by intro h; have := congrArg Fin.val h; dsimp [row_t1, row_t] at this; omega) _)))
      -- Compute N₂ explicitly before N₃
      have hN2_eq : ∀ i j : Fin (m + r + 1),
          N₂ i j = if j.val = 0 then N₁ i col_0 + N₁ i col_t1 * c_clr else N₁ i j := by
        intro i j
        dsimp only [N₂]
        rw [mul_elemTransvection_apply]
        by_cases hj0 : j.val = 0
        · have hjeq : j = col_0 := Fin.ext hj0; subst hjeq; simp [col_0]
        · have hjne : j ≠ col_0 := fun h => hj0 (congrArg Fin.val h); simp only [hj0, hjne, ↓reduceIte]
      have hrow_t_N2 : ∀ k : Fin (m + r + 1),
          N₂ row_t k = if k.val = t + 1 then 1 else 0 := by
        intro k
        rw [hN2_eq row_t k]
        by_cases hk0 : k.val = 0
        · rw [hN1_eq row_t col_0, hN1_col_t1 row_t]
          simp only [hk0, row_t, col_0, ↓reduceIte, one_mul, show (0 : ℕ) ≠ t + 1 by omega]
          dsimp only [c_clr]; ring
        · simp only [hk0, ↓reduceIte, hN1_eq row_t k, row_t]
      let f_next : R := c row_t1 + d row_t1 * c_clr
      refine ⟨N₃, f_next, isMatGLEquiv_trans hMN hN_to_N3, fun i j => ?_⟩
      dsimp only [N₃]
      rw [elemTransvection_mul_apply]
      by_cases hi_lt : i.val < t + 1
      · by_cases hi_t : i.val = t
        · have hieq : i = row_t := Fin.ext hi_t
          have hne : i ≠ row_t1 := fun h => by have := congrArg Fin.val h; dsimp [row_t1] at this; omega
          simp only [hi_lt, hne, ↓reduceIte]
          rw [hieq]; exact hrow_t_N2 j
        · have hi_lt' : i.val < t := by omega
          have hne : i ≠ row_t1 := fun h => by have := congrArg Fin.val h; dsimp [row_t1] at this; omega
          simp only [hi_lt, hne, ↓reduceIte, hN2_eq i j]
          by_cases hj0 : j.val = 0
          · rw [hN1_eq i col_0, hN1_col_t1 i, hN i col_0]
            have hne1 : i.val ≠ t + 1 := by omega
            have h0ne : (0 : ℕ) ≠ i.val + 1 := by omega
            simp only [hj0, hi_t, hi_lt', hne1, col_0, h0ne, ↓reduceIte, zero_mul, add_zero]
          · rw [hN1_eq i j, hN i j]
            simp only [hj0, hi_t, hi_lt', ↓reduceIte]
      · simp only [hi_lt, ↓reduceIte]
        by_cases hi_t1 : i.val = t + 1
        · have hieq : i = row_t1 := Fin.ext hi_t1
          simp only [hieq, ↓reduceIte, hrow_t_N2 j, hN2_eq row_t1 j]
          by_cases hj0 : j.val = 0
          · simp only [hj0, ↓reduceIte, show (0 : ℕ) ≠ t + 1 by omega, mul_zero, add_zero]
            rw [hN1_eq row_t1 col_0, hN1_col_t1 row_t1, hN row_t1 col_0]
            have h1 : ¬ (row_t1.val < t) := by dsimp [row_t1]; omega
            have h2 : row_t1.val ≠ t := by dsimp [row_t1]; omega
            have h3 : row_t1.val ≠ 0 := by dsimp [row_t1]; omega
            simp only [h1, h2, h3, row_t1, col_0, ↓reduceIte, M₀, Companion.genBidiag, f_next]
          · simp only [hj0, ↓reduceIte]
            by_cases hjle : j.val ≤ t + 1
            · simp only [hjle, ↓reduceIte]
              by_cases hjt1 : j.val = t + 1
              · have hjeq : j = col_t1 := Fin.ext hjt1
                rw [hjeq, hN1_col_t1 row_t1]
                have h2 : row_t1.val ≠ t := by dsimp [row_t1]; omega
                simp only [h2, row_t1, col_t1, ↓reduceIte]; ring
              · rw [hN1_eq row_t1 j, hN row_t1 j]
                have h1 : ¬ (row_t1.val < t) := by dsimp [row_t1]; omega
                have h2 : row_t1.val ≠ t := by dsimp [row_t1]; omega
                have h3 : row_t1.val ≠ 0 := by dsimp [row_t1]; omega
                have h4 : j.val ≠ row_t1.val := by dsimp [row_t1]; omega
                have h5 : j.val ≠ row_t1.val + 1 := by dsimp [row_t1]; omega
                simp only [h1, h2, h3, h4, h5, hj0, row_t1, ↓reduceIte, M₀, Companion.genBidiag, mul_zero, add_zero]
            · have hjt1 : j.val ≠ t + 1 := by omega
              rw [hN1_eq row_t1 j, hN row_t1 j]
              have h1 : ¬ (row_t1.val < t) := by dsimp [row_t1]; omega
              have h2 : row_t1.val ≠ t := by dsimp [row_t1]; omega
              simp only [hjle, hjt1, h1, h2, row_t1, ↓reduceIte, mul_zero, add_zero]
        · have hine : i ≠ row_t1 := fun h => hi_t1 (congrArg Fin.val h)
          have h1 : ¬ (i.val < t) := by omega
          have h2 : i.val ≠ t := by omega
          simp only [hi_t1, hine, ↓reduceIte, hN2_eq i j]
          by_cases hj0 : j.val = 0
          · rw [hN1_eq i col_0, hN1_col_t1 i, hN i col_0]
            simp only [hj0, h1, h2, hi_t1, ↓reduceIte, zero_mul, add_zero]
            have hjeq : j = col_0 := Fin.ext hj0; rw [hjeq]
          · rw [hN1_eq i j, hN i j]
            simp only [hj0, h1, h2, ↓reduceIte]
  -- Apply hloop at t = m, then cyclically shift columns 0..m (moving col 0 to col m)!
  rcases hloop m le_rfl with ⟨N, f_m, hMN, hN⟩
  let τcyc : Equiv.Perm (Fin (m + r + 1)) :=
    { toFun := fun j =>
        if h1 : j.val < m then ⟨j.val + 1, by omega⟩
        else if h2 : j.val = m then ⟨0, by omega⟩
        else j
      invFun := fun j =>
        if h1 : j.val = 0 then ⟨m, by omega⟩
        else if h2 : j.val ≤ m then ⟨j.val - 1, by omega⟩
        else j
      left_inv := fun j => by
        by_cases h1 : j.val < m
        · have hne0 : j.val + 1 ≠ 0 := by omega
          have hle : j.val + 1 ≤ m := by omega
          ext; simp [h1, hle]
        · by_cases h2 : j.val = m
          · ext; simp [h2]
          · have hne0 : j.val ≠ 0 := by omega
            have hnotle : ¬ (j.val ≤ m) := by omega
            ext; simp [h1, h2, hne0, hnotle]
      right_inv := fun j => by
        by_cases h1 : j.val = 0
        · have hnotlt : ¬ (m < m) := lt_irrefl m
          ext; simp [h1]
        · by_cases h2 : j.val ≤ m
          · have hlt : j.val - 1 < m := by omega
            ext; simp [h1, h2, hlt]; omega
          · have hnotlt : ¬ (j.val < m) := by omega
            have hnem : j.val ≠ m := by omega
            ext; simp [h1, h2, hnotlt, hnem] }
  refine ⟨f_m, isMatGLEquiv_trans hMN ?_⟩
  have hsub_eq : N.submatrix (Equiv.refl _) τcyc =
      blockDiagMat (by omega : m + (r + 1) = m + r + 1) (1 : Matrix (Fin m) (Fin m) R)
        (Companion.genBidiag
          (fun i : Fin (r + 1) => if h : i.val = 0 then 0 else c ⟨m + i.val, by omega⟩)
          (fun i : Fin (r + 1) => if h : i.val = 0 then f_m else d ⟨m + i.val, by omega⟩)
          (fun i : Fin r => u ⟨m + i.val, by omega⟩)) := by
    ext i j
    simp only [Matrix.submatrix_apply, Equiv.refl_apply, hN, blockDiagMat]
    by_cases him : i.val < m
    · simp only [him, ↓reduceIte, ↓reduceDIte]
      by_cases hjm : j.val < m
      · have hτ : (τcyc j).val = j.val + 1 := by simp [τcyc, hjm]
        simp only [hjm, ↓reduceDIte, hτ, Matrix.one_apply]
        by_cases hij : j.val = i.val
        · have heq : (⟨i.val, him⟩ : Fin m) = ⟨j.val, hjm⟩ := Fin.ext hij.symm
          simp only [hij, heq, ↓reduceIte]
        · have hne : (⟨i.val, him⟩ : Fin m) ≠ ⟨j.val, hjm⟩ := fun h => hij (congrArg Fin.val h).symm
          have hne1 : j.val + 1 ≠ i.val + 1 := by omega
          simp only [hne, hne1, ↓reduceIte]
      · simp only [hjm, ↓reduceDIte]
        have hne1 : (τcyc j).val ≠ i.val + 1 := by
          by_cases hjm' : j.val = m
          · simp [τcyc, hjm']
          · simp only [τcyc, Equiv.coe_fn_mk, hjm, hjm', ↓reduceDIte]; omega
        simp [hne1]
    · simp only [him, ↓reduceIte, ↓reduceDIte]
      by_cases hjm : j.val < m
      · simp only [hjm]
        have hτ : (τcyc j).val = j.val + 1 := by simp [τcyc, hjm]
        by_cases him' : i.val = m
        · have hne0 : (τcyc j).val ≠ 0 := by omega
          have hle : (τcyc j).val ≤ m := by omega
          simp [him', hne0, hle]
        · simp only [him', ↓reduceIte, M₀, Companion.genBidiag]
          have hi0 : i.val ≠ 0 := by omega
          have hne0 : (τcyc j).val ≠ 0 := by omega
          have hne_i : (τcyc j).val ≠ i.val := by omega
          have hne_i1 : (τcyc j).val ≠ i.val + 1 := by omega
          simp [hi0, hne0, hne_i, hne_i1]
      · have hi' : i.val - m < r + 1 := by omega
        have hj' : j.val - m < r + 1 := by omega
        simp only [hjm, hi', hj', ↓reduceDIte]
        by_cases him' : i.val = m
        · have hisub : i.val - m = 0 := by omega
          simp only [him', ↓reduceIte, Companion.genBidiag]
          by_cases hjm' : j.val = m
          · have hjsub : j.val - m = 0 := by omega
            have hτ : (τcyc j).val = 0 := by simp [τcyc, hjm']
            simp [hjsub, hτ]
          · have hjsub : j.val - m ≠ 0 := by omega
            have hτ : τcyc j = j := by simp [τcyc, hjm, hjm']
            have hne0 : j.val ≠ 0 := by omega
            have hnotle : ¬ (j.val ≤ m) := by omega
            rw [hτ]
            simp only [hne0, hnotle, ↓reduceIte, hjsub, M₀, Companion.genBidiag]
            by_cases hj1 : j.val - m = 1
            · have hj_eq : j.val = m + 1 := by omega
              have hrpos : 0 < r := by omega
              simp only [hj1, ↓reduceIte, hrpos, ↓reduceDIte]
              by_cases hm0 : m = 0
              · have h1 : j.val = 1 := by omega
                have hpos : 0 < 0 + r := by omega
                have hfin : (⟨0, hpos⟩ : Fin (0 + r)) = ⟨0 + 0, by omega⟩ := Fin.ext rfl
                subst hm0
                simp only [him', h1, hpos, ↓reduceIte, ↓reduceDIte, hfin]
              · have hlt : m < m + r := by omega
                have hne_m : m + 1 ≠ m := by omega
                have hfin : (⟨m, hlt⟩ : Fin (m + r)) = ⟨m + 0, by omega⟩ := Fin.ext rfl
                simp only [him', hm0, hj_eq, hne_m, hlt, Nat.sub_self, ↓reduceIte, ↓reduceDIte, hfin]
            · have hne_m : j.val ≠ m := by omega
              have hne_m1 : j.val ≠ m + 1 := by omega
              by_cases hm0 : m = 0
              · have hne1 : j.val ≠ 1 := by omega
                simp [him', hm0, hne1]
              · simp [him', hm0, hj1, hne_m, hne_m1]
        · -- i.val > m: compare M₀ i (τcyc j) with genBidiag (i - m) (j - m)
          have hisub : i.val - m ≠ 0 := by omega
          have hi0 : i.val ≠ 0 := by omega
          simp only [him', ↓reduceIte, M₀, Companion.genBidiag, hi0, hisub]
          by_cases hjm' : j.val = m
          · have hjsub : j.val - m = 0 := by omega
            have hτ : (τcyc j).val = 0 := by simp [τcyc, hjm']
            have hfin : (⟨m + (i.val - m), by omega⟩ : Fin (m + r + 1)) = i := Fin.ext (by dsimp; omega)
            simp [hjsub, hτ, hfin]
          · have hjsub : j.val - m ≠ 0 := by omega
            have hτ : τcyc j = j := by simp [τcyc, hjm, hjm']
            have hj0 : j.val ≠ 0 := by omega
            rw [hτ]
            simp only [hj0, hjsub, ↓reduceIte]
            by_cases hji : j.val = i.val
            · have hji' : j.val - m = i.val - m := by omega
              have hfin : (⟨m + (i.val - m), by omega⟩ : Fin (m + r + 1)) = i := Fin.ext (by dsimp; omega)
              simp [hji, hfin]
            · have hji' : j.val - m ≠ i.val - m := by omega
              simp only [hji, hji', ↓reduceIte]
              by_cases hji1 : j.val = i.val + 1
              · have hji1' : j.val - m = i.val - m + 1 := by omega
                by_cases hilt : i.val < m + r
                · have hilt' : i.val - m < r := by omega
                  have hsub1 : i.val + 1 - m = i.val - m + 1 := by omega
                  have hfin : (⟨m + (i.val - m), by omega⟩ : Fin (m + r)) = ⟨i.val, hilt⟩ :=
                    Fin.ext (by dsimp; omega)
                  simp only [hji1, hilt, hilt', hsub1, ↓reduceIte, ↓reduceDIte, hfin]
                · have hilt' : ¬ (i.val - m < r) := by omega
                  simp [hji1, hilt, hilt']
              · have hji1' : j.val - m ≠ i.val - m + 1 := by omega
                simp [hji1, hji1']
  rw [← hsub_eq]
  exact isMatGLEquiv_submatrix_perm N (Equiv.refl _) τcyc

/-- **Main SNF Theorem for `derogIB` (Step 4a–4b of Theorem 2):**
Over `LaurentPolynomial K`, `derogIB L ks ws a vs d0 vstar (X * qs * hU) Ds` is
`GL_{R + r_derog + 2}(K[t, t⁻¹])`-equivalent to `diagPolyMat (toLaurent ∘ qs)`. -/
theorem derogIB_laurent_glEquiv_diagPolyMat
    {K : Subfield ℝ} {R r_derog : ℕ} (L : ℕ)
    (ks : Fin R → ℕ) (ws : Fin R → K)
    (a : Polynomial K) (vs : Fin R → Polynomial K) (d0 : Polynomial K)
    (vstar : Fin (r_derog + 1) → Polynomial K)
    (qs : Fin (r_derog + 1) → Polynomial K)
    (hU hD Dhat_polys Ds : Fin r_derog → Polynomial K)
    (hqs_nz : ∀ i : Fin (r_derog + 1), qs i ≠ 0)
    (hqs_div : ∀ i : Fin r_derog, qs i.castSucc ∣ qs i.succ)
    (hD_fac : ∀ i : Fin r_derog, 1 - Ds i = qs i.castSucc * hD i * Dhat_polys i)
    (hvstar_dvd : ∀ i : Fin r_derog, qs i.castSucc ∣ vstar i.succ)
    (hcop_hU_hD : ∀ i j : Fin r_derog, IsCoprime (hU i) (hD j))
    (hcop_hU_Dhat : ∀ i j : Fin r_derog, IsCoprime (hU i) (Dhat_polys j))
    (hcop_q_hD : ∀ i j : Fin r_derog, IsCoprime (qs i.castSucc) (hD j))
    (hcop_q_Dhat : ∀ i j : Fin r_derog, IsCoprime (qs i.castSucc) (Dhat_polys j))
    (hdet : (derogIB L ks ws a vs d0 vstar (fun i => Polynomial.X * qs i.castSucc * hU i) Ds).det =
      ∏ i : Fin (r_derog + 1), qs i) :
    IsMatGLEquiv
      ((derogIB L ks ws a vs d0 vstar (fun i => Polynomial.X * qs i.castSucc * hU i) Ds).map
        (Polynomial.toLaurentAlg (R := K)).toRingHom)
      (diagPolyMat (k := R + r_derog + 2) (s := r_derog + 1)
        (fun i => (Polynomial.toLaurentAlg (R := K)).toRingHom (qs i))) := by
  let φ : Polynomial K →+* LaurentPolynomial K := (Polynomial.toLaurentAlg (R := K)).toRingHom
  let Us : Fin r_derog → Polynomial K := fun i => Polynomial.X * qs i.castSucc * hU i
  -- Express (derogIB ...).map φ as Companion.genBidiag over LaurentPolynomial K!
  let cL : Fin ((R + 1) + r_derog + 1) → LaurentPolynomial K := fun i =>
    if hi0 : i.val = 0 then 0
    else if hiR : i.val ≤ R then φ (-(Polynomial.X * vs ⟨i.val - 1, by omega⟩))
    else if hiR1 : i.val = R + 1 then φ (-(Polynomial.X * vstar 0))
    else φ (-(Polynomial.X * vstar ⟨i.val - (R + 2) + 1, by omega⟩))
  let dL : Fin ((R + 1) + r_derog + 1) → LaurentPolynomial K := fun i =>
    if hi0 : i.val = 0 then φ (1 - a)
    else if hiR : i.val ≤ R then φ (1 - Polynomial.C (ws ⟨i.val - 1, by omega⟩) * Polynomial.X ^ (ks ⟨i.val - 1, by omega⟩))
    else if hiR1 : i.val = R + 1 then φ (1 - d0)
    else φ (1 - Ds ⟨i.val - (R + 2), by omega⟩)
  let uL : Fin ((R + 1) + r_derog) → LaurentPolynomial K := fun i =>
    if hi0 : i.val = 0 then φ (-Polynomial.X ^ (L - 1))
    else if hiR : i.val ≤ R then φ (-Polynomial.X ^ (ks ⟨i.val - 1, by omega⟩))
    else φ (-(Us ⟨i.val - (R + 1), by omega⟩))
  have hmap_eq : (derogIB L ks ws a vs d0 vstar Us Ds).map φ =
      (Companion.genBidiag cL dL uL).reindex (finCongr (by omega)) (finCongr (by omega)) := by
    rw [derogIB_eq_genBidiag]
    funext i j
    simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm,
      finCongr_apply, Fin.val_cast, Companion.genBidiag]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      by_cases hj0 : j.val = 0
      · simp [hj0, dL]
      · by_cases hj1 : j.val = 1
        · by_cases hpos : 0 < R + r_derog + 1
          · have hpos' : 0 < (R + 1) + r_derog := by omega
            simp [hj1, hpos, hpos', uL]
          · omega
        · simp [hj0, hj1]
    · simp only [hi0, ↓reduceIte]
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte, cL, hi0, Fin.val_cast, ↓reduceDIte]
        by_cases hiR : i.val ≤ R
        · simp only [hiR, ↓reduceDIte]
        · by_cases hiR1 : i.val = R + 1
          · have hnotR : ¬ (R + 1 ≤ R) := by omega
            simp only [hiR1, hnotR, ↓reduceDIte]
          · simp only [hiR, hiR1, ↓reduceDIte]
      · by_cases hji : j.val = i.val
        · simp only [hji, ↓reduceIte, dL, hi0, Fin.val_cast, ↓reduceDIte]
          by_cases hiR : i.val ≤ R
          · simp only [hiR, ↓reduceDIte]
          · by_cases hiR1 : i.val = R + 1
            · have hnotR : ¬ (R + 1 ≤ R) := by omega
              simp only [hiR1, hnotR, ↓reduceDIte]
            · simp only [hiR, hiR1, ↓reduceDIte]
        · by_cases hji1 : j.val = i.val + 1
          · by_cases hilt : i.val < R + r_derog + 1
            · have hilt' : i.val < (R + 1) + r_derog := by omega
              simp only [hji1, hilt, hilt', ↓reduceIte, ↓reduceDIte, uL, hi0]
              by_cases hiR : i.val ≤ R
              · simp [hiR]
              · simp [hiR]
            · have hilt' : ¬ (i.val < (R + 1) + r_derog) := by omega
              simp [hji1, hilt, hilt']
          · simp [hj0, hji, hji1]
  -- Every top R + 1 superdiagonal entry uL i is -T^e, a unit in LaurentPolynomial K!
  have hT_unit : ∀ e : ℕ, IsUnit (φ (-Polynomial.X ^ e)) := by
    intro e
    have h1 : φ (-Polynomial.X ^ e) = -(LaurentPolynomial.T (e : ℤ)) := by
      dsimp only [φ]
      rw [map_neg, map_pow]
      change -(Polynomial.toLaurent (Polynomial.X : Polynomial K) ^ e) = _
      rw [Polynomial.toLaurent_X, LaurentPolynomial.T_pow]
      simp
    rw [h1]
    exact (LaurentPolynomial.isUnit_T (e : ℤ)).neg
  have hu_unit : ∀ i : Fin (R + 1), IsUnit (uL ⟨i.val, by omega⟩) := by
    intro i
    dsimp only [uL]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte]; exact hT_unit (L - 1)
    · have hiR : i.val ≤ R := by omega
      simp only [hi0, hiR, ↓reduceDIte]; exact hT_unit (ks ⟨i.val - 1, by omega⟩)
  -- Clear top R + 1 units via genBidiag_clear_top_units!
  rcases genBidiag_clear_top_units cL dL uL hu_unit with ⟨F₁, hclear⟩
  -- Build the bottom (r_derog + 1) × (r_derog + 1) matrix in genBidiag_sl2_snf_equiv form!
  let qsL : Fin (r_derog + 1) → LaurentPolynomial K := fun i => φ (qs i)
  let gL : Fin r_derog → LaurentPolynomial K := fun i => φ (-(Polynomial.X * vstar i.succ))
  let DtildeL : Fin r_derog → LaurentPolynomial K := fun i => φ (hD i * Dhat_polys i)
  let WtildeL : Fin r_derog → LaurentPolynomial K := fun i => φ (-(Polynomial.X * hU i))
  have hbot_eq :
      Companion.genBidiag
        (fun i : Fin (r_derog + 1) => if h : i.val = 0 then 0 else cL ⟨R + 1 + i.val, by omega⟩)
        (fun i : Fin (r_derog + 1) => if h : i.val = 0 then F₁ else dL ⟨R + 1 + i.val, by omega⟩)
        (fun i : Fin r_derog => uL ⟨R + 1 + i.val, by omega⟩) =
      Companion.genBidiag
        (fun i : Fin (r_derog + 1) => if h : i.val = 0 then 0 else gL ⟨i.val - 1, by omega⟩)
        (fun i : Fin (r_derog + 1) => if h : i.val = 0 then F₁ else qsL ⟨i.val - 1, by omega⟩ * DtildeL ⟨i.val - 1, by omega⟩)
        (fun i : Fin r_derog => qsL i.castSucc * WtildeL i) := by
    congr 1
    · funext i; by_cases hi0 : i.val = 0
      · simp [hi0]
      · have h1 : R + 1 + i.val ≠ 0 := by omega
        have h2 : ¬ (R + 1 + i.val ≤ R) := by omega
        have h3 : R + 1 + i.val ≠ R + 1 := by omega
        have hidx : (⟨R + 1 + i.val - (R + 2) + 1, by omega⟩ : Fin (r_derog + 1)) =
            (⟨i.val - 1, by omega⟩ : Fin r_derog).succ := Fin.ext (by simp; omega)
        simp only [hi0, ↓reduceDIte, cL, h1, h2, h3, gL, hidx]
    · funext i; by_cases hi0 : i.val = 0
      · simp [hi0]
      · have h1 : R + 1 + i.val ≠ 0 := by omega
        have h2 : ¬ (R + 1 + i.val ≤ R) := by omega
        have h3 : R + 1 + i.val ≠ R + 1 := by omega
        have hidx : (⟨R + 1 + i.val - (R + 2), by omega⟩ : Fin r_derog) = ⟨i.val - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [hi0, ↓reduceDIte, dL, h1, h2, h3, hidx, qsL, DtildeL]
        rw [← map_mul, hD_fac ⟨i.val - 1, by omega⟩, mul_assoc]
        rfl
    · funext i
      have h1 : R + 1 + i.val ≠ 0 := by omega
      have h2 : ¬ (R + 1 + i.val ≤ R) := by omega
      simp only [uL, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, Us, qsL, WtildeL]
      rw [← map_mul]; congr 1; ring
  -- Verify all hypotheses of genBidiag_sl2_snf_equiv!
  have hφ_inj : Function.Injective φ := Polynomial.toLaurent_injective
  have hqsL_nz : ∀ i : Fin (r_derog + 1), qsL i ≠ 0 := fun i h =>
    hqs_nz i (hφ_inj (by simpa [qsL] using h))
  have hqsL_div : ∀ i : Fin r_derog, qsL i.castSucc ∣ qsL i.succ := fun i =>
    map_dvd φ (hqs_div i)
  have hgL_dvd : ∀ i : Fin r_derog, qsL i.castSucc ∣ gL i := fun i => by
    rcases hvstar_dvd i with ⟨t, ht⟩
    refine ⟨φ (-(Polynomial.X * t)), ?_⟩
    dsimp only [gL, qsL]; rw [← map_mul, ht]; congr 1; ring
  have hcop_map : ∀ {p₁ p₂ : Polynomial K}, IsCoprime p₁ p₂ → IsCoprime (φ p₁) (φ p₂) := by
    intro p₁ p₂ ⟨u₁, u₂, huv⟩
    refine ⟨φ u₁, φ u₂, ?_⟩
    have hm := congrArg φ huv
    simpa [map_add, map_mul, map_one] using hm
  have hcop_WDL : ∀ i : Fin r_derog,
      IsCoprime (∏ ℓ : Fin r_derog, if ℓ.val ≤ i.val then WtildeL ℓ else 1) (DtildeL i) := by
    intro i
    apply IsCoprime.prod_left
    intro ℓ _
    by_cases hℓ : ℓ.val ≤ i.val
    · simp only [hℓ, ↓reduceIte, WtildeL, DtildeL]
      have hW_eq : φ (-(Polynomial.X * hU ℓ)) = (φ (-Polynomial.X ^ 1)) * φ (hU ℓ) := by
        rw [← map_mul]; congr 1; ring
      rw [hW_eq]
      apply IsCoprime.mul_left
      · rcases hT_unit 1 with ⟨u, hu⟩
        exact ⟨(↑u⁻¹ : LaurentPolynomial K), 0, by rw [← hu]; simp⟩
      · exact hcop_map ((hcop_hU_hD ℓ i).mul_right (hcop_hU_Dhat ℓ i))
    · simp only [hℓ, ↓reduceIte]; exact isCoprime_one_left
  have hcop_qDL : ∀ i j : Fin r_derog, IsCoprime (qsL i.castSucc) (DtildeL j) := fun i j =>
    hcop_map ((hcop_q_hD i j).mul_right (hcop_q_Dhat i j))
  have hbot_det : ∃ u : LaurentPolynomial K, IsUnit u ∧
      (Companion.genBidiag
        (fun i : Fin (r_derog + 1) => if h : i.val = 0 then 0 else gL ⟨i.val - 1, by omega⟩)
        (fun i : Fin (r_derog + 1) => if h : i.val = 0 then F₁ else qsL ⟨i.val - 1, by omega⟩ * DtildeL ⟨i.val - 1, by omega⟩)
        (fun i : Fin r_derog => qsL i.castSucc * WtildeL i)).det = u * ∏ i : Fin (r_derog + 1), qsL i := by
    rcases hclear with ⟨U₁, V₁, hU₁, hV₁, hEq₁⟩
    rw [hbot_eq] at hEq₁
    have hdet_lhs : (Companion.genBidiag cL dL uL).det = ∏ i : Fin (r_derog + 1), qsL i := by
      have h1 : ((derogIB L ks ws a vs d0 vstar Us Ds).map φ).det = (Companion.genBidiag cL dL uL).det := by
        rw [hmap_eq, Matrix.det_reindex_self]
      have h2 : ((derogIB L ks ws a vs d0 vstar Us Ds).map φ).det =
          φ (derogIB L ks ws a vs d0 vstar Us Ds).det := (RingHom.map_det φ _).symm
      rw [← h1, h2, hdet, map_prod]
    have hdet_rhs := congrArg Matrix.det hEq₁
    rw [Matrix.det_mul, Matrix.det_mul, det_blockDiagMat, Matrix.det_one, one_mul, hdet_lhs] at hdet_rhs
    refine ⟨U₁.det * V₁.det, hU₁.mul hV₁, ?_⟩
    rw [← hdet_rhs]; ring
  have hsnf := genBidiag_sl2_snf_equiv r_derog F₁ qsL gL DtildeL WtildeL hqsL_nz hqsL_div hgL_dvd hcop_WDL hcop_qDL hbot_det
  -- Combine hclear + hsnf + reindex!
  have hbd_eq : IsMatGLEquiv (Companion.genBidiag cL dL uL)
      (blockDiagMat (by omega : (R + 1) + (r_derog + 1) = (R + 1) + r_derog + 1)
        (1 : Matrix (Fin (R + 1)) (Fin (R + 1)) (LaurentPolynomial K))
        (Matrix.diagonal qsL)) :=
    isMatGLEquiv_trans (hbot_eq ▸ hclear)
      (isMatGLEquiv_blockDiag (by omega) (isMatGLEquiv_refl 1) hsnf)
  rcases hbd_eq with ⟨U, V, hU, hV, hEq⟩
  let e : Fin ((R + 1) + r_derog + 1) ≃ Fin (R + r_derog + 2) := finCongr (by omega)
  refine ⟨U.reindex e e, V.reindex e e, ?_, ?_, ?_⟩
  · rw [Matrix.det_reindex_self]; exact hU
  · rw [Matrix.det_reindex_self]; exact hV
  · rw [hmap_eq]
    have hmul : U.reindex e e * (Companion.genBidiag cL dL uL).reindex e e * V.reindex e e =
        (U * Companion.genBidiag cL dL uL * V).reindex e e := by
      simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [hmul, hEq]
    funext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, blockDiagMat, diagPolyMat,
      Matrix.diagonal_apply, e, finCongr_symm, finCongr_apply, Fin.val_cast]
    by_cases hij : i = j
    · subst hij
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      by_cases hi : i.val < R + 1
      · have hnot : ¬ (R + r_derog + 2 - (r_derog + 1) ≤ i.val) := by omega
        simp only [hi, hnot, ↓reduceDIte, ↓reduceIte, Matrix.one_apply]
      · have hge : R + r_derog + 2 - (r_derog + 1) ≤ i.val := by omega
        have hlt1 : i.val - (R + 1) < r_derog + 1 := by omega
        have hlt2 : i.val - (R + r_derog + 2 - (r_derog + 1)) < r_derog + 1 := by omega
        have hidx : (⟨i.val - (R + 1), hlt1⟩ : Fin (r_derog + 1)) =
            ⟨i.val - (R + r_derog + 2 - (r_derog + 1)), hlt2⟩ := Fin.ext (by dsimp; omega)
        simp only [hi, hge, hlt1, hlt2, ↓reduceDIte, ↓reduceIte, qsL, hidx]
        rfl
    · simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte]
      by_cases hi : i.val < R + 1 <;> by_cases hj : j.val < R + 1
      · have hne : (⟨i.val, hi⟩ : Fin (R + 1)) ≠ ⟨j.val, hj⟩ := fun h =>
          hij (Fin.ext (by have := congrArg Fin.val h; exact this))
        simp [hi, hj, hne]
      · simp [hi, hj]
      · simp [hi, hj]
      · have hlt1 : i.val - (R + 1) < r_derog + 1 := by omega
        have hlt2 : j.val - (R + 1) < r_derog + 1 := by omega
        have hne : (⟨i.val - (R + 1), hlt1⟩ : Fin (r_derog + 1)) ≠ ⟨j.val - (R + 1), hlt2⟩ := fun h =>
          hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        simp [hi, hj, hlt1, hlt2, hne]

end BoyleHandelmanGSC.Proofs

