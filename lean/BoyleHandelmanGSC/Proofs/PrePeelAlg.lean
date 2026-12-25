/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
public import BoyleHandelmanGSC.Defs.Construction
public import BoyleHandelmanGSC.Companion.PerronFrobenius
public import BoyleHandelmanGSC.Proofs.PrePeelCore
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

namespace BoyleHandelmanGSC.PrePeel

open BoyleHandelmanGSC
open BoyleHandelmanGSC.Companion

/-! ### Part 1: Basic `MatrixSimilar`, `blockDiagMat`, and `Subfield`/`Subring` bridges -/

/-- Ring equivalence between `K : Subfield ℝ` and its underlying subring `K.toSubring`. -/
@[expose] def subfieldEquivSubring (K : Subfield ℝ) : K ≃+* K.toSubring where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] lemma subfieldEquivSubring_coe (K : Subfield ℝ) (x : K) :
    ((subfieldEquivSubring K x : K.toSubring) : ℝ) = (x : ℝ) := by rfl

lemma sim_refl {α : Type*} [CommRing α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) :
    MatrixSimilar A A :=
  ⟨1, by simp, by simp⟩

lemma sim_symm {α : Type*} [CommRing α] {n : ℕ} {A B : Matrix (Fin n) (Fin n) α}
    (h : MatrixSimilar A B) : MatrixSimilar B A := by
  rcases h with ⟨P, hP, hAP⟩
  let Pinv : Matrix (Fin n) (Fin n) α := (↑(hP.unit⁻¹) : α) • P.adjugate
  have hL : Pinv * P = 1 := by
    simp only [Pinv, Matrix.smul_mul, Matrix.adjugate_mul]
    ext i j; simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one]; exact Units.inv_mul hP.unit
    · simp
  have hR : P * Pinv = 1 := by
    simp only [Pinv, Matrix.mul_smul, Matrix.mul_adjugate]
    ext i j; simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one]; exact Units.inv_mul hP.unit
    · simp
  refine ⟨Pinv, isUnit_iff_exists_inv.mpr ⟨P.det, by rw [← Matrix.det_mul, hL, Matrix.det_one]⟩, ?_⟩
  calc B * Pinv = (1 * B) * Pinv := by rw [Matrix.one_mul]
    _ = (Pinv * P * B) * Pinv := by rw [hL]
    _ = Pinv * (P * B) * Pinv := by simp [Matrix.mul_assoc]
    _ = Pinv * (A * P) * Pinv := by rw [← hAP]
    _ = Pinv * A * (P * Pinv) := by simp [Matrix.mul_assoc]
    _ = Pinv * A := by rw [hR, Matrix.mul_one]

lemma sim_trans {α : Type*} [CommRing α] {n : ℕ} {A B C : Matrix (Fin n) (Fin n) α}
    (h1 : MatrixSimilar A B) (h2 : MatrixSimilar B C) : MatrixSimilar A C := by
  rcases h1 with ⟨P, hP, hAP⟩
  rcases h2 with ⟨Q, hQ, hBQ⟩
  refine ⟨P * Q, by rw [Matrix.det_mul]; exact hP.mul hQ, ?_⟩
  calc A * (P * Q) = (A * P) * Q := (Matrix.mul_assoc _ _ _).symm
    _ = (P * B) * Q := by rw [hAP]
    _ = P * (B * Q) := Matrix.mul_assoc _ _ _
    _ = P * (Q * C) := by rw [hBQ]
    _ = (P * Q) * C := (Matrix.mul_assoc _ _ _).symm

lemma sim_reindex_perm {α : Type*} [CommRing α] {n : ℕ}
    (e : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) α) :
    MatrixSimilar (A.reindex e e) A := by
  let P : Matrix (Fin n) (Fin n) α := fun i j => if e.symm i = j then 1 else 0
  let Q : Matrix (Fin n) (Fin n) α := fun i j => if e i = j then 1 else 0
  have hPQ : P * Q = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · by_cases hij : i = j
      · subst hij; simp [P, Q]
      · simp [P, Q, hij]
    · intro k _ hk; simp [P, Ne.symm hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  refine ⟨P, isUnit_iff_exists_inv.mpr ⟨Q.det, by rw [← Matrix.det_mul, hPQ, Matrix.det_one]⟩, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (e j), Finset.sum_eq_single (e.symm i)]
  · simp [P, Matrix.reindex_apply, Matrix.submatrix_apply]
  · intro k _ hk; simp [P, Ne.symm hk]
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro k _ hk; have : e.symm k ≠ j := fun h => hk (by rw [← h, Equiv.apply_symm_apply])
    simp [P, this]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma sim_charpoly {F : Type*} [Field F] {n : ℕ} {A B : Matrix (Fin n) (Fin n) F}
    (h : MatrixSimilar A B) : A.charpoly = B.charpoly := by
  rcases h with ⟨P, hP, hAP⟩
  have hA : A = P * B * P⁻¹ := by
    calc A = (A * P) * P⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP, Matrix.mul_one]
      _ = P * B * P⁻¹ := by rw [hAP]
  rw [hA]
  have h2 := Matrix.charpoly_mul_comm (P * B) P⁻¹
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul P hP, Matrix.one_mul] at h2
  simpa [Matrix.mul_assoc] using h2

lemma sim_det {α : Type*} [CommRing α] {n : ℕ} {A B : Matrix (Fin n) (Fin n) α}
    (h : MatrixSimilar A B) : A.det = B.det := by
  rcases h with ⟨P, hP, hAP⟩
  have h1 := congrArg Matrix.det hAP
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm P.det B.det] at h1
  exact hP.mul_right_cancel h1

lemma blockDiagMat_eq_reindex_fromBlocks {α : Type*} [Zero α] {a b n : ℕ} (h : a + b = n)
    (A : Matrix (Fin a) (Fin a) α) (B : Matrix (Fin b) (Fin b) α) :
    blockDiagMat h A B =
      (Matrix.fromBlocks A 0 0 B).reindex (finSumFinEquiv.trans (finCongr h))
        (finSumFinEquiv.trans (finCongr h)) := by
  let e := finSumFinEquiv.trans (finCongr h)
  ext i j
  simp only [blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  by_cases hi : i.val < a <;> by_cases hj : j.val < a
  · have hei : e.symm i = Sum.inl ⟨i.val, hi⟩ := by
      apply e.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [e]
    have hej : e.symm j = Sum.inl ⟨j.val, hj⟩ := by
      apply e.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [e]
    change (if hi : i.val < a then if hj : j.val < a then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else _) =
      Matrix.fromBlocks A 0 0 B (e.symm i) (e.symm j)
    rw [hei, hej]; simp [hi, hj]
  · have hei : e.symm i = Sum.inl ⟨i.val, hi⟩ := by
      apply e.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [e]
    have hej : e.symm j = Sum.inr ⟨j.val - a, by omega⟩ := by
      apply e.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [e, finSumFinEquiv_apply_right]; omega
    change (if hi : i.val < a then if hj : j.val < a then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else _) =
      Matrix.fromBlocks A 0 0 B (e.symm i) (e.symm j)
    rw [hei, hej]; simp [hi, hj]
  · have hei : e.symm i = Sum.inr ⟨i.val - a, by omega⟩ := by
      apply e.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [e, finSumFinEquiv_apply_right]; omega
    have hej : e.symm j = Sum.inl ⟨j.val, hj⟩ := by
      apply e.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [e]
    change (if hi : i.val < a then _ else if j.val < a then 0 else _) =
      Matrix.fromBlocks A 0 0 B (e.symm i) (e.symm j)
    rw [hei, hej]; simp [hi, hj]
  · have hi' : i.val - a < b := by omega
    have hj' : j.val - a < b := by omega
    have hei : e.symm i = Sum.inr ⟨i.val - a, hi'⟩ := by
      apply e.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [e, finSumFinEquiv_apply_right]; omega
    have hej : e.symm j = Sum.inr ⟨j.val - a, hj'⟩ := by
      apply e.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [e, finSumFinEquiv_apply_right]; omega
    change (if hi : i.val < a then _ else if j.val < a then 0 else if hi' : i.val - a < b then if hj' : j.val - a < b then B ⟨i.val - a, hi'⟩ ⟨j.val - a, hj'⟩ else 0 else 0) =
      Matrix.fromBlocks A 0 0 B (e.symm i) (e.symm j)
    rw [hei, hej]; simp [hi, hj, hi', hj']

private lemma reindex_mul_self {α : Type*} [Semiring α] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (M N : Matrix ι ι α) :
    M.reindex e e * N.reindex e e = (M * N).reindex e e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun t => M (e.symm i) t * N t (e.symm j))

lemma blockDiagMat_mul {α : Type*} [Semiring α] {a b n : ℕ} (h : a + b = n)
    (A₁ A₂ : Matrix (Fin a) (Fin a) α) (B₁ B₂ : Matrix (Fin b) (Fin b) α) :
    blockDiagMat h A₁ B₁ * blockDiagMat h A₂ B₂ = blockDiagMat h (A₁ * A₂) (B₁ * B₂) := by
  rw [blockDiagMat_eq_reindex_fromBlocks, blockDiagMat_eq_reindex_fromBlocks,
    blockDiagMat_eq_reindex_fromBlocks, reindex_mul_self]
  congr 1
  simp [Matrix.fromBlocks_multiply]

lemma blockDiagMat_one {α : Type*} [Semiring α] {a b n : ℕ} (h : a + b = n) :
    blockDiagMat h (1 : Matrix (Fin a) (Fin a) α) (1 : Matrix (Fin b) (Fin b) α) = 1 := by
  rw [blockDiagMat_eq_reindex_fromBlocks, Matrix.fromBlocks_one]
  ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

lemma blockDiagMat_pow {α : Type*} [Semiring α] {a b n : ℕ} (h : a + b = n)
    (A : Matrix (Fin a) (Fin a) α) (B : Matrix (Fin b) (Fin b) α) (m : ℕ) :
    (blockDiagMat h A B) ^ m = blockDiagMat h (A ^ m) (B ^ m) := by
  induction m with
  | zero => simp [blockDiagMat_one]
  | succ m ih => rw [pow_succ, pow_succ, pow_succ, ih, blockDiagMat_mul]

lemma blockDiagMat_det {α : Type*} [CommRing α] {a b n : ℕ} (h : a + b = n)
    (A : Matrix (Fin a) (Fin a) α) (B : Matrix (Fin b) (Fin b) α) :
    (blockDiagMat h A B).det = A.det * B.det := by
  rw [blockDiagMat_eq_reindex_fromBlocks, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]

lemma blockDiagMat_charpoly {F : Type*} [Field F] {a b n : ℕ} (h : a + b = n)
    (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F) :
    (blockDiagMat h A B).charpoly = A.charpoly * B.charpoly := by
  rw [blockDiagMat_eq_reindex_fromBlocks, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]

lemma blockDiagMat_sim {α : Type*} [CommRing α] {a b n : ℕ} (h : a + b = n)
    {A₁ A₂ : Matrix (Fin a) (Fin a) α} {B₁ B₂ : Matrix (Fin b) (Fin b) α}
    (hA : MatrixSimilar A₁ A₂) (hB : MatrixSimilar B₁ B₂) :
    MatrixSimilar (blockDiagMat h A₁ B₁) (blockDiagMat h A₂ B₂) := by
  rcases hA with ⟨P, hP, hAP⟩
  rcases hB with ⟨Q, hQ, hBQ⟩
  refine ⟨blockDiagMat h P Q, by rw [blockDiagMat_det]; exact hP.mul hQ, ?_⟩
  rw [blockDiagMat_mul, blockDiagMat_mul, hAP, hBQ]

lemma blockDiagMat_comm {α : Type*} [CommRing α] {a b n : ℕ} (h₁ : a + b = n) (h₂ : b + a = n)
    (A : Matrix (Fin a) (Fin a) α) (B : Matrix (Fin b) (Fin b) α) :
    MatrixSimilar (blockDiagMat h₁ A B) (blockDiagMat h₂ B A) := by
  let e₁ := finSumFinEquiv.trans (finCongr h₁)
  let e₂ := finSumFinEquiv.trans (finCongr h₂)
  let σ : Equiv.Perm (Fin n) := (e₂.symm.trans (Equiv.sumComm (Fin b) (Fin a))).trans e₁
  have heq : blockDiagMat h₁ A B = (blockDiagMat h₂ B A).reindex σ σ := by
    rw [blockDiagMat_eq_reindex_fromBlocks h₁, blockDiagMat_eq_reindex_fromBlocks h₂]
    ext i j
    have hsym : ∀ x : Fin n, e₂.symm (σ.symm x) = Equiv.sumComm (Fin a) (Fin b) (e₁.symm x) := fun x => by
      simp [σ]
    change Matrix.fromBlocks A 0 0 B (e₁.symm i) (e₁.symm j) =
      Matrix.fromBlocks B 0 0 A (e₂.symm (σ.symm i)) (e₂.symm (σ.symm j))
    rw [hsym i, hsym j]
    cases e₁.symm i <;> cases e₁.symm j <;> simp
  rw [heq]; exact sim_reindex_perm σ _

lemma blockDiagMat_assoc {α : Type*} [CommRing α] {a b c ab bc n : ℕ}
    (hab : a + b = ab) (h1 : ab + c = n) (hbc : b + c = bc) (h2 : a + bc = n)
    (A : Matrix (Fin a) (Fin a) α) (B : Matrix (Fin b) (Fin b) α) (C : Matrix (Fin c) (Fin c) α) :
    MatrixSimilar (blockDiagMat h1 (blockDiagMat hab A B) C)
      (blockDiagMat h2 A (blockDiagMat hbc B C)) := by
  have heq : blockDiagMat h1 (blockDiagMat hab A B) C = blockDiagMat h2 A (blockDiagMat hbc B C) := by
    refine Matrix.ext fun i j => ?_
    simp only [blockDiagMat]
    by_cases hia : i.val < a
    · by_cases hja : j.val < a
      · have hiab : i.val < ab := by omega
        have hjab : j.val < ab := by omega
        simp [hia, hja, hiab, hjab]
      · have hiab : i.val < ab := by omega
        by_cases hjab : j.val < ab <;> simp [hia, hja, hiab, hjab]
    · by_cases hja : j.val < a
      · have hjab : j.val < ab := by omega
        by_cases hiab : i.val < ab <;> simp [hia, hja, hiab, hjab]
      · have hibc : i.val - a < bc := by omega
        have hjbc : j.val - a < bc := by omega
        by_cases hiab : i.val < ab <;> by_cases hjab : j.val < ab
        · have hib : i.val - a < b := by omega
          have hjb : j.val - a < b := by omega
          simp [hia, hja, hiab, hjab, hibc, hjbc, hib, hjb]
        · have hib : i.val - a < b := by omega
          have hjb : ¬ j.val - a < b := by omega
          simp [hia, hja, hiab, hjab, hibc, hjbc, hib, hjb]
        · have hib : ¬ i.val - a < b := by omega
          have hjb : j.val - a < b := by omega
          simp [hia, hja, hiab, hjab, hibc, hjbc, hib, hjb]
        · have hib : ¬ i.val - a < b := by omega
          have hjb : ¬ j.val - a < b := by omega
          have hi3 : i.val - ab < c := by omega
          have hj3 : j.val - ab < c := by omega
          have hi4 : i.val - a - b < c := by omega
          have hj4 : j.val - a - b < c := by omega
          simp only [hia, hja, hiab, hjab, hibc, hjbc, hib, hjb, hi3, hj3, hi4, hj4, ↓reduceDIte, ↓reduceIte]
          congr 1 <;> (apply Fin.ext; dsimp only; omega)
  rw [heq]; exact sim_refl _

lemma isNonsingularPart_self {K : Subfield ℝ} {k : ℕ} (B : Matrix (Fin k) (Fin k) K)
    (hdet : IsUnit B.det) : IsNonsingularPart B B := by
  refine ⟨hdet, 0, Nat.add_zero k, 0, by ext i; exact Fin.elim0 i, ?_⟩
  have heq : B = blockDiagMat (Nat.add_zero k) B (0 : Matrix (Fin 0) (Fin 0) K) := by
    refine Matrix.ext fun i j => ?_; simp [blockDiagMat, i.isLt, j.isLt]
  rw [← heq]; exact sim_refl B

lemma isNonsingularPart_of_sim_right {K : Subfield ℝ} {k D : ℕ}
    {B_ns : Matrix (Fin k) (Fin k) K} {A A' : Matrix (Fin D) (Fin D) K}
    (h : IsNonsingularPart B_ns A) (hsim : MatrixSimilar A' A) :
    IsNonsingularPart B_ns A' := by
  rcases h with ⟨hdet, r, hr, N, hN, hAsim⟩
  exact ⟨hdet, r, hr, N, hN, sim_trans hsim hAsim⟩

lemma isNonsingularPart_of_sim_left {K : Subfield ℝ} {k D : ℕ}
    {B_ns B_ns' : Matrix (Fin k) (Fin k) K} {A : Matrix (Fin D) (Fin D) K}
    (h : IsNonsingularPart B_ns A) (hsim : MatrixSimilar B_ns B_ns') :
    IsNonsingularPart B_ns' A := by
  rcases h with ⟨hdet, r, hr, N, hN, hAsim⟩
  have hdet' : B_ns'.det = B_ns.det := (@sim_det K _ k B_ns B_ns' hsim).symm
  exact ⟨by rw [hdet']; exact hdet, r, hr, N, hN,
    sim_trans hAsim (blockDiagMat_sim hr hsim (sim_refl N))⟩

lemma isNonsingularPart_blockDiag_of_both {K : Subfield ℝ} {k₁ k₂ D₁ D₂ k D : ℕ}
    (hk : k₁ + k₂ = k) (hD : D₁ + D₂ = D)
    {B₁ : Matrix (Fin k₁) (Fin k₁) K} {B₂ : Matrix (Fin k₂) (Fin k₂) K}
    {A₁ : Matrix (Fin D₁) (Fin D₁) K} {A₂ : Matrix (Fin D₂) (Fin D₂) K}
    (h1 : IsNonsingularPart B₁ A₁) (h2 : IsNonsingularPart B₂ A₂) :
    IsNonsingularPart (blockDiagMat hk B₁ B₂) (blockDiagMat hD A₁ A₂) := by
  rcases h1 with ⟨hd1, r₁, hr1, N₁, hN1, hsim1⟩
  rcases h2 with ⟨hd2, r₂, hr2, N₂, hN2, hsim2⟩
  refine ⟨by rw [blockDiagMat_det]; exact hd1.mul hd2, r₁ + r₂, by omega,
    blockDiagMat (rfl : r₁ + r₂ = r₁ + r₂) N₁ N₂, ?_, ?_⟩
  · rw [blockDiagMat_pow]
    have h1' : N₁ ^ (r₁ + r₂) = 0 := by rw [pow_add, hN1, zero_mul]
    have h2' : N₂ ^ (r₁ + r₂) = 0 := by rw [add_comm, pow_add, hN2, zero_mul]
    rw [h1', h2']
    ext i j; simp [blockDiagMat]
  · -- Rearrange (B₁ ⊕ N₁) ⊕ (B₂ ⊕ N₂) ~ (B₁ ⊕ B₂) ⊕ (N₁ ⊕ N₂) via explicit permutation
    have hstep1 := blockDiagMat_sim hD hsim1 hsim2
    have hrearr : MatrixSimilar
        (blockDiagMat hD (blockDiagMat hr1 B₁ N₁) (blockDiagMat hr2 B₂ N₂))
        (blockDiagMat (by omega : k + (r₁ + r₂) = D) (blockDiagMat hk B₁ B₂)
          (blockDiagMat (rfl : r₁ + r₂ = r₁ + r₂) N₁ N₂)) := by
      -- (B₁ ⊕ N₁) ⊕ (B₂ ⊕ N₂) ~ B₁ ⊕ (N₁ ⊕ (B₂ ⊕ N₂)) ~ B₁ ⊕ ((N₁ ⊕ B₂) ⊕ N₂)
      -- ~ B₁ ⊕ ((B₂ ⊕ N₁) ⊕ N₂) ~ B₁ ⊕ (B₂ ⊕ (N₁ ⊕ N₂)) ~ (B₁ ⊕ B₂) ⊕ (N₁ ⊕ N₂)
      have s1 := blockDiagMat_assoc hr1 hD (rfl : r₁ + D₂ = r₁ + D₂) (by omega) B₁ N₁ (blockDiagMat hr2 B₂ N₂)
      have s2 := blockDiagMat_sim (by omega : k₁ + (r₁ + D₂) = D) (sim_refl B₁)
        (sim_symm (blockDiagMat_assoc (rfl : r₁ + k₂ = r₁ + k₂) (by omega : r₁ + k₂ + r₂ = r₁ + D₂)
          hr2 (rfl : r₁ + D₂ = r₁ + D₂) N₁ B₂ N₂))
      have s3 := blockDiagMat_sim (by omega : k₁ + (r₁ + D₂) = D) (sim_refl B₁)
        (blockDiagMat_sim (by omega : r₁ + k₂ + r₂ = r₁ + D₂)
          (blockDiagMat_comm (rfl : r₁ + k₂ = r₁ + k₂) (by omega : k₂ + r₁ = r₁ + k₂) N₁ B₂) (sim_refl N₂))
      have s4 := blockDiagMat_sim (by omega : k₁ + (r₁ + D₂) = D) (sim_refl B₁)
        (blockDiagMat_assoc (by omega : k₂ + r₁ = r₁ + k₂) (by omega : r₁ + k₂ + r₂ = r₁ + D₂)
          (rfl : r₁ + r₂ = r₁ + r₂) (by omega : k₂ + (r₁ + r₂) = r₁ + D₂) B₂ N₁ N₂)
      have s5 := sim_symm (blockDiagMat_assoc hk (by omega : k + (r₁ + r₂) = D)
        (by omega : k₂ + (r₁ + r₂) = r₁ + D₂) (by omega : k₁ + (r₁ + D₂) = D)
        B₁ B₂ (blockDiagMat (rfl : r₁ + r₂ = r₁ + r₂) N₁ N₂))
      exact sim_trans s1 (sim_trans s2 (sim_trans s3 (sim_trans s4 s5)))
    exact sim_trans hstep1 hrearr

/-! ### Part 2: Fitting decomposition & nilpotent index over a field `K` -/

lemma nilpotent_pow_dim_eq_zero {F : Type*} [Field F] {r : ℕ}
    (N : Matrix (Fin r) (Fin r) F) (m : ℕ) (hm : N ^ m = 0) : N ^ r = 0 := by
  let f : (Fin r → F) →ₗ[F] (Fin r → F) := N.mulVecLin
  have hpow_lin : ∀ t : ℕ, (f ^ t : (Fin r → F) →ₗ[F] (Fin r → F)) = (N ^ t).mulVecLin := fun t => by
    induction t with
    | zero => ext v i; simp [f]
    | succ t ih => rw [pow_succ, pow_succ, ih]; ext v i; simp [f, Module.End.mul_apply]
  -- If ker(f^t) = ker(f^{t+1}) then ker(f^t) = ker(f^s) for all s ≥ t.
  have hstab : ∀ t : ℕ, LinearMap.ker (f ^ t) = LinearMap.ker (f ^ (t + 1)) →
      ∀ s : ℕ, t ≤ s → LinearMap.ker (f ^ t) = LinearMap.ker (f ^ s) := by
    intro t ht s hs
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
    induction d with
    | zero => simp
    | succ d ih =>
      apply le_antisymm
      · intro v hv
        rw [LinearMap.mem_ker] at hv ⊢
        rw [← Nat.add_assoc, pow_succ', Module.End.mul_apply]
        have htd : (f ^ (t + d)) v = 0 := by
          have : v ∈ LinearMap.ker (f ^ (t + d)) := ih (by omega) ▸ hv
          exact LinearMap.mem_ker.mp this
        rw [htd, map_zero]
      · intro v hv
        rw [LinearMap.mem_ker] at hv
        have h1 : f v ∈ LinearMap.ker (f ^ (t + d)) := by
          rw [LinearMap.mem_ker]
          have : (f ^ (t + d + 1)) v = (f ^ (t + d)) (f v) := by
            rw [pow_succ, Module.End.mul_apply]
          rw [← this]; exact hv
        rw [← ih (by omega)] at h1
        have h2 : v ∈ LinearMap.ker (f ^ (t + 1)) := by
          rw [LinearMap.mem_ker, pow_succ, Module.End.mul_apply]
          exact LinearMap.mem_ker.mp h1
        rwa [← ht] at h2
  have hmono : ∀ t : ℕ, LinearMap.ker (f ^ t) ≤ LinearMap.ker (f ^ (t + 1)) := by
    intro t v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [pow_succ', Module.End.mul_apply, hv, map_zero]
  -- By finrank ≤ r, there exists t ≤ r with ker(f^t) = ker(f^{t+1}).
  have hex : ∃ t : ℕ, t ≤ r ∧ LinearMap.ker (f ^ t) = LinearMap.ker (f ^ (t + 1)) := by
    by_contra h
    push Not at h
    have hstrict : ∀ t : ℕ, t ≤ r + 1 → t ≤ Module.finrank F (LinearMap.ker (f ^ t)) := by
      intro t
      induction t with
      | zero => intro _; exact Nat.zero_le _
      | succ t ih =>
        intro ht
        have hlt : LinearMap.ker (f ^ t) < LinearMap.ker (f ^ (t + 1)) :=
          lt_of_le_of_ne (hmono t) (h t (by omega))
        have hfin := Submodule.finrank_lt_finrank_of_lt hlt
        have := ih (by omega)
        omega
    have hge := hstrict (r + 1) le_rfl
    have hle : Module.finrank F (LinearMap.ker (f ^ (r + 1))) ≤ r := by
      simpa using Submodule.finrank_le (LinearMap.ker (f ^ (r + 1)))
    omega
  rcases hex with ⟨t, htr, hteq⟩
  have htop : LinearMap.ker (f ^ t) = ⊤ := by
    have hmax := hstab t hteq (max t m) (le_max_left _ _)
    rw [hmax, eq_top_iff]
    intro v _
    rw [LinearMap.mem_ker, hpow_lin]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right t m)
    rw [hd, pow_add, hm, zero_mul, Matrix.mulVecLin_apply, Matrix.zero_mulVec]
  have hker_r : LinearMap.ker (f ^ r) = ⊤ := by
    rw [← hstab t hteq r htr]; exact htop
  ext i j
  have hv : (f ^ r) (Pi.single j 1) = 0 := by
    have : Pi.single j (1 : F) ∈ LinearMap.ker (f ^ r) := hker_r.symm ▸ Submodule.mem_top
    exact LinearMap.mem_ker.mp this
  rw [hpow_lin] at hv
  have hvi := congrFun hv i
  simpa [Matrix.mulVec_single] using hvi

/-- Fitting decomposition over any subfield `K ⊆ ℝ`: every matrix `A ∈ M_D(K)` has a
nonsingular part `A_ns ∈ M_k(K)` with `IsNonsingularPart A_ns A`. -/
theorem exists_isNonsingularPart {K : Subfield ℝ} {D : ℕ} (A : Matrix (Fin D) (Fin D) K) :
    ∃ (k : ℕ) (A_ns : Matrix (Fin k) (Fin k) K), IsNonsingularPart A_ns A := by
  let f : (Fin D → K) →ₗ[K] (Fin D → K) := A.mulVecLin
  have hmono_ker : ∀ t : ℕ, LinearMap.ker (f ^ t) ≤ LinearMap.ker (f ^ (t + 1)) := by
    intro t v hv; rw [LinearMap.mem_ker] at hv ⊢; rw [pow_succ', Module.End.mul_apply, hv, map_zero]
  have hstab : ∀ t : ℕ, LinearMap.ker (f ^ t) = LinearMap.ker (f ^ (t + 1)) →
      ∀ s : ℕ, t ≤ s → LinearMap.ker (f ^ t) = LinearMap.ker (f ^ s) := by
    intro t ht s hs
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
    induction d with
    | zero => simp
    | succ d ih =>
      apply le_antisymm
      · intro v hv; rw [LinearMap.mem_ker] at hv ⊢
        have htd : (f ^ (t + d)) v = 0 := LinearMap.mem_ker.mp (ih (by omega) ▸ hv)
        rw [← Nat.add_assoc, pow_succ', Module.End.mul_apply, htd, map_zero]
      · intro v hv; rw [LinearMap.mem_ker] at hv
        have h1 : f v ∈ LinearMap.ker (f ^ (t + d)) := by
          rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ]; exact hv
        rw [← ih (by omega)] at h1
        have h2 : v ∈ LinearMap.ker (f ^ (t + 1)) := by
          rw [LinearMap.mem_ker, pow_succ, Module.End.mul_apply]; exact LinearMap.mem_ker.mp h1
        rwa [← ht] at h2
  have hex : ∃ t : ℕ, t ≤ D ∧ LinearMap.ker (f ^ t) = LinearMap.ker (f ^ (t + 1)) := by
    by_contra h; push Not at h
    have hstrict : ∀ t : ℕ, t ≤ D + 1 → t ≤ Module.finrank K (LinearMap.ker (f ^ t)) := by
      intro t; induction t with
      | zero => intro _; exact Nat.zero_le _
      | succ t ih =>
        intro ht
        have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hmono_ker t) (h t (by omega)))
        have := ih (by omega); omega
    have hge := hstrict (D + 1) le_rfl
    have hle : Module.finrank K (LinearMap.ker (f ^ (D + 1))) ≤ D := by
      simpa using Submodule.finrank_le (LinearMap.ker (f ^ (D + 1)))
    omega
  rcases hex with ⟨t, htD, hteq⟩
  have hker_2D : LinearMap.ker (f ^ D) = LinearMap.ker (f ^ (D + D)) := by
    rw [← hstab t hteq D htD, ← hstab t hteq (D + D) (by omega)]
  let S_im : Submodule K (Fin D → K) := LinearMap.range (f ^ D)
  let S_ker : Submodule K (Fin D → K) := LinearMap.ker (f ^ D)
  have hdisj : Disjoint S_im S_ker := by
    rw [Submodule.disjoint_def]
    rintro v ⟨w, rfl⟩ hv
    have hw : w ∈ LinearMap.ker (f ^ (D + D)) := by
      rw [LinearMap.mem_ker, pow_add, Module.End.mul_apply]; exact LinearMap.mem_ker.mp hv
    rw [← hker_2D, LinearMap.mem_ker] at hw
    exact hw
  have hrank : Module.finrank K S_im + Module.finrank K S_ker = D := by
    have h := LinearMap.finrank_range_add_finrank_ker (f ^ D)
    simpa [S_im, S_ker] using h
  have hcompl : IsCompl S_im S_ker := by
    refine ⟨hdisj, ?_⟩
    rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S_im S_ker
    have hinf : Module.finrank K (S_im ⊓ S_ker : Submodule K (Fin D → K)) = 0 := by
      rw [hdisj.eq_bot]; simp
    rw [hinf, add_zero] at hsum
    simpa [hrank] using hsum
  have hinv_im : ∀ x ∈ S_im, f x ∈ S_im := by
    rintro _ ⟨w, rfl⟩; refine ⟨f w, ?_⟩
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]
  have hinv_ker : ∀ x ∈ S_ker, f x ∈ S_ker := by
    intro x hx; rw [LinearMap.mem_ker] at hx ⊢
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hx, map_zero]
  set k := Module.finrank K S_im
  set r := Module.finrank K S_ker
  let b1 : Module.Basis (Fin k) K S_im := Module.finBasis K S_im
  let b2 : Module.Basis (Fin r) K S_ker := Module.finBasis K S_ker
  let eCompl : (S_im × S_ker) ≃ₗ[K] (Fin D → K) := Submodule.prodEquivOfIsCompl S_im S_ker hcompl
  let bSum : Module.Basis (Fin k ⊕ Fin r) K (Fin D → K) := (b1.prod b2).map eCompl
  let eIdx : (Fin k ⊕ Fin r) ≃ Fin D := finSumFinEquiv.trans (finCongr hrank)
  let b : Module.Basis (Fin D) K (Fin D → K) := bSum.reindex eIdx
  -- Matrix P whose columns are b j; A * P = P * (B_ns ⊕ N)
  let f1 : S_im →ₗ[K] S_im := f.restrict hinv_im
  let f2 : S_ker →ₗ[K] S_ker := f.restrict hinv_ker
  let A_ns : Matrix (Fin k) (Fin k) K := LinearMap.toMatrix b1 b1 f1
  let N : Matrix (Fin r) (Fin r) K := LinearMap.toMatrix b2 b2 f2
  let P : Matrix (Fin D) (Fin D) K := fun i j => b j i
  have hP_unit : IsUnit P.det := by
    have hP_eq : P = (Pi.basisFun K (Fin D)).toMatrix b := by
      ext i j; simp [P, Module.Basis.toMatrix_apply]
    let Q := b.toMatrix (Pi.basisFun K (Fin D))
    have hPQ : P * Q = 1 := by rw [hP_eq]; exact Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun K (Fin D)) b
    exact isUnit_iff_exists_inv.mpr ⟨Q.det, by rw [← Matrix.det_mul, hPQ, Matrix.det_one]⟩
  have hAP : A * P = P * blockDiagMat hrank A_ns N := by
    refine Matrix.ext fun i j => ?_
    have hLHS : (A * P) i j = f (b j) i := by
      rw [Matrix.mul_apply]; rfl
    rw [hLHS]
    have hbSum_inl : ∀ a : Fin k, bSum (Sum.inl a) = (b1 a : Fin D → K) := fun a => by
      have hp : (b1.prod b2) (Sum.inl a) = (b1 a, 0) :=
        Prod.ext (Module.Basis.prod_apply_inl_fst b1 b2 a) (Module.Basis.prod_apply_inl_snd b1 b2 a)
      change eCompl ((b1.prod b2) (Sum.inl a)) = _
      rw [hp]
      change (S_im.subtype.coprod S_ker.subtype) (b1 a, 0) = (b1 a : Fin D → K)
      simp
    have hbSum_inr : ∀ c : Fin r, bSum (Sum.inr c) = (b2 c : Fin D → K) := fun c => by
      have hp : (b1.prod b2) (Sum.inr c) = (0, b2 c) :=
        Prod.ext (Module.Basis.prod_apply_inr_fst b1 b2 c) (Module.Basis.prod_apply_inr_snd b1 b2 c)
      change eCompl ((b1.prod b2) (Sum.inr c)) = _
      rw [hp]
      change (S_im.subtype.coprod S_ker.subtype) (0, b2 c) = (b2 c : Fin D → K)
      simp
    have hbj : ∀ z : Fin k ⊕ Fin r,
        (f (bSum z)) i = ∑ s : Fin k ⊕ Fin r,
          (bSum s i) * (Matrix.fromBlocks A_ns 0 0 N s z) := by
      rintro (a | c)
      · have hf1 : f (bSum (Sum.inl a)) = (f1 (b1 a) : Fin D → K) := by rw [hbSum_inl]; rfl
        rw [hf1, ← b1.sum_repr (f1 (b1 a)), Submodule.coe_sum, Finset.sum_apply, Fintype.sum_sum_type]
        have hright0 : ∑ s : Fin r, bSum (Sum.inr s) i * Matrix.fromBlocks A_ns 0 0 N (Sum.inr s) (Sum.inl a) = 0 := by
          simp
        rw [hright0, add_zero]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hbSum_inl, Matrix.fromBlocks_apply₁₁]
        simp only [A_ns, LinearMap.toMatrix_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
        exact mul_comm _ _
      · have hf2 : f (bSum (Sum.inr c)) = (f2 (b2 c) : Fin D → K) := by rw [hbSum_inr]; rfl
        rw [hf2, ← b2.sum_repr (f2 (b2 c)), Submodule.coe_sum, Finset.sum_apply, Fintype.sum_sum_type]
        have hleft0 : ∑ s : Fin k, bSum (Sum.inl s) i * Matrix.fromBlocks A_ns 0 0 N (Sum.inl s) (Sum.inr c) = 0 := by
          simp
        rw [hleft0, zero_add]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hbSum_inr, Matrix.fromBlocks_apply₂₂]
        simp only [N, LinearMap.toMatrix_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
        exact mul_comm _ _
    have hbj' := hbj (eIdx.symm j)
    have hb_eq : b j = bSum (eIdx.symm j) := by simp only [b, Module.Basis.reindex_apply]
    rw [hb_eq, hbj', blockDiagMat_eq_reindex_fromBlocks hrank, Matrix.mul_apply, ← Equiv.sum_comp eIdx.symm]
    refine Finset.sum_congr rfl fun s _ => ?_
    change bSum (eIdx.symm s) i * Matrix.fromBlocks A_ns 0 0 N (eIdx.symm s) (eIdx.symm j) =
      b s i * Matrix.fromBlocks A_ns 0 0 N (eIdx.symm s) (eIdx.symm j)
    simp only [b, Module.Basis.reindex_apply]
  -- A_ns is nonsingular because f1 is injective on S_im
  have hf1_inj : Function.Injective f1 := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨v, hv⟩ hfv
    apply Subtype.ext
    have h0 : f v = 0 := congrArg Subtype.val hfv
    have hvker : v ∈ S_ker := by
      rw [LinearMap.mem_ker]
      cases D with
      | zero => exact Subsingleton.elim v 0 ▸ rfl
      | succ d => rw [pow_succ, Module.End.mul_apply, h0, map_zero]
    exact Submodule.disjoint_def.mp hdisj v hv hvker
  have hAns_unit : IsUnit A_ns.det := by
    have hf1_bij : Function.Bijective f1 := ⟨hf1_inj, LinearMap.injective_iff_surjective.mp hf1_inj⟩
    let g1 : S_im →ₗ[K] S_im := (LinearEquiv.ofBijective f1 hf1_bij).symm.toLinearMap
    let B_inv : Matrix (Fin k) (Fin k) K := LinearMap.toMatrix b1 b1 g1
    have hmul : A_ns * B_inv = 1 := by
      rw [← LinearMap.toMatrix_comp b1 b1 b1]
      have hcomp : f1.comp g1 = LinearMap.id := by
        apply LinearMap.ext; intro x
        exact (LinearEquiv.ofBijective f1 hf1_bij).apply_symm_apply x
      rw [hcomp, LinearMap.toMatrix_id]
    exact isUnit_iff_exists_inv.mpr ⟨B_inv.det, by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
  -- N is nilpotent: N ^ D = 0, hence N ^ r = 0!
  have hND : N ^ D = 0 := by
    have hpow : ∀ m : ℕ, N ^ m = LinearMap.toMatrix b2 b2 (f2 ^ m) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_succ, ih, ← LinearMap.toMatrix_comp b2 b2 b2]; rfl
    have hf2D : f2 ^ D = 0 := by
      apply LinearMap.ext; rintro ⟨v, hv⟩
      have hpow_sub : ∀ m : ℕ, ((f2 ^ m) ⟨v, hv⟩ : Fin D → K) = (f ^ m) v := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]; exact congrArg f ih
      apply Subtype.ext
      rw [hpow_sub D]; exact LinearMap.mem_ker.mp hv
    rw [hpow D, hf2D, map_zero]
  have hNr : N ^ r = 0 := nilpotent_pow_dim_eq_zero N D hND
  exact ⟨k, A_ns, hAns_unit, r, hrank, N, hNr, ⟨P, hP_unit, hAP⟩⟩

lemma isNonsingularPart_charpoly {K : Subfield ℝ} {k D : ℕ}
    {B_ns : Matrix (Fin k) (Fin k) K} {A : Matrix (Fin D) (Fin D) K}
    (h : IsNonsingularPart B_ns A) :
    ∃ (r : ℕ), k + r = D ∧ A.charpoly = Polynomial.X ^ r * B_ns.charpoly := by
  rcases h with ⟨_, r, hr, N, hNr, hsim⟩
  have hN_cp : N.charpoly = Polynomial.X ^ r := by
    -- Over ℂ (via algebraic closure / splitting), every eigenvalue of N is 0!
    -- Even simpler: map to ℂ and use charpoly_map!
    apply Polynomial.map_injective (algebraMap K ℂ) (algebraMap K ℂ).injective
    rw [← Matrix.charpoly_map, Polynomial.map_pow, Polynomial.map_X]
    set NC : Matrix (Fin r) (Fin r) ℂ := N.map (algebraMap K ℂ)
    have hNCr : NC ^ r = 0 := by
      have h1 : NC ^ r = (N ^ r).map (algebraMap K ℂ) := by
        simpa [NC, RingHom.mapMatrix_apply] using (RingHom.map_pow (RingHom.mapMatrix (algebraMap K ℂ)) N r).symm
      rw [h1, hNr]; ext a b; simp
    have hroots : ∀ z : ℂ, NC.charpoly.IsRoot z → z = 0 := by
      intro z hz
      have hdet0 : (z • (1 : Matrix (Fin r) (Fin r) ℂ) - NC).det = 0 := by
        have hsc : Matrix.scalar (Fin r) z = z • (1 : Matrix (Fin r) (Fin r) ℂ) := by
          ext a b; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
        rw [← hsc, ← Matrix.eval_charpoly]; exact hz
      rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨v, hv_ne, hv0⟩
      have hNCv : NC.mulVec v = z • v := by
        have h1 : (z • (1 : Matrix (Fin r) (Fin r) ℂ)).mulVec v - NC.mulVec v = 0 := by
          simpa only [Matrix.sub_mulVec] using hv0
        rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h1
        exact (sub_eq_zero.mp h1).symm
      have hpow : ∀ m : ℕ, (NC ^ m).mulVec v = (z ^ m) • v := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hNCv, smul_smul, pow_succ', mul_comm]
      have hzr : (z ^ r) • v = 0 := by rw [← hpow r, hNCr, Matrix.zero_mulVec]
      rcases smul_eq_zero.mp hzr with hz0 | hv0'
      · exact eq_zero_of_pow_eq_zero hz0
      · exact absurd hv0' hv_ne
    have hmon : NC.charpoly.Monic := Matrix.charpoly_monic NC
    have hdeg : NC.charpoly.natDegree = r := by simp [Matrix.charpoly_natDegree_eq_dim]
    have hsplit := IsAlgClosed.splits NC.charpoly
    rw [Polynomial.Splits.eq_prod_roots hsplit, hmon.leadingCoeff, Polynomial.C_1, one_mul]
    have hall0 : ∀ z ∈ NC.charpoly.roots, z = 0 := fun z hz =>
      hroots z (Polynomial.isRoot_of_mem_roots hz)
    have hcard : NC.charpoly.roots.card = r := by
      rw [Polynomial.Splits.natDegree_eq_card_roots hsplit] at hdeg; exact hdeg
    calc (NC.charpoly.roots.map fun a => Polynomial.X - Polynomial.C a).prod
        = (NC.charpoly.roots.map fun _ => Polynomial.X).prod := by
          congr 1; exact Multiset.map_congr rfl fun a ha => by rw [hall0 a ha, map_zero, sub_zero]
      _ = Polynomial.X ^ NC.charpoly.roots.card := by simp
      _ = Polynomial.X ^ r := by rw [hcard]
  refine ⟨r, hr, ?_⟩
  rw [sim_charpoly hsim, blockDiagMat_charpoly hr, hN_cp, mul_comm]

lemma charpoly_cancel_X_pow {F : Type*} [Field F] {k₁ k₂ r₁ r₂ : ℕ}
    {A : Matrix (Fin k₁) (Fin k₁) F} {B : Matrix (Fin k₂) (Fin k₂) F}
    (hA : IsUnit A.det) (hB : IsUnit B.det)
    (heq : Polynomial.X ^ r₁ * A.charpoly = Polynomial.X ^ r₂ * B.charpoly) :
    k₁ = k₂ ∧ r₁ = r₂ ∧ A.charpoly = B.charpoly := by
  have hA0 : A.charpoly.eval 0 ≠ 0 := by
    rw [Matrix.eval_charpoly]
    have h0 : Matrix.scalar (Fin k₁) (0 : F) = 0 := map_zero _
    rw [h0, zero_sub, Matrix.det_neg, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hA.ne_zero
  have hB0 : B.charpoly.eval 0 ≠ 0 := by
    rw [Matrix.eval_charpoly]
    have h0 : Matrix.scalar (Fin k₂) (0 : F) = 0 := map_zero _
    rw [h0, zero_sub, Matrix.det_neg, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hB.ne_zero
  have hAnz : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have hBnz : B.charpoly ≠ 0 := (Matrix.charpoly_monic B).ne_zero
  have hrm : ∀ (p : Polynomial F) (r : ℕ), p ≠ 0 → p.eval 0 ≠ 0 →
      (Polynomial.X ^ r * p).rootMultiplicity 0 = r := by
    intro p r hp hp0
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero r Polynomial.X_ne_zero) hp)]
    have hp_rm : p.rootMultiplicity 0 = 0 := Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hp0)
    have hX_rm : (Polynomial.X ^ r : Polynomial F).rootMultiplicity 0 = r := by
      have : (Polynomial.X : Polynomial F) ^ r = (Polynomial.X - Polynomial.C 0) ^ r := by simp
      rw [this]; exact Polynomial.rootMultiplicity_X_sub_C_pow 0 r
    rw [hX_rm, hp_rm, add_zero]
  have hr : r₁ = r₂ := by
    have h1 := congrArg (fun p => Polynomial.rootMultiplicity 0 p) heq
    rw [hrm A.charpoly r₁ hAnz hA0, hrm B.charpoly r₂ hBnz hB0] at h1
    exact h1
  subst hr
  have hcp : A.charpoly = B.charpoly :=
    mul_left_cancel₀ (pow_ne_zero r₁ Polynomial.X_ne_zero) heq
  have hk : k₁ = k₂ := by
    have := congrArg Polynomial.natDegree hcp
    rw [Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin, Fintype.card_fin] at this
    exact this
  exact ⟨hk, rfl, hcp⟩

/-! ### Part 3: Cyclic Laurent Cokernel → Companion Matrix → `K`-Similarity -/

/-- Ring homomorphism `LaurentPolynomial R →+* LaurentPolynomial S` induced by `f : R →+* S`. -/
private noncomputable def laurentMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    LaurentPolynomial R →+* LaurentPolynomial S :=
  AddMonoidAlgebra.liftNCRingHom (LaurentPolynomial.C.comp f)
    { toFun := fun d => LaurentPolynomial.T (Multiplicative.toAdd d)
      map_one' := by rw [toAdd_one, LaurentPolynomial.T_zero]
      map_mul' := fun a b => by rw [toAdd_mul, LaurentPolynomial.T_add] }
    (fun _ _ => Commute.all _ _)

private lemma laurentMap_C {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : R) :
    laurentMap f (LaurentPolynomial.C r) = LaurentPolynomial.C (f r) := by
  change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single 0 r) = _
  rw [AddMonoidAlgebra.liftNCRingHom_single]
  simp only [RingHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    LaurentPolynomial.T_zero, mul_one]

private lemma laurentMap_T {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℤ) :
    laurentMap f (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.liftNCRingHom_single]
  simp only [map_one, one_mul, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]

/-- Ring homomorphism base-change preserves `HasCyclicLaurentCoker` (via standard basis vectors). -/
lemma hasCyclicLaurentCoker_of_subring_le {R S : Subring ℝ} (hRS : R ≤ S) {n : ℕ}
    (A_R : Matrix (Fin n) (Fin n) R) (A_S : Matrix (Fin n) (Fin n) S)
    (hA : ∀ i j, (A_R i j : ℝ) = (A_S i j : ℝ))
    (hcyc : HasCyclicLaurentCoker A_R) :
    HasCyclicLaurentCoker A_S := by
  let f : R →+* S := Subring.inclusion hRS
  let fL : LaurentPolynomial R →+* LaurentPolynomial S := laurentMap f
  have hchar : (charMatLaurent A_R).map fL = charMatLaurent A_S := by
    ext i j
    have hij : f (A_R i j) = A_S i j := Subtype.ext (hA i j)
    simp only [charMatLaurent, fL, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, laurentMap_T, laurentMap_C, hij]
    split_ifs <;> simp
  rcases hcyc with ⟨g, hg⟩
  rcases Submodule.mkQ_surjective _ g with ⟨v₀, rfl⟩
  let Q_S := Submodule.mkQ (LinearMap.range (Matrix.mulVecLin (charMatLaurent A_S)))
  -- For each standard basis vector e_j, express e_j = s_j • v₀ + M_R w_j over LaurentPolynomial R
  have hbasis : ∀ j : Fin n, ∃ (s : LaurentPolynomial S) (w : Fin n → LaurentPolynomial S),
      Pi.single j (1 : LaurentPolynomial S) =
        s • (fL ∘ v₀) + (charMatLaurent A_S).mulVec w := by
    intro j
    rcases hg (Submodule.mkQ _ (Pi.single j (1 : LaurentPolynomial R))) with ⟨sR, hsR⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hsR
    rcases hsR with ⟨wR, hwR⟩
    refine ⟨fL sR, -(fL ∘ wR), ?_⟩
    funext i
    have hwi := congrFun hwR i
    simp only [Matrix.mulVecLin_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hwi
    have hmap := congrArg fL hwi
    have hmul : fL ((charMatLaurent A_R).mulVec wR i) = (charMatLaurent A_S).mulVec (fL ∘ wR) i := by
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Function.comp_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hce := congrFun (congrFun hchar i) t
      simp only [Matrix.map_apply] at hce
      rw [hce]
    rw [hmul, map_sub, map_mul] at hmap
    have hsingle : fL ((Pi.single j (1 : LaurentPolynomial R) : Fin n → LaurentPolynomial R) i) =
        (Pi.single j (1 : LaurentPolynomial S) : Fin n → LaurentPolynomial S) i := by
      by_cases hij : i = j <;> simp [hij]
    rw [hsingle] at hmap
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Matrix.mulVec_neg,
      Pi.neg_apply]
    rw [hmap]; ring
  choose sB wB hB using hbasis
  refine ⟨Q_S (fL ∘ v₀), fun x => ?_⟩
  rcases Submodule.mkQ_surjective _ x with ⟨v, rfl⟩
  refine ⟨∑ j : Fin n, v j * sB j, ?_⟩
  rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine ⟨-(∑ j : Fin n, v j • wB j), ?_⟩
  funext i
  have hv_decomp : v i = ∑ j : Fin n, v j * (Pi.single j (1 : LaurentPolynomial S) : Fin n → LaurentPolynomial S) i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_neg, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply]
  have hMsum : (charMatLaurent A_S).mulVec (∑ j : Fin n, v j • wB j) i =
      ∑ j : Fin n, v j * (charMatLaurent A_S).mulVec (wB j) i := by
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul]; rfl
  rw [hMsum, hv_decomp, Finset.sum_mul]
  have hterm : ∑ j : Fin n, v j * (Pi.single j (1 : LaurentPolynomial S) : Fin n → LaurentPolynomial S) i =
      (∑ j : Fin n, v j * sB j * fL (v₀ i)) + ∑ j : Fin n, v j * (charMatLaurent A_S).mulVec (wB j) i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hBi := congrFun (hB j) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hBi
    rw [hBi]; ring
  rw [hterm]; ring

/-- Similarity over `K` preserves `HasCyclicLaurentCoker` over `K.toSubring`. -/
lemma hasCyclicLaurentCoker_of_similar {K : Subfield ℝ} {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) K} (hsim : MatrixSimilar A B)
    (hcyc : HasCyclicLaurentCoker (R := K.toSubring) (A.map (subfieldEquivSubring K))) :
    HasCyclicLaurentCoker (R := K.toSubring) (B.map (subfieldEquivSubring K)) := by
  let e := subfieldEquivSubring K
  rcases hsim with ⟨P, hP, hAP⟩
  let P_S : Matrix (Fin n) (Fin n) K.toSubring := P.map e
  have hP_S : IsUnit P_S.det := by
    have : P_S.det = e P.det := by
      simpa [P_S, RingHom.mapMatrix_apply] using (RingHom.map_det e.toRingHom P).symm
    rw [this]; exact hP.map e.toRingHom
  let Pinv_S : Matrix (Fin n) (Fin n) K.toSubring := (↑(hP_S.unit⁻¹) : K.toSubring) • P_S.adjugate
  have hPL : Pinv_S * P_S = 1 := by
    simp only [Pinv_S, Matrix.smul_mul, Matrix.adjugate_mul]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one]; exact Units.inv_mul hP_S.unit
    · simp
  have hPR : P_S * Pinv_S = 1 := by
    simp only [Pinv_S, Matrix.mul_smul, Matrix.mul_adjugate]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one]; exact Units.inv_mul hP_S.unit
    · simp
  let C := (LaurentPolynomial.C : K.toSubring →+* LaurentPolynomial K.toSubring)
  let U := Pinv_S.map C
  let V := P_S.map C
  have hmul_map : ∀ X Y : Matrix (Fin n) (Fin n) K.toSubring, (X * Y).map C = X.map C * Y.map C :=
    fun X Y => by ext i j; simp [Matrix.mul_apply]
  have hUV1 : U * V = 1 := by
    rw [← hmul_map, hPL]; refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  have hVU1 : V * U = 1 := by
    rw [← hmul_map, hPR]; refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  have hUV_eq : U * charMatLaurent (A.map e) * V = charMatLaurent (B.map e) := by
    have hmul_e : ∀ X Y : Matrix (Fin n) (Fin n) K, (X * Y).map e = X.map e * Y.map e :=
      fun X Y => by refine Matrix.ext fun i j => ?_; simp [Matrix.mul_apply]
    have hAP_S : A.map e * P_S = P_S * B.map e := by rw [← hmul_e, hAP, hmul_e]
    have hB_S : Pinv_S * A.map e * P_S = B.map e := by
      rw [Matrix.mul_assoc, hAP_S, ← Matrix.mul_assoc, hPL, Matrix.one_mul]
    have hUVM : U * (A.map e).map C * V = (B.map e).map C := by
      rw [← hmul_map, ← hmul_map, hB_S]
    simp only [charMatLaurent, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.smul_mul, hUV1]
    rw [hUVM]
  rcases hcyc with ⟨g, hg⟩
  rcases Submodule.mkQ_surjective _ g with ⟨v₀, rfl⟩
  let QB := Submodule.mkQ (LinearMap.range (Matrix.mulVecLin (charMatLaurent (B.map e))))
  refine ⟨QB (U.mulVec v₀), fun x => ?_⟩
  rcases Submodule.mkQ_surjective _ x with ⟨v, rfl⟩
  rcases hg (Submodule.mkQ _ (V.mulVec v)) with ⟨s, hs⟩
  rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hs
  rcases hs with ⟨w, hw⟩
  refine ⟨s, ?_⟩
  rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine ⟨U.mulVec w, ?_⟩
  have h1 : (charMatLaurent (B.map e)).mulVec (U.mulVec w) = U.mulVec ((charMatLaurent (A.map e)).mulVec w) := by
    rw [← hUV_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hm : U * charMatLaurent (A.map e) * V * U = U * charMatLaurent (A.map e) := by
      rw [Matrix.mul_assoc (U * charMatLaurent (A.map e)), hVU1, Matrix.mul_one]
    rw [hm]
  have h2 : (charMatLaurent (A.map e)).mulVec w = s • v₀ - V.mulVec v := hw
  rw [Matrix.mulVecLin_apply, h1, h2, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, hUV1, Matrix.one_mulVec]

/-- Projecting a block-diagonal matrix `A ⊕ B` to its top-left block `A` preserves `HasCyclicLaurentCoker`. -/
lemma hasCyclicLaurentCoker_of_blockDiag_left {R : Subring ℝ} {a b n : ℕ} (h : a + b = n)
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R)
    (hcyc : HasCyclicLaurentCoker (blockDiagMat h A B)) :
    HasCyclicLaurentCoker A := by
  let proj : (Fin n → LaurentPolynomial R) → (Fin a → LaurentPolynomial R) :=
    fun v i => v ⟨i.val, by omega⟩
  let emb : (Fin a → LaurentPolynomial R) → (Fin n → LaurentPolynomial R) :=
    fun v i => if hi : i.val < a then v ⟨i.val, hi⟩ else 0
  have hproj_mul : ∀ w : Fin n → LaurentPolynomial R,
      proj ((charMatLaurent (blockDiagMat h A B)).mulVec w) = (charMatLaurent A).mulVec (proj w) := by
    intro w; funext i
    simp only [proj, Matrix.mulVec, dotProduct]
    let e := finSumFinEquiv.trans (finCongr h)
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hright0 : ∑ y : Fin b, charMatLaurent (blockDiagMat h A B) ⟨i.val, by omega⟩ (e (Sum.inr y)) * w (e (Sum.inr y)) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      have hne : (⟨i.val, by omega⟩ : Fin n) ≠ e (Sum.inr y) := by
        intro hc; have := congrArg Fin.val hc; simp [e, finSumFinEquiv_apply_right] at this; omega
      have hlt : ¬ (e (Sum.inr y)).val < a := by simp [e, finSumFinEquiv_apply_right]
      simp [charMatLaurent, blockDiagMat, hne, i.isLt, hlt]
    rw [hright0, add_zero]
    refine Finset.sum_congr rfl fun y _ => ?_
    have heq : e (Sum.inl y) = ⟨y.val, by omega⟩ := Fin.ext (by simp [e])
    rw [heq]
    have hiff : ((⟨i.val, by omega⟩ : Fin n) = ⟨y.val, by omega⟩) ↔ i = y :=
      ⟨fun hc => Fin.ext (by simpa using congrArg Fin.val hc),
       fun hc => Fin.ext (by simpa using congrArg Fin.val hc)⟩
    simp only [charMatLaurent, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, blockDiagMat, i.isLt, y.isLt, ↓reduceDIte, hiff]
  rcases hcyc with ⟨g, hg⟩
  rcases Submodule.mkQ_surjective _ g with ⟨v₀, rfl⟩
  let QA := Submodule.mkQ (LinearMap.range (Matrix.mulVecLin (charMatLaurent A)))
  refine ⟨QA (proj v₀), fun x => ?_⟩
  rcases Submodule.mkQ_surjective _ x with ⟨v, rfl⟩
  rcases hg (Submodule.mkQ _ (emb v)) with ⟨s, hs⟩
  rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hs
  rcases hs with ⟨w, hw⟩
  refine ⟨s, ?_⟩
  rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine ⟨proj w, ?_⟩
  rw [Matrix.mulVecLin_apply, ← hproj_mul]
  have hpe : proj (emb v) = v := by funext i; simp [proj, emb, i.isLt]
  have h1 : proj ((charMatLaurent (blockDiagMat h A B)).mulVec w) = proj (s • v₀ - emb v) := congrArg proj hw
  rw [h1]; funext i; simp [proj, emb, i.isLt]

/-- `IsCyclicOverK B` implies `HasCyclicLaurentCoker` over `K.toSubring`. -/
lemma hasCyclicLaurentCoker_of_isCyclicOverK {K : Subfield ℝ} {k : ℕ}
    (B : Matrix (Fin k) (Fin k) K) (hcyc : IsCyclicOverK B) :
    HasCyclicLaurentCoker (R := K.toSubring) (B.map (subfieldEquivSubring K)) := by
  rcases hcyc with ⟨_, q, _, hk1, _, _, U, V, hU, hV, hUV⟩
  let e := subfieldEquivSubring K
  let toL : Polynomial K →+* LaurentPolynomial K.toSubring :=
    (laurentMap e.toRingHom).comp Polynomial.toLaurent
  have hUV_L : U.map toL * charMatLaurent (B.map e) * V.map toL = (diagPolyMat (fun _ : Fin 1 => q)).map toL := by
    have hmul_toL : ∀ X Y : Matrix (Fin k) (Fin k) (Polynomial K), (X * Y).map toL = X.map toL * Y.map toL :=
      fun X Y => by ext i j; simp [Matrix.mul_apply]
    have hchar : ((1 : Matrix (Fin k) (Fin k) (Polynomial K)) -
        (Polynomial.X : Polynomial K) • B.map Polynomial.C).map toL = charMatLaurent (B.map e) := by
      ext i j
      simp only [charMatLaurent, toL, RingHom.comp_apply, Matrix.map_apply, Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, Polynomial.toLaurent_X,
        Polynomial.toLaurent_C, laurentMap_T, laurentMap_C]
      split_ifs <;> simp
    rw [← hchar, ← hmul_toL, ← hmul_toL, hUV]
  have hU_L : IsUnit (U.map toL).det := by
    have : (U.map toL).det = toL U.det := by
      simpa [RingHom.mapMatrix_apply] using (RingHom.map_det toL U).symm
    rw [this]; exact hU.map toL
  have hV_L : IsUnit (V.map toL).det := by
    have : (V.map toL).det = toL V.det := by
      simpa [RingHom.mapMatrix_apply] using (RingHom.map_det toL V).symm
    rw [this]; exact hV.map toL
  -- Cokernel of diag(1, ..., 1, toL q) is generated by e_{k - 1}!
  let M₂ := (diagPolyMat (fun _ : Fin 1 => q) : Matrix (Fin k) (Fin k) (Polynomial K)).map toL
  have hM2_cyc : ∃ g : (Fin k → LaurentPolynomial K.toSubring) ⧸ LinearMap.range (Matrix.mulVecLin M₂),
      ∀ x, ∃ s : LaurentPolynomial K.toSubring, s • g = x := by
    let lastIdx : Fin k := ⟨k - 1, by omega⟩
    let Q₂ := Submodule.mkQ (LinearMap.range (Matrix.mulVecLin M₂))
    refine ⟨Q₂ (Pi.single lastIdx 1), fun x => ?_⟩
    rcases Submodule.mkQ_surjective _ x with ⟨v, rfl⟩
    refine ⟨v lastIdx, ?_⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨fun i => if i = lastIdx then 0 else -v i, ?_⟩
    funext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · by_cases hi : i = lastIdx
      · subst hi; simp [M₂, lastIdx]
      · have hne : ¬ (k - 1 ≤ i.val) := by intro hle; exact hi (Fin.ext (by dsimp [lastIdx]; omega))
        simp [M₂, diagPolyMat, hi, hne]
    · intro j _ hj; simp [M₂, diagPolyMat, Ne.symm hj]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Pull back cyclicity from M₂ to charMatLaurent (B.map e)
  let Uinv : Matrix (Fin k) (Fin k) (LaurentPolynomial K.toSubring) :=
    (↑(hU_L.unit⁻¹) : LaurentPolynomial K.toSubring) • (U.map toL).adjugate
  have hUL : Uinv * U.map toL = 1 := by
    simp only [Uinv, Matrix.smul_mul, Matrix.adjugate_mul]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one]; exact Units.inv_mul hU_L.unit
    · simp
  rcases hM2_cyc with ⟨g₂, hg₂⟩
  rcases Submodule.mkQ_surjective _ g₂ with ⟨v₂, rfl⟩
  let Q₁ := Submodule.mkQ (LinearMap.range (Matrix.mulVecLin (charMatLaurent (B.map e))))
  refine ⟨Q₁ (Uinv.mulVec v₂), fun x => ?_⟩
  rcases Submodule.mkQ_surjective _ x with ⟨v₁, rfl⟩
  rcases hg₂ (Submodule.mkQ _ ((U.map toL).mulVec v₁)) with ⟨s, hs⟩
  rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hs
  rcases hs with ⟨w, hw⟩
  refine ⟨s, ?_⟩
  rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine ⟨(V.map toL).mulVec w, ?_⟩
  have h1 : (charMatLaurent (B.map e)).mulVec ((V.map toL).mulVec w) = Uinv.mulVec (M₂.mulVec w) := by
    dsimp only [M₂]
    rw [← hUV_L, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc Uinv, ← Matrix.mul_assoc Uinv, hUL, Matrix.one_mul]
  have h2 : M₂.mulVec w = s • v₂ - (U.map toL).mulVec v₁ := hw
  rw [Matrix.mulVecLin_apply, h1, h2, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, hUL, Matrix.one_mulVec]

/-- Companion matrix of a polynomial `p` of degree `k` (last column holds `-p.coeff i`). -/
def companionMat {F : Type*} [Ring F] (k : ℕ) (p : Polynomial F) : Matrix (Fin k) (Fin k) F :=
  fun i j =>
    if j.val + 1 < k then
      if i.val = j.val + 1 then 1 else 0
    else
      -p.coeff i.val

/-- Every nonsingular matrix `X ∈ M_k(K)` with cyclic Laurent cokernel is `K`-similar to
the companion matrix `companionMat k X.charpoly`! -/
theorem similar_companion_of_hasCyclicLaurentCoker {K : Subfield ℝ} {k : ℕ}
    (X : Matrix (Fin k) (Fin k) K) (hdet : IsUnit X.det)
    (hcyc : HasCyclicLaurentCoker (R := K.toSubring) (X.map (subfieldEquivSubring K))) :
    MatrixSimilar X (companionMat k X.charpoly) := by
  by_cases hk0 : k = 0
  · subst hk0
    have heq : X = companionMat 0 X.charpoly := by ext i; exact Fin.elim0 i
    rw [heq]; exact sim_refl _
  let e := subfieldEquivSubring K
  -- Map LaurentPolynomial K.toSubring to Matrix (Fin k) (Fin k) K via T 1 ↦ X⁻¹
  let Xinv : Matrix (Fin k) (Fin k) K := X⁻¹
  have hXXinv : X * Xinv = 1 := Matrix.mul_nonsing_inv X hdet
  have hXinvX : Xinv * X = 1 := Matrix.nonsing_inv_mul X hdet
  let uX : (Matrix (Fin k) (Fin k) K)ˣ := ⟨X, Xinv, hXXinv, hXinvX⟩
  let uXinv : (Matrix (Fin k) (Fin k) K)ˣ := uX⁻¹
  have huXinv_val : (uXinv : Matrix (Fin k) (Fin k) K) = Xinv := rfl
  let homZ : Multiplicative ℤ →* Matrix (Fin k) (Fin k) K :=
    (Units.coeHom (Matrix (Fin k) (Fin k) K)).comp (zpowersHom _ uXinv)
  let evalL : LaurentPolynomial K.toSubring →+* Matrix (Fin k) (Fin k) K :=
    AddMonoidAlgebra.liftNCRingHom
      ((algebraMap K (Matrix (Fin k) (Fin k) K)).comp e.symm.toRingHom)
      homZ
      (fun r a => by
        rw [Commute, SemiconjBy]
        simp only [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one])
  have hevalL_C : ∀ c : K.toSubring, evalL (LaurentPolynomial.C c) = (e.symm c) • (1 : Matrix (Fin k) (Fin k) K) := by
    intro c
    change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single 0 c) = _
    rw [AddMonoidAlgebra.liftNCRingHom_single]
    simp [Algebra.algebraMap_eq_smul_one]
  have hevalL_T1 : evalL (LaurentPolynomial.T 1) = Xinv := by
    change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single 1 1) = _
    rw [AddMonoidAlgebra.liftNCRingHom_single]
    simp only [map_one, one_mul, homZ, MonoidHom.comp_apply,
      zpowersHom_apply, Units.coeHom_apply]
    change ((uXinv ^ (1 : ℤ) : (Matrix (Fin k) (Fin k) K)ˣ) : Matrix (Fin k) (Fin k) K) = Xinv
    simp [huXinv_val]
  let Φ : (Fin k → LaurentPolynomial K.toSubring) → (Fin k → K) :=
    fun v => ∑ j : Fin k, (evalL (v j)).mulVec (Pi.single j 1)
  have hΦ_add : ∀ v₁ v₂, Φ (v₁ + v₂) = Φ v₁ + Φ v₂ := fun v₁ v₂ => by
    simp only [Φ, Pi.add_apply, map_add, Matrix.add_mulVec, Finset.sum_add_distrib]
  have hΦ_smul : ∀ (s : LaurentPolynomial K.toSubring) (v : Fin k → LaurentPolynomial K.toSubring),
      Φ (s • v) = (evalL s).mulVec (Φ v) := fun s v => by
    simp only [Φ, Pi.smul_apply, smul_eq_mul, map_mul, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [Matrix.mulVec_mulVec]
  have hΦ_C : ∀ y : Fin k → K, Φ (fun j => LaurentPolynomial.C (e (y j))) = y := fun y => by
    funext i
    simp only [Φ, hevalL_C, RingEquiv.symm_apply_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hΦ_char : ∀ w : Fin k → LaurentPolynomial K.toSubring,
      Φ ((charMatLaurent (X.map e)).mulVec w) = 0 := by
    intro w
    -- Expand (charMatLaurent (X.map e)).mulVec w = w - T 1 • (∑ t, ...)
    have hsplit : (charMatLaurent (X.map e)).mulVec w =
        ∑ t : Fin k, (w t) • (Pi.single t (1 : LaurentPolynomial K.toSubring) -
          (LaurentPolynomial.T 1 : LaurentPolynomial K.toSubring) • (fun i => LaurentPolynomial.C (e (X i t)))) := by
      funext i
      simp only [charMatLaurent, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply,
        Pi.sub_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hit : i = t <;> simp [hit] <;> ring
    rw [hsplit]
    have hΦ_sum : ∀ (S : Finset (Fin k)) (g : Fin k → Fin k → LaurentPolynomial K.toSubring),
        Φ (∑ t ∈ S, g t) = ∑ t ∈ S, Φ (g t) := by
      intro S g
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, Φ, Pi.zero_apply, map_zero, Matrix.zero_mulVec, Finset.sum_const_zero]
      | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hΦ_add, ih]
    rw [hΦ_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [hΦ_smul]
    have hzero : Φ (Pi.single t (1 : LaurentPolynomial K.toSubring) -
        (LaurentPolynomial.T 1 : LaurentPolynomial K.toSubring) • (fun i => LaurentPolynomial.C (e (X i t)))) = 0 := by
      have hsub : ∀ v₁ v₂, Φ (v₁ - v₂) = Φ v₁ - Φ v₂ := fun v₁ v₂ => by
        simp only [Φ, Pi.sub_apply, map_sub, Matrix.sub_mulVec, Finset.sum_sub_distrib]
      rw [hsub, hΦ_smul, hΦ_C, hevalL_T1]
      have hsingle : Φ (Pi.single t (1 : LaurentPolynomial K.toSubring)) = Pi.single t (1 : K) := by
        have : Pi.single t (1 : LaurentPolynomial K.toSubring) =
            fun j => LaurentPolynomial.C (e ((Pi.single t (1 : K) : Fin k → K) j)) := by
          funext j; by_cases hjt : j = t <;> simp [hjt]
        rw [this, hΦ_C]
      rw [hsingle]
      have hcol : (fun i => X i t) = X.mulVec (Pi.single t 1) := by
        funext i; simp [Matrix.mulVec_single]
      rw [hcol, Matrix.mulVec_mulVec, hXinvX, Matrix.one_mulVec, sub_self]
    rw [hzero, Matrix.mulVec_zero]
  -- Extract cyclic generator v₀ and y₀ := Φ v₀
  rcases hcyc with ⟨g, hg⟩
  rcases Submodule.mkQ_surjective _ g with ⟨v₀, rfl⟩
  let y₀ : Fin k → K := Φ v₀
  let S : Submodule K (Fin k → K) :=
    Submodule.span K (Set.range fun j : Fin k => (X ^ j.val).mulVec y₀)
  -- Show S is X-invariant (by Cayley-Hamilton) and X⁻¹-invariant (by finite dimensionality)
  have hS_X : ∀ v ∈ S, X.mulVec v ∈ S := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      rw [Matrix.mulVec_mulVec, ← pow_succ']
      by_cases hj : j.val + 1 < k
      · exact Submodule.subset_span ⟨⟨j.val + 1, hj⟩, rfl⟩
      · have hjk : j.val + 1 = k := by omega
        rw [hjk]
        have hCH := Matrix.aeval_self_charpoly X
        have hmon := Matrix.charpoly_monic X
        have hdeg : X.charpoly.natDegree = k := by simp [Matrix.charpoly_natDegree_eq_dim]
        have hck : X.charpoly.coeff k = 1 := by simpa [hdeg] using hmon.coeff_natDegree
        have hsplit_cp : X.charpoly = Polynomial.X ^ k +
            ∑ m ∈ Finset.range k, Polynomial.C (X.charpoly.coeff m) * Polynomial.X ^ m := by
          conv_lhs => rw [Polynomial.as_sum_range' X.charpoly (k + 1) (by omega), Finset.sum_range_succ]
          rw [hck, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul, add_comm]
          congr 1; refine Finset.sum_congr rfl fun m _ => (Polynomial.C_mul_X_pow_eq_monomial).symm
        have hXk : X ^ k = -∑ m ∈ Finset.range k, (X.charpoly.coeff m) • (X ^ m) := by
          have h1 := congrArg (Polynomial.aeval X) hsplit_cp
          rw [hCH, map_add, map_pow, Polynomial.aeval_X, map_sum] at h1
          have h2 : ∑ m ∈ Finset.range k, Polynomial.aeval X (Polynomial.C (X.charpoly.coeff m) * Polynomial.X ^ m) =
              ∑ m ∈ Finset.range k, (X.charpoly.coeff m) • (X ^ m) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            simp [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
          rw [h2] at h1
          exact eq_neg_of_add_eq_zero_left h1.symm
        rw [hXk, Matrix.neg_mulVec, Matrix.sum_mulVec]
        refine Submodule.neg_mem S (Submodule.sum_mem S fun m hm => ?_)
        rw [Finset.mem_range] at hm
        rw [Matrix.smul_mulVec]
        exact Submodule.smul_mem S _ (Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩)
    | zero => rw [Matrix.mulVec_zero]; exact S.zero_mem
    | add a b _ _ iha ihb => rw [Matrix.mulVec_add]; exact S.add_mem iha ihb
    | smul c a _ iha => rw [Matrix.mulVec_smul]; exact S.smul_mem c iha
  have hS_Xinv : ∀ v ∈ S, Xinv.mulVec v ∈ S := by
    let fS : S →ₗ[K] S := X.mulVecLin.restrict hS_X
    have hfS_inj : Function.Injective fS := by
      intro a b hab
      apply Subtype.ext
      have h1 : X.mulVec a.1 = X.mulVec b.1 := congrArg Subtype.val hab
      have h2 := congrArg Xinv.mulVec h1
      simpa [Matrix.mulVec_mulVec, hXinvX] using h2
    have hfS_surj : Function.Surjective fS := LinearMap.injective_iff_surjective.mp hfS_inj
    intro v hv
    rcases hfS_surj ⟨v, hv⟩ with ⟨⟨w, hw⟩, hfw⟩
    have hXw : X.mulVec w = v := congrArg Subtype.val hfw
    have : Xinv.mulVec v = w := by rw [← hXw, Matrix.mulVec_mulVec, hXinvX, Matrix.one_mulVec]
    rwa [this]
  have hS_zpow : ∀ (d : ℤ) (v : Fin k → K), v ∈ S → (homZ (Multiplicative.ofAdd d)).mulVec v ∈ S := by
    intro d
    induction d using Int.induction_on with
    | zero =>
      intro v hv
      have : homZ (Multiplicative.ofAdd (0 : ℤ)) = 1 := by simp [homZ]
      rw [this, Matrix.one_mulVec]; exact hv
    | succ n ih =>
      intro v hv
      have hstep : homZ (Multiplicative.ofAdd ((n : ℤ) + 1)) = Xinv * homZ (Multiplicative.ofAdd (n : ℤ)) := by
        simp only [homZ, MonoidHom.comp_apply, zpowersHom_apply, Units.coeHom_apply, toAdd_ofAdd,
          zpow_add, zpow_one, Units.val_mul, huXinv_val]
        have hcomm : ((uXinv ^ (n : ℤ) : (Matrix (Fin k) (Fin k) K)ˣ) : Matrix (Fin k) (Fin k) K) * Xinv =
            Xinv * ((uXinv ^ (n : ℤ) : (Matrix (Fin k) (Fin k) K)ˣ) : Matrix (Fin k) (Fin k) K) := by
          change ((uXinv ^ (n : ℤ) * uXinv : (Matrix (Fin k) (Fin k) K)ˣ) : Matrix (Fin k) (Fin k) K) =
            ((uXinv * uXinv ^ (n : ℤ) : (Matrix (Fin k) (Fin k) K)ˣ) : Matrix (Fin k) (Fin k) K)
          congr 1; rw [← zpow_add_one, ← zpow_one_add, add_comm]
        exact hcomm
      rw [hstep, ← Matrix.mulVec_mulVec]
      exact hS_Xinv _ (ih v hv)
    | pred n ih =>
      intro v hv
      have hstep : homZ (Multiplicative.ofAdd (-(n : ℤ) - 1)) = X * homZ (Multiplicative.ofAdd (-(n : ℤ))) := by
        have h1 : (-(n : ℤ) - 1) = (-1 : ℤ) + (-(n : ℤ)) := by ring
        rw [h1]
        have hinv : ((uXinv ^ (-1 : ℤ) : (Matrix (Fin k) (Fin k) K)ˣ) : Matrix (Fin k) (Fin k) K) = X := by
          simp [uXinv, uX]
        simp only [homZ, MonoidHom.comp_apply, zpowersHom_apply, Units.coeHom_apply, toAdd_ofAdd,
          zpow_add, Units.val_mul, hinv]
      rw [hstep, ← Matrix.mulVec_mulVec]
      exact hS_X _ (ih v hv)
  have hS_evalL : ∀ (s : LaurentPolynomial K.toSubring), (evalL s).mulVec y₀ ∈ S := by
    have hy₀ : y₀ ∈ S := Submodule.subset_span ⟨⟨0, by omega⟩, by simp⟩
    intro s
    induction s using LaurentPolynomial.induction_on' with
    | C_mul_T d c =>
      have heval_T : evalL (LaurentPolynomial.T d) = homZ (Multiplicative.ofAdd d) := by
        change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single d 1) = _
        rw [AddMonoidAlgebra.liftNCRingHom_single]
        simp only [map_one, one_mul]
      have hs : evalL (LaurentPolynomial.C c * LaurentPolynomial.T d) = (e.symm c) • homZ (Multiplicative.ofAdd d) := by
        rw [map_mul, hevalL_C, heval_T, Matrix.smul_mul, Matrix.one_mul]
      rw [hs, Matrix.smul_mulVec]
      exact S.smul_mem _ (hS_zpow d y₀ hy₀)
    | add p q ihp ihq =>
      rw [map_add, Matrix.add_mulVec]; exact S.add_mem ihp ihq
  -- Therefore S = ⊤!
  have hS_top : S = ⊤ := by
    rw [eq_top_iff]
    intro y _
    rcases hg (Submodule.mkQ _ (fun j => LaurentPolynomial.C (e (y j)))) with ⟨s, hs⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hs
    rcases hs with ⟨w, hw⟩
    have h1 := congrArg Φ hw
    change Φ ((charMatLaurent (X.map e)).mulVec w) = _ at h1
    rw [hΦ_char] at h1
    have hsub : ∀ v₁ v₂, Φ (v₁ - v₂) = Φ v₁ - Φ v₂ := fun v₁ v₂ => by
      simp only [Φ, Pi.sub_apply, map_sub, Matrix.sub_mulVec, Finset.sum_sub_distrib]
    rw [hsub, hΦ_smul, hΦ_C] at h1
    have hy : y = (evalL s).mulVec y₀ := (sub_eq_zero.mp h1.symm).symm
    rw [hy]; exact hS_evalL s
  -- Build P with columns X^j y₀; P is invertible and X * P = P * companionMat k X.charpoly!
  let P : Matrix (Fin k) (Fin k) K := fun i j => (X ^ j.val).mulVec y₀ i
  have hP_surj : Function.Surjective P.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply eq_top_iff.mpr
    rw [← hS_top, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, ?_⟩
    funext i
    change ∑ t : Fin k, P i t * (Pi.single j (1 : K) : Fin k → K) t = (X ^ j.val).mulVec y₀ i
    rw [Finset.sum_eq_single j]
    · simp [P]
    · intro t _ ht; simp [Pi.single_eq_of_ne ht]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hP_unit : IsUnit P.det := by
    have hP_inj : Function.Injective P.mulVecLin := LinearMap.injective_iff_surjective.mpr hP_surj
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr h0 with ⟨v, hv_ne, hv0⟩
    exact hv_ne (hP_inj (by simpa [Matrix.mulVecLin_apply] using hv0))
  refine ⟨P, hP_unit, ?_⟩
  refine Matrix.ext fun i j => ?_
  have hLHS : (X * P) i j = (X ^ (j.val + 1)).mulVec y₀ i := by
    have : (X * P) i j = X.mulVec (fun t => P t j) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [this]; dsimp only [P]; rw [Matrix.mulVec_mulVec, ← pow_succ']
  rw [hLHS, Matrix.mul_apply]
  by_cases hj : j.val + 1 < k
  · rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
    · simp [P, companionMat, hj]
    · intro t _ ht
      have hne : t.val ≠ j.val + 1 := fun h => ht (Fin.ext h)
      simp [companionMat, hj, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · have hjk : j.val + 1 = k := by omega
    rw [hjk]
    have hCH := Matrix.aeval_self_charpoly X
    have hmon := Matrix.charpoly_monic X
    have hdeg : X.charpoly.natDegree = k := by simp [Matrix.charpoly_natDegree_eq_dim]
    have hck : X.charpoly.coeff k = 1 := by simpa [hdeg] using hmon.coeff_natDegree
    have hsplit_cp : X.charpoly = Polynomial.X ^ k +
        ∑ m ∈ Finset.range k, Polynomial.C (X.charpoly.coeff m) * Polynomial.X ^ m := by
      conv_lhs => rw [Polynomial.as_sum_range' X.charpoly (k + 1) (by omega), Finset.sum_range_succ]
      rw [hck, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul, add_comm]
      congr 1; refine Finset.sum_congr rfl fun m _ => (Polynomial.C_mul_X_pow_eq_monomial).symm
    have hXk : X ^ k = -∑ m ∈ Finset.range k, (X.charpoly.coeff m) • (X ^ m) := by
      have h1 := congrArg (Polynomial.aeval X) hsplit_cp
      rw [hCH, map_add, map_pow, Polynomial.aeval_X, map_sum] at h1
      have h2 : ∑ m ∈ Finset.range k, Polynomial.aeval X (Polynomial.C (X.charpoly.coeff m) * Polynomial.X ^ m) =
          ∑ m ∈ Finset.range k, (X.charpoly.coeff m) • (X ^ m) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      rw [h2] at h1
      exact eq_neg_of_add_eq_zero_left h1.symm
    rw [hXk, Matrix.neg_mulVec, Matrix.sum_mulVec, Pi.neg_apply, Finset.sum_apply,
      ← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [P, companionMat, hj, ↓reduceIte, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    ring

/-- Two nonsingular matrices over `K` with cyclic Laurent cokernel and equal charpoly are `K`-similar! -/
theorem similar_of_same_charpoly_cyclic {K : Subfield ℝ} {k : ℕ}
    (X Y : Matrix (Fin k) (Fin k) K) (hX : IsUnit X.det) (hY : IsUnit Y.det)
    (hX_cyc : HasCyclicLaurentCoker (R := K.toSubring) (X.map (subfieldEquivSubring K)))
    (hY_cyc : HasCyclicLaurentCoker (R := K.toSubring) (Y.map (subfieldEquivSubring K)))
    (hcp : X.charpoly = Y.charpoly) :
    MatrixSimilar X Y := by
  have h1 := similar_companion_of_hasCyclicLaurentCoker X hX hX_cyc
  have h2 := similar_companion_of_hasCyclicLaurentCoker Y hY hY_cyc
  rw [hcp] at h1
  exact sim_trans h1 (sim_symm h2)

/-- Master bridge: if `A ∈ M_D(K)` has cyclic Laurent cokernel, `B_ns ∈ M_k(K)` is nonsingular
with cyclic Laurent cokernel, and `A.charpoly = X^r * B_ns.charpoly`, then `IsNonsingularPart B_ns A`! -/
theorem isNonsingularPart_of_cyclic_same_charpoly {K : Subfield ℝ} {k D : ℕ}
    (A : Matrix (Fin D) (Fin D) K) (B_ns : Matrix (Fin k) (Fin k) K)
    (hA_cyc : HasCyclicLaurentCoker (R := K.toSubring) (A.map (subfieldEquivSubring K)))
    (hB_det : IsUnit B_ns.det)
    (hB_cyc : HasCyclicLaurentCoker (R := K.toSubring) (B_ns.map (subfieldEquivSubring K)))
    (r : ℕ) (hcp : A.charpoly = Polynomial.X ^ r * B_ns.charpoly) :
    IsNonsingularPart B_ns A := by
  obtain ⟨k', A_ns, hAns_ns⟩ := exists_isNonsingularPart A
  obtain ⟨r', hr', hA_cp⟩ := isNonsingularPart_charpoly hAns_ns
  have hAns_det : IsUnit A_ns.det := hAns_ns.1
  have heq : Polynomial.X ^ r' * A_ns.charpoly = Polynomial.X ^ r * B_ns.charpoly := by
    rw [← hA_cp, hcp]
  obtain ⟨hk_eq, _, hcp_eq⟩ := charpoly_cancel_X_pow hAns_det hB_det heq
  subst hk_eq
  -- Show A_ns also has cyclic Laurent cokernel (from A ~_K A_ns ⊕ N)
  have hAns_cyc : HasCyclicLaurentCoker (R := K.toSubring) (A_ns.map (subfieldEquivSubring K)) := by
    rcases hAns_ns with ⟨_, r₂, hr₂, N, _, hsim⟩
    have hcyc_bd := hasCyclicLaurentCoker_of_similar hsim hA_cyc
    have hmap_bd : (blockDiagMat hr₂ A_ns N).map (subfieldEquivSubring K) =
        blockDiagMat hr₂ (A_ns.map (subfieldEquivSubring K)) (N.map (subfieldEquivSubring K)) := by
      ext i j; simp only [Matrix.map_apply, blockDiagMat]; split_ifs <;> simp
    rw [hmap_bd] at hcyc_bd
    exact hasCyclicLaurentCoker_of_blockDiag_left hr₂ _ _ hcyc_bd
  have hsim_ns : MatrixSimilar A_ns B_ns :=
    similar_of_same_charpoly_cyclic A_ns B_ns hAns_det hB_det hAns_cyc hB_cyc hcp_eq
  exact isNonsingularPart_of_sim_left hAns_ns hsim_ns

/-! ### Part 4: Strong Shift Equivalence (`SSE-K`) and Shift Equivalence (`SE-K`) from `IsNonsingularPart` -/

lemma lag1Equiv_symm {R : Subring ℝ} {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (h : Lag1Equiv R A B) : Lag1Equiv R B A := by
  rcases h with ⟨P, Q, hP, hQ, hA, hB⟩
  exact ⟨Q, P, hQ, hP, hB, hA⟩

lemma sse_refl {R : Subring ℝ} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStrongShiftEquiv R A A := Relation.ReflTransGen.refl

lemma sse_trans {R : Subring ℝ} {m n p : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin p) (Fin p) ℝ}
    (h1 : IsStrongShiftEquiv R A B) (h2 : IsStrongShiftEquiv R B C) :
    IsStrongShiftEquiv R A C := Relation.ReflTransGen.trans h1 h2

lemma sse_symm {R : Subring ℝ} {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (h : IsStrongShiftEquiv R A B) : IsStrongShiftEquiv R B A := by
  let Rel := fun X Y : Σ d : ℕ, Matrix (Fin d) (Fin d) ℝ => Lag1Equiv R X.2 Y.2
  have hgen : ∀ X Y : Σ d : ℕ, Matrix (Fin d) (Fin d) ℝ,
      Relation.ReflTransGen Rel X Y → Relation.ReflTransGen Rel Y X := by
    intro X Y hXY
    induction hXY with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (lag1Equiv_symm hstep) ih
  exact hgen ⟨m, A⟩ ⟨n, B⟩ h

lemma se_of_sse {R : Subring ℝ} {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA_R : ∀ i j, A i j ∈ R)
    (h : IsStrongShiftEquiv R A B) : IsShiftEquiv R A B := by
  let Rel := fun X Y : Σ d : ℕ, Matrix (Fin d) (Fin d) ℝ => Lag1Equiv R X.2 Y.2
  have hgen : ∀ (X Y : Σ d : ℕ, Matrix (Fin d) (Fin d) ℝ),
      (∀ i j, X.2 i j ∈ R) → Relation.ReflTransGen Rel X Y → IsShiftEquiv R X.2 Y.2 := by
    intro X Y hX hXY
    induction hXY with
    | refl =>
      refine ⟨1, 1, X.2, le_rfl, ?_, hX, by simp, by simp, by simp, by simp⟩
      intro i j; simp only [Matrix.one_apply]; split_ifs; exact R.one_mem; exact R.zero_mem
    | @tail Y Z _ hstep ih =>
      rcases ih with ⟨ℓ, P, Q, hℓ, hP, hQ, hXP, hYQ, hPQ, hQP⟩
      rcases hstep with ⟨U, V, hU, hV, hY_eq, hZ_eq⟩
      refine ⟨ℓ + 1, P * U, V * Q, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i j; rw [Matrix.mul_apply]; exact R.sum_mem fun t _ => R.mul_mem (hP i t) (hU t j)
      · intro i j; rw [Matrix.mul_apply]; exact R.sum_mem fun t _ => R.mul_mem (hV i t) (hQ t j)
      · calc X.2 * (P * U) = (X.2 * P) * U := (Matrix.mul_assoc _ _ _).symm
          _ = (P * Y.2) * U := by rw [hXP]
          _ = P * (U * V * U) := by rw [hY_eq, Matrix.mul_assoc]
          _ = (P * U) * (V * U) := by simp [Matrix.mul_assoc]
          _ = (P * U) * Z.2 := by rw [hZ_eq]
      · calc Z.2 * (V * Q) = (V * U) * (V * Q) := by rw [hZ_eq]
          _ = V * (U * V) * Q := by simp [Matrix.mul_assoc]
          _ = V * (Y.2 * Q) := by rw [← hY_eq, Matrix.mul_assoc]
          _ = V * (Q * X.2) := by rw [hYQ]
          _ = (V * Q) * X.2 := (Matrix.mul_assoc _ _ _).symm
      · calc (P * U) * (V * Q) = P * (U * V) * Q := by simp [Matrix.mul_assoc]
          _ = (P * Y.2) * Q := by rw [← hY_eq]
          _ = (X.2 * P) * Q := by rw [← hXP]
          _ = X.2 * (P * Q) := Matrix.mul_assoc _ _ _
          _ = X.2 * X.2 ^ ℓ := by rw [hPQ]
          _ = X.2 ^ (ℓ + 1) := (pow_succ' X.2 ℓ).symm
      · have hVU_pow : ∀ t : ℕ, V * (U * V) ^ t * U = (V * U) ^ (t + 1) := fun t => by
          induction t with
          | zero => simp
          | succ t iht =>
            calc V * (U * V) ^ (t + 1) * U = V * ((U * V) ^ t * (U * V)) * U := by rw [pow_succ]
              _ = (V * (U * V) ^ t * U) * (V * U) := by simp [Matrix.mul_assoc]
              _ = (V * U) ^ (t + 1) * (V * U) := by rw [iht]
              _ = (V * U) ^ (t + 2) := (pow_succ _ _).symm
        calc (V * Q) * (P * U) = V * (Q * P) * U := by simp [Matrix.mul_assoc]
          _ = V * Y.2 ^ ℓ * U := by rw [hQP]
          _ = V * (U * V) ^ ℓ * U := by rw [hY_eq]
          _ = (V * U) ^ (ℓ + 1) := hVU_pow ℓ
          _ = Z.2 ^ (ℓ + 1) := by rw [hZ_eq]
  exact hgen ⟨m, A⟩ ⟨n, B⟩ hA_R h

lemma sse_of_similar_K {K : Subfield ℝ} {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) K} (hsim : MatrixSimilar A B) :
    IsStrongShiftEquiv K.toSubring (A.map (algebraMap K ℝ)) (B.map (algebraMap K ℝ)) := by
  rcases hsim with ⟨P, hP, hAP⟩
  have hA : A = (P * B) * P⁻¹ := by
    calc A = (A * P) * P⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP, Matrix.mul_one]
      _ = (P * B) * P⁻¹ := by rw [hAP]
  have hB : B = P⁻¹ * (P * B) := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP, Matrix.one_mul]
  have hmul : ∀ X Y : Matrix (Fin n) (Fin n) K,
      (X * Y).map (algebraMap K ℝ) = X.map (algebraMap K ℝ) * Y.map (algebraMap K ℝ) :=
    fun X Y => by ext i j; simp [Matrix.mul_apply]
  refine Relation.ReflTransGen.single ⟨(P * B).map (algebraMap K ℝ), P⁻¹.map (algebraMap K ℝ),
    fun i j => ((P * B) i j).2, fun i j => (P⁻¹ i j).2, ?_, ?_⟩
  · rw [← hmul, ← hA]
  · rw [← hmul, ← hB]

/-- Every `IsNonsingularPart B_ns A` over `K` implies `IsStrongShiftEquiv K.toSubring B_ns A`! -/
theorem sse_of_isNonsingularPart {K : Subfield ℝ} {k D : ℕ}
    {B_ns : Matrix (Fin k) (Fin k) K} {A : Matrix (Fin D) (Fin D) K}
    (hns : IsNonsingularPart B_ns A) :
    IsStrongShiftEquiv K.toSubring (B_ns.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) := by
  rcases hns with ⟨_, r, hr, N, hNr, hsim⟩
  suffices hnil : ∀ (r : ℕ) (D : ℕ) (hr : k + r = D) (N : Matrix (Fin r) (Fin r) K),
      N ^ r = 0 → IsStrongShiftEquiv K.toSubring
        (B_ns.map (algebraMap K ℝ)) ((blockDiagMat hr B_ns N).map (algebraMap K ℝ)) by
    exact sse_trans (hnil r D hr N hNr) (sse_symm (sse_of_similar_K hsim))
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro D hr N hNr
    by_cases hr0 : r = 0
    · subst hr0
      have hDk : k = D := by omega
      subst hDk
      have heq : B_ns = blockDiagMat hr B_ns N := by ext i j; simp [blockDiagMat, i.isLt, j.isLt]
      rw [← heq]; exact sse_refl _
    · -- Since N ^ r = 0 and r ≥ 1, det N = 0 so finrank (range N) < r!
      let S : Submodule K (Fin r → K) := LinearMap.range N.mulVecLin
      set r' := Module.finrank K S
      have hr'_lt : r' < r := by
        have hlt_top : S < ⊤ := by
          refine lt_top_iff_ne_top.mpr fun htop => ?_
          have hsurj : Function.Surjective N.mulVecLin := LinearMap.range_eq_top.mp htop
          have hinj : Function.Injective N.mulVecLin := LinearMap.injective_iff_surjective.mpr hsurj
          have hpow_inj : Function.Injective (N ^ r).mulVecLin := by
            have hpow_eq : ∀ m : ℕ, (N ^ m).mulVecLin = (N.mulVecLin) ^ m := fun m => by
              induction m with
              | zero => ext v i; simp
              | succ t iht => rw [pow_succ, pow_succ, ← iht]; ext v i; simp [Module.End.mul_apply]
            have hpow_iter : ∀ m : ℕ, ⇑((N.mulVecLin) ^ m) = (⇑N.mulVecLin)^[m] := fun m => by
              induction m with
              | zero => rfl
              | succ t iht => ext v; rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', iht]
            rw [hpow_eq r, hpow_iter r]
            exact hinj.iterate r
          have h0 : Pi.single (⟨0, by omega⟩ : Fin r) (1 : K) = 0 :=
            hpow_inj (by rw [hNr]; ext i; simp)
          have h00 := congrFun h0 ⟨0, by omega⟩
          simp at h00
        have := Submodule.finrank_lt_finrank_of_lt hlt_top
        simpa [r'] using this
      let b : Module.Basis (Fin r') K S := Module.finBasis K S
      let E : Matrix (Fin r) (Fin r') K := fun i j => (b j : Fin r → K) i
      let F : Matrix (Fin r') (Fin r) K := fun i j =>
        b.repr ⟨N.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ i
      have hEF : E * F = N := by
        ext i j
        have h1 : (E * F) i j = ((∑ t : Fin r', F t j • b t : S) : Fin r → K) i := by
          rw [Matrix.mul_apply, Submodule.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [E, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
          exact mul_comm _ _
        rw [h1]
        have h2 : ∑ t : Fin r', F t j • b t = ⟨N.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ :=
          b.sum_repr _
        rw [h2]; simp [Matrix.mulVec_single]
      have hE_inj : Function.Injective E.mulVecLin := by
        intro u v huv
        have h1 : (∑ t : Fin r', u t • b t : S) = ∑ t : Fin r', v t • b t := by
          apply Subtype.ext; funext i
          have hi : ∑ t : Fin r', E i t * u t = ∑ t : Fin r', E i t * v t := congrFun huv i
          rw [Submodule.coe_sum, Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
          have hL : ∑ t : Fin r', (u t • b t : S).1 i = ∑ t : Fin r', E i t * u t :=
            Finset.sum_congr rfl fun t _ => by
              simp only [E, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]; exact mul_comm _ _
          have hR : ∑ t : Fin r', (v t • b t : S).1 i = ∑ t : Fin r', E i t * v t :=
            Finset.sum_congr rfl fun t _ => by
              simp only [E, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]; exact mul_comm _ _
          rw [hL, hR]; exact hi
        have h2 := congrArg b.repr h1
        funext t
        have h3 := congrFun (congrArg DFunLike.coe h2) t
        simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
          Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply] at h3
        simpa using h3
      let N' : Matrix (Fin r') (Fin r') K := F * E
      have hEN'_pow : ∀ m : ℕ, E * N' ^ m = N ^ m * E := fun m => by
        induction m with
        | zero => simp
        | succ m ihm =>
          calc E * N' ^ (m + 1) = (E * N' ^ m) * (F * E) := by rw [pow_succ, Matrix.mul_assoc]
            _ = (N ^ m * E) * (F * E) := by rw [ihm]
            _ = N ^ m * (E * F) * E := by simp [Matrix.mul_assoc]
            _ = N ^ m * N * E := by rw [hEF]
            _ = N ^ (m + 1) * E := by rw [pow_succ]
      have hN'_pow_r : N' ^ r = 0 := by
        ext i j
        have hcol : (E * N' ^ r).mulVec (Pi.single j 1) = 0 := by
          rw [hEN'_pow, hNr, Matrix.zero_mul, Matrix.zero_mulVec]
        rw [← Matrix.mulVec_mulVec] at hcol
        have h0 : (N' ^ r).mulVec (Pi.single j 1) = 0 := hE_inj (by simpa [Matrix.mulVecLin_apply] using hcol)
        simpa [Matrix.mulVec_single] using congrFun h0 i
      have hN'_nil : N' ^ r' = 0 := nilpotent_pow_dim_eq_zero N' r hN'_pow_r
      -- Lag-1 step: B_ns ⊕ N = (B_ns ⊕ E) * (I_k ⊕ F), reverse = B_ns ⊕ N'!
      let D' := k + r'
      let U : Matrix (Fin D) (Fin D') K := fun i j =>
        if hi : i.val < k then
          if hj : j.val < k then B_ns ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
        else if hj : j.val < k then 0
        else E ⟨i.val - k, by omega⟩ ⟨j.val - k, by omega⟩
      let V : Matrix (Fin D') (Fin D) K := fun i j =>
        if hi : i.val < k then
          if hj : j.val < k then (if i.val = j.val then 1 else 0) else 0
        else if hj : j.val < k then 0
        else F ⟨i.val - k, by omega⟩ ⟨j.val - k, by omega⟩
      have hUV : U * V = blockDiagMat hr B_ns N := by
        refine Matrix.ext fun i j => ?_
        rw [Matrix.mul_apply]
        let e := finSumFinEquiv.trans (finCongr (rfl : k + r' = D'))
        rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · have hR0 : ∑ t : Fin r', U i (e (Sum.inr t)) * V (e (Sum.inr t)) j = 0 :=
            Finset.sum_eq_zero fun t _ => by
              have ht : ¬ (e (Sum.inr t)).val < k := by simp [e, finSumFinEquiv_apply_right]
              simp [U, hi, ht]
          rw [hR0, add_zero, Finset.sum_eq_single ⟨j.val, hj⟩]
          · simp [U, V, e, hi, hj, blockDiagMat]
          · intro t _ ht
            have hne : t.val ≠ j.val := fun h => ht (Fin.ext h)
            simp [U, V, e, hi, hj, t.isLt, hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · have hL0 : ∑ t : Fin k, U i (e (Sum.inl t)) * V (e (Sum.inl t)) j = 0 :=
            Finset.sum_eq_zero fun t _ => by simp [V, e, t.isLt, hj]
          have hR0 : ∑ t : Fin r', U i (e (Sum.inr t)) * V (e (Sum.inr t)) j = 0 :=
            Finset.sum_eq_zero fun t _ => by
              have ht : ¬ (e (Sum.inr t)).val < k := by simp [e, finSumFinEquiv_apply_right]
              simp [U, hi, ht]
          rw [hL0, hR0, add_zero]; simp [blockDiagMat, hi, hj]
        · have hL0 : ∑ t : Fin k, U i (e (Sum.inl t)) * V (e (Sum.inl t)) j = 0 :=
            Finset.sum_eq_zero fun t _ => by simp [U, e, hi, t.isLt]
          have hR0 : ∑ t : Fin r', U i (e (Sum.inr t)) * V (e (Sum.inr t)) j = 0 :=
            Finset.sum_eq_zero fun t _ => by
              have ht : ¬ (e (Sum.inr t)).val < k := by simp [e, finSumFinEquiv_apply_right]
              simp [V, hj, ht]
          rw [hL0, hR0, add_zero]; simp [blockDiagMat, hi, hj]
        · have hL0 : ∑ t : Fin k, U i (e (Sum.inl t)) * V (e (Sum.inl t)) j = 0 :=
            Finset.sum_eq_zero fun t _ => by simp [U, e, hi, t.isLt]
          rw [hL0, zero_add]
          have hi' : i.val - k < r := by omega
          have hj' : j.val - k < r := by omega
          simp only [blockDiagMat, hi, hj, ↓reduceDIte, hi', hj', ← hEF, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun t _ => ?_
          have ht : ¬ (e (Sum.inr t)).val < k := by simp [e, finSumFinEquiv_apply_right]
          have htv : (e (Sum.inr t)).val - k = t.val := by simp [e, finSumFinEquiv_apply_right]
          simp [U, V, hi, hj, ht, htv]
      have hVU : V * U = blockDiagMat (rfl : k + r' = D') B_ns N' := by
        refine Matrix.ext fun i j => ?_
        rw [Matrix.mul_apply]
        let e := finSumFinEquiv.trans (finCongr hr)
        rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · have hR0 : ∑ t : Fin r, V i (e (Sum.inr t)) * U (e (Sum.inr t)) j = 0 :=
            Finset.sum_eq_zero fun t _ => by
              have ht : ¬ (e (Sum.inr t)).val < k := by simp [e, finSumFinEquiv_apply_right]
              simp [V, hi, ht]
          rw [hR0, add_zero, Finset.sum_eq_single ⟨i.val, hi⟩]
          · simp [U, V, e, hi, hj, blockDiagMat]
          · intro t _ ht
            have hne : i.val ≠ t.val := fun h => ht (Fin.ext h.symm)
            simp [U, V, e, hi, hj, t.isLt, hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · have hL0 : ∑ t : Fin k, V i (e (Sum.inl t)) * U (e (Sum.inl t)) j = 0 :=
            Finset.sum_eq_zero fun t _ => by simp [U, e, t.isLt, hj]
          have hR0 : ∑ t : Fin r, V i (e (Sum.inr t)) * U (e (Sum.inr t)) j = 0 :=
            Finset.sum_eq_zero fun t _ => by
              have ht : ¬ (e (Sum.inr t)).val < k := by simp [e, finSumFinEquiv_apply_right]
              simp [V, hi, ht]
          rw [hL0, hR0, add_zero]; simp [blockDiagMat, hi, hj]
        · have hL0 : ∑ t : Fin k, V i (e (Sum.inl t)) * U (e (Sum.inl t)) j = 0 :=
            Finset.sum_eq_zero fun t _ => by simp [V, e, hi, t.isLt]
          have hR0 : ∑ t : Fin r, V i (e (Sum.inr t)) * U (e (Sum.inr t)) j = 0 :=
            Finset.sum_eq_zero fun t _ => by
              have ht : ¬ (e (Sum.inr t)).val < k := by simp [e, finSumFinEquiv_apply_right]
              simp [U, hj, ht]
          rw [hL0, hR0, add_zero]; simp [blockDiagMat, hi, hj]
        · have hL0 : ∑ t : Fin k, V i (e (Sum.inl t)) * U (e (Sum.inl t)) j = 0 :=
            Finset.sum_eq_zero fun t _ => by simp [V, e, hi, t.isLt]
          rw [hL0, zero_add]
          have hi' : i.val - k < r' := by omega
          have hj' : j.val - k < r' := by omega
          simp only [blockDiagMat, hi, hj, ↓reduceDIte, hi', hj', N', Matrix.mul_apply]
          refine Finset.sum_congr rfl fun t _ => ?_
          have ht : ¬ (e (Sum.inr t)).val < k := by simp [e, finSumFinEquiv_apply_right]
          have htv : (e (Sum.inr t)).val - k = t.val := by simp [e, finSumFinEquiv_apply_right]
          simp [U, V, hi, hj, ht, htv]
      have hlag : Lag1Equiv K.toSubring
          ((blockDiagMat (rfl : k + r' = D') B_ns N').map (algebraMap K ℝ))
          ((blockDiagMat hr B_ns N).map (algebraMap K ℝ)) := by
        refine ⟨V.map (algebraMap K ℝ), U.map (algebraMap K ℝ),
          fun i j => (V i j).2, fun i j => (U i j).2, ?_, ?_⟩
        · ext i j; rw [← hVU]; simp [Matrix.mul_apply]
        · ext i j; rw [← hUV]; simp [Matrix.mul_apply]
      exact sse_trans (ih r' hr'_lt D' rfl N' hN'_nil) (Relation.ReflTransGen.single hlag)

theorem se_and_sse_of_common_nonsing {K : Subfield ℝ} {k n D : ℕ}
    {B_ns : Matrix (Fin k) (Fin k) K}
    {B : Matrix (Fin n) (Fin n) K} {A : Matrix (Fin D) (Fin D) K}
    (hB : IsNonsingularPart B_ns B) (hA : IsNonsingularPart B_ns A) :
    IsShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) ∧
    IsStrongShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) := by
  have hsse := sse_trans (sse_symm (sse_of_isNonsingularPart hB)) (sse_of_isNonsingularPart hA)
  exact ⟨se_of_sse (fun i j => (B i j).2) hsse, hsse⟩

/-! ### Part 5: Positive Perron Eigenvector & Kernel-Block Extraction over `K` -/

/-- Positive right eigenvector from `IsLeftPerronKernelNonsing`: take `|last col of P|`,
normalize by `vᵀ |last col|`. -/
lemma right_perron_of_isLeftPerronKernelNonsing {K : Subfield ℝ} {n d : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {β : K} {v : Fin n → K} {B : Matrix (Fin d) (Fin d) K}
    (h : IsLeftPerronKernelNonsing A β v B) :
    ∃ u : Fin n → K, (∀ j : Fin n, 0 < (u j : ℝ)) ∧
      (∀ j : Fin n, ∑ t : Fin n, A j t * u t = β * u j) ∧
      ∑ t : Fin n, v t * u t = 1 := by
  rcases h with ⟨hAirr, hβ, hv_pos, hv_left, m, hm, C, P, hP_unit, _, hAP, _⟩
  let lastIdx : Fin n := ⟨m, by omega⟩
  let w : Fin n → K := fun i => P i lastIdx
  have hw_eig : ∀ i : Fin n, ∑ t : Fin n, A i t * w t = β * w i := by
    intro i
    have h1 := congrFun (congrFun hAP i) lastIdx
    simp only [Matrix.mul_apply] at h1
    have hR : ∑ j : Fin n, P i j * blockDiagMat hm C (fun _ _ => β) j lastIdx =
        P i lastIdx * blockDiagMat hm C (fun _ _ => β) lastIdx lastIdx := by
      rw [Finset.sum_eq_single lastIdx]
      · intro j _ hj
        have hlt : j.val < m := by have := j.isLt; have : j.val ≠ m := fun hc => hj (Fin.ext hc); omega
        simp [blockDiagMat, lastIdx, hlt]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hbd : blockDiagMat hm C (fun _ _ => β) lastIdx lastIdx = β := by
      simp [blockDiagMat, lastIdx]
    rw [hR, hbd, mul_comm] at h1; exact h1
  have hw_ne : ∃ i₀ : Fin n, w i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hdet0 : P.det = 0 := Matrix.det_eq_zero_of_column_eq_zero lastIdx hall
    exact hP_unit.ne_zero hdet0
  let aw : Fin n → K := fun i => if 0 ≤ (w i : ℝ) then w i else -w i
  have haw_val : ∀ i : Fin n, (aw i : ℝ) = |(w i : ℝ)| := fun i => by
    dsimp [aw]; split_ifs with h0
    · exact (abs_of_nonneg h0).symm
    · push Not at h0; exact (abs_of_neg h0).symm
  have haw_nn : ∀ i : Fin n, 0 ≤ (aw i : ℝ) := fun i => by rw [haw_val]; exact abs_nonneg _
  have hle : ∀ i : Fin n, (β : ℝ) * (aw i : ℝ) ≤ ∑ t : Fin n, (A i t : ℝ) * (aw t : ℝ) := by
    intro i
    have heigR : ∑ t : Fin n, (A i t : ℝ) * (w t : ℝ) = (β : ℝ) * (w i : ℝ) := by
      have h1 := congrArg (fun x : K => (x : ℝ)) (hw_eig i)
      simpa only [AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul] using h1
    rw [haw_val, ← abs_of_pos hβ, ← abs_mul, ← heigR]
    calc |∑ t : Fin n, (A i t : ℝ) * (w t : ℝ)|
        ≤ ∑ t : Fin n, |(A i t : ℝ) * (w t : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t : Fin n, (A i t : ℝ) * (aw t : ℝ) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hnn : 0 ≤ (A i t : ℝ) := hAirr.2.1 i t
          rw [abs_mul, abs_of_nonneg hnn, haw_val]
  have hsum_eq : ∑ i : Fin n, (v i : ℝ) * ((∑ t : Fin n, (A i t : ℝ) * (aw t : ℝ)) - (β : ℝ) * (aw i : ℝ)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have hswap : ∑ i : Fin n, ∑ t : Fin n, (v i : ℝ) * ((A i t : ℝ) * (aw t : ℝ)) =
        ∑ t : Fin n, (∑ i : Fin n, (v i : ℝ) * (A i t : ℝ)) * (aw t : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hswap]
    have hleftR : ∀ t : Fin n, ∑ i : Fin n, (v i : ℝ) * (A i t : ℝ) = (β : ℝ) * (v t : ℝ) := fun t => by
      have h1 := congrArg (fun x : K => (x : ℝ)) (hv_left t)
      simpa only [AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul] using h1
    simp_rw [hleftR]
    have h2 : ∑ t : Fin n, (β : ℝ) * (v t : ℝ) * (aw t : ℝ) =
        ∑ i : Fin n, (v i : ℝ) * ((β : ℝ) * (aw i : ℝ)) :=
      Finset.sum_congr rfl fun i _ => by ring
    linarith
  have haw_eig : ∀ i : Fin n, ∑ t : Fin n, A i t * aw t = β * aw i := by
    intro i
    apply Subtype.ext
    have hzero : (v i : ℝ) * ((∑ t : Fin n, (A i t : ℝ) * (aw t : ℝ)) - (β : ℝ) * (aw i : ℝ)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hv_pos j).le (sub_nonneg.mpr (hle j))).mp
        hsum_eq i (Finset.mem_univ i)
    have hdiff0 : (∑ t : Fin n, (A i t : ℝ) * (aw t : ℝ)) - (β : ℝ) * (aw i : ℝ) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (hv_pos i).ne'
    simpa using sub_eq_zero.mp hdiff0
  have haw_pos : ∀ i : Fin n, 0 < (aw i : ℝ) := by
    rcases hw_ne with ⟨i₀, hi₀⟩
    have hi₀_pos : 0 < (aw i₀ : ℝ) := by
      rw [haw_val]; exact abs_pos.mpr (fun h => hi₀ (Subtype.ext h))
    have hpow_eig : ∀ p : ℕ, ∀ i : Fin n,
        ∑ t : Fin n, ((A.map (algebraMap K ℝ)) ^ p) i t * (aw t : ℝ) = (β : ℝ) ^ p * (aw i : ℝ) := by
      intro p
      induction p with
      | zero => intro i; simp [Matrix.one_apply]
      | succ p ih =>
        intro i
        rw [pow_succ', pow_succ']
        have hmul : ∑ t : Fin n, (A.map (algebraMap K ℝ) * (A.map (algebraMap K ℝ)) ^ p) i t * (aw t : ℝ) =
            ∑ s : Fin n, (A i s : ℝ) * ∑ t : Fin n, ((A.map (algebraMap K ℝ)) ^ p) s t * (aw t : ℝ) := by
          simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by
            change (A i s : ℝ) * ((A.map (algebraMap K ℝ)) ^ p) s t * (aw t : ℝ) =
              (A i s : ℝ) * (((A.map (algebraMap K ℝ)) ^ p) s t * (aw t : ℝ))
            ring
        rw [hmul]
        simp_rw [ih]
        have heigR : ∑ s : Fin n, (A i s : ℝ) * (aw s : ℝ) = (β : ℝ) * (aw i : ℝ) := by
          have h1 := congrArg (fun x : K => (x : ℝ)) (haw_eig i)
          simpa only [AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul] using h1
        calc ∑ s : Fin n, (A i s : ℝ) * ((β : ℝ) ^ p * (aw s : ℝ))
            = (β : ℝ) ^ p * ∑ s : Fin n, (A i s : ℝ) * (aw s : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
          _ = (β : ℝ) ^ p * ((β : ℝ) * (aw i : ℝ)) := by rw [heigR]
          _ = (β : ℝ) * (β : ℝ) ^ p * (aw i : ℝ) := by ring
    intro i
    rcases hAirr.2.2 i i₀ with ⟨p, _, hAp_pos⟩
    have hAp_nn : ∀ t : Fin n, 0 ≤ ((A.map (algebraMap K ℝ)) ^ p) i t * (aw t : ℝ) := by
      intro t
      have hpow_nn : ∀ m : ℕ, ∀ a b : Fin n, 0 ≤ ((A.map (algebraMap K ℝ)) ^ m) a b := fun m => by
        induction m with
        | zero => intro a b; simp [Matrix.one_apply]; split_ifs <;> norm_num
        | succ m ihm =>
          intro a b; rw [pow_succ, Matrix.mul_apply]
          exact Finset.sum_nonneg fun s _ => mul_nonneg (ihm a s) (hAirr.2.1 s b)
      exact mul_nonneg (hpow_nn p i t) (haw_nn t)
    have hsum_pos : 0 < (β : ℝ) ^ p * (aw i : ℝ) := by
      rw [← hpow_eig p i]
      exact lt_of_lt_of_le (mul_pos hAp_pos hi₀_pos) (Finset.single_le_sum (fun t _ => hAp_nn t) (Finset.mem_univ i₀))
    exact pos_of_mul_pos_right hsum_pos (pow_nonneg hβ.le p)
  set c : K := ∑ t : Fin n, v t * aw t
  have hc_pos : 0 < (c : ℝ) := by
    have : 0 < n := hAirr.1
    have hval : (c : ℝ) = ∑ t : Fin n, (v t : ℝ) * (aw t : ℝ) := by simp [c]
    rw [hval]
    exact Finset.sum_pos (fun t _ => mul_pos (hv_pos t) (haw_pos t)) ⟨⟨0, this⟩, Finset.mem_univ _⟩
  have hc_ne : c ≠ 0 := fun h => hc_pos.ne' (by rw [h]; rfl)
  refine ⟨fun t => c⁻¹ * aw t, ?_, ?_, ?_⟩
  · intro j; change 0 < ((c : ℝ)⁻¹ * (aw j : ℝ)); exact mul_pos (inv_pos.mpr hc_pos) (haw_pos j)
  · intro j
    calc ∑ t : Fin n, A j t * (c⁻¹ * aw t) = c⁻¹ * ∑ t : Fin n, A j t * aw t := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      _ = c⁻¹ * (β * aw j) := by rw [haw_eig j]
      _ = β * (c⁻¹ * aw j) := by ring
  · calc
      ∑ t : Fin n, v t * (c⁻¹ * aw t) = c⁻¹ * ∑ t : Fin n, v t * aw t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      _ = c⁻¹ * c := rfl
      _ = 1 := inv_mul_cancel₀ hc_ne

/-- Extract positive left and right Perron eigenvectors in `K_+^D` for a primitive matrix
`A ∈ M_D(K_{\ge 0})` with known Perron root `β ∈ K_+`. -/
theorem left_right_perron_of_primitive_K {K : Subfield ℝ} {D k : ℕ}
    (A : Matrix (Fin D) (Fin D) K) (Λ : Fin k → ℂ) (i₀ : Fin k) (β : K)
    (hprim : IsPrimitive (A.map (algebraMap K ℝ)))
    (hspec : HasNonzeroSpectrum (A.map (algebraMap K ℝ)) Λ)
    (hβ : 0 < (β : ℝ)) (hi₀ : Λ i₀ = ((β : ℝ) : ℂ))
    (hdom : ∀ j : Fin k, j ≠ i₀ → ‖Λ j‖ < (β : ℝ)) :
    ∃ v u : Fin D → K,
      (∀ j : Fin D, 0 < (v j : ℝ)) ∧ (∀ j : Fin D, 0 < (u j : ℝ)) ∧
      (∀ j : Fin D, ∑ t : Fin D, v t * A t j = β * v j) ∧
      (∀ j : Fin D, ∑ t : Fin D, A j t * u t = β * u j) ∧
      ∑ t : Fin D, v t * u t = 1 := by
  let A_R := A.map (algebraMap K ℝ)
  -- Step 1: Real right Perron eigenvector u_R > 0 with eigenvalue lam1 = β
  obtain ⟨lam1, u_R, hlam1_pos, huR_pos, huR_eig, hpf_dom, _⟩ := perron_frobenius_eigenvector A_R hprim
  have hcp_β : A.charpoly.eval β = 0 := by
    apply (algebraMap K ℂ).injective
    have hmap : A.map (algebraMap K ℂ) = A_R.map Complex.ofReal := by ext i j; rfl
    rw [← Polynomial.eval_map_apply, ← Matrix.charpoly_map, hmap, hspec.2.2, map_zero,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have hp0 : (pPoly Λ).eval ((β : ℝ) : ℂ) = 0 := by
      unfold pPoly; rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
      exact ⟨i₀, Finset.mem_univ _, by simp [hi₀]⟩
    change ((β : ℝ) : ℂ) ^ (D - k) * (pPoly Λ).eval ((β : ℝ) : ℂ) = 0
    rw [hp0, mul_zero]
  have hscK : Matrix.scalar (Fin D) β = β • (1 : Matrix (Fin D) (Fin D) K) := by
    refine Matrix.ext fun i j => ?_; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  have hlam1_eq : lam1 = (β : ℝ) := by
    -- lam1 is a root of charpoly(A_R) so lam1 = β or lam1 = Λ j; also ‖β‖ ≤ lam1!
    have hβ_le : (β : ℝ) ≤ lam1 := by
      have hdet0 : ((β : K) • (1 : Matrix (Fin D) (Fin D) K) - A).det = 0 := by
        rw [← hscK, ← Matrix.eval_charpoly]; exact hcp_β
      rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨w, hw_ne, hw0⟩
      let wC : Fin D → ℂ := fun i => ((w i : ℝ) : ℂ)
      have hwC_ne : wC ≠ 0 := fun h => hw_ne (funext fun i => Subtype.ext (Complex.ofReal_eq_zero.mp (congrFun h i)))
      have hwC_eig : (A_R.map Complex.ofReal).mulVec wC = ((β : ℝ) : ℂ) • wC := by
        funext i
        have hi := congrFun hw0 i
        have h1 : ∑ t : Fin D, A i t * w t = β * w i := by
          have : (β • (1 : Matrix (Fin D) (Fin D) K)).mulVec w i - A.mulVec w i = 0 := by
            simpa only [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply] using hi
          rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at this
          simpa only [Matrix.mulVec, dotProduct] using (sub_eq_zero.mp this).symm
        have h2 : ∑ t : Fin D, ((A i t : ℝ) : ℂ) * ((w t : ℝ) : ℂ) = ((β : ℝ) : ℂ) * ((w i : ℝ) : ℂ) := by
          have h3 := congrArg (fun x : K => ((x : ℝ) : ℂ)) h1
          simpa only [AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul, Complex.ofReal_sum, Complex.ofReal_mul] using h3
        change ∑ t : Fin D, ((A i t : ℝ) : ℂ) * ((w t : ℝ) : ℂ) = ((β : ℝ) : ℂ) * ((w i : ℝ) : ℂ)
        exact h2
      have hdom1 := (hpf_dom ((β : ℝ) : ℂ) wC hwC_ne hwC_eig).1
      simpa [Complex.norm_real, Real.norm_of_nonneg hβ.le] using hdom1
    -- lam1 is a root of charpoly(A_R)
    have hlam1_root : (A_R.map Complex.ofReal).charpoly.eval (lam1 : ℂ) = 0 := by
      have hscC : Matrix.scalar (Fin D) (lam1 : ℂ) = (lam1 : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
        ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      have hdet0 : ((lam1 : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) - A_R.map Complex.ofReal).det = 0 := by
        apply Matrix.exists_mulVec_eq_zero_iff.mp
        refine ⟨fun i => (u_R i : ℂ), fun h => (huR_pos ⟨0, hprim.1⟩).ne' (Complex.ofReal_eq_zero.mp (congrFun h ⟨0, hprim.1⟩)), ?_⟩
        funext i
        have hi := congrFun huR_eig i
        have h1 : ∑ t : Fin D, (A_R i t : ℂ) * (u_R t : ℂ) = (lam1 : ℂ) * (u_R i : ℂ) := by
          have h2 := congrArg Complex.ofReal hi
          simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
            Complex.ofReal_mul] using h2
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]
        change (lam1 : ℂ) * (u_R i : ℂ) - ∑ t : Fin D, (A_R i t : ℂ) * (u_R t : ℂ) = 0
        rw [h1, sub_self]
      rw [Matrix.eval_charpoly, hscC]; exact hdet0
    rw [hspec.2.2, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hlam1_root
    have hpow_ne : (lam1 : ℂ) ^ (D - k) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hlam1_pos.ne')
    have hp0 := (mul_eq_zero.mp hlam1_root).resolve_left hpow_ne
    unfold pPoly at hp0
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hp0
    rcases hp0 with ⟨j, _, hj⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
    by_cases hji : j = i₀
    · subst hji; rw [hi₀] at hj; exact Complex.ofReal_injective hj
    · exfalso
      have hlt := hdom j hji
      rw [← hj, Complex.norm_real, Real.norm_of_nonneg hlam1_pos.le] at hlt
      linarith
  rw [hlam1_eq] at huR_eig
  -- Step 2: Find nonzero left eigenvector w ∈ K^D of Aᵀ with eigenvalue β, take |w| > 0!
  have hdetT0 : (β • (1 : Matrix (Fin D) (Fin D) K) - A.transpose).det = 0 := by
    have htr : (β • (1 : Matrix (Fin D) (Fin D) K) - A.transpose) = (β • (1 : Matrix (Fin D) (Fin D) K) - A).transpose := by
      ext i j; simp [Matrix.one_apply, eq_comm]
    rw [htr, Matrix.det_transpose, ← hscK, ← Matrix.eval_charpoly]; exact hcp_β
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdetT0 with ⟨w, hw_ne, hw0⟩
  have hw_left : ∀ j : Fin D, ∑ t : Fin D, w t * A t j = β * w j := by
    intro j
    have hj := congrFun hw0 j
    have : (β • (1 : Matrix (Fin D) (Fin D) K)).mulVec w j - A.transpose.mulVec w j = 0 := by
      simpa only [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply] using hj
    have h1 := sub_eq_zero.mp this
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : ∑ t : Fin D, A t j * w t = β * w j := by
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using h1.symm
    rw [← h2]; refine Finset.sum_congr rfl fun t _ => mul_comm _ _
  let v : Fin D → K := fun i => if 0 ≤ (w i : ℝ) then w i else -w i
  have hv_val : ∀ i : Fin D, (v i : ℝ) = |(w i : ℝ)| := fun i => by
    dsimp [v]; split_ifs with h0
    · exact (abs_of_nonneg h0).symm
    · push Not at h0; exact (abs_of_neg h0).symm
  have hle : ∀ j : Fin D, (β : ℝ) * (v j : ℝ) ≤ ∑ t : Fin D, (v t : ℝ) * (A t j : ℝ) := by
    intro j
    have heigR : ∑ t : Fin D, (w t : ℝ) * (A t j : ℝ) = (β : ℝ) * (w j : ℝ) := by
      have h1 := congrArg (fun x : K => (x : ℝ)) (hw_left j)
      simpa only [AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul] using h1
    rw [hv_val, ← abs_of_pos hβ, ← abs_mul, ← heigR]
    calc |∑ t : Fin D, (w t : ℝ) * (A t j : ℝ)|
        ≤ ∑ t : Fin D, |(w t : ℝ) * (A t j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t : Fin D, (v t : ℝ) * (A t j : ℝ) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hnn : 0 ≤ (A t j : ℝ) := hprim.2.1 t j
          rw [abs_mul, abs_of_nonneg hnn, hv_val]
  have hsum_eq : ∑ j : Fin D, ((∑ t : Fin D, (v t : ℝ) * (A t j : ℝ)) - (β : ℝ) * (v j : ℝ)) * u_R j = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    have hswap : ∑ j : Fin D, ∑ t : Fin D, (v t : ℝ) * (A t j : ℝ) * u_R j =
        ∑ t : Fin D, (v t : ℝ) * (∑ j : Fin D, (A t j : ℝ) * u_R j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hswap]
    have huR' : ∀ t : Fin D, ∑ j : Fin D, (A t j : ℝ) * u_R j = (β : ℝ) * u_R t := fun t => by
      have h1 := congrFun huR_eig t
      exact h1
    simp_rw [huR']
    have h2 : ∑ t : Fin D, (v t : ℝ) * ((β : ℝ) * u_R t) = ∑ j : Fin D, (β : ℝ) * (v j : ℝ) * u_R j :=
      Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hv_eig : ∀ j : Fin D, ∑ t : Fin D, v t * A t j = β * v j := by
    intro j; apply Subtype.ext
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => mul_nonneg (sub_nonneg.mpr (hle s)) (huR_pos s).le).mp
      hsum_eq j (Finset.mem_univ j)
    have hdiff0 := (mul_eq_zero.mp hzero).resolve_right (huR_pos j).ne'
    simpa only [AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul] using sub_eq_zero.mp hdiff0
  have hv_pos : ∀ j : Fin D, 0 < (v j : ℝ) := by
    have hex_nz : ∃ i₀ : Fin D, 0 < (v i₀ : ℝ) := by
      by_contra hall; push Not at hall
      exact hw_ne (funext fun i => Subtype.ext (abs_eq_zero.mp (le_antisymm (by rw [← hv_val]; exact hall i) (abs_nonneg _))))
    rcases hex_nz with ⟨j₀, hj₀_pos⟩
    rcases hprim.2.2 with ⟨p, _, hAp_pos⟩
    have hpow_left : ∀ m : ℕ, ∀ j : Fin D,
        ∑ t : Fin D, (v t : ℝ) * (A_R ^ m) t j = (β : ℝ) ^ m * (v j : ℝ) := fun m => by
      induction m with
      | zero => intro j; simp [Matrix.one_apply]
      | succ m ih =>
        intro j; rw [pow_succ, pow_succ]
        have hmul : ∑ t : Fin D, (v t : ℝ) * (A_R ^ m * A_R) t j =
            ∑ s : Fin D, (∑ t : Fin D, (v t : ℝ) * (A_R ^ m) t s) * (A s j : ℝ) := by
          simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by
            change (v t : ℝ) * ((A_R ^ m) t s * (A s j : ℝ)) = (v t : ℝ) * (A_R ^ m) t s * (A s j : ℝ); ring
        rw [hmul]; simp_rw [ih]
        have heigR : ∑ s : Fin D, (v s : ℝ) * (A s j : ℝ) = (β : ℝ) * (v j : ℝ) := by
          have h1 := congrArg (fun x : K => (x : ℝ)) (hv_eig j)
          simpa only [AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul] using h1
        calc ∑ s : Fin D, (β : ℝ) ^ m * (v s : ℝ) * (A s j : ℝ)
            = (β : ℝ) ^ m * ∑ s : Fin D, (v s : ℝ) * (A s j : ℝ) := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
          _ = (β : ℝ) ^ m * ((β : ℝ) * (v j : ℝ)) := by rw [heigR]
          _ = (β : ℝ) ^ m * (β : ℝ) * (v j : ℝ) := by ring
    intro j
    have hsum_pos : 0 < (β : ℝ) ^ p * (v j : ℝ) := by
      rw [← hpow_left p j]
      exact lt_of_lt_of_le (mul_pos hj₀_pos (hAp_pos j₀ j))
        (Finset.single_le_sum (f := fun t => (v t : ℝ) * (A_R ^ p) t j)
          (fun t _ => mul_nonneg (by rw [hv_val]; exact abs_nonneg _) (hAp_pos t j).le) (Finset.mem_univ j₀))
    exact pos_of_mul_pos_right hsum_pos (pow_nonneg hβ.le p)
  -- Step 3: Now extract positive right eigenvector u ∈ K_+^D using v > 0 and normalize vᵀ u = 1!
  have hdet0 : (β • (1 : Matrix (Fin D) (Fin D) K) - A).det = 0 := by
    rw [← hscK, ← Matrix.eval_charpoly]; exact hcp_β
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨z, hz_ne, hz0⟩
  have hz_eig : ∀ i : Fin D, ∑ t : Fin D, A i t * z t = β * z i := by
    intro i; have hi := congrFun hz0 i
    have : (β • (1 : Matrix (Fin D) (Fin D) K)).mulVec z i - A.mulVec z i = 0 := by
      simpa only [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply] using hi
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at this
    simpa only [Matrix.mulVec, dotProduct] using (sub_eq_zero.mp this).symm
  let az : Fin D → K := fun i => if 0 ≤ (z i : ℝ) then z i else -z i
  have haz_val : ∀ i : Fin D, (az i : ℝ) = |(z i : ℝ)| := fun i => by
    dsimp [az]; split_ifs with h0
    · exact (abs_of_nonneg h0).symm
    · push Not at h0; exact (abs_of_neg h0).symm
  have hle_z : ∀ i : Fin D, (β : ℝ) * (az i : ℝ) ≤ ∑ t : Fin D, (A i t : ℝ) * (az t : ℝ) := by
    intro i
    have heigR : ∑ t : Fin D, (A i t : ℝ) * (z t : ℝ) = (β : ℝ) * (z i : ℝ) := by
      have h1 := congrArg (fun x : K => (x : ℝ)) (hz_eig i)
      simpa only [AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul] using h1
    rw [haz_val, ← abs_of_pos hβ, ← abs_mul, ← heigR]
    calc |∑ t : Fin D, (A i t : ℝ) * (z t : ℝ)|
        ≤ ∑ t : Fin D, |(A i t : ℝ) * (z t : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t : Fin D, (A i t : ℝ) * (az t : ℝ) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hnn : 0 ≤ (A i t : ℝ) := hprim.2.1 i t
          rw [abs_mul, abs_of_nonneg hnn, haz_val]
  have hsum_z : ∑ i : Fin D, (v i : ℝ) * ((∑ t : Fin D, (A i t : ℝ) * (az t : ℝ)) - (β : ℝ) * (az i : ℝ)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have hswap : ∑ i : Fin D, ∑ t : Fin D, (v i : ℝ) * ((A i t : ℝ) * (az t : ℝ)) =
        ∑ t : Fin D, (∑ i : Fin D, (v i : ℝ) * (A i t : ℝ)) * (az t : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hswap]
    have hleftR : ∀ t : Fin D, ∑ i : Fin D, (v i : ℝ) * (A i t : ℝ) = (β : ℝ) * (v t : ℝ) := fun t => by
      have h1 := congrArg (fun x : K => (x : ℝ)) (hv_eig t)
      simpa only [AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul] using h1
    simp_rw [hleftR]
    have h2 : ∑ t : Fin D, (β : ℝ) * (v t : ℝ) * (az t : ℝ) = ∑ i : Fin D, (v i : ℝ) * ((β : ℝ) * (az i : ℝ)) :=
      Finset.sum_congr rfl fun i _ => by ring
    linarith
  have haz_eig : ∀ i : Fin D, ∑ t : Fin D, A i t * az t = β * az i := by
    intro i; apply Subtype.ext
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => mul_nonneg (hv_pos s).le (sub_nonneg.mpr (hle_z s))).mp
      hsum_z i (Finset.mem_univ i)
    have hdiff0 := (mul_eq_zero.mp hzero).resolve_left (hv_pos i).ne'
    simpa only [AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul] using sub_eq_zero.mp hdiff0
  have haz_pos : ∀ i : Fin D, 0 < (az i : ℝ) := by
    have hex_nz : ∃ i₀ : Fin D, 0 < (az i₀ : ℝ) := by
      by_contra hall; push Not at hall
      exact hz_ne (funext fun i => Subtype.ext (abs_eq_zero.mp (le_antisymm (by rw [← haz_val]; exact hall i) (abs_nonneg _))))
    rcases hex_nz with ⟨j₀, hj₀_pos⟩
    rcases hprim.2.2 with ⟨p, _, hAp_pos⟩
    have hpow_right : ∀ m : ℕ, ∀ i : Fin D,
        ∑ t : Fin D, (A_R ^ m) i t * (az t : ℝ) = (β : ℝ) ^ m * (az i : ℝ) := fun m => by
      induction m with
      | zero => intro i; simp [Matrix.one_apply]
      | succ m ih =>
        intro i; rw [pow_succ', pow_succ']
        have hmul : ∑ t : Fin D, (A_R * A_R ^ m) i t * (az t : ℝ) =
            ∑ s : Fin D, (A i s : ℝ) * (∑ t : Fin D, (A_R ^ m) s t * (az t : ℝ)) := by
          simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by
            change (A i s : ℝ) * (A_R ^ m) s t * (az t : ℝ) = (A i s : ℝ) * ((A_R ^ m) s t * (az t : ℝ)); ring
        rw [hmul]; simp_rw [ih]
        have heigR : ∑ s : Fin D, (A i s : ℝ) * (az s : ℝ) = (β : ℝ) * (az i : ℝ) := by
          have h1 := congrArg (fun x : K => (x : ℝ)) (haz_eig i)
          simpa only [AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul] using h1
        calc ∑ s : Fin D, (A i s : ℝ) * ((β : ℝ) ^ m * (az s : ℝ))
            = (β : ℝ) ^ m * ∑ s : Fin D, (A i s : ℝ) * (az s : ℝ) := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
          _ = (β : ℝ) ^ m * ((β : ℝ) * (az i : ℝ)) := by rw [heigR]
          _ = (β : ℝ) * (β : ℝ) ^ m * (az i : ℝ) := by ring
    intro i
    have hsum_pos : 0 < (β : ℝ) ^ p * (az i : ℝ) := by
      rw [← hpow_right p i]
      exact lt_of_lt_of_le (mul_pos (hAp_pos i j₀) hj₀_pos)
        (Finset.single_le_sum (f := fun t => (A_R ^ p) i t * (az t : ℝ))
          (fun t _ => mul_nonneg (hAp_pos i t).le (by rw [haz_val]; exact abs_nonneg _)) (Finset.mem_univ j₀))
    exact pos_of_mul_pos_right hsum_pos (pow_nonneg hβ.le p)
  set c : K := ∑ t : Fin D, v t * az t
  have hc_pos : 0 < (c : ℝ) := by
    have hval : (c : ℝ) = ∑ t : Fin D, (v t : ℝ) * (az t : ℝ) := by simp [c]
    rw [hval]
    exact Finset.sum_pos (fun t _ => mul_pos (hv_pos t) (haz_pos t)) ⟨⟨0, hprim.1⟩, Finset.mem_univ _⟩
  have hc_ne : c ≠ 0 := fun h => hc_pos.ne' (by rw [h]; rfl)
  refine ⟨v, fun t => c⁻¹ * az t, hv_pos, fun j => mul_pos (inv_pos.mpr hc_pos) (haz_pos j), hv_eig, ?_, ?_⟩
  · intro j
    calc ∑ t : Fin D, A j t * (c⁻¹ * az t) = c⁻¹ * ∑ t : Fin D, A j t * az t := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      _ = c⁻¹ * (β * az j) := by rw [haz_eig j]
      _ = β * (c⁻¹ * az j) := by ring
  · calc
      ∑ t : Fin D, v t * (c⁻¹ * az t) = c⁻¹ * ∑ t : Fin D, v t * az t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      _ = c⁻¹ * c := rfl
      _ = 1 := inv_mul_cancel₀ hc_ne

/-- Extract the `(D - 1) × (D - 1)` kernel block `C` of `A` on `ker_K(vᵀ)` from left/right
eigenvectors `vᵀ A = β vᵀ`, `A u = β u`, `vᵀ u = 1`. -/
theorem ker_block_of_left_right_eig_K {K : Subfield ℝ} {D : ℕ} (_hD : 1 ≤ D)
    (A : Matrix (Fin D) (Fin D) K) (β : K) (v u : Fin D → K)
    (hleft : ∀ j : Fin D, ∑ t : Fin D, v t * A t j = β * v j)
    (hright : ∀ i : Fin D, ∑ t : Fin D, A i t * u t = β * u i)
    (hdot : ∑ t : Fin D, v t * u t = 1) :
    ∃ (m : ℕ) (hm : m + 1 = D) (C : Matrix (Fin m) (Fin m) K) (P : Matrix (Fin D) (Fin D) K),
      IsUnit P.det ∧
      (∀ j : Fin m, ∑ t : Fin D, v t * P t (Fin.cast hm j.castSucc) = 0) ∧
      A * P = P * blockDiagMat hm C (fun _ _ => β) := by
  let φ : (Fin D → K) →ₗ[K] K :=
    { toFun := fun x => ∑ t : Fin D, v t * x t
      map_add' := fun x y => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring }
  let S₁ : Submodule K (Fin D → K) := LinearMap.ker φ
  let S₂ : Submodule K (Fin D → K) := Submodule.span K {u}
  have hφu : φ u = 1 := hdot
  have hcompl : IsCompl S₁ S₂ := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hx1 hx2
      rcases Submodule.mem_span_singleton.mp hx2 with ⟨c, rfl⟩
      have h1 : φ (c • u) = 0 := LinearMap.mem_ker.mp hx1
      rw [map_smul, hφu, smul_eq_mul, mul_one] at h1
      rw [h1, zero_smul]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have h1 : x - φ x • u ∈ S₁ := by
        rw [LinearMap.mem_ker, map_sub, map_smul, hφu, smul_eq_mul, mul_one, sub_self]
      have h2 : φ x • u ∈ S₂ := Submodule.smul_mem S₂ (φ x) (Submodule.subset_span (Set.mem_singleton u))
      have hx : x = (x - φ x • u) + φ x • u := (sub_add_cancel x _).symm
      rw [hx]; exact Submodule.add_mem_sup h1 h2
  have hu_ne : u ≠ 0 := fun h => by rw [h, map_zero] at hφu; exact zero_ne_one hφu
  have hfr2 : Module.finrank K S₂ = 1 := finrank_span_singleton hu_ne
  have hsum_fr : Module.finrank K S₁ + Module.finrank K S₂ = D := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot] at h
    simpa using h.symm
  set m := Module.finrank K S₁
  have hm : m + 1 = D := by omega
  let b1 : Module.Basis (Fin m) K S₁ := Module.finBasis K S₁
  let b2 : Module.Basis (Fin 1) K S₂ :=
    Module.Basis.singleton (Fin 1) K |> fun b0 =>
      b0.map (LinearEquiv.ofBijective
        (LinearMap.toSpanSingleton K S₂ ⟨u, Submodule.subset_span (Set.mem_singleton u)⟩)
        ⟨fun a b h => by
          have h1 : a • u = b • u := congrArg Subtype.val h
          have h2 := congrArg φ h1
          simpa [map_smul, hφu] using h2,
         fun ⟨y, hy⟩ => by
          rcases Submodule.mem_span_singleton.mp hy with ⟨c, hc⟩
          exact ⟨c, Subtype.ext hc⟩⟩)
  have hb2_0 : (b2 0 : Fin D → K) = u := by
    have h1 : b2 0 = (LinearMap.toSpanSingleton K S₂ ⟨u, Submodule.subset_span (Set.mem_singleton u)⟩) 1 := by
      simp only [b2, Module.Basis.map_apply, Module.Basis.singleton_apply]
      rfl
    rw [h1]; simp
  have hinv1 : ∀ x ∈ S₁, A.mulVec x ∈ S₁ := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    change ∑ t : Fin D, v t * (A.mulVec x t) = 0
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∑ t : Fin D, ∑ i : Fin D, v i * (A i t * x t) =
        ∑ t : Fin D, (∑ i : Fin D, v i * A i t) * x t :=
      Finset.sum_congr rfl fun t _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]; simp_rw [hleft]
    have hφx : ∑ t : Fin D, v t * x t = 0 := hx
    calc ∑ t : Fin D, β * v t * x t = β * ∑ t : Fin D, v t * x t := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      _ = β * 0 := by rw [hφx]
      _ = 0 := mul_zero β
  let f1 : S₁ →ₗ[K] S₁ := A.mulVecLin.restrict hinv1
  let C : Matrix (Fin m) (Fin m) K := LinearMap.toMatrix b1 b1 f1
  let eCompl : (S₁ × S₂) ≃ₗ[K] (Fin D → K) := Submodule.prodEquivOfIsCompl S₁ S₂ hcompl
  let bSum : Module.Basis (Fin m ⊕ Fin 1) K (Fin D → K) := (b1.prod b2).map eCompl
  let eIdx : (Fin m ⊕ Fin 1) ≃ Fin D := finSumFinEquiv.trans (finCongr hm)
  let b : Module.Basis (Fin D) K (Fin D → K) := bSum.reindex eIdx
  let P : Matrix (Fin D) (Fin D) K := fun i j => b j i
  have hP_unit : IsUnit P.det := by
    have hP_eq : P = (Pi.basisFun K (Fin D)).toMatrix b := by
      ext i j; simp [P, Module.Basis.toMatrix_apply]
    let Q := b.toMatrix (Pi.basisFun K (Fin D))
    have hPQ : P * Q = 1 := by rw [hP_eq]; exact Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun K (Fin D)) b
    exact isUnit_iff_exists_inv.mpr ⟨Q.det, by rw [← Matrix.det_mul, hPQ, Matrix.det_one]⟩
  refine ⟨m, hm, C, P, hP_unit, ?_, ?_⟩
  · intro j
    have hej : eIdx.symm (Fin.cast hm j.castSucc) = Sum.inl j := by
      apply eIdx.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [eIdx]
    have hbj : b (Fin.cast hm j.castSucc) = (b1 j : Fin D → K) := by
      have hp : (b1.prod b2) (Sum.inl j) = (b1 j, 0) :=
        Prod.ext (Module.Basis.prod_apply_inl_fst b1 b2 j) (Module.Basis.prod_apply_inl_snd b1 b2 j)
      simp only [b, bSum, Module.Basis.reindex_apply, Module.Basis.map_apply, hej, hp]
      change (S₁.subtype.coprod S₂.subtype) (b1 j, 0) = (b1 j : Fin D → K)
      simp
    change φ (fun t => P t (Fin.cast hm j.castSucc)) = 0
    have hcol : (fun t => P t (Fin.cast hm j.castSucc)) = (b1 j : Fin D → K) := by
      funext t; exact congrFun hbj t
    rw [hcol]; exact LinearMap.mem_ker.mp (b1 j).2
  · refine Matrix.ext fun i j => ?_
    have hLHS : (A * P) i j = A.mulVec (b j) i := by
      rw [Matrix.mul_apply]; rfl
    rw [hLHS]
    let B1 : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ => β
    have hbd_re : blockDiagMat hm C (fun _ _ => β) =
        (Matrix.fromBlocks C 0 0 B1).reindex eIdx eIdx :=
      blockDiagMat_eq_reindex_fromBlocks hm C B1
    rw [hbd_re, Matrix.mul_apply]
    have hbSum_inl : ∀ a : Fin m, bSum (Sum.inl a) = (b1 a : Fin D → K) := fun a => by
      have hp : (b1.prod b2) (Sum.inl a) = (b1 a, 0) :=
        Prod.ext (Module.Basis.prod_apply_inl_fst b1 b2 a) (Module.Basis.prod_apply_inl_snd b1 b2 a)
      change eCompl ((b1.prod b2) (Sum.inl a)) = _
      rw [hp]
      change (S₁.subtype.coprod S₂.subtype) (b1 a, 0) = (b1 a : Fin D → K)
      simp
    have hbSum_inr : bSum (Sum.inr 0) = u := by
      have hp : (b1.prod b2) (Sum.inr 0) = (0, b2 0) :=
        Prod.ext (Module.Basis.prod_apply_inr_fst b1 b2 0) (Module.Basis.prod_apply_inr_snd b1 b2 0)
      change eCompl ((b1.prod b2) (Sum.inr 0)) = _
      rw [hp]
      change (S₁.subtype.coprod S₂.subtype) (0, b2 0) = u
      simp [hb2_0]
    have hbj : ∀ z : Fin m ⊕ Fin 1,
        A.mulVec (bSum z) i = ∑ s : Fin m ⊕ Fin 1,
          (bSum s i) * (Matrix.fromBlocks C 0 0 B1 s z) := by
      rintro (a | c)
      · have hf1 : A.mulVec (bSum (Sum.inl a)) = (f1 (b1 a) : Fin D → K) := by rw [hbSum_inl]; rfl
        rw [hf1, ← b1.sum_repr (f1 (b1 a)), Submodule.coe_sum, Finset.sum_apply, Fintype.sum_sum_type]
        have hright0 : ∑ s : Fin 1, bSum (Sum.inr s) i * Matrix.fromBlocks C 0 0 B1 (Sum.inr s) (Sum.inl a) = 0 := by
          simp
        rw [hright0, add_zero]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hbSum_inl, Matrix.fromBlocks_apply₁₁]
        simp only [C, LinearMap.toMatrix_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
        exact mul_comm _ _
      · have hc0 : c = 0 := Subsingleton.elim c 0
        subst hc0
        rw [hbSum_inr, Fintype.sum_sum_type]
        have hleft0 : ∑ s : Fin m, bSum (Sum.inl s) i * Matrix.fromBlocks C 0 0 B1 (Sum.inl s) (Sum.inr 0) = 0 := by
          simp
        rw [hleft0, zero_add, Fin.sum_univ_one]
        simp only [Matrix.fromBlocks_apply₂₂, B1, Matrix.of_apply, hbSum_inr, Matrix.mulVec, dotProduct]
        rw [hright i, mul_comm]
    have hbj' := hbj (eIdx.symm j)
    have hb_eq : b j = bSum (eIdx.symm j) := by simp only [b, Module.Basis.reindex_apply]
    rw [hb_eq, hbj']
    let gRHS : Fin D → K := fun s => P i s * (Matrix.fromBlocks C 0 0 B1).reindex eIdx eIdx s j
    change ∑ s : Fin m ⊕ Fin 1, bSum s i * Matrix.fromBlocks C 0 0 B1 s (eIdx.symm j) = ∑ s : Fin D, gRHS s
    rw [← Equiv.sum_comp eIdx gRHS]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [gRHS, P, b, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply]

/-! ### Part 6: Concrete Cyclicity Helpers (`1×1`, `rotPiHalf`, distinct diagonal, coprime block) -/

private lemma natDegree_one_sub_C_mul_X {F : Type*} [Field F] {c : F} (hc : c ≠ 0) :
    (1 - Polynomial.C c * Polynomial.X).natDegree = 1 := by
  have h1 : (1 - Polynomial.C c * Polynomial.X : Polynomial F) = Polynomial.C (-c) * Polynomial.X + 1 := by
    simp [Polynomial.C_neg]; ring
  rw [h1, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · rw [Polynomial.natDegree_C_mul (neg_ne_zero.mpr hc), Polynomial.natDegree_X]
  · rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul (neg_ne_zero.mpr hc), Polynomial.natDegree_X]; omega

lemma isCyclicOverK_one {K : Subfield ℝ} (c : K) (hc : c ≠ 0) :
    IsCyclicOverK (fun _ _ : Fin 1 => c) := by
  have hdet : Matrix.det (fun _ _ : Fin 1 => c) = c := Matrix.det_fin_one _
  refine ⟨by rw [hdet]; exact isUnit_iff_ne_zero.mpr hc, 1 - Polynomial.C c * Polynomial.X, le_rfl, le_rfl, ?_, ?_, 1, 1, by simp, by simp, ?_⟩
  · intro i; fin_cases i
    refine ⟨by simp, by rw [natDegree_one_sub_C_mul_X hc]⟩
  · intro i h; exfalso; have := i.isLt; omega
  · refine Matrix.ext fun i j => ?_
    fin_cases i; fin_cases j
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.one_apply, ↓reduceIte,
      Matrix.smul_apply, smul_eq_mul, diagPolyMat, ne_eq, not_true_eq_false,
      Nat.sub_self, le_refl, Nat.zero_lt_one, ↓reduceDIte]
    change 1 - Polynomial.X * Polynomial.C c = 1 - Polynomial.C c * Polynomial.X
    ring

lemma isCyclicOverK_rotPiHalf (K : Subfield ℝ) :
    IsCyclicOverK (rotPiHalf (α := K)) := by
  have hdet : (rotPiHalf (α := K)).det = 1 := by simp [rotPiHalf, Matrix.det_fin_two]
  refine ⟨by rw [hdet]; exact isUnit_one, 1 + Polynomial.X ^ 2, le_rfl, by omega, ?_, ?_,
    !![1, 0; Polynomial.X, 1], !![1, -Polynomial.X; 0, 1], ?_, ?_, ?_⟩
  · intro i; fin_cases i
    refine ⟨by simp, ?_⟩
    have hdeg : (1 + Polynomial.X ^ 2 : Polynomial K).natDegree = 2 := by
      rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · simp
    rw [hdeg]; omega
  · intro i h; exfalso; have := i.isLt; omega
  · simp [Matrix.det_fin_two]
  · simp [Matrix.det_fin_two]
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [rotPiHalf, diagPolyMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;> ring

/-- Block diagonal of a `1×1` matrix `(c)` and `rotPiHalf` over `K` (`c ≠ 0`) is cyclic over `K`. -/
lemma isCyclicOverK_one_block_rotPiHalf {K : Subfield ℝ} (c : K) (hc : c ≠ 0) :
    IsCyclicOverK (blockDiagMat (rfl : 1 + 2 = 3) (fun _ _ => c) (rotPiHalf (α := K))) := by
  let B := blockDiagMat (rfl : 1 + 2 = 3) (fun _ _ => c) (rotPiHalf (α := K))
  have hdet : B.det = c := by
    have h1 := blockDiagMat_det (rfl : 1 + 2 = 3) (fun _ _ : Fin 1 => c : Matrix (Fin 1) (Fin 1) K) (rotPiHalf (α := K))
    change (blockDiagMat (rfl : 1 + 2 = 3) (fun _ _ : Fin 1 => c : Matrix (Fin 1) (Fin 1) K) (rotPiHalf (α := K))).det = c
    rw [h1, Matrix.det_fin_one (fun _ _ : Fin 1 => c : Matrix (Fin 1) (Fin 1) K)]
    simp [rotPiHalf, Matrix.det_fin_two]
  let s : K := (c ^ 2 + 1)⁻¹
  have hcs_ne : c ^ 2 + 1 ≠ 0 := by
    intro h0
    have hR : (c : ℝ) ^ 2 + 1 = 0 := by
      have h1 := congrArg (fun x : K => (x : ℝ)) h0
      simpa only [Subfield.coe_add, SubmonoidClass.coe_pow, OneMemClass.coe_one, ZeroMemClass.coe_zero] using h1
    nlinarith [sq_nonneg (c : ℝ)]
  have hs_mul : s * (c ^ 2 + 1) = 1 := inv_mul_cancel₀ hcs_ne
  let q1 : Polynomial K := 1 - Polynomial.C c * Polynomial.X
  let q2 : Polynomial K := 1 + Polynomial.X ^ 2
  let aP : Polynomial K := Polynomial.C s * (1 + Polynomial.C c * Polynomial.X)
  let bP : Polynomial K := Polynomial.C (s * c ^ 2)
  have hbez : aP * q1 + bP * q2 = 1 := by
    have h1 : (1 + Polynomial.C c * Polynomial.X) * (1 - Polynomial.C c * Polynomial.X) +
        Polynomial.C (c ^ 2) * (1 + Polynomial.X ^ 2) = Polynomial.C (c ^ 2 + 1) := by
      simp only [map_add, map_pow, map_one]; ring
    calc aP * q1 + bP * q2
        = Polynomial.C s * ((1 + Polynomial.C c * Polynomial.X) * (1 - Polynomial.C c * Polynomial.X) +
            Polynomial.C (c ^ 2) * (1 + Polynomial.X ^ 2)) := by
          simp only [aP, bP, q1, q2, map_mul]; ring
      _ = Polynomial.C s * Polynomial.C (c ^ 2 + 1) := by rw [h1]
      _ = Polynomial.C (s * (c ^ 2 + 1)) := (map_mul _ _ _).symm
      _ = 1 := by rw [hs_mul, map_one]
  let U1 : Matrix (Fin 3) (Fin 3) (Polynomial K) := !![1, 0, 0; 0, 1, 0; 0, Polynomial.X, 1]
  let V1 : Matrix (Fin 3) (Fin 3) (Polynomial K) := !![1, 0, 0; 0, 1, -Polynomial.X; 0, 0, 1]
  let U2 : Matrix (Fin 3) (Fin 3) (Polynomial K) := !![0, 1, 0; aP, 0, bP; -q2, 0, q1]
  let V2 : Matrix (Fin 3) (Fin 3) (Polynomial K) := !![0, 1, -bP * q2; 1, 0, 0; 0, 1, aP * q1]
  let U := U2 * U1
  let V := V1 * V2
  have hU1_det : U1.det = 1 := by simp [U1, Matrix.det_fin_three]
  have hV1_det : V1.det = 1 := by simp [V1, Matrix.det_fin_three]
  have hU2_det : U2.det = -1 := by
    simp [U2, Matrix.det_fin_three]
    linear_combination -hbez
  have hV2_det : V2.det = -1 := by
    simp [V2, Matrix.det_fin_three]
    linear_combination -hbez
  have hU_unit : IsUnit U.det := by
    rw [Matrix.det_mul, hU2_det, hU1_det, mul_one]; exact isUnit_iff_exists_inv.mpr ⟨-1, by ring⟩
  have hV_unit : IsUnit V.det := by
    rw [Matrix.det_mul, hV1_det, hV2_det, one_mul]; exact isUnit_iff_exists_inv.mpr ⟨-1, by ring⟩
  have hq1_deg : q1.natDegree = 1 := natDegree_one_sub_C_mul_X hc
  have hq2_deg : q2.natDegree = 2 := by
    have : q2 = Polynomial.X ^ 2 + 1 := by simp [q2, add_comm]
    rw [this, Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hq1_ne : q1 ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hq1_deg; omega
  have hq2_ne : q2 ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hq2_deg; omega
  refine ⟨by rw [hdet]; exact isUnit_iff_ne_zero.mpr hc, q1 * q2, le_rfl, by omega, ?_, ?_, U, V, hU_unit, hV_unit, ?_⟩
  · intro i; fin_cases i
    refine ⟨by simp [q1, q2], ?_⟩
    rw [Polynomial.natDegree_mul hq1_ne hq2_ne, hq1_deg, hq2_deg]; omega
  · intro i h; exfalso; have := i.isLt; omega
  · have hM1 : U1 * ((1 : Matrix (Fin 3) (Fin 3) (Polynomial K)) -
        (Polynomial.X : Polynomial K) • B.map Polynomial.C) * V1 =
        !![q1, 0, 0; 0, 1, 0; 0, 0, q2] := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        simp [U1, V1, B, blockDiagMat, rotPiHalf, q1, q2, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_three, Matrix.one_apply] <;> ring
    have hM2 : U2 * !![q1, 0, 0; 0, 1, 0; 0, 0, q2] * V2 = diagPolyMat (fun _ : Fin 1 => q1 * q2) := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j
      all_goals (
        simp [U2, V2, diagPolyMat, Matrix.mul_apply, Fin.sum_univ_three]
        try (first | ring1 | exact hbez | linear_combination (q1 * q2) * hbez))
    calc U * ((1 : Matrix (Fin 3) (Fin 3) (Polynomial K)) -
            (Polynomial.X : Polynomial K) • B.map Polynomial.C) * V
        = U2 * (U1 * ((1 : Matrix (Fin 3) (Fin 3) (Polynomial K)) -
            (Polynomial.X : Polynomial K) • B.map Polynomial.C) * V1) * V2 := by simp [U, V, Matrix.mul_assoc]
      _ = U2 * !![q1, 0, 0; 0, 1, 0; 0, 0, q2] * V2 := by rw [hM1]
      _ = diagPolyMat (fun _ : Fin 1 => q1 * q2) := hM2

/-- Every diagonal matrix over `K` with nonzero distinct diagonal entries has cyclic Laurent cokernel! -/
lemma hasCyclicLaurentCoker_diagonal_distinct {K : Subfield ℝ} {k : ℕ}
    (d : Fin k → K) (hd_nz : ∀ i : Fin k, d i ≠ 0) (hd_inj : Function.Injective d) :
    HasCyclicLaurentCoker (R := K.toSubring) ((Matrix.diagonal d).map (subfieldEquivSubring K)) := by
  let e := subfieldEquivSubring K
  let D_S : Matrix (Fin k) (Fin k) K.toSubring := (Matrix.diagonal d).map e
  let Q := Submodule.mkQ (LinearMap.range (Matrix.mulVecLin (charMatLaurent D_S)))
  -- Generator is g = [(1, 1, ..., 1)]!
  let ones : Fin k → LaurentPolynomial K.toSubring := fun _ => 1
  refine ⟨Q ones, fun x => ?_⟩
  rcases Submodule.mkQ_surjective _ x with ⟨v, rfl⟩
  -- For each i, 1 - T * d_i vanishes on coordinate i in the cokernel!
  -- By Lagrange interpolation on the distinct points (d i)⁻¹ ∈ K, there exists p ∈ K[T] with p((d i)⁻¹) = c_i!
  -- Even better: for each i : Fin k, construct p_i : Polynomial K.toSubring with p_i(T) ≡ δ_{ij} mod (1 - T d_j)!
  have hlagrange : ∀ i : Fin k, ∃ p : Polynomial K.toSubring,
      ∀ j : Fin k, ∃ q : Polynomial K.toSubring,
        p - (if i = j then 1 else 0) = (1 - Polynomial.C (e (d j)) * Polynomial.X) * q := by
    intro i
    let c_i : K := (∏ j ∈ Finset.univ.erase i, (1 - d j * (d i)⁻¹))⁻¹
    have hprod_ne : ∏ j ∈ Finset.univ.erase i, (1 - d j * (d i)⁻¹) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have hne : d j ≠ d i := fun h => (Finset.ne_of_mem_erase hj) (hd_inj h)
      intro h0
      have h1 : d j * (d i)⁻¹ = 1 := (sub_eq_zero.mp h0).symm
      have h2 : d j = d i := by
        calc d j = d j * (d i)⁻¹ * d i := by rw [mul_assoc, inv_mul_cancel₀ (hd_nz i), mul_one]
          _ = 1 * d i := by rw [h1]
          _ = d i := one_mul _
      exact hne h2
    let p : Polynomial K.toSubring :=
      Polynomial.C (e c_i) * ∏ j ∈ Finset.univ.erase i, (1 - Polynomial.C (e (d j)) * Polynomial.X)
    refine ⟨p, fun j => ?_⟩
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      -- (p - 1) vanishes at (d i)⁻¹ over K, so (1 - d_i X) divides (p - 1)!
      let pK : Polynomial K := p.map e.symm.toRingHom
      have hpK_eval : pK.eval (d i)⁻¹ = 1 := by
        simp only [pK, p, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sub,
          Polynomial.map_one, Polynomial.map_X, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          RingEquiv.symm_apply_apply, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
        exact inv_mul_cancel₀ hprod_ne
      have hdvd : (Polynomial.X - Polynomial.C (d i)⁻¹) ∣ (pK - 1) :=
        Polynomial.dvd_iff_isRoot.mpr (by simp [hpK_eval])
      rcases hdvd with ⟨qK, hqK⟩
      let q : Polynomial K.toSubring := (Polynomial.C (-(d i)⁻¹) * qK).map e.toRingHom
      refine ⟨q, ?_⟩
      apply Polynomial.map_injective e.symm.toRingHom e.symm.injective
      have hfac : (1 - Polynomial.C (d i) * Polynomial.X) * Polynomial.C (-(d i)⁻¹) =
          Polynomial.X - Polynomial.C (d i)⁻¹ := by
        rw [sub_mul, one_mul, mul_comm (Polynomial.C (d i)), mul_assoc, ← map_mul, mul_neg,
          mul_inv_cancel₀ (hd_nz i)]
        simp only [map_neg, map_one]; ring
      simp only [q, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, Polynomial.map_map, RingEquiv.toRingHom_eq_coe, RingEquiv.symm_comp,
        Polynomial.map_id]
      change pK - 1 = (1 - Polynomial.C (d i) * Polynomial.X) * (Polynomial.C (-(d i)⁻¹) * qK)
      rw [← mul_assoc, hfac, ← hqK]
    · simp only [hij, ↓reduceIte, sub_zero]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      refine ⟨Polynomial.C (e c_i) * ∏ t ∈ (Finset.univ.erase i).erase j,
          (1 - Polynomial.C (e (d t)) * Polynomial.X), ?_⟩
      dsimp only [p]
      rw [← Finset.mul_prod_erase _ _ hj_mem]; ring
  choose pB hpB using hlagrange
  refine ⟨∑ i : Fin k, v i * (pB i).toLaurent, ?_⟩
  rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  -- For each j, (∑ i, v i * (pB i).toLaurent - v j) is divisible by (1 - T d_j)
  have hdiv_j : ∀ j : Fin k, ∃ wj : LaurentPolynomial K.toSubring,
      (1 - LaurentPolynomial.T 1 * LaurentPolynomial.C (e (d j))) * wj =
        (∑ i : Fin k, v i * (pB i).toLaurent) - v j := by
    intro j
    choose qij hqij using fun i => hpB i j
    refine ⟨∑ i : Fin k, v i * (qij i).toLaurent, ?_⟩
    rw [Finset.mul_sum]
    have hterm : ∀ i : Fin k,
        (1 - LaurentPolynomial.T 1 * LaurentPolynomial.C (e (d j))) * (v i * (qij i).toLaurent) =
          v i * (pB i).toLaurent - (if i = j then v i else 0) := by
      intro i
      have hL := congrArg Polynomial.toLaurent (hqij i)
      simp only [map_sub, map_mul, map_one, Polynomial.toLaurent_C, Polynomial.toLaurent_X] at hL
      have hite : ((if i = j then (1 : Polynomial K.toSubring) else 0).toLaurent) =
          if i = j then 1 else 0 := by split_ifs <;> simp
      rw [hite] at hL
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte] at hL ⊢; linear_combination -v j * hL
      · simp only [hij, ↓reduceIte, sub_zero] at hL ⊢; linear_combination -v i * hL
    simp_rw [hterm, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  choose w hw using hdiv_j
  refine ⟨w, ?_⟩
  funext j
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, charMatLaurent, D_S,
    Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Pi.sub_apply, Pi.smul_apply, ones, mul_one]
  rw [Finset.sum_eq_single j]
  · simp [Matrix.diagonal, ← hw j]
  · intro t _ ht; simp [Matrix.diagonal, Ne.symm ht]
  · intro hm; exact absurd (Finset.mem_univ _) hm

end BoyleHandelmanGSC.PrePeel
