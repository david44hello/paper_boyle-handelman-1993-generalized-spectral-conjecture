/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
public import BoyleHandelmanGSC.Defs.Construction
public import BoyleHandelmanGSC.Companion.DenseRing
public import BoyleHandelmanGSC.Companion.CyclePeeling
public import BoyleHandelmanGSC.Companion.Positivity
public import BoyleHandelmanGSC.Companion.Bidiag
public import BoyleHandelmanGSC.Companion.Subdivision
public import BoyleHandelmanGSC.Companion.PerronFrobenius
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace BoyleHandelmanGSC.Proofs

open BoyleHandelmanGSC
open BoyleHandelmanGSC.Companion

/-! ### Part 1: Basic algebra of `MatrixSimilar`, `blockDiagMat`, `IsShiftEquiv`, `IsStrongShiftEquiv` -/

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
      _ = P⁻¹ * A * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = P⁻¹ * A := by rw [Matrix.mul_nonsing_inv P hP, Matrix.mul_one]

lemma matrixSimilar_trans {α : Type*} [CommRing α] {n : ℕ} {A B C : Matrix (Fin n) (Fin n) α}
    (h1 : MatrixSimilar A B) (h2 : MatrixSimilar B C) : MatrixSimilar A C := by
  rcases h1 with ⟨P, hP, hAP⟩
  rcases h2 with ⟨Q, hQ, hBQ⟩
  refine ⟨P * Q, ?_, ?_⟩
  · rw [Matrix.det_mul]; exact hP.mul hQ
  · calc A * (P * Q) = (A * P) * Q := by rw [Matrix.mul_assoc]
      _ = (P * B) * Q := by rw [hAP]
      _ = P * (B * Q) := by rw [Matrix.mul_assoc]
      _ = P * (Q * C) := by rw [hBQ]
      _ = (P * Q) * C := by rw [Matrix.mul_assoc]

lemma matrix_map_pow {α β : Type*} [Semiring α] [Semiring β] (f : α →+* β) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) α) (k : ℕ) :
    (A ^ k).map f = (A.map f) ^ k := by
  induction k with
  | zero =>
    apply Matrix.ext; intro i j
    by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.map_mul, ih]

lemma blockDiagMat_mul {α : Type*} [CommRing α] {a b n : ℕ} (h : a + b = n)
    (A₁ A₂ : Matrix (Fin a) (Fin a) α) (B₁ B₂ : Matrix (Fin b) (Fin b) α) :
    blockDiagMat h A₁ B₁ * blockDiagMat h A₂ B₂ = blockDiagMat h (A₁ * A₂) (B₁ * B₂) := by
  apply Matrix.ext; intro i j
  simp only [Matrix.mul_apply, blockDiagMat]
  by_cases hi : i.val < a <;> by_cases hj : j.val < a
  · simp only [hi, hj, dite_true, ite_true]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k.val < a)]
    have h2 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.val < a),
        (if hk : k.val < a then A₁ ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0) *
        (if hk : k.val < a then A₂ ⟨k.val, hk⟩ ⟨j.val, hj⟩ else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      simp only [Finset.mem_filter] at hk
      simp [hk.2]
    rw [h2, add_zero]
    refine Finset.sum_nbij
      (fun k : Fin n => if hk : k.val < a then ⟨k.val, hk⟩ else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hi⟩)
      ?_ ?_ ?_ ?_
    · intro k _; simp
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      simp only [hk₁, hk₂, dite_true, Fin.mk.injEq] at heq
      exact Fin.ext heq
    · intro k _
      exact ⟨⟨k.val, by omega⟩, by simp [k.isLt], by simp [k.isLt]⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp [hk]
  · simp only [hi, hj, dite_true, dite_false, ite_false]
    apply Finset.sum_eq_zero; intro k _
    by_cases hk : k.val < a <;> simp [hk]
  · simp only [hi, hj, dite_false, dite_true, ite_true]
    apply Finset.sum_eq_zero; intro k _
    by_cases hk : k.val < a <;> simp [hk]
  · have hi' : i.val - a < b := by omega
    have hj' : j.val - a < b := by omega
    simp only [hi, hj, hi', hj', dite_false, dite_true, ite_false]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k.val < a)]
    have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < a),
        (if k.val < a then 0 else if hk' : k.val - a < b then B₁ ⟨i.val - a, hi'⟩ ⟨k.val - a, hk'⟩ else 0) *
        (if hk : k.val < a then 0 else if hk' : k.val - a < b then B₂ ⟨k.val - a, hk'⟩ ⟨j.val - a, hj'⟩ else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      simp only [Finset.mem_filter] at hk
      simp [hk.2]
    rw [h1, zero_add]
    refine Finset.sum_nbij
      (fun k : Fin n => if hk : k.val - a < b then ⟨k.val - a, hk⟩ else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hi'⟩)
      ?_ ?_ ?_ ?_
    · intro k _; simp
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      have h1' : k₁.val - a < b := by omega
      have h2' : k₂.val - a < b := by omega
      simp only [h1', h2', dite_true, Fin.mk.injEq] at heq
      exact Fin.ext (by omega)
    · intro k _
      refine ⟨⟨a + k.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · have hsub : a + k.val - a = k.val := Nat.add_sub_cancel_left a k.val
        simp [hsub, k.isLt]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hk' : k.val - a < b := by omega
      simp [hk, hk']

lemma blockDiagMat_one {α : Type*} [CommRing α] {a b n : ℕ} (h : a + b = n) :
    blockDiagMat h (1 : Matrix (Fin a) (Fin a) α) (1 : Matrix (Fin b) (Fin b) α) = 1 := by
  apply Matrix.ext; intro i j
  simp only [blockDiagMat, Matrix.one_apply]
  by_cases hi : i.val < a <;> by_cases hj : j.val < a
  · simp [hi, hj, Fin.ext_iff]
  · have hne : i ≠ j := fun heq => hj (heq ▸ hi)
    simp [hi, hj, hne]
  · have hne : i ≠ j := fun heq => hi (heq ▸ hj)
    simp [hi, hj, hne]
  · have hi' : i.val - a < b := by omega
    have hj' : j.val - a < b := by omega
    simp only [hi, hj, hi', hj', dite_false, dite_true, ite_false, Fin.ext_iff]
    by_cases hij : i.val = j.val
    · simp [hij]
    · have : i.val - a ≠ j.val - a := by omega
      simp [hij, this]

lemma blockDiagMat_pow {α : Type*} [CommRing α] {a b n : ℕ} (h : a + b = n)
    (A : Matrix (Fin a) (Fin a) α) (B : Matrix (Fin b) (Fin b) α) (k : ℕ) :
    (blockDiagMat h A B) ^ k = blockDiagMat h (A ^ k) (B ^ k) := by
  induction k with
  | zero => simp [blockDiagMat_one]
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, blockDiagMat_mul]

lemma isNonsingularPart_of_isUnit {K : Subfield ℝ} {k : ℕ} (B : Matrix (Fin k) (Fin k) K)
    (hB : IsUnit B.det) : IsNonsingularPart B B := by
  refine ⟨hB, 0, Nat.add_zero k, 0, Matrix.ext fun i => i.elim0, ?_⟩
  have h1 : blockDiagMat (Nat.add_zero k) B (0 : Matrix (Fin 0) (Fin 0) K) = B := by
    apply Matrix.ext; intro i j; simp [blockDiagMat, i.isLt, j.isLt]
  rw [h1]
  exact matrixSimilar_refl B

lemma isNonsingularPart_of_similar {K : Subfield ℝ} {k D : ℕ}
    {B_ns : Matrix (Fin k) (Fin k) K} {A A' : Matrix (Fin D) (Fin D) K}
    (h : IsNonsingularPart B_ns A) (hsim : MatrixSimilar A' A) : IsNonsingularPart B_ns A' := by
  rcases h with ⟨hdet, r, hr, N, hN, hA⟩
  exact ⟨hdet, r, hr, N, hN, matrixSimilar_trans hsim hA⟩

lemma isNonsingularPart_of_ns_similar {K : Subfield ℝ} {k D : ℕ}
    {B₁ B₂ : Matrix (Fin k) (Fin k) K} {A : Matrix (Fin D) (Fin D) K}
    (h : IsNonsingularPart B₁ A) (hsim : MatrixSimilar B₂ B₁) : IsNonsingularPart B₂ A := by
  rcases h with ⟨hdet, r, hr, N, hN, hA⟩
  rcases hsim with ⟨Q, hQ, hQB⟩
  have hdet2 : IsUnit B₂.det := by
    have := congrArg Matrix.det hQB
    simp only [Matrix.det_mul] at this
    have hmul : IsUnit (Q.det * B₁.det) := hQ.mul hdet
    rw [← this] at hmul
    exact isUnit_of_mul_isUnit_left hmul
  refine ⟨hdet2, r, hr, N, hN, matrixSimilar_trans hA ?_⟩
  have hsim_sym := matrixSimilar_symm ⟨Q, hQ, hQB⟩
  rcases hsim_sym with ⟨Q', hQ', hQ'B⟩
  refine ⟨blockDiagMat hr Q' 1, ?_, ?_⟩
  · have hinv : blockDiagMat hr Q' (1 : Matrix (Fin r) (Fin r) K) *
        blockDiagMat hr Q'⁻¹ (1 : Matrix (Fin r) (Fin r) K) = 1 := by
      rw [blockDiagMat_mul, Matrix.mul_nonsing_inv Q' hQ', Matrix.mul_one, blockDiagMat_one]
    have hd := congrArg Matrix.det hinv
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact isUnit_iff_exists_inv.mpr ⟨_, hd⟩
  · rw [blockDiagMat_mul, blockDiagMat_mul, hQ'B, Matrix.mul_one, Matrix.one_mul]

lemma isShiftEquiv_refl (R : Subring ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j ∈ R) : IsShiftEquiv R A A :=
  ⟨1, A, 1, le_rfl, hA,
    fun i j => by by_cases hij : i = j <;> simp [Matrix.one_apply, hij, R.one_mem, R.zero_mem],
    rfl, by simp, by simp, by simp⟩

lemma isShiftEquiv_symm (R : Subring ℝ) {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (h : IsShiftEquiv R A B) : IsShiftEquiv R B A := by
  rcases h with ⟨ℓ, P, Q, hℓ, hP, hQ, hAP, hBQ, hPQ, hQP⟩
  exact ⟨ℓ, Q, P, hℓ, hQ, hP, hBQ, hAP, hQP, hPQ⟩

lemma isShiftEquiv_trans (R : Subring ℝ) {m n p : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin p) (Fin p) ℝ}
    (h1 : IsShiftEquiv R A B) (h2 : IsShiftEquiv R B C) : IsShiftEquiv R A C := by
  rcases h1 with ⟨ℓ₁, P₁, Q₁, hℓ₁, hP₁, hQ₁, hAP₁, hBQ₁, hPQ₁, hQP₁⟩
  rcases h2 with ⟨ℓ₂, P₂, Q₂, hℓ₂, hP₂, hQ₂, hBP₂, hCQ₂, hPQ₂, hQP₂⟩
  have hmem_mul : ∀ {a b c : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) (Y : Matrix (Fin b) (Fin c) ℝ),
      (∀ i j, X i j ∈ R) → (∀ i j, Y i j ∈ R) → ∀ i j, (X * Y) i j ∈ R := by
    intro a b c X Y hX hY i j
    rw [Matrix.mul_apply]
    exact R.sum_mem fun k _ => R.mul_mem (hX i k) (hY k j)
  have hpow_comm_P : ∀ t : ℕ, A ^ t * P₁ = P₁ * B ^ t := by
    intro t; induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, hAP₁, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have hpow_comm_Q : ∀ t : ℕ, C ^ t * Q₂ = Q₂ * B ^ t := by
    intro t; induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, hCQ₂, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  refine ⟨ℓ₁ + ℓ₂, P₁ * P₂, Q₂ * Q₁, by omega,
    hmem_mul P₁ P₂ hP₁ hP₂, hmem_mul Q₂ Q₁ hQ₂ hQ₁, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hAP₁, Matrix.mul_assoc, hBP₂, ← Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, hCQ₂, Matrix.mul_assoc, hBQ₁, ← Matrix.mul_assoc]
  · calc (P₁ * P₂) * (Q₂ * Q₁) = P₁ * (P₂ * Q₂) * Q₁ := by simp only [Matrix.mul_assoc]
      _ = P₁ * B ^ ℓ₂ * Q₁ := by rw [hPQ₂]
      _ = A ^ ℓ₂ * P₁ * Q₁ := by rw [← hpow_comm_P ℓ₂]
      _ = A ^ ℓ₂ * (P₁ * Q₁) := by rw [Matrix.mul_assoc]
      _ = A ^ ℓ₂ * A ^ ℓ₁ := by rw [hPQ₁]
      _ = A ^ (ℓ₁ + ℓ₂) := by rw [← pow_add, add_comm]
  · calc (Q₂ * Q₁) * (P₁ * P₂) = Q₂ * (Q₁ * P₁) * P₂ := by simp only [Matrix.mul_assoc]
      _ = Q₂ * B ^ ℓ₁ * P₂ := by rw [hQP₁]
      _ = C ^ ℓ₁ * Q₂ * P₂ := by rw [← hpow_comm_Q ℓ₁]
      _ = C ^ ℓ₁ * (Q₂ * P₂) := by rw [Matrix.mul_assoc]
      _ = C ^ ℓ₁ * C ^ ℓ₂ := by rw [hQP₂]
      _ = C ^ (ℓ₁ + ℓ₂) := by rw [← pow_add]

lemma lag1Equiv_imp_isShiftEquiv (R : Subring ℝ) {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (h : Lag1Equiv R A B) : IsShiftEquiv R A B := by
  rcases h with ⟨P, Q, hP, hQ, rfl, rfl⟩
  exact ⟨1, P, Q, le_rfl, hP, hQ, by rw [Matrix.mul_assoc], by rw [Matrix.mul_assoc],
    by simp, by simp⟩

lemma isStrongShiftEquiv_imp_isShiftEquiv (R : Subring ℝ) {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j ∈ R) (h : IsStrongShiftEquiv R A B) : IsShiftEquiv R A B := by
  have hgen : ∀ X Y : Σ d : ℕ, Matrix (Fin d) (Fin d) ℝ,
      Relation.ReflTransGen (fun U V : Σ d : ℕ, Matrix (Fin d) (Fin d) ℝ => Lag1Equiv R U.2 V.2) X Y →
      (∀ i j, X.2 i j ∈ R) → IsShiftEquiv R X.2 Y.2 := by
    intro X Y hXY hX
    induction hXY with
    | refl => exact isShiftEquiv_refl R X.2 hX
    | tail _ hstep ih => exact isShiftEquiv_trans R ih (lag1Equiv_imp_isShiftEquiv R hstep)
  exact hgen ⟨m, A⟩ ⟨n, B⟩ h hA

lemma isStrongShiftEquiv_symm (R : Subring ℝ) {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (h : IsStrongShiftEquiv R A B) : IsStrongShiftEquiv R B A := by
  have hsym : ∀ X Y : Σ d : ℕ, Matrix (Fin d) (Fin d) ℝ,
      Lag1Equiv R X.2 Y.2 → Lag1Equiv R Y.2 X.2 := by
    rintro X Y ⟨P, Q, hP, hQ, h1, h2⟩
    exact ⟨Q, P, hQ, hP, h2, h1⟩
  have hgen : ∀ X Y : Σ d : ℕ, Matrix (Fin d) (Fin d) ℝ,
      Relation.ReflTransGen (fun U V : Σ d : ℕ, Matrix (Fin d) (Fin d) ℝ => Lag1Equiv R U.2 V.2) X Y →
      Relation.ReflTransGen (fun U V : Σ d : ℕ, Matrix (Fin d) (Fin d) ℝ => Lag1Equiv R U.2 V.2) Y X := by
    intro X Y hXY
    induction hXY with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (hsym _ _ hstep) ih
  exact hgen ⟨m, A⟩ ⟨n, B⟩ h

lemma isStrongShiftEquiv_trans (R : Subring ℝ) {m n p : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin p) (Fin p) ℝ}
    (h1 : IsStrongShiftEquiv R A B) (h2 : IsStrongShiftEquiv R B C) :
    IsStrongShiftEquiv R A C :=
  Relation.ReflTransGen.trans h1 h2

lemma matrixSimilar_imp_lag1Equiv (K : Subfield ℝ) {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) K} (h : MatrixSimilar A B) :
    Lag1Equiv K.toSubring (A.map (algebraMap K ℝ)) (B.map (algebraMap K ℝ)) := by
  rcases h with ⟨P, hP, hAP⟩
  have hmap : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) K),
      ∀ i j, (M.map (algebraMap K ℝ)) i j ∈ K.toSubring := fun M i j => (M i j).2
  let U : Matrix (Fin n) (Fin n) K := P * B
  let V : Matrix (Fin n) (Fin n) K := P⁻¹
  have hUV : U * V = A := by
    calc (P * B) * P⁻¹ = (A * P) * P⁻¹ := by rw [← hAP]
      _ = A * (P * P⁻¹) := by rw [Matrix.mul_assoc]
      _ = A := by rw [Matrix.mul_nonsing_inv P hP, Matrix.mul_one]
  have hVU : V * U = B := by
    calc P⁻¹ * (P * B) = (P⁻¹ * P) * B := by rw [Matrix.mul_assoc]
      _ = B := by rw [Matrix.nonsing_inv_mul P hP, Matrix.one_mul]
  refine ⟨U.map (algebraMap K ℝ), V.map (algebraMap K ℝ), hmap U, hmap V, ?_, ?_⟩
  · rw [← Matrix.map_mul, hUV]
  · rw [← Matrix.map_mul, hVU]

/-! ### Part 2: Fitting's lemma & `NonsingularPartsSimilar ↔ IsStrongShiftEquiv ↔ IsShiftEquiv` over `K` -/

private lemma mulVecLin_pow {K : Type*} [Field K] {r : ℕ}
    (N : Matrix (Fin r) (Fin r) K) (m : ℕ) :
    (Matrix.mulVecLin N) ^ m = Matrix.mulVecLin (N ^ m) := by
  induction m with
  | zero => ext v i; simp
  | succ m ih =>
    rw [pow_succ, pow_succ, ih, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul]

private lemma end_range_antitone {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (f : Module.End K V) (m : ℕ) :
    LinearMap.range (f ^ (m + 1)) ≤ LinearMap.range (f ^ m) := by
  rintro y ⟨x, rfl⟩
  exact ⟨f x, by rw [pow_succ, Module.End.mul_apply]⟩

private lemma end_range_stabilize {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (f : Module.End K V) (m : ℕ) (hm : LinearMap.range (f ^ (m + 1)) = LinearMap.range (f ^ m)) :
    ∀ k : ℕ, LinearMap.range (f ^ (m + k)) = LinearMap.range (f ^ m) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc]
    apply le_antisymm (le_trans (end_range_antitone f (m + k)) (le_of_eq ih))
    intro y hy
    rw [← hm] at hy
    rcases hy with ⟨x, rfl⟩
    have hx : (f ^ m) x ∈ LinearMap.range (f ^ (m + k)) := by rw [ih]; exact ⟨x, rfl⟩
    rcases hx with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    calc (f ^ (m + k + 1)) z = f ((f ^ (m + k)) z) := by rw [pow_succ', Module.End.mul_apply]
      _ = f ((f ^ m) x) := by rw [hz]
      _ = (f ^ (m + 1)) x := by rw [pow_succ', Module.End.mul_apply]

private lemma end_exists_stab {K : Type*} [Field K] {r : ℕ}
    (f : Module.End K (Fin r → K)) :
    ∃ m ≤ r, LinearMap.range (f ^ (m + 1)) = LinearMap.range (f ^ m) := by
  by_contra hno
  push Not at hno
  have hdrop : ∀ m ≤ r + 1, Module.finrank K (LinearMap.range (f ^ m)) + m ≤ r := by
    intro m
    induction m with
    | zero =>
      intro _
      have := Submodule.finrank_le (LinearMap.range (f ^ 0))
      rw [Module.finrank_fin_fun] at this
      omega
    | succ m ih =>
      intro hm
      have hlt : LinearMap.range (f ^ (m + 1)) < LinearMap.range (f ^ m) :=
        lt_of_le_of_ne (end_range_antitone f m) (hno m (by omega))
      have hfl := Submodule.finrank_lt_finrank_of_lt hlt
      have hprev := ih (by omega)
      omega
  have := hdrop (r + 1) le_rfl
  omega

private lemma nilpotent_pow_finrank_eq_zero {K : Type*} [Field K] {r : ℕ}
    (N : Matrix (Fin r) (Fin r) K) (hN : ∃ t : ℕ, N ^ t = 0) : N ^ r = 0 := by
  let f : Module.End K (Fin r → K) := Matrix.mulVecLin N
  rcases end_exists_stab f with ⟨m, hmr, hstab_m⟩
  rcases hN with ⟨t, ht⟩
  have hzero_m : LinearMap.range (f ^ m) = ⊥ := by
    have h1 := end_range_stabilize f m hstab_m t
    have h2 : f ^ (m + t) = 0 := by
      rw [pow_add, show f ^ t = Matrix.mulVecLin (N ^ t) from mulVecLin_pow N t, ht,
        Matrix.mulVecLin_zero, mul_zero]
    rw [h2, LinearMap.range_zero] at h1
    exact h1.symm
  have hzero_r : LinearMap.range (f ^ r) = ⊥ := by
    have h1 := end_range_stabilize f m hstab_m (r - m)
    rw [Nat.add_sub_cancel' hmr] at h1
    rw [h1, hzero_m]
  rw [show f ^ r = Matrix.mulVecLin (N ^ r) from mulVecLin_pow N r] at hzero_r
  apply Matrix.ext; intro i j
  have hv : Matrix.mulVecLin (N ^ r) (Pi.single j 1) = 0 := by
    have hmem : Matrix.mulVecLin (N ^ r) (Pi.single j 1) ∈ LinearMap.range (Matrix.mulVecLin (N ^ r)) :=
      ⟨Pi.single j 1, rfl⟩
    rw [hzero_r, Submodule.mem_bot] at hmem
    exact hmem
  have := congrFun hv i
  simpa [Matrix.mulVec_single] using this

private lemma matrix_isUnit_det_of_mulVecLin_injective {K : Type*} [Field K] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) K) (hinj : Function.Injective (Matrix.mulVecLin P)) :
    IsUnit P.det := by
  have hbij : Function.Bijective (Matrix.mulVecLin P) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let eP : (Fin n → K) ≃ₗ[K] (Fin n → K) := LinearEquiv.ofBijective (Matrix.mulVecLin P) hbij
  let P_inv : Matrix (Fin n) (Fin n) K := fun i j => eP.symm (Pi.single j 1) i
  have hmul : P * P_inv = 1 := by
    apply Matrix.ext; intro i j
    have hcol : Matrix.mulVec P (fun t => P_inv t j) = Pi.single j 1 := eP.apply_symm_apply (Pi.single j 1)
    have hi := congrFun hcol i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using hi
  have hd := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact isUnit_iff_exists_inv.mpr ⟨_, hd⟩

private lemma basis_mat_pow {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {r : ℕ} (b : Module.Basis (Fin r) K V) (g : Module.End K V) :
    let M : Matrix (Fin r) (Fin r) K := fun t s => b.repr (g (b s)) t
    ∀ (t : ℕ) (i j : Fin r), (M ^ t) i j = b.repr ((g ^ t) (b j)) i := by
  intro M t
  induction t with
  | zero =>
    intro i j
    simp [Matrix.one_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  | succ t ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    have hexp : g (b j) = ∑ s : Fin r, M s j • b s := (b.sum_repr (g (b j))).symm
    have hf : (g ^ (t + 1)) (b j) = ∑ s : Fin r, M s j • (g ^ t) (b s) := by
      rw [pow_succ, Module.End.mul_apply, hexp, map_sum]
      refine Finset.sum_congr rfl fun s _ => map_smul _ _ _
    rw [hf, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ih i s, mul_comm]

private lemma basis_mat_isUnit_of_ker_eq_bot {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] {k : ℕ} (b : Module.Basis (Fin k) K V) (g : Module.End K V)
    (hker : LinearMap.ker g = ⊥) :
    let M : Matrix (Fin k) (Fin k) K := fun t s => b.repr (g (b s)) t
    IsUnit M.det := by
  intro M
  apply matrix_isUnit_det_of_mulVecLin_injective M
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have hv0 : Matrix.mulVec M v = 0 := hv
  let x : V := ∑ s : Fin k, v s • b s
  have hgx : g x = 0 := by
    apply b.repr.injective
    ext t
    rw [map_zero, Finsupp.zero_apply]
    have h1 : b.repr (g x) t = ∑ s : Fin k, v s * M t s := by
      simp only [x, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M]
    have h2 : (Matrix.mulVec M v) t = ∑ s : Fin k, M t s * v s := rfl
    rw [h1]
    have h3 : (∑ s : Fin k, v s * M t s) = (Matrix.mulVec M v) t := by
      rw [h2]; exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    rw [h3, hv0]; rfl
  have hx0 : x = 0 := by
    have : x ∈ LinearMap.ker g := hgx
    rwa [hker, Submodule.mem_bot] at this
  ext s
  have h1 := congrArg (fun u => b.repr u s) hx0
  rw [map_zero, Finsupp.zero_apply] at h1
  have h2 : b.repr x s = v s := by
    simp [x, map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply]
  rwa [h2] at h1

private lemma direct_sum_basis_det_unit {K : Type*} [Field K] {n k r : ℕ} (hkr : k + r = n)
    (I Z : Submodule K (Fin n → K)) (hdisj : Disjoint I Z)
    (bI : Module.Basis (Fin k) K I) (bZ : Module.Basis (Fin r) K Z) :
    let P : Matrix (Fin n) (Fin n) K := fun row col =>
      if hc : col.val < k then (bI ⟨col.val, hc⟩ : Fin n → K) row
      else (bZ ⟨col.val - k, by omega⟩ : Fin n → K) row
    IsUnit P.det := by
  intro P
  apply matrix_isUnit_det_of_mulVecLin_injective P
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have hv0 : Matrix.mulVec P v = 0 := hv
  let xI : I := ∑ t : Fin k, v ⟨t.val, by omega⟩ • bI t
  let xZ : Z := ∑ t : Fin r, v ⟨k + t.val, by omega⟩ • bZ t
  have hsum : (xI : Fin n → K) + (xZ : Fin n → K) = 0 := by
    ext row
    have hrow := congrFun hv0 row
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun col : Fin n => col.val < k)] at hrow
    have hI_eq : ∑ col ∈ Finset.univ.filter (fun col : Fin n => col.val < k), P row col * v col =
        (xI : Fin n → K) row := by
      simp only [xI, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      by_cases hk0 : k = 0
      · have hempty : Finset.univ.filter (fun col : Fin n => col.val < k) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun col _ => by omega
        have hsum0 : (∑ t : Fin k, v ⟨t.val, by omega⟩ * (bI t : Fin n → K) row) = 0 :=
          Finset.sum_eq_zero fun t _ => absurd t.isLt (by omega)
        rw [hempty, Finset.sum_empty, hsum0]
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        refine Finset.sum_nbij
          (fun col : Fin n => if hc : col.val < k then (⟨col.val, hc⟩ : Fin k) else ⟨0, hkpos⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; simp
        · intro c₁ hc₁ c₂ hc₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
          simp only [hc₁, hc₂, dite_true, Fin.mk.injEq] at heq
          exact Fin.ext heq
        · intro t _
          exact ⟨⟨t.val, by omega⟩, by simp [t.isLt], by simp [t.isLt]⟩
        · intro col hcol
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcol
          simp [P, hcol, mul_comm]
    have hZ_eq : ∑ col ∈ Finset.univ.filter (fun col : Fin n => ¬ col.val < k), P row col * v col =
        (xZ : Fin n → K) row := by
      simp only [xZ, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      by_cases hr0 : r = 0
      · have hempty : Finset.univ.filter (fun col : Fin n => ¬ col.val < k) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun col _ => by omega
        have hsum0 : (∑ t : Fin r, v ⟨k + t.val, by omega⟩ * (bZ t : Fin n → K) row) = 0 :=
          Finset.sum_eq_zero fun t _ => absurd t.isLt (by omega)
        rw [hempty, Finset.sum_empty, hsum0]
      · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
        refine Finset.sum_nbij
          (fun col : Fin n => if hc : col.val - k < r then (⟨col.val - k, hc⟩ : Fin r) else ⟨0, hrpos⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; simp
        · intro c₁ hc₁ c₂ hc₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
          have h1' : c₁.val - k < r := by omega
          have h2' : c₂.val - k < r := by omega
          simp only [h1', h2', dite_true, Fin.mk.injEq] at heq
          exact Fin.ext (by omega)
        · intro t _
          refine ⟨⟨k + t.val, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · have hsub : k + t.val - k = t.val := Nat.add_sub_cancel_left k t.val
            simp [hsub, t.isLt]
        · intro col hcol
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcol
          have hcol' : col.val - k < r := by omega
          have hadd : k + (col.val - k) = col.val := by omega
          have hcol_eq : (⟨k + (col.val - k), by omega⟩ : Fin n) = col := Fin.ext hadd
          simp only [P, hcol, hcol', dite_false, dite_true, hcol_eq, mul_comm]
    rw [Pi.add_apply, ← hI_eq, ← hZ_eq, hrow]; rfl
  have hxI_eq : (xI : Fin n → K) = -(xZ : Fin n → K) := eq_neg_of_add_eq_zero_left hsum
  have hxI_in_Z : (xI : Fin n → K) ∈ Z := by rw [hxI_eq]; exact Z.neg_mem xZ.2
  have hxI_0 : xI = 0 := Subtype.ext (Submodule.disjoint_def.mp hdisj xI.1 xI.2 hxI_in_Z)
  have hxZ_0 : xZ = 0 := Subtype.ext (by
    have h1 : (xI : Fin n → K) = 0 := congrArg Subtype.val hxI_0
    rw [h1, zero_add] at hsum; exact hsum)
  have hvI : ∀ t : Fin k, v ⟨t.val, by omega⟩ = 0 := by
    intro t
    have h1 := congrArg (fun u => bI.repr u t) hxI_0
    simpa [xI, map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using h1
  have hvZ : ∀ t : Fin r, v ⟨k + t.val, by omega⟩ = 0 := by
    intro t
    have h1 := congrArg (fun u => bZ.repr u t) hxZ_0
    simpa [xZ, map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using h1
  ext col
  by_cases hc : col.val < k
  · exact hvI ⟨col.val, hc⟩
  · have h1 := hvZ ⟨col.val - k, by omega⟩
    have hadd : k + (col.val - k) = col.val := by omega
    simpa [Fin.ext_iff, hadd] using h1

/-- Fitting's lemma in matrix form over any subfield `K \subseteq \mathbb{R}`:
every square matrix `A \in M_n(K)` admits a nonsingular part `B_{\mathrm{ns}} \in M_k(K)`. -/
theorem exists_isNonsingularPart {K : Subfield ℝ} {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ∃ (k : ℕ) (B_ns : Matrix (Fin k) (Fin k) K), IsNonsingularPart B_ns A := by
  let f : Module.End K (Fin n → K) := Matrix.mulVecLin A
  rcases end_exists_stab f with ⟨m, hmn, hstab_m⟩
  have hrange_n : LinearMap.range (f ^ n) = LinearMap.range (f ^ m) := by
    have := end_range_stabilize f m hstab_m (n - m)
    rwa [Nat.add_sub_cancel' hmn] at this
  have hrange_2n : LinearMap.range (f ^ (n + n)) = LinearMap.range (f ^ n) := by
    have h1 := end_range_stabilize f m hstab_m (n - m + n)
    have heq : m + (n - m + n) = n + n := by omega
    rw [heq] at h1
    rw [h1, hrange_n]
  set I : Submodule K (Fin n → K) := LinearMap.range (f ^ n)
  set Z : Submodule K (Fin n → K) := LinearMap.ker (f ^ n)
  have hdisj : Disjoint I Z := by
    rw [Submodule.disjoint_def]
    intro x hxI hxZ
    have hker_eq : Z = LinearMap.ker (f ^ (n + n)) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · intro y hy
        rw [LinearMap.mem_ker, pow_add, Module.End.mul_apply, LinearMap.mem_ker.mp hy, map_zero]
      · have h1 := LinearMap.finrank_range_add_finrank_ker (f ^ (n + n))
        have h2 := LinearMap.finrank_range_add_finrank_ker (f ^ n)
        rw [hrange_2n] at h1
        change Module.finrank K (LinearMap.ker (f ^ n)) = Module.finrank K (LinearMap.ker (f ^ (n + n)))
        linarith
    rcases hxI with ⟨y, rfl⟩
    have hy : y ∈ LinearMap.ker (f ^ (n + n)) := by
      rw [LinearMap.mem_ker, pow_add, Module.End.mul_apply]
      exact hxZ
    rw [← hker_eq] at hy
    exact hy
  have hI_inv : ∀ x ∈ I, f x ∈ I := by
    rintro _ ⟨y, rfl⟩
    refine ⟨f y, ?_⟩
    calc (f ^ n) (f y) = (f ^ n * f) y := rfl
      _ = (f ^ (n + 1)) y := by rw [← pow_succ]
      _ = (f * f ^ n) y := by rw [pow_succ']
      _ = f ((f ^ n) y) := rfl
  have hZ_inv : ∀ x ∈ Z, f x ∈ Z := by
    intro x hx
    rw [LinearMap.mem_ker]
    calc (f ^ n) (f x) = (f ^ n * f) x := rfl
      _ = (f ^ (n + 1)) x := by rw [← pow_succ]
      _ = (f * f ^ n) x := by rw [pow_succ']
      _ = f ((f ^ n) x) := rfl
      _ = 0 := by rw [LinearMap.mem_ker.mp hx, map_zero]
  let k := Module.finrank K I
  let r := Module.finrank K Z
  have hkr : k + r = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (f ^ n)
    rw [Module.finrank_fin_fun] at h1
    exact h1
  let bI : Module.Basis (Fin k) K I := Module.finBasis K I
  let bZ : Module.Basis (Fin r) K Z := Module.finBasis K Z
  let P : Matrix (Fin n) (Fin n) K := fun row col =>
    if hc : col.val < k then (bI ⟨col.val, hc⟩ : Fin n → K) row
    else (bZ ⟨col.val - k, by omega⟩ : Fin n → K) row
  let fI : Module.End K I := LinearMap.restrict f (fun x hx => hI_inv x hx)
  let fZ : Module.End K Z := LinearMap.restrict f (fun x hx => hZ_inv x hx)
  let B_ns : Matrix (Fin k) (Fin k) K := fun t s => bI.repr (fI (bI s)) t
  let N : Matrix (Fin r) (Fin r) K := fun t s => bZ.repr (fZ (bZ s)) t
  have hP_cols : ∀ col : Fin n, (fun row => P row col) =
      if hc : col.val < k then (bI ⟨col.val, hc⟩ : Fin n → K)
      else (bZ ⟨col.val - k, by omega⟩ : Fin n → K) := by
    intro col; ext row; simp only [P]; split_ifs <;> rfl
  have hAP : A * P = P * blockDiagMat hkr B_ns N := by
    apply Matrix.ext; intro row col
    have hL : (A * P) row col = f (fun i => P i col) row := by
      simp [Matrix.mul_apply, f, Matrix.mulVec, dotProduct]
    rw [hL, hP_cols col]
    by_cases hc : col.val < k
    · simp only [hc, dite_true]
      have hexp : fI (bI ⟨col.val, hc⟩) = ∑ t : Fin k, B_ns t ⟨col.val, hc⟩ • bI t :=
        (bI.sum_repr (fI (bI ⟨col.val, hc⟩))).symm
      have hfi : f (bI ⟨col.val, hc⟩ : Fin n → K) row =
          ∑ t : Fin k, B_ns t ⟨col.val, hc⟩ * (bI t : Fin n → K) row := by
        have h1 : f (bI ⟨col.val, hc⟩ : Fin n → K) = ((fI (bI ⟨col.val, hc⟩) : I) : Fin n → K) := rfl
        rw [h1, hexp, Submodule.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun t _ => rfl
      rw [hfi, Matrix.mul_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin n => t.val < k)]
      have h0 : ∑ t ∈ Finset.univ.filter (fun t : Fin n => ¬ t.val < k),
          P row t * blockDiagMat hkr B_ns N t col = 0 := by
        apply Finset.sum_eq_zero; intro t ht
        simp only [Finset.mem_filter] at ht
        simp [blockDiagMat, ht.2, hc]
      rw [h0, add_zero]
      symm
      refine Finset.sum_nbij
        (fun t : Fin n => if ht : t.val < k then (⟨t.val, ht⟩ : Fin k) else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hc⟩)
        ?_ ?_ ?_ ?_
      · intro t _; simp
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        simp only [ht₁, ht₂, dite_true, Fin.mk.injEq] at heq
        exact Fin.ext heq
      · intro t _
        exact ⟨⟨t.val, by omega⟩, by simp [t.isLt], by simp [t.isLt]⟩
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [P, blockDiagMat, ht, hc, dite_true]
        exact mul_comm _ _
    · have hc' : col.val - k < r := by omega
      simp only [hc, dite_false]
      have hexp : fZ (bZ ⟨col.val - k, hc'⟩) = ∑ t : Fin r, N t ⟨col.val - k, hc'⟩ • bZ t :=
        (bZ.sum_repr (fZ (bZ ⟨col.val - k, hc'⟩))).symm
      have hfz : f (bZ ⟨col.val - k, hc'⟩ : Fin n → K) row =
          ∑ t : Fin r, N t ⟨col.val - k, hc'⟩ * (bZ t : Fin n → K) row := by
        have h1 : f (bZ ⟨col.val - k, hc'⟩ : Fin n → K) = ((fZ (bZ ⟨col.val - k, hc'⟩) : Z) : Fin n → K) := rfl
        rw [h1, hexp, Submodule.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun t _ => rfl
      rw [hfz, Matrix.mul_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin n => t.val < k)]
      have h0 : ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.val < k),
          P row t * blockDiagMat hkr B_ns N t col = 0 := by
        apply Finset.sum_eq_zero; intro t ht
        simp only [Finset.mem_filter] at ht
        simp [blockDiagMat, ht.2, hc]
      rw [h0, zero_add]
      symm
      refine Finset.sum_nbij
        (fun t : Fin n => if ht : t.val - k < r then (⟨t.val - k, ht⟩ : Fin r) else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hc'⟩)
        ?_ ?_ ?_ ?_
      · intro t _; simp
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        have h1' : t₁.val - k < r := by omega
        have h2' : t₂.val - k < r := by omega
        simp only [h1', h2', dite_true, Fin.mk.injEq] at heq
        exact Fin.ext (by omega)
      · intro t _
        refine ⟨⟨k + t.val, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · have hsub : k + t.val - k = t.val := Nat.add_sub_cancel_left k t.val
          simp [hsub, t.isLt]
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have ht' : t.val - k < r := by omega
        simp only [P, blockDiagMat, ht, ht', hc, hc', dite_false, dite_true, ite_false]
        exact mul_comm _ _
  have hP_unit : IsUnit P.det := direct_sum_basis_det_unit hkr I Z hdisj bI bZ
  have hB_unit : IsUnit B_ns.det := by
    apply basis_mat_isUnit_of_ker_eq_bot bI fI
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hfx : f (x : Fin n → K) = 0 := congrArg Subtype.val hx
    have hxZ : (x : Fin n → K) ∈ Z := by
      rw [LinearMap.mem_ker]
      cases n with
      | zero => exact Subsingleton.elim _ _
      | succ n' => rw [pow_succ, Module.End.mul_apply, hfx, map_zero]
    exact Subtype.ext (Submodule.disjoint_def.mp hdisj x.1 x.2 hxZ)
  have hN_nilp : N ^ r = 0 := by
    apply nilpotent_pow_finrank_eq_zero N
    refine ⟨n, ?_⟩
    have hfZ_pow : ∀ t : ℕ, ∀ z : Z, ((fZ ^ t) z : Fin n → K) = (f ^ t) (z : Fin n → K) := by
      intro t
      induction t with
      | zero => intro z; rfl
      | succ t ih =>
        intro z
        rw [pow_succ', Module.End.mul_apply]
        change f (((fZ ^ t) z : Z) : Fin n → K) = (f ^ (t + 1)) (z : Fin n → K)
        rw [ih z, pow_succ', Module.End.mul_apply]
    apply Matrix.ext; intro i j
    rw [basis_mat_pow bZ fZ n i j]
    have hz0 : (fZ ^ n) (bZ j) = 0 := Subtype.ext (by rw [hfZ_pow n]; exact LinearMap.mem_ker.mp (bZ j).2)
    rw [hz0, map_zero]; rfl
  exact ⟨k, B_ns, hB_unit, r, hkr, N, hN_nilp, ⟨P, hP_unit, hAP⟩⟩

/-- Rank-factoring a singular nilpotent block peels off a lag-1 step strictly decreasing `r`. -/
private lemma blockDiag_nilp_strongShiftEquiv (K : Subfield ℝ) {k : ℕ}
    (B : Matrix (Fin k) (Fin k) K) :
    ∀ (r : ℕ) (N : Matrix (Fin r) (Fin r) K), N ^ r = 0 →
      IsStrongShiftEquiv K.toSubring
        ((blockDiagMat (rfl : k + r = k + r) B N).map (algebraMap K ℝ))
        (B.map (algebraMap K ℝ)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro N hN
    cases r with
    | zero =>
      have heq : (blockDiagMat (rfl : k + 0 = k + 0) B N).map (algebraMap K ℝ) =
          B.map (algebraMap K ℝ) := by
        apply Matrix.ext; intro i j; simp [blockDiagMat]
      rw [heq]
      exact Relation.ReflTransGen.refl
    | succ r' =>
      let fN : Module.End K (Fin (r' + 1) → K) := Matrix.mulVecLin N
      let Rsub : Submodule K (Fin (r' + 1) → K) := LinearMap.range fN
      let d' : ℕ := Module.finrank K Rsub
      have hd'_lt : d' < r' + 1 := by
        by_contra hge
        have hle : d' ≤ r' + 1 := by
          have := Submodule.finrank_le Rsub
          rw [Module.finrank_fin_fun] at this
          exact this
        have heq : d' = r' + 1 := by omega
        have htop : Rsub = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact heq)
        have hsurj : Function.Surjective fN := LinearMap.range_eq_top.mp htop
        have hsurj_pow : ∀ m : ℕ, Function.Surjective (fN ^ m) := by
          intro m; induction m with
          | zero => exact Function.surjective_id
          | succ m ihm => rw [pow_succ, Module.End.mul_eq_comp]; exact ihm.comp hsurj
        have hpow := hsurj_pow (r' + 1)
        rw [show fN ^ (r' + 1) = Matrix.mulVecLin (N ^ (r' + 1)) from mulVecLin_pow N (r' + 1),
          hN, Matrix.mulVecLin_zero] at hpow
        rcases hpow (fun _ => (1 : K)) with ⟨x, hx⟩
        have := congrFun hx ⟨0, Nat.zero_lt_succ r'⟩
        simp at this
      let bR : Module.Basis (Fin d') K Rsub := Module.finBasis K Rsub
      let C : Matrix (Fin (r' + 1)) (Fin d') K := fun i t => (bR t : Fin (r' + 1) → K) i
      let D : Matrix (Fin d') (Fin (r' + 1)) K := fun t j =>
        bR.repr ⟨fN (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ t
      have hCD : C * D = N := by
        apply Matrix.ext; intro i j
        have h1 : (∑ t : Fin d', D t j • (bR t : Fin (r' + 1) → K)) = fN (Pi.single j 1) := by
          have hrep := bR.sum_repr ⟨fN (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
          have hv := congrArg Subtype.val hrep
          rw [Submodule.coe_sum] at hv
          exact hv
        have h2 := congrFun h1 i
        rw [Finset.sum_apply] at h2
        simp only [Pi.smul_apply, smul_eq_mul] at h2
        have h3 : fN (Pi.single j 1) i = N i j := by
          change Matrix.mulVec N (Pi.single j 1) i = N i j
          simp [Matrix.mulVec_single]
        rw [h3] at h2
        rw [Matrix.mul_apply, ← h2]
        refine Finset.sum_congr rfl fun t _ => mul_comm _ _
      let N' : Matrix (Fin d') (Fin d') K := D * C
      have hN'_nilp : N' ^ d' = 0 := by
        apply nilpotent_pow_finrank_eq_zero N'
        refine ⟨r' + 2, ?_⟩
        have hpow_shift : ∀ m : ℕ, (D * C) ^ (m + 1) = D * (C * D) ^ m * C := by
          intro m; induction m with
          | zero => simp
          | succ m ihm =>
            calc (D * C) ^ (m + 2) = (D * C) ^ (m + 1) * (D * C) := by rw [pow_succ]
              _ = D * (C * D) ^ m * C * (D * C) := by rw [ihm]
              _ = D * ((C * D) ^ m * (C * D)) * C := by simp only [Matrix.mul_assoc]
              _ = D * (C * D) ^ (m + 1) * C := by rw [← pow_succ]
        rw [show N' = D * C from rfl, hpow_shift (r' + 1), hCD, hN, Matrix.mul_zero, Matrix.zero_mul]
      let P_mat : Matrix (Fin (k + (r' + 1))) (Fin (k + d')) K := fun i j =>
        if hi : i.val < k then
          if hj : j.val < k then B ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
        else if hj : j.val < k then 0
        else C ⟨i.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩
               ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩
      let Q_mat : Matrix (Fin (k + d')) (Fin (k + (r' + 1))) K := fun i j =>
        if hi : i.val < k then
          if hj : j.val < k then (1 : Matrix (Fin k) (Fin k) K) ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
        else if hj : j.val < k then 0
        else D ⟨i.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩
               ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩
      have hPQ : P_mat * Q_mat = blockDiagMat (rfl : k + (r' + 1) = k + (r' + 1)) B N := by
        apply Matrix.ext; intro i j
        rw [Matrix.mul_apply]
        simp only [blockDiagMat]
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · simp only [hi, hj, dite_true]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin (k + d') => t.val < k)]
          have h2 : ∑ t ∈ Finset.univ.filter (fun t : Fin (k + d') => ¬ t.val < k),
              P_mat i t * Q_mat t j = 0 := by
            apply Finset.sum_eq_zero; intro t ht
            simp only [Finset.mem_filter] at ht
            simp [P_mat, hi, ht.2]
          rw [h2, add_zero]
          have h1 : ∑ t ∈ Finset.univ.filter (fun t : Fin (k + d') => t.val < k),
              P_mat i t * Q_mat t j =
              ∑ t : Fin k, B ⟨i.val, hi⟩ t * (1 : Matrix (Fin k) (Fin k) K) t ⟨j.val, hj⟩ := by
            refine Finset.sum_nbij
              (fun t : Fin (k + d') => if ht : t.val < k then (⟨t.val, ht⟩ : Fin k) else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hi⟩)
              ?_ ?_ ?_ ?_
            · intro _ _; simp
            · intro t₁ ht₁ t₂ ht₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
              simp only [ht₁, ht₂, dite_true, Fin.mk.injEq] at heq
              exact Fin.ext heq
            · intro t _; exact ⟨⟨t.val, by omega⟩, by simp [t.isLt], by simp [t.isLt]⟩
            · intro t ht
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
              simp only [P_mat, Q_mat, hi, hj, ht, dite_true]
              refine congrArg (B ⟨i.val, hi⟩ ⟨t.val, ht⟩ * ·) ?_
              exact congrArg (fun x : Fin k => (1 : Matrix (Fin k) (Fin k) K) x ⟨j.val, hj⟩)
                (by simp [ht])
          rw [h1, ← Matrix.mul_apply, Matrix.mul_one]
        · simp only [hi, hj, dite_true, dite_false]
          apply Finset.sum_eq_zero; intro t _
          by_cases ht : t.val < k <;> simp [P_mat, Q_mat, hi, hj, ht]
        · simp only [hi, hj, dite_false, ite_true]
          apply Finset.sum_eq_zero; intro t _
          by_cases ht : t.val < k <;> simp [P_mat, Q_mat, hi, hj, ht]
        · have hi' : i.val - k < r' + 1 := by omega
          have hj' : j.val - k < r' + 1 := by omega
          simp only [hi, hj, hi', hj', dite_false, dite_true, ite_false]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin (k + d') => t.val < k)]
          have h1 : ∑ t ∈ Finset.univ.filter (fun t : Fin (k + d') => t.val < k),
              P_mat i t * Q_mat t j = 0 := by
            apply Finset.sum_eq_zero; intro t ht
            simp only [Finset.mem_filter] at ht
            simp [P_mat, hi, ht.2]
          rw [h1, zero_add, ← hCD, Matrix.mul_apply]
          by_cases hd0 : d' = 0
          · have hempty : Finset.univ.filter (fun t : Fin (k + d') => ¬ t.val < k) = ∅ :=
              Finset.filter_eq_empty_iff.mpr fun t _ => by omega
            have hsum0 : (∑ t : Fin d', C ⟨i.val - k, hi'⟩ t * D t ⟨j.val - k, hj'⟩) = 0 :=
              Finset.sum_eq_zero fun t _ => absurd t.isLt (by omega)
            rw [hempty, Finset.sum_empty, hsum0]
          · have hdpos : 0 < d' := Nat.pos_of_ne_zero hd0
            refine Finset.sum_nbij
              (fun t : Fin (k + d') => if ht : t.val - k < d' then (⟨t.val - k, ht⟩ : Fin d') else ⟨0, hdpos⟩)
              ?_ ?_ ?_ ?_
            · intro _ _; simp
            · intro t₁ ht₁ t₂ ht₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
              have h1' : t₁.val - k < d' := by omega
              have h2' : t₂.val - k < d' := by omega
              simp only [h1', h2', dite_true, Fin.mk.injEq] at heq
              exact Fin.ext (by omega)
            · intro t _
              refine ⟨⟨k + t.val, by omega⟩, ?_, ?_⟩
              · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
              · have hsub : k + t.val - k = t.val := Nat.add_sub_cancel_left k t.val
                simp [hsub, t.isLt]
            · intro t ht
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
              have ht' : t.val - k < d' := by omega
              simp [P_mat, Q_mat, hi, hj, ht, ht']
      have hQP : Q_mat * P_mat = blockDiagMat (rfl : k + d' = k + d') B N' := by
        apply Matrix.ext; intro i j
        rw [Matrix.mul_apply]
        simp only [blockDiagMat]
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · simp only [hi, hj, dite_true]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin (k + (r' + 1)) => t.val < k)]
          have h2 : ∑ t ∈ Finset.univ.filter (fun t : Fin (k + (r' + 1)) => ¬ t.val < k),
              Q_mat i t * P_mat t j = 0 := by
            apply Finset.sum_eq_zero; intro t ht
            simp only [Finset.mem_filter] at ht
            simp [Q_mat, hi, ht.2]
          rw [h2, add_zero]
          have h1 : ∑ t ∈ Finset.univ.filter (fun t : Fin (k + (r' + 1)) => t.val < k),
              Q_mat i t * P_mat t j =
              ∑ t : Fin k, (1 : Matrix (Fin k) (Fin k) K) ⟨i.val, hi⟩ t * B t ⟨j.val, hj⟩ := by
            refine Finset.sum_nbij
              (fun t : Fin (k + (r' + 1)) => if ht : t.val < k then (⟨t.val, ht⟩ : Fin k) else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hi⟩)
              ?_ ?_ ?_ ?_
            · intro _ _; simp
            · intro t₁ ht₁ t₂ ht₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
              simp only [ht₁, ht₂, dite_true, Fin.mk.injEq] at heq
              exact Fin.ext heq
            · intro t _; exact ⟨⟨t.val, by omega⟩, by simp [t.isLt], by simp [t.isLt]⟩
            · intro t ht
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
              simp only [P_mat, Q_mat, hi, hj, ht, dite_true]
              refine congrArg (· * B ⟨t.val, ht⟩ ⟨j.val, hj⟩) ?_
              exact congrArg (fun x : Fin k => (1 : Matrix (Fin k) (Fin k) K) ⟨i.val, hi⟩ x)
                (by simp [ht])
          rw [h1, ← Matrix.mul_apply, Matrix.one_mul]
        · simp only [hi, hj, dite_true, dite_false]
          apply Finset.sum_eq_zero; intro t _
          by_cases ht : t.val < k <;> simp [P_mat, Q_mat, hi, hj, ht]
        · simp only [hi, hj, dite_false, ite_true]
          apply Finset.sum_eq_zero; intro t _
          by_cases ht : t.val < k <;> simp [P_mat, Q_mat, hi, hj, ht]
        · have hi' : i.val - k < d' := by omega
          have hj' : j.val - k < d' := by omega
          simp only [hi, hj, hi', hj', dite_false, dite_true, ite_false]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin (k + (r' + 1)) => t.val < k)]
          have h1 : ∑ t ∈ Finset.univ.filter (fun t : Fin (k + (r' + 1)) => t.val < k),
              Q_mat i t * P_mat t j = 0 := by
            apply Finset.sum_eq_zero; intro t ht
            simp only [Finset.mem_filter] at ht
            simp [Q_mat, hi, ht.2]
          rw [h1, zero_add]
          change _ = (D * C) ⟨i.val - k, hi'⟩ ⟨j.val - k, hj'⟩
          rw [Matrix.mul_apply]
          refine Finset.sum_nbij
            (fun t : Fin (k + (r' + 1)) => if ht : t.val - k < r' + 1 then (⟨t.val - k, ht⟩ : Fin (r' + 1)) else ⟨0, Nat.zero_lt_succ r'⟩)
            ?_ ?_ ?_ ?_
          · intro _ _; simp
          · intro t₁ ht₁ t₂ ht₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
            have h1' : t₁.val - k < r' + 1 := by omega
            have h2' : t₂.val - k < r' + 1 := by omega
            simp only [h1', h2', dite_true, Fin.mk.injEq] at heq
            exact Fin.ext (by omega)
          · intro t _
            refine ⟨⟨k + t.val, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            · have hsub : k + t.val - k = t.val := Nat.add_sub_cancel_left k t.val
              simp [hsub, t.isLt]
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            have ht' : t.val - k < r' + 1 := by omega
            simp [P_mat, Q_mat, hi, hj, ht, ht']
      have hstep : Lag1Equiv K.toSubring
          ((blockDiagMat (rfl : k + (r' + 1) = k + (r' + 1)) B N).map (algebraMap K ℝ))
          ((blockDiagMat (rfl : k + d' = k + d') B N').map (algebraMap K ℝ)) := by
        refine ⟨P_mat.map (algebraMap K ℝ), Q_mat.map (algebraMap K ℝ),
          fun i j => (P_mat i j).2, fun i j => (Q_mat i j).2, ?_, ?_⟩
        · rw [← Matrix.map_mul, hPQ]
        · rw [← Matrix.map_mul, hQP]
      exact Relation.ReflTransGen.head hstep (ih d' hd'_lt N' hN'_nilp)

/-- Over any subfield `K \subseteq \mathbb{R}`, if `B_{\mathrm{ns}}` is the nonsingular part of
`A`, then `A` is `SSE-K` (and `SE-K`) to `B_{\mathrm{ns}}`. -/
theorem isNonsingularPart_imp_strongShiftEquiv {K : Subfield ℝ} {k D : ℕ}
    {B_ns : Matrix (Fin k) (Fin k) K} {A : Matrix (Fin D) (Fin D) K}
    (h : IsNonsingularPart B_ns A) :
    IsStrongShiftEquiv K.toSubring (A.map (algebraMap K ℝ)) (B_ns.map (algebraMap K ℝ)) := by
  rcases h with ⟨_, r, hr, N, hN, hsim⟩
  subst hr
  have h1 : IsStrongShiftEquiv K.toSubring
      (A.map (algebraMap K ℝ))
      ((blockDiagMat (rfl : k + r = k + r) B_ns N).map (algebraMap K ℝ)) :=
    Relation.ReflTransGen.single (matrixSimilar_imp_lag1Equiv K hsim)
  exact isStrongShiftEquiv_trans K.toSubring h1 (blockDiag_nilp_strongShiftEquiv K B_ns r N hN)

/-- Over any subfield `K \subseteq \mathbb{R}`, `NonsingularPartsSimilar B A` implies both
`IsStrongShiftEquiv` and `IsShiftEquiv`. -/
theorem nonsingularPartsSimilar_imp_sse_and_se {K : Subfield ℝ} {n D : ℕ}
    {B : Matrix (Fin n) (Fin n) K} {A : Matrix (Fin D) (Fin D) K}
    (h : NonsingularPartsSimilar B A) :
    IsStrongShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) ∧
    IsShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) := by
  rcases h with ⟨k, B_ns, hB, hA⟩
  have hSSE : IsStrongShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) :=
    isStrongShiftEquiv_trans K.toSubring
      (isNonsingularPart_imp_strongShiftEquiv hB)
      (isStrongShiftEquiv_symm K.toSubring (isNonsingularPart_imp_strongShiftEquiv hA))
  exact ⟨hSSE, isStrongShiftEquiv_imp_isShiftEquiv K.toSubring (fun i j => (B i j).2) hSSE⟩

/-- Two nonsingular matrices over a subfield `K \subseteq \mathbb{R}` that are `SE-K` must have
the same dimension and be `K`-similar. -/
theorem isShiftEquiv_nonsingular_imp_similar {K : Subfield ℝ} {k₁ k₂ : ℕ}
    {B₁ : Matrix (Fin k₁) (Fin k₁) K} {B₂ : Matrix (Fin k₂) (Fin k₂) K}
    (h1 : IsUnit B₁.det) (h2 : IsUnit B₂.det)
    (hSE : IsShiftEquiv K.toSubring (B₁.map (algebraMap K ℝ)) (B₂.map (algebraMap K ℝ))) :
    ∃ (hk : k₁ = k₂), MatrixSimilar (B₁.reindex (finCongr hk) (finCongr hk)) B₂ := by
  rcases hSE with ⟨ℓ, P_R, Q_R, _, hP_mem, hQ_mem, hBP, _, hPQ, hQP⟩
  let P : Matrix (Fin k₁) (Fin k₂) K := fun i j => ⟨P_R i j, hP_mem i j⟩
  let Q : Matrix (Fin k₂) (Fin k₁) K := fun i j => ⟨Q_R i j, hQ_mem i j⟩
  have hBP_K : B₁ * P = P * B₂ := by
    apply Matrix.ext; intro i j; apply Subtype.ext
    have h1 := congrFun (congrFun hBP i) j
    simp only [Matrix.mul_apply, Matrix.map_apply] at h1 ⊢
    change (↑(∑ t, B₁ i t * P t j) : ℝ) = (↑(∑ t, P i t * B₂ t j) : ℝ)
    push_cast
    exact h1
  have hPQ_K : P * Q = B₁ ^ ℓ := by
    apply Matrix.ext; intro i j; apply Subtype.ext
    have h1 := congrFun (congrFun hPQ i) j
    rw [← matrix_map_pow] at h1
    simp only [Matrix.mul_apply, Matrix.map_apply] at h1 ⊢
    change (↑(∑ t, P i t * Q t j) : ℝ) = ((B₁ ^ ℓ) i j : ℝ)
    push_cast
    exact h1
  have hQP_K : Q * P = B₂ ^ ℓ := by
    apply Matrix.ext; intro i j; apply Subtype.ext
    have h1 := congrFun (congrFun hQP i) j
    rw [← matrix_map_pow] at h1
    simp only [Matrix.mul_apply, Matrix.map_apply] at h1 ⊢
    change (↑(∑ t, Q i t * P t j) : ℝ) = ((B₂ ^ ℓ) i j : ℝ)
    push_cast
    exact h1
  have hB1_pow_unit : IsUnit (B₁ ^ ℓ).det := by rw [Matrix.det_pow]; exact h1.pow ℓ
  have hB2_pow_unit : IsUnit (B₂ ^ ℓ).det := by rw [Matrix.det_pow]; exact h2.pow ℓ
  have hP_surj : Function.Surjective (Matrix.mulVecLin P) := by
    intro y
    refine ⟨(Q * (B₁ ^ ℓ)⁻¹).mulVec y, ?_⟩
    change Matrix.mulVec P (Matrix.mulVec (Q * (B₁ ^ ℓ)⁻¹) y) = y
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPQ_K,
      Matrix.mul_nonsing_inv (B₁ ^ ℓ) hB1_pow_unit, Matrix.one_mulVec]
  have hQ_surj : Function.Surjective (Matrix.mulVecLin Q) := by
    intro y
    refine ⟨(P * (B₂ ^ ℓ)⁻¹).mulVec y, ?_⟩
    change Matrix.mulVec Q (Matrix.mulVec (P * (B₂ ^ ℓ)⁻¹) y) = y
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hQP_K,
      Matrix.mul_nonsing_inv (B₂ ^ ℓ) hB2_pow_unit, Matrix.one_mulVec]
  have hk_le1 : k₁ ≤ k₂ := by
    have := LinearMap.finrank_le_finrank_of_surjective hP_surj
    simpa using this
  have hk_le2 : k₂ ≤ k₁ := by
    have := LinearMap.finrank_le_finrank_of_surjective hQ_surj
    simpa using this
  have hk : k₁ = k₂ := le_antisymm hk_le1 hk_le2
  subst hk
  refine ⟨rfl, P, ?_, ?_⟩
  · have hmul : P * (Q * (B₁ ^ ℓ)⁻¹) = 1 := by
      rw [← Matrix.mul_assoc, hPQ_K, Matrix.mul_nonsing_inv (B₁ ^ ℓ) hB1_pow_unit]
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact isUnit_iff_exists_inv.mpr ⟨_, hd⟩
  · simpa using hBP_K

/-- Over any subfield `K \subseteq \mathbb{R}`, `SE-K` implies `NonsingularPartsSimilar` and `SSE-K`. -/
theorem isShiftEquiv_imp_nonsingularPartsSimilar_and_sse {K : Subfield ℝ} {n D : ℕ}
    {B : Matrix (Fin n) (Fin n) K} {A : Matrix (Fin D) (Fin D) K}
    (hSE : IsShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ))) :
    NonsingularPartsSimilar B A ∧
    IsStrongShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) := by
  obtain ⟨k₁, B_ns, hB_ns⟩ := exists_isNonsingularPart B
  obtain ⟨k₂, A_ns, hA_ns⟩ := exists_isNonsingularPart A
  have hSE_B : IsShiftEquiv K.toSubring (B_ns.map (algebraMap K ℝ)) (B.map (algebraMap K ℝ)) :=
    isShiftEquiv_symm K.toSubring
      (isStrongShiftEquiv_imp_isShiftEquiv K.toSubring (fun i j => (B i j).2)
        (isNonsingularPart_imp_strongShiftEquiv hB_ns))
  have hSE_A : IsShiftEquiv K.toSubring (A.map (algebraMap K ℝ)) (A_ns.map (algebraMap K ℝ)) :=
    isStrongShiftEquiv_imp_isShiftEquiv K.toSubring (fun i j => (A i j).2)
      (isNonsingularPart_imp_strongShiftEquiv hA_ns)
  have hSE_ns : IsShiftEquiv K.toSubring (B_ns.map (algebraMap K ℝ)) (A_ns.map (algebraMap K ℝ)) :=
    isShiftEquiv_trans K.toSubring (isShiftEquiv_trans K.toSubring hSE_B hSE) hSE_A
  obtain ⟨hk, hsim⟩ := isShiftEquiv_nonsingular_imp_similar hB_ns.1 hA_ns.1 hSE_ns
  subst hk
  have hsim' : MatrixSimilar B_ns A_ns := by simpa using hsim
  have hA_ns' : IsNonsingularPart B_ns A := isNonsingularPart_of_ns_similar hA_ns hsim'
  have hNS : NonsingularPartsSimilar B A := ⟨k₁, B_ns, hB_ns, hA_ns'⟩
  exact ⟨hNS, (nonsingularPartsSimilar_imp_sse_and_se hNS).1⟩

end BoyleHandelmanGSC.Proofs
