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
public import BoyleHandelmanGSC.Proofs.ShiftEquiv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace BoyleHandelmanGSC.Proofs

open BoyleHandelmanGSC
open BoyleHandelmanGSC.Companion

/-! ### Part 4: Laurent cokernel isomorphism implies shift equivalence (`SE-R`) -/

private lemma laurentCoker_T_neg_one_smul {R : Subring ℝ} {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) (v : Fin d → LaurentPolynomial R) :
    let q := Submodule.mkQ (LinearMap.range (Matrix.mulVecLin (charMatLaurent M)))
    (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) • q v =
      q ((M.map LaurentPolynomial.C).mulVec v) := by
  intro q
  rw [← map_smul, ← sub_eq_zero, ← map_sub]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨(LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) • v, ?_⟩
  change Matrix.mulVec (charMatLaurent M) ((LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) • v) =
    (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) • v - (M.map LaurentPolynomial.C).mulVec v
  unfold charMatLaurent
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
    ← LaurentPolynomial.T_add, show (1 : ℤ) + (-1 : ℤ) = 0 by norm_num, LaurentPolynomial.T_zero,
    one_smul]

private lemma laurentCoker_T_neg_nat_smul {R : Subring ℝ} {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) (k : ℕ) (x : Fin d → R) :
    let q := Submodule.mkQ (LinearMap.range (Matrix.mulVecLin (charMatLaurent M)))
    (LaurentPolynomial.T (-(k : ℤ)) : LaurentPolynomial R) • q (fun i => LaurentPolynomial.C (x i)) =
      q (fun i => LaurentPolynomial.C ((M ^ k).mulVec x i)) := by
  intro q
  induction k with
  | zero => simp [LaurentPolynomial.T_zero]
  | succ k ih =>
    have hsplit : (LaurentPolynomial.T (-((k + 1 : ℕ) : ℤ)) : LaurentPolynomial R) =
        LaurentPolynomial.T (-1 : ℤ) * LaurentPolynomial.T (-(k : ℤ)) := by
      rw [← LaurentPolynomial.T_add]
      congr 1; push_cast; ring
    rw [hsplit, mul_smul, ih]
    rw [laurentCoker_T_neg_one_smul M (fun i => LaurentPolynomial.C ((M ^ k).mulVec x i))]
    congr 1; funext i
    change ((M.map LaurentPolynomial.C).mulVec (fun j => LaurentPolynomial.C ((M ^ k).mulVec x j))) i =
      LaurentPolynomial.C ((M ^ (k + 1)).mulVec x i)
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]

private lemma laurent_coeff_add {α : Type*} [CommRing α] (f g : LaurentPolynomial α) (m : ℤ) :
    (f + g).coeff m = f.coeff m + g.coeff m := rfl

private lemma laurent_coeff_sub {α : Type*} [CommRing α] (f g : LaurentPolynomial α) (m : ℤ) :
    (f - g).coeff m = f.coeff m - g.coeff m := rfl

private lemma laurent_coeff_sum {α ι : Type*} [CommRing α] [DecidableEq ι] (s : Finset ι)
    (f : ι → LaurentPolynomial α) (m : ℤ) :
    (∑ w ∈ s, f w).coeff m = ∑ w ∈ s, (f w).coeff m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, laurent_coeff_add, ih]

private lemma laurent_coeff_T_mul {α : Type*} [CommRing α] (n : ℤ) (f : LaurentPolynomial α) (z : ℤ) :
    ((LaurentPolynomial.T n : LaurentPolynomial α) * f).coeff z = f.coeff (z - n) := by
  have hf : f = ∑ w ∈ f.coeff.support, LaurentPolynomial.C (f.coeff w) * LaurentPolynomial.T w := by
    apply LaurentPolynomial.ext; intro m
    rw [laurent_coeff_sum]
    have hterm : ∀ w ∈ f.coeff.support,
        (LaurentPolynomial.C (f.coeff w) * LaurentPolynomial.T w).coeff m =
          if w = m then f.coeff m else 0 := by
      intro w _
      rw [← LaurentPolynomial.single_eq_C_mul_T]
      change (Finsupp.single w (f.coeff w)) m = _
      rw [Finsupp.single_apply]
      by_cases hwm : w = m <;> simp [hwm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hm : m ∈ f.coeff.support
    · simp [hm]
    · simp only [hm, ite_false]
      exact Classical.not_not.mp (fun hnz => hm (Finsupp.mem_support_iff.mpr hnz))
  conv_lhs => rw [hf]
  rw [Finset.mul_sum, laurent_coeff_sum]
  have hterm : ∀ w ∈ f.coeff.support,
      ((LaurentPolynomial.T n : LaurentPolynomial α) * (LaurentPolynomial.C (f.coeff w) * LaurentPolynomial.T w)).coeff z =
        if w = z - n then f.coeff (z - n) else 0 := by
    intro w _
    have hmul : (LaurentPolynomial.T n : LaurentPolynomial α) * (LaurentPolynomial.C (f.coeff w) * LaurentPolynomial.T w) =
        LaurentPolynomial.C (f.coeff w) * LaurentPolynomial.T (n + w) := by
      rw [LaurentPolynomial.T_add]; ring
    rw [hmul, ← LaurentPolynomial.single_eq_C_mul_T]
    change (Finsupp.single (n + w) (f.coeff w)) z = _
    rw [Finsupp.single_apply]
    by_cases h : w = z - n
    · subst h; simp
    · have hne : n + w ≠ z := by omega
      simp [h, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hzn : z - n ∈ f.coeff.support
  · simp [hzn]
  · simp only [hzn, ite_false]
    exact Classical.not_not.mp (fun hnz => hzn (Finsupp.mem_support_iff.mpr (Ne.symm hnz)))

private lemma laurent_coeff_C_mul {α : Type*} [CommRing α] (r : α) (f : LaurentPolynomial α) (z : ℤ) :
    (LaurentPolynomial.C r * f).coeff z = r * f.coeff z := by
  rw [← LaurentPolynomial.smul_eq_C_mul]
  change (r • f.coeff) z = r * f.coeff z
  simp

private lemma laurentCoker_mkQ_C_eq_zero_imp_pow_zero {R : Subring ℝ} {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) (w : Fin d → R)
    (h0 : Submodule.mkQ (LinearMap.range (Matrix.mulVecLin (charMatLaurent M)))
      (fun i => LaurentPolynomial.C (w i)) = 0) :
    ∃ N : ℕ, (M ^ N).mulVec w = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  rcases h0 with ⟨h, hh⟩
  have hrel : ∀ (i : Fin d) (z : ℤ),
      (h i).coeff z - ∑ j : Fin d, M i j * (h j).coeff (z - 1) = if z = 0 then w i else 0 := by
    intro i z
    have hi := congrFun hh i
    have hval := congrArg (fun f : LaurentPolynomial R => f.coeff z) hi
    have hlhs : ((charMatLaurent M).mulVec h i).coeff z =
        (h i).coeff z - ∑ j : Fin d, M i j * (h j).coeff (z - 1) := by
      have h1 : (charMatLaurent M).mulVec h i =
          h i - (LaurentPolynomial.T 1 : LaurentPolynomial R) *
            ∑ j : Fin d, LaurentPolynomial.C (M i j) * h j := by
        unfold charMatLaurent
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [h1, laurent_coeff_sub, laurent_coeff_T_mul, laurent_coeff_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => laurent_coeff_C_mul (M i j) (h j) (z - 1)
    have hrhs : (LaurentPolynomial.C (w i)).coeff z = if z = 0 then w i else 0 :=
      LaurentPolynomial.C_apply (w i) z
    have hlhs' : ((charMatLaurent M).mulVecLin h i).coeff z =
        (h i).coeff z - ∑ j : Fin d, M i j * (h j).coeff (z - 1) := hlhs
    rw [← hlhs', ← hrhs, hval]
  let supAll : Finset ℤ := Finset.univ.biUnion fun i : Fin d => (h i).coeff.support
  have hlb : ∃ B : ℕ, ∀ (i : Fin d) (z : ℤ), z < -(B : ℤ) → (h i).coeff z = 0 := by
    by_cases hne : supAll.Nonempty
    · refine ⟨(supAll.min' hne).natAbs + 1, fun i z hz => ?_⟩
      by_contra hnz
      have hmem : z ∈ supAll :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.mpr hnz⟩
      have hle := Finset.min'_le supAll z hmem
      have habs : -((supAll.min' hne).natAbs : ℤ) ≤ supAll.min' hne := by omega
      omega
    · refine ⟨0, fun i z _ => ?_⟩
      by_contra hnz
      exact hne ⟨z, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.mpr hnz⟩⟩
  have hub : ∃ U : ℕ, ∀ (i : Fin d) (z : ℤ), (U : ℤ) < z → (h i).coeff z = 0 := by
    by_cases hne : supAll.Nonempty
    · refine ⟨(supAll.max' hne).natAbs + 1, fun i z hz => ?_⟩
      by_contra hnz
      have hmem : z ∈ supAll :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.mpr hnz⟩
      have hle := Finset.le_max' supAll z hmem
      have habs : supAll.max' hne ≤ ((supAll.max' hne).natAbs : ℤ) := by omega
      omega
    · refine ⟨0, fun i z _ => ?_⟩
      by_contra hnz
      exact hne ⟨z, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.mpr hnz⟩⟩
  rcases hlb with ⟨B, hB⟩
  rcases hub with ⟨U, hU⟩
  have hneg : ∀ (t : ℕ) (i : Fin d), (-(B : ℤ) + (t : ℤ)) < 0 → (h i).coeff (-(B : ℤ) + (t : ℤ)) = 0 := by
    intro t
    induction t with
    | zero =>
      intro i hlt
      have h0 := hrel i (-(B : ℤ))
      have hne0 : (-(B : ℤ)) ≠ 0 := ne_of_lt (by simpa using hlt)
      simp only [hne0, ite_false] at h0
      have hprev : ∀ j, (h j).coeff (-(B : ℤ) - 1) = 0 := fun j => hB j _ (by omega)
      simp only [hprev, mul_zero, Finset.sum_const_zero, sub_zero] at h0
      simpa using h0
    | succ t ih =>
      intro i hlt
      have h0 := hrel i (-(B : ℤ) + ((t + 1 : ℕ) : ℤ))
      have hne0 : (-(B : ℤ) + ((t + 1 : ℕ) : ℤ)) ≠ 0 := ne_of_lt hlt
      simp only [hne0, ite_false] at h0
      have hprev_eq : (-(B : ℤ) + ((t + 1 : ℕ) : ℤ)) - 1 = -(B : ℤ) + (t : ℤ) := by push_cast; ring
      have hprev : ∀ j, (h j).coeff ((-(B : ℤ) + ((t + 1 : ℕ) : ℤ)) - 1) = 0 := by
        intro j; rw [hprev_eq]; exact ih j (by push_cast at hlt ⊢; omega)
      simp only [hprev, mul_zero, Finset.sum_const_zero, sub_zero] at h0
      exact h0
  have hm1 : ∀ j : Fin d, (h j).coeff (-1) = 0 := by
    intro j
    by_cases hB0 : B = 0
    · exact hB j (-1) (by omega)
    · have h1 := hneg (B - 1) j (by omega)
      have heq : -(B : ℤ) + ((B - 1 : ℕ) : ℤ) = -1 := by omega
      rwa [heq] at h1
  have hpow : ∀ (n : ℕ) (i : Fin d), (h i).coeff (n : ℤ) = (M ^ n).mulVec w i := by
    intro n
    induction n with
    | zero =>
      intro i
      have h0 := hrel i 0
      simp only [ite_true, zero_sub, hm1, mul_zero, Finset.sum_const_zero, sub_zero] at h0
      simpa using h0
    | succ n ih =>
      intro i
      have h0 := hrel i ((n + 1 : ℕ) : ℤ)
      have hne0 : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      simp only [hne0, ite_false] at h0
      have hsub : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
      rw [hsub] at h0
      have heq : (h i).coeff ((n + 1 : ℕ) : ℤ) = ∑ j : Fin d, M i j * (M ^ n).mulVec w j := by
        rw [sub_eq_zero.mp h0]
        refine Finset.sum_congr rfl fun j _ => by rw [ih j]
      rw [heq, pow_succ', ← Matrix.mulVec_mulVec]
      rfl
  refine ⟨U + 1, ?_⟩
  ext i
  change ((M ^ (U + 1)).mulVec w i : ℝ) = (0 : ℝ)
  have h0 : (M ^ (U + 1)).mulVec w i = 0 := by
    rw [← hpow (U + 1) i]
    exact hU i ((U + 1 : ℕ) : ℤ) (by omega)
  rw [h0]; rfl

private lemma laurentCoker_reduce_to_C {R : Subring ℝ} {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) (u : Fin d → LaurentPolynomial R) :
    let q := Submodule.mkQ (LinearMap.range (Matrix.mulVecLin (charMatLaurent M)))
    ∃ (k : ℕ) (c : Fin d → R),
      (LaurentPolynomial.T (-(k : ℤ)) : LaurentPolynomial R) • q u =
        q (fun i => LaurentPolynomial.C (c i)) := by
  intro q
  let supAll : Finset ℤ := Finset.univ.biUnion fun i : Fin d => (u i).coeff.support
  have hub : ∃ k : ℕ, ∀ (i : Fin d) (z : ℤ), z ∈ (u i).coeff.support → z ≤ (k : ℤ) := by
    by_cases hne : supAll.Nonempty
    · refine ⟨(supAll.max' hne).natAbs, fun i z hz => ?_⟩
      have hle := Finset.le_max' supAll z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩)
      have : supAll.max' hne ≤ ((supAll.max' hne).natAbs : ℤ) := by omega
      omega
    · refine ⟨0, fun i z hz => ?_⟩
      exact absurd ⟨z, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩⟩ hne
  rcases hub with ⟨k, hk⟩
  have hu_eq : u = ∑ z ∈ supAll, (LaurentPolynomial.T z : LaurentPolynomial R) •
      (fun i => LaurentPolynomial.C ((u i).coeff z)) := by
    funext i
    apply LaurentPolynomial.ext; intro m
    rw [Finset.sum_apply, laurent_coeff_sum]
    have hterm : ∀ w ∈ supAll,
        (((LaurentPolynomial.T w : LaurentPolynomial R) •
          (fun j => LaurentPolynomial.C ((u j).coeff w))) i).coeff m =
          if w = m then (u i).coeff m else 0 := by
      intro w _
      change ((LaurentPolynomial.T w : LaurentPolynomial R) * LaurentPolynomial.C ((u i).coeff w)).coeff m = _
      rw [laurent_coeff_T_mul, LaurentPolynomial.C_apply]
      by_cases hwm : w = m
      · subst hwm; simp
      · have hne : m - w ≠ 0 := by omega
        simp [hwm, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hm : m ∈ supAll
    · simp [hm]
    · simp only [hm, ite_false]
      by_contra hnz
      exact hm (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.mpr hnz⟩)
  have hz_le : ∀ z ∈ supAll, z ≤ (k : ℤ) := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨i, _, hi⟩
    exact hk i z hi
  let c : Fin d → R := fun i =>
    ∑ z ∈ supAll, (M ^ ((k : ℤ) - z).toNat).mulVec (fun j => (u j).coeff z) i
  refine ⟨k, c, ?_⟩
  conv_lhs => rw [hu_eq]
  rw [map_sum, Finset.smul_sum]
  have hterm_eq : ∀ z ∈ supAll,
      (LaurentPolynomial.T (-(k : ℤ)) : LaurentPolynomial R) •
        q ((LaurentPolynomial.T z : LaurentPolynomial R) • (fun i => LaurentPolynomial.C ((u i).coeff z))) =
      q (fun i => LaurentPolynomial.C ((M ^ ((k : ℤ) - z).toNat).mulVec (fun j => (u j).coeff z) i)) := by
    intro z hz
    rw [map_smul, smul_smul, ← LaurentPolynomial.T_add]
    have hle := hz_le z hz
    have hneg : -(k : ℤ) + z = -(((k : ℤ) - z).toNat : ℤ) := by omega
    rw [hneg]
    exact laurentCoker_T_neg_nat_smul M ((k : ℤ) - z).toNat (fun j => (u j).coeff z)
  rw [Finset.sum_congr rfl hterm_eq, ← map_sum]
  congr 1; funext i
  rw [Finset.sum_apply, map_sum]

/-- Standard module characterization of shift equivalence (`main.tex` Section 1 & Section 2):
over any unital subring `R \subset \mathbb{R}`, an `R[t, t^{-1}]`-module isomorphism
`\operatorname{coker}(I - tA) \simeq \operatorname{coker}(I - tB)` yields `SE-R` between `A` and `B`. -/
theorem laurentCoker_equiv_imp_isShiftEquiv {R : Subring ℝ} {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R)
    (e : laurentCoker A ≃ₗ[LaurentPolynomial R] laurentCoker B) :
    IsShiftEquiv R (A.map R.subtype) (B.map R.subtype) := by
  let qA := Submodule.mkQ (LinearMap.range (Matrix.mulVecLin (charMatLaurent A)))
  let qB := Submodule.mkQ (LinearMap.range (Matrix.mulVecLin (charMatLaurent B)))
  have hlB : ∀ j : Fin m, ∃ (kj : ℕ) (cj : Fin n → R),
      (LaurentPolynomial.T (-(kj : ℤ)) : LaurentPolynomial R) •
        e (qA (fun i => LaurentPolynomial.C ((Pi.single j (1 : R) : Fin m → R) i))) =
        qB (fun i => LaurentPolynomial.C (cj i)) := by
    intro j
    obtain ⟨u, hu⟩ := Submodule.mkQ_surjective _
      (e (qA (fun i => LaurentPolynomial.C ((Pi.single j (1 : R) : Fin m → R) i))))
    rw [← hu]
    exact laurentCoker_reduce_to_C B u
  choose kB cB hkB using hlB
  let k₁ : ℕ := Finset.univ.sup kB
  let Q₀ : Matrix (Fin n) (Fin m) R := fun i j => (B ^ (k₁ - kB j)).mulVec (cB j) i
  have hQ₀_act : ∀ x : Fin m → R,
      e ((LaurentPolynomial.T (-(k₁ : ℤ)) : LaurentPolynomial R) • qA (fun i => LaurentPolynomial.C (x i))) =
        qB (fun i => LaurentPolynomial.C (Q₀.mulVec x i)) := by
    intro x
    have hx : (fun i => LaurentPolynomial.C (x i)) =
        ∑ j : Fin m, (LaurentPolynomial.C (x j)) • (fun i => LaurentPolynomial.C ((Pi.single j (1 : R) : Fin m → R) i)) := by
      funext i
      rw [Finset.sum_apply]
      simp [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [hx, map_sum, Finset.smul_sum, map_sum]
    have hterm : ∀ j : Fin m,
        e ((LaurentPolynomial.T (-(k₁ : ℤ)) : LaurentPolynomial R) •
          qA ((LaurentPolynomial.C (x j)) • (fun i => LaurentPolynomial.C ((Pi.single j (1 : R) : Fin m → R) i)))) =
        (LaurentPolynomial.C (x j)) • qB (fun i => LaurentPolynomial.C (Q₀ i j)) := by
      intro j
      rw [map_smul, map_smul, map_smul, smul_comm]
      congr 1
      have hkj_le : kB j ≤ k₁ := Finset.le_sup (Finset.mem_univ j)
      have hsplit : (LaurentPolynomial.T (-(k₁ : ℤ)) : LaurentPolynomial R) =
          LaurentPolynomial.T (-((k₁ - kB j : ℕ) : ℤ)) * LaurentPolynomial.T (-(kB j : ℤ)) := by
        rw [← LaurentPolynomial.T_add]; congr 1; omega
      rw [hsplit, mul_smul, hkB j]
      exact laurentCoker_T_neg_nat_smul B (k₁ - kB j) (cB j)
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    simp only [← map_smul, ← map_sum]
    congr 1; funext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
      map_mul, mul_comm]
  have hBQ_nilp : ∀ j : Fin m, ∃ N : ℕ, (B ^ N).mulVec (fun i => (B * Q₀ - Q₀ * A) i j) = 0 := by
    intro j
    apply laurentCoker_mkQ_C_eq_zero_imp_pow_zero B
    have h1 : qB (fun i => LaurentPolynomial.C ((B * Q₀).mulVec (Pi.single j 1) i)) =
        qB (fun i => LaurentPolynomial.C ((Q₀ * A).mulVec (Pi.single j 1) i)) := by
      have hL : qB (fun i => LaurentPolynomial.C ((B * Q₀).mulVec (Pi.single j 1) i)) =
          (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) •
            e ((LaurentPolynomial.T (-(k₁ : ℤ)) : LaurentPolynomial R) •
              qA (fun i => LaurentPolynomial.C ((Pi.single j (1 : R) : Fin m → R) i))) := by
        rw [hQ₀_act (Pi.single j 1)]
        have hstep := laurentCoker_T_neg_nat_smul B 1 (Q₀.mulVec (Pi.single j 1))
        rw [pow_one] at hstep
        rw [show (LaurentPolynomial.T (-((1 : ℕ) : ℤ)) : LaurentPolynomial R) =
          LaurentPolynomial.T (-1 : ℤ) by norm_num] at hstep
        rw [hstep]
        congr 1; funext i; rw [Matrix.mulVec_mulVec]
      have hR : qB (fun i => LaurentPolynomial.C ((Q₀ * A).mulVec (Pi.single j 1) i)) =
          e ((LaurentPolynomial.T (-(k₁ : ℤ)) : LaurentPolynomial R) •
            ((LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) •
              qA (fun i => LaurentPolynomial.C ((Pi.single j (1 : R) : Fin m → R) i)))) := by
        have hstep := laurentCoker_T_neg_nat_smul A 1 (Pi.single j (1 : R))
        rw [pow_one] at hstep
        rw [show (LaurentPolynomial.T (-((1 : ℕ) : ℤ)) : LaurentPolynomial R) =
          LaurentPolynomial.T (-1 : ℤ) by norm_num] at hstep
        rw [hstep, hQ₀_act (A.mulVec (Pi.single j 1))]
        congr 1; funext i; rw [Matrix.mulVec_mulVec]
      rw [hL, hR, ← map_smul, smul_comm]
    have h2 : (fun i => LaurentPolynomial.C ((B * Q₀ - Q₀ * A) i j)) =
        (fun i => LaurentPolynomial.C ((B * Q₀).mulVec (Pi.single j 1) i)) -
        (fun i => LaurentPolynomial.C ((Q₀ * A).mulVec (Pi.single j 1) i)) := by
      funext i; simp [Matrix.mulVec_single, map_sub]
    rw [h2, map_sub, sub_eq_zero]
    exact h1
  choose NB hNB using hBQ_nilp
  let N₁ : ℕ := Finset.univ.sup NB
  let Q₁ : Matrix (Fin n) (Fin m) R := B ^ N₁ * Q₀
  have hQ₁_comm : B * Q₁ = Q₁ * A := by
    rw [← sub_eq_zero]
    apply Matrix.ext; intro i j
    have hle : NB j ≤ N₁ := Finset.le_sup (Finset.mem_univ j)
    have hpow_split : B ^ N₁ = B ^ (N₁ - NB j) * B ^ (NB j) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hmul : B * Q₁ - Q₁ * A = B ^ N₁ * (B * Q₀ - Q₀ * A) := by
      simp only [Q₁, Matrix.mul_sub, Matrix.mul_assoc]
      congr 1
      rw [← Matrix.mul_assoc B (B ^ N₁), ← pow_succ', pow_succ, Matrix.mul_assoc]
    rw [hmul, hpow_split, Matrix.mul_assoc]
    have hcol : (B ^ (NB j) * (B * Q₀ - Q₀ * A)).mulVec (Pi.single j 1) = 0 := by
      rw [← Matrix.mulVec_mulVec]
      have hcol_eq : (B * Q₀ - Q₀ * A).mulVec (Pi.single j 1) = fun i => (B * Q₀ - Q₀ * A) i j := by
        funext i; simp [Matrix.mulVec_single]
      rw [hcol_eq]; exact hNB j
    have hcol2 : ((B ^ (N₁ - NB j) * (B ^ (NB j) * (B * Q₀ - Q₀ * A))).mulVec (Pi.single j 1)) i = 0 := by
      rw [← Matrix.mulVec_mulVec, hcol, Matrix.mulVec_zero]; rfl
    simpa [Matrix.mulVec_single] using hcol2
  have hQ₁_act : ∀ x : Fin m → R,
      e ((LaurentPolynomial.T (-((k₁ + N₁ : ℕ) : ℤ)) : LaurentPolynomial R) •
        qA (fun i => LaurentPolynomial.C (x i))) =
        qB (fun i => LaurentPolynomial.C (Q₁.mulVec x i)) := by
    intro x
    have hsplit : (LaurentPolynomial.T (-((k₁ + N₁ : ℕ) : ℤ)) : LaurentPolynomial R) =
        LaurentPolynomial.T (-(N₁ : ℤ)) * LaurentPolynomial.T (-(k₁ : ℤ)) := by
      rw [← LaurentPolynomial.T_add]; congr 1; push_cast; ring
    rw [hsplit, mul_smul, map_smul, hQ₀_act x, laurentCoker_T_neg_nat_smul B N₁ (Q₀.mulVec x)]
    congr 1; funext i; simp [Q₁, Matrix.mulVec_mulVec]
  -- Symmetrically lift e.symm to P₁ with A * P₁ = P₁ * B
  have hlA : ∀ j : Fin n, ∃ (kj : ℕ) (cj : Fin m → R),
      (LaurentPolynomial.T (-(kj : ℤ)) : LaurentPolynomial R) •
        e.symm (qB (fun i => LaurentPolynomial.C ((Pi.single j (1 : R) : Fin n → R) i))) =
        qA (fun i => LaurentPolynomial.C (cj i)) := by
    intro j
    obtain ⟨u, hu⟩ := Submodule.mkQ_surjective _
      (e.symm (qB (fun i => LaurentPolynomial.C ((Pi.single j (1 : R) : Fin n → R) i))))
    rw [← hu]
    exact laurentCoker_reduce_to_C A u
  choose kA cA hkA using hlA
  let k₂ : ℕ := Finset.univ.sup kA
  let P₀ : Matrix (Fin m) (Fin n) R := fun i j => (A ^ (k₂ - kA j)).mulVec (cA j) i
  have hP₀_act : ∀ y : Fin n → R,
      e.symm ((LaurentPolynomial.T (-(k₂ : ℤ)) : LaurentPolynomial R) • qB (fun i => LaurentPolynomial.C (y i))) =
        qA (fun i => LaurentPolynomial.C (P₀.mulVec y i)) := by
    intro y
    have hy : (fun i => LaurentPolynomial.C (y i)) =
        ∑ j : Fin n, (LaurentPolynomial.C (y j)) • (fun i => LaurentPolynomial.C ((Pi.single j (1 : R) : Fin n → R) i)) := by
      funext i; rw [Finset.sum_apply]; simp [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [hy, map_sum, Finset.smul_sum, map_sum]
    have hterm : ∀ j : Fin n,
        e.symm ((LaurentPolynomial.T (-(k₂ : ℤ)) : LaurentPolynomial R) •
          qB ((LaurentPolynomial.C (y j)) • (fun i => LaurentPolynomial.C ((Pi.single j (1 : R) : Fin n → R) i)))) =
        (LaurentPolynomial.C (y j)) • qA (fun i => LaurentPolynomial.C (P₀ i j)) := by
      intro j
      rw [map_smul, map_smul, map_smul, smul_comm]
      congr 1
      have hkj_le : kA j ≤ k₂ := Finset.le_sup (Finset.mem_univ j)
      have hsplit : (LaurentPolynomial.T (-(k₂ : ℤ)) : LaurentPolynomial R) =
          LaurentPolynomial.T (-((k₂ - kA j : ℕ) : ℤ)) * LaurentPolynomial.T (-(kA j : ℤ)) := by
        rw [← LaurentPolynomial.T_add]; congr 1; omega
      rw [hsplit, mul_smul, hkA j]
      exact laurentCoker_T_neg_nat_smul A (k₂ - kA j) (cA j)
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    simp only [← map_smul, ← map_sum]
    congr 1; funext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
      map_mul, mul_comm]
  have hAP_nilp : ∀ j : Fin n, ∃ N : ℕ, (A ^ N).mulVec (fun i => (A * P₀ - P₀ * B) i j) = 0 := by
    intro j
    apply laurentCoker_mkQ_C_eq_zero_imp_pow_zero A
    have h1 : qA (fun i => LaurentPolynomial.C ((A * P₀).mulVec (Pi.single j 1) i)) =
        qA (fun i => LaurentPolynomial.C ((P₀ * B).mulVec (Pi.single j 1) i)) := by
      have hL : qA (fun i => LaurentPolynomial.C ((A * P₀).mulVec (Pi.single j 1) i)) =
          (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) •
            e.symm ((LaurentPolynomial.T (-(k₂ : ℤ)) : LaurentPolynomial R) •
              qB (fun i => LaurentPolynomial.C ((Pi.single j (1 : R) : Fin n → R) i))) := by
        rw [hP₀_act (Pi.single j 1)]
        have hstep := laurentCoker_T_neg_nat_smul A 1 (P₀.mulVec (Pi.single j 1))
        rw [pow_one] at hstep
        rw [show (LaurentPolynomial.T (-((1 : ℕ) : ℤ)) : LaurentPolynomial R) =
          LaurentPolynomial.T (-1 : ℤ) by norm_num] at hstep
        rw [hstep]
        congr 1; funext i; rw [Matrix.mulVec_mulVec]
      have hR : qA (fun i => LaurentPolynomial.C ((P₀ * B).mulVec (Pi.single j 1) i)) =
          e.symm ((LaurentPolynomial.T (-(k₂ : ℤ)) : LaurentPolynomial R) •
            ((LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) •
              qB (fun i => LaurentPolynomial.C ((Pi.single j (1 : R) : Fin n → R) i)))) := by
        have hstep := laurentCoker_T_neg_nat_smul B 1 (Pi.single j (1 : R))
        rw [pow_one] at hstep
        rw [show (LaurentPolynomial.T (-((1 : ℕ) : ℤ)) : LaurentPolynomial R) =
          LaurentPolynomial.T (-1 : ℤ) by norm_num] at hstep
        rw [hstep, hP₀_act (B.mulVec (Pi.single j 1))]
        congr 1; funext i; rw [Matrix.mulVec_mulVec]
      rw [hL, hR, ← map_smul, smul_comm]
    have h2 : (fun i => LaurentPolynomial.C ((A * P₀ - P₀ * B) i j)) =
        (fun i => LaurentPolynomial.C ((A * P₀).mulVec (Pi.single j 1) i)) -
        (fun i => LaurentPolynomial.C ((P₀ * B).mulVec (Pi.single j 1) i)) := by
      funext i; simp [Matrix.mulVec_single, map_sub]
    rw [h2, map_sub, sub_eq_zero]
    exact h1
  choose NA hNA using hAP_nilp
  let N₂ : ℕ := Finset.univ.sup NA
  let P₁ : Matrix (Fin m) (Fin n) R := A ^ N₂ * P₀
  have hP₁_comm : A * P₁ = P₁ * B := by
    rw [← sub_eq_zero]
    apply Matrix.ext; intro i j
    have hle : NA j ≤ N₂ := Finset.le_sup (Finset.mem_univ j)
    have hpow_split : A ^ N₂ = A ^ (N₂ - NA j) * A ^ (NA j) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hmul : A * P₁ - P₁ * B = A ^ N₂ * (A * P₀ - P₀ * B) := by
      simp only [P₁, Matrix.mul_sub, Matrix.mul_assoc]
      congr 1
      rw [← Matrix.mul_assoc A (A ^ N₂), ← pow_succ', pow_succ, Matrix.mul_assoc]
    rw [hmul, hpow_split, Matrix.mul_assoc]
    have hcol : (A ^ (NA j) * (A * P₀ - P₀ * B)).mulVec (Pi.single j 1) = 0 := by
      rw [← Matrix.mulVec_mulVec]
      have hcol_eq : (A * P₀ - P₀ * B).mulVec (Pi.single j 1) = fun i => (A * P₀ - P₀ * B) i j := by
        funext i; simp [Matrix.mulVec_single]
      rw [hcol_eq]; exact hNA j
    have hcol2 : ((A ^ (N₂ - NA j) * (A ^ (NA j) * (A * P₀ - P₀ * B))).mulVec (Pi.single j 1)) i = 0 := by
      rw [← Matrix.mulVec_mulVec, hcol, Matrix.mulVec_zero]; rfl
    simpa [Matrix.mulVec_single] using hcol2
  have hP₁_act : ∀ y : Fin n → R,
      e.symm ((LaurentPolynomial.T (-((k₂ + N₂ : ℕ) : ℤ)) : LaurentPolynomial R) •
        qB (fun i => LaurentPolynomial.C (y i))) =
        qA (fun i => LaurentPolynomial.C (P₁.mulVec y i)) := by
    intro y
    have hsplit : (LaurentPolynomial.T (-((k₂ + N₂ : ℕ) : ℤ)) : LaurentPolynomial R) =
        LaurentPolynomial.T (-(N₂ : ℤ)) * LaurentPolynomial.T (-(k₂ : ℤ)) := by
      rw [← LaurentPolynomial.T_add]; congr 1; push_cast; ring
    rw [hsplit, mul_smul, map_smul, hP₀_act y, laurentCoker_T_neg_nat_smul A N₂ (P₀.mulVec y)]
    congr 1; funext i; simp [P₁, Matrix.mulVec_mulVec]
  let ℓ₀ : ℕ := (k₁ + N₁) + (k₂ + N₂)
  have hPQ_nilp : ∀ j : Fin m, ∃ N : ℕ, (A ^ N).mulVec (fun i => (P₁ * Q₁ - A ^ ℓ₀) i j) = 0 := by
    intro j
    apply laurentCoker_mkQ_C_eq_zero_imp_pow_zero A
    have h1 : qA (fun i => LaurentPolynomial.C ((P₁ * Q₁).mulVec (Pi.single j 1) i)) =
        qA (fun i => LaurentPolynomial.C ((A ^ ℓ₀).mulVec (Pi.single j 1) i)) := by
      rw [← laurentCoker_T_neg_nat_smul A ℓ₀ (Pi.single j 1)]
      have h2 := hP₁_act (Q₁.mulVec (Pi.single j 1))
      rw [← hQ₁_act (Pi.single j 1), ← map_smul, smul_smul, ← LaurentPolynomial.T_add] at h2
      have hexp : -((k₂ + N₂ : ℕ) : ℤ) + -((k₁ + N₁ : ℕ) : ℤ) = -(ℓ₀ : ℤ) := by
        simp only [ℓ₀]; push_cast; ring
      rw [hexp, e.symm_apply_apply] at h2
      rw [show qA (fun i => LaurentPolynomial.C ((P₁ * Q₁).mulVec (Pi.single j 1) i)) =
        qA (fun i => LaurentPolynomial.C (P₁.mulVec (Q₁.mulVec (Pi.single j 1)) i)) by
          congr 1; funext i; rw [Matrix.mulVec_mulVec]]
      exact h2.symm
    have h2 : (fun i => LaurentPolynomial.C ((P₁ * Q₁ - A ^ ℓ₀) i j)) =
        (fun i => LaurentPolynomial.C ((P₁ * Q₁).mulVec (Pi.single j 1) i)) -
        (fun i => LaurentPolynomial.C ((A ^ ℓ₀).mulVec (Pi.single j 1) i)) := by
      funext i; simp [Matrix.mulVec_single, map_sub]
    rw [h2, map_sub, sub_eq_zero]
    exact h1
  have hQP_nilp : ∀ j : Fin n, ∃ N : ℕ, (B ^ N).mulVec (fun i => (Q₁ * P₁ - B ^ ℓ₀) i j) = 0 := by
    intro j
    apply laurentCoker_mkQ_C_eq_zero_imp_pow_zero B
    have h1 : qB (fun i => LaurentPolynomial.C ((Q₁ * P₁).mulVec (Pi.single j 1) i)) =
        qB (fun i => LaurentPolynomial.C ((B ^ ℓ₀).mulVec (Pi.single j 1) i)) := by
      rw [← laurentCoker_T_neg_nat_smul B ℓ₀ (Pi.single j 1)]
      have h2 := hQ₁_act (P₁.mulVec (Pi.single j 1))
      rw [← hP₁_act (Pi.single j 1), ← map_smul, smul_smul, ← LaurentPolynomial.T_add] at h2
      have hexp : -((k₁ + N₁ : ℕ) : ℤ) + -((k₂ + N₂ : ℕ) : ℤ) = -(ℓ₀ : ℤ) := by
        simp only [ℓ₀]; push_cast; ring
      rw [hexp, e.apply_symm_apply] at h2
      rw [show qB (fun i => LaurentPolynomial.C ((Q₁ * P₁).mulVec (Pi.single j 1) i)) =
        qB (fun i => LaurentPolynomial.C (Q₁.mulVec (P₁.mulVec (Pi.single j 1)) i)) by
          congr 1; funext i; rw [Matrix.mulVec_mulVec]]
      exact h2.symm
    have h2 : (fun i => LaurentPolynomial.C ((Q₁ * P₁ - B ^ ℓ₀) i j)) =
        (fun i => LaurentPolynomial.C ((Q₁ * P₁).mulVec (Pi.single j 1) i)) -
        (fun i => LaurentPolynomial.C ((B ^ ℓ₀).mulVec (Pi.single j 1) i)) := by
      funext i; simp [Matrix.mulVec_single, map_sub]
    rw [h2, map_sub, sub_eq_zero]
    exact h1
  choose NPQ hNPQ using hPQ_nilp
  choose NQP hNQP using hQP_nilp
  let N : ℕ := max (Finset.univ.sup NPQ) (Finset.univ.sup NQP) + 1
  let P_fin : Matrix (Fin m) (Fin n) R := A ^ N * P₁
  have hpowQ : ∀ t : ℕ, Q₁ * A ^ t = B ^ t * Q₁ := by
    intro t; induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← hQ₁_comm, ← Matrix.mul_assoc]
  have hP_comm : A * P_fin = P_fin * B := by
    simp only [P_fin]
    rw [← Matrix.mul_assoc, ← pow_succ', pow_succ, Matrix.mul_assoc, hP₁_comm, ← Matrix.mul_assoc]
  have hPQ_eq : P_fin * Q₁ = A ^ (ℓ₀ + N) := by
    rw [← sub_eq_zero]
    apply Matrix.ext; intro i j
    have hle : NPQ j ≤ N := le_trans (Finset.le_sup (Finset.mem_univ j)) (le_trans (le_max_left _ _) (Nat.le_succ _))
    have hsplit : A ^ N = A ^ (N - NPQ j) * A ^ (NPQ j) := by rw [← pow_add, Nat.sub_add_cancel hle]
    have hmul : P_fin * Q₁ - A ^ (ℓ₀ + N) = A ^ N * (P₁ * Q₁ - A ^ ℓ₀) := by
      simp only [P_fin, Matrix.mul_sub, Matrix.mul_assoc, ← pow_add, add_comm]
    rw [hmul, hsplit, Matrix.mul_assoc]
    have hcol : (A ^ (NPQ j) * (P₁ * Q₁ - A ^ ℓ₀)).mulVec (Pi.single j 1) = 0 := by
      rw [← Matrix.mulVec_mulVec]
      have hcol_eq : (P₁ * Q₁ - A ^ ℓ₀).mulVec (Pi.single j 1) = fun i => (P₁ * Q₁ - A ^ ℓ₀) i j := by
        funext i; simp [Matrix.mulVec_single]
      rw [hcol_eq]; exact hNPQ j
    have hcol2 : ((A ^ (N - NPQ j) * (A ^ (NPQ j) * (P₁ * Q₁ - A ^ ℓ₀))).mulVec (Pi.single j 1)) i = 0 := by
      rw [← Matrix.mulVec_mulVec, hcol, Matrix.mulVec_zero]; rfl
    simpa [Matrix.mulVec_single] using hcol2
  have hQP_eq : Q₁ * P_fin = B ^ (ℓ₀ + N) := by
    rw [← sub_eq_zero]
    apply Matrix.ext; intro i j
    have hle : NQP j ≤ N := le_trans (Finset.le_sup (Finset.mem_univ j)) (le_trans (le_max_right _ _) (Nat.le_succ _))
    have hsplit : B ^ N = B ^ (N - NQP j) * B ^ (NQP j) := by rw [← pow_add, Nat.sub_add_cancel hle]
    have hmul : Q₁ * P_fin - B ^ (ℓ₀ + N) = B ^ N * (Q₁ * P₁ - B ^ ℓ₀) := by
      dsimp only [P_fin]
      rw [← Matrix.mul_assoc Q₁ (A ^ N) P₁, hpowQ N, Matrix.mul_assoc, Matrix.mul_sub, ← pow_add, add_comm ℓ₀ N]
    rw [hmul, hsplit, Matrix.mul_assoc]
    have hcol : (B ^ (NQP j) * (Q₁ * P₁ - B ^ ℓ₀)).mulVec (Pi.single j 1) = 0 := by
      rw [← Matrix.mulVec_mulVec]
      have hcol_eq : (Q₁ * P₁ - B ^ ℓ₀).mulVec (Pi.single j 1) = fun i => (Q₁ * P₁ - B ^ ℓ₀) i j := by
        funext i; simp [Matrix.mulVec_single]
      rw [hcol_eq]; exact hNQP j
    have hcol2 : ((B ^ (N - NQP j) * (B ^ (NQP j) * (Q₁ * P₁ - B ^ ℓ₀))).mulVec (Pi.single j 1)) i = 0 := by
      rw [← Matrix.mulVec_mulVec, hcol, Matrix.mulVec_zero]; rfl
    simpa [Matrix.mulVec_single] using hcol2
  refine ⟨ℓ₀ + N, P_fin.map R.subtype, Q₁.map R.subtype, by omega,
    fun i j => (P_fin i j).2, fun i j => (Q₁ i j).2, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, ← Matrix.map_mul, hP_comm]
  · rw [← Matrix.map_mul, ← Matrix.map_mul, hQ₁_comm]
  · rw [← Matrix.map_mul, hPQ_eq, matrix_map_pow]
  · rw [← Matrix.map_mul, hQP_eq, matrix_map_pow]

/-! ### Part 5: Cyclic cokernel over any commutative ring `S` equals `S / (det M)` -/

/-- Over any commutative ring `S`, if `\operatorname{coker}_S(M)` (`M \in M_n(S)`) is cyclic,
then `\operatorname{coker}_S(M) \simeq_S S / (\det M)` via the block-determinant adjugate identity. -/
theorem coker_cyclic_equiv_quot_det {S : Type*} [CommRing S] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) S)
    (g : (Fin n → S) ⧸ LinearMap.range (Matrix.mulVecLin M))
    (hg : ∀ x : (Fin n → S) ⧸ LinearMap.range (Matrix.mulVecLin M), ∃ s : S, s • g = x) :
    Nonempty (((Fin n → S) ⧸ LinearMap.range (Matrix.mulVecLin M)) ≃ₗ[S]
      (S ⧸ Ideal.span ({M.det} : Set S))) := by
  let q := Submodule.mkQ (LinearMap.range (Matrix.mulVecLin M))
  obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ g
  let φ : S →ₗ[S] ((Fin n → S) ⧸ LinearMap.range (Matrix.mulVecLin M)) :=
    LinearMap.toSpanSingleton S _ g
  have hsurj : Function.Surjective φ := fun x => by
    rcases hg x with ⟨s, hs⟩
    exact ⟨s, hs⟩
  have hker : LinearMap.ker φ = Ideal.span ({M.det} : Set S) := by
    apply le_antisymm
    · intro s hs
      rw [LinearMap.mem_ker] at hs
      have hs0 : q (s • v) = 0 := by
        change s • g = 0 at hs
        rw [← hv, ← map_smul] at hs
        exact hs
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hs0
      rcases hs0 with ⟨u, hu⟩
      have hbasis : ∀ j : Fin n, ∃ (rj : S) (wj : Fin n → S),
          Pi.single j (1 : S) = rj • v + M.mulVec wj := by
        intro j
        rcases hg (q (Pi.single j 1)) with ⟨rj, hrj⟩
        rw [← hv, ← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero] at hrj
        rcases hrj with ⟨wj, hwj⟩
        refine ⟨rj, -wj, ?_⟩
        have h1 : M.mulVec wj = rj • v - Pi.single j 1 := hwj
        rw [Matrix.mulVec_neg, h1]; abel
      choose r W hW using hbasis
      let W_mat : Matrix (Fin n) (Fin n) S := fun i j => W j i
      let L_blk : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) S :=
        Matrix.fromBlocks (Matrix.of fun _ _ => (1 : S)) 0 (Matrix.of fun i _ => v i) M
      let R_blk : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) S :=
        Matrix.fromBlocks (Matrix.of fun _ _ => s) (Matrix.of fun _ j => r j)
          (Matrix.of fun i _ => -u i) W_mat
      have hmul : L_blk * R_blk =
          Matrix.fromBlocks (Matrix.of fun _ _ => s) (Matrix.of fun _ j => r j)
            0 (1 : Matrix (Fin n) (Fin n) S) := by
        dsimp only [L_blk, R_blk]
        rw [Matrix.fromBlocks_multiply]
        congr 1
        · ext _ _; simp [Matrix.mul_apply]
        · ext _ j; simp [Matrix.mul_apply]
        · ext i _
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique,
            Finset.sum_singleton, Matrix.zero_apply]
          have hui : M.mulVec u i = s * v i := congrFun hu i
          have hneg : ∑ x : Fin n, M i x * -u x = -M.mulVec u i := by
            simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
          rw [hneg, hui]; ring
        · ext i j
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique,
            Finset.sum_singleton]
          have hWij : (Pi.single j (1 : S) : Fin n → S) i = r j * v i + M.mulVec (W j) i :=
            congrFun (hW j) i
          have hmw : ∑ x : Fin n, M i x * W_mat x j = M.mulVec (W j) i := rfl
          rw [hmw, mul_comm (v i) (r j), ← hWij]
          simp [Matrix.one_apply, Pi.single_apply]
      have hdet := congrArg Matrix.det hmul
      dsimp only [L_blk] at hdet
      rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁] at hdet
      simp only [Matrix.det_unique, Matrix.det_one, Matrix.of_apply, one_mul, mul_one] at hdet
      rw [Ideal.mem_span_singleton]
      exact ⟨R_blk.det, hdet.symm⟩
    · rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]
      change M.det • g = 0
      rw [← hv, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨M.adjugate.mulVec v, ?_⟩
      change M.mulVec (M.adjugate.mulVec v) = M.det • v
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  let e1 : (S ⧸ LinearMap.ker φ) ≃ₗ[S] ((Fin n → S) ⧸ LinearMap.range (Matrix.mulVecLin M)) :=
    LinearMap.quotKerEquivOfSurjective φ hsurj
  let e2 : (S ⧸ LinearMap.ker φ) ≃ₗ[S] (S ⧸ Ideal.span ({M.det} : Set S)) :=
    Submodule.quotEquivOfEq (LinearMap.ker φ) (Ideal.span ({M.det} : Set S)) hker
  exact ⟨e1.symm.trans e2⟩

/-! ### Part 6: `bidiagIB` cyclic Laurent cokernel and Theorem 1 (`C01`) -/

private lemma coker_equiv_of_isGLEquiv {S : Type*} [CommRing S] {n : ℕ}
    {M₁ M₂ : Matrix (Fin n) (Fin n) S}
    (U V : Matrix (Fin n) (Fin n) S) (hU : IsUnit U.det) (hV : IsUnit V.det)
    (hUV : U * M₁ * V = M₂) :
    Nonempty (((Fin n → S) ⧸ LinearMap.range (Matrix.mulVecLin M₁)) ≃ₗ[S]
      ((Fin n → S) ⧸ LinearMap.range (Matrix.mulVecLin M₂))) := by
  let eU : (Fin n → S) ≃ₗ[S] (Fin n → S) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin U) (Matrix.mulVecLin U⁻¹)
      (by apply LinearMap.ext; intro v; change U.mulVec (U⁻¹.mulVec v) = v
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hU, Matrix.one_mulVec])
      (by apply LinearMap.ext; intro v; change U⁻¹.mulVec (U.mulVec v) = v
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul U hU, Matrix.one_mulVec])
  have hmap : Submodule.map eU.toLinearMap (LinearMap.range (Matrix.mulVecLin M₁)) =
      LinearMap.range (Matrix.mulVecLin M₂) := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨V⁻¹.mulVec x, ?_⟩
      change M₂.mulVec (V⁻¹.mulVec x) = U.mulVec (M₁.mulVec x)
      rw [← hUV, Matrix.mulVec_mulVec, Matrix.mul_assoc U M₁ V, Matrix.mul_assoc U (M₁ * V),
        Matrix.mul_assoc M₁ V V⁻¹, Matrix.mul_nonsing_inv V hV, Matrix.mul_one, Matrix.mulVec_mulVec]
    · rintro ⟨x, rfl⟩
      refine ⟨M₁.mulVec (V.mulVec x), ⟨V.mulVec x, rfl⟩, ?_⟩
      change U.mulVec (M₁.mulVec (V.mulVec x)) = M₂.mulVec x
      rw [← hUV, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  exact ⟨Submodule.Quotient.equiv (LinearMap.range (Matrix.mulVecLin M₁))
    (LinearMap.range (Matrix.mulVecLin M₂)) eU hmap⟩

private lemma coker_padWithId_equiv {S : Type*} [CommRing S] {a : ℕ} (m : ℕ)
    (M : Matrix (Fin a) (Fin a) S) :
    Nonempty (((Fin (a + m) → S) ⧸ LinearMap.range (Matrix.mulVecLin (padWithId m M))) ≃ₗ[S]
      ((Fin a → S) ⧸ LinearMap.range (Matrix.mulVecLin M))) := by
  let proj : (Fin (a + m) → S) →ₗ[S] (Fin a → S) :=
    { toFun := fun v i => v ⟨i.val, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let incl : (Fin a → S) →ₗ[S] (Fin (a + m) → S) :=
    { toFun := fun v i => if hi : i.val < a then v ⟨i.val, hi⟩ else 0
      map_add' := fun u v => by ext i; by_cases hi : i.val < a <;> simp [hi]
      map_smul' := fun c v => by ext i; by_cases hi : i.val < a <;> simp [hi] }
  have hproj_ran : ∀ x : Fin (a + m) → S,
      proj ((padWithId m M).mulVec x) = M.mulVec (proj x) := by
    intro x; ext i
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (a + m) => j.val < a)]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (a + m) => ¬ j.val < a),
        padWithId m M ⟨i.val, by omega⟩ j * x j = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      simp only [Finset.mem_filter] at hj
      simp [padWithId, i.isLt, hj.2]
    rw [h2, add_zero]
    refine Finset.sum_nbij
      (fun j : Fin (a + m) => if hj : j.val < a then (⟨j.val, hj⟩ : Fin a) else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; simp
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      simp only [hj₁, hj₂, dite_true, Fin.mk.injEq] at heq
      exact Fin.ext heq
    · intro j _; exact ⟨⟨j.val, by omega⟩, by simp [j.isLt], by simp [j.isLt]⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [padWithId, i.isLt, hj, dite_true]
  have hincl_ran : ∀ y : Fin a → S,
      (padWithId m M).mulVec (incl y) = incl (M.mulVec y) := by
    intro y; ext i
    by_cases hi : i.val < a
    · have h1 := congrFun (hproj_ran (incl y)) ⟨i.val, hi⟩
      have hpi : proj (incl y) = y := by ext j; simp [proj, incl, j.isLt]
      rw [hpi] at h1
      simpa [proj, incl, hi] using h1
    · simp only [incl, LinearMap.coe_mk, AddHom.coe_mk, hi, dite_false, Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero; intro j _
      by_cases hj : j.val < a
      · have hne : i ≠ j := fun h => hi (h ▸ hj)
        have h0 : padWithId m M i j = 0 := by simp [padWithId, hi, hne]
        rw [h0, zero_mul]
      · simp [hj]
  let f : ((Fin (a + m) → S) ⧸ LinearMap.range (Matrix.mulVecLin (padWithId m M))) →ₗ[S]
      ((Fin a → S) ⧸ LinearMap.range (Matrix.mulVecLin M)) :=
    Submodule.mapQ _ _ proj (by
      rintro _ ⟨x, rfl⟩
      exact ⟨proj x, (hproj_ran x).symm⟩)
  let g : ((Fin a → S) ⧸ LinearMap.range (Matrix.mulVecLin M)) →ₗ[S]
      ((Fin (a + m) → S) ⧸ LinearMap.range (Matrix.mulVecLin (padWithId m M))) :=
    Submodule.mapQ _ _ incl (by
      rintro _ ⟨y, rfl⟩
      exact ⟨incl y, by change (padWithId m M).mulVec (incl y) = incl (M.mulVec y); exact hincl_ran y⟩)
  refine ⟨LinearEquiv.ofLinearMap f g ?_ ?_⟩
  · apply LinearMap.ext; intro qy
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ qy
    change Submodule.mkQ _ (proj (incl y)) = Submodule.mkQ _ y
    congr 1; ext j; simp [proj, incl, j.isLt]
  · apply LinearMap.ext; intro qx
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ qx
    change Submodule.mkQ _ (incl (proj x)) = Submodule.mkQ _ x
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨incl (proj x) - x, ?_⟩
    change (padWithId m M).mulVec (incl (proj x) - x) = incl (proj x) - x
    ext i
    by_cases hi : i.val < a
    · have h1 := congrFun (hproj_ran (incl (proj x) - x)) ⟨i.val, hi⟩
      have hp0 : proj (incl (proj x) - x) = 0 := by ext j; simp [proj, incl, j.isLt]
      rw [hp0, Matrix.mulVec_zero] at h1
      have hsub0 : (incl (proj x) - x) i = 0 := by simp [incl, proj, hi]
      rw [hsub0]
      simpa [proj] using h1
    · simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single i]
      · simp [padWithId, hi]
      · intro j _ hji; simp [padWithId, hi, hji.symm]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'

private lemma coker_cyclic_of_deleteLastRowFirstCol_unit {S : Type*} [CommRing S] {r : ℕ}
    (M : Matrix (Fin (r + 2)) (Fin (r + 2)) S)
    (hU : IsUnit (deleteLastRowFirstCol M).det) :
    ∃ g : (Fin (r + 2) → S) ⧸ LinearMap.range (Matrix.mulVecLin M),
      ∀ x, ∃ s : S, s • g = x := by
  let q := Submodule.mkQ (LinearMap.range (Matrix.mulVecLin M))
  refine ⟨q (Pi.single (Fin.last (r + 1)) 1), fun x => ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  let U₀ : Matrix (Fin (r + 1)) (Fin (r + 1)) S := deleteLastRowFirstCol M
  let y_top : Fin (r + 1) → S := fun i => y i.castSucc
  let x_tail : Fin (r + 1) → S := U₀⁻¹.mulVec y_top
  let x_full : Fin (r + 2) → S := Fin.cons 0 x_tail
  have htop : ∀ i : Fin (r + 1), (M.mulVec x_full) i.castSucc = y i.castSucc := by
    intro i
    have h1 : (M.mulVec x_full) i.castSucc = (U₀.mulVec x_tail) i := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, x_full, Fin.cons_zero,
        Fin.cons_succ, mul_zero, zero_add, U₀, deleteLastRowFirstCol]
    rw [h1]
    have h2 : U₀.mulVec x_tail = y_top := by
      simp only [x_tail, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U₀ hU, Matrix.one_mulVec]
    exact congrFun h2 i
  refine ⟨y (Fin.last (r + 1)) - M.mulVec x_full (Fin.last (r + 1)), ?_⟩
  rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨-x_full, ?_⟩
  change M.mulVec (-x_full) =
    (y (Fin.last (r + 1)) - M.mulVec x_full (Fin.last (r + 1))) • Pi.single (Fin.last (r + 1)) 1 - y
  ext i
  rw [Matrix.mulVec_neg]
  cases i using Fin.lastCases with
  | last => simp
  | cast j =>
    have hne : j.castSucc ≠ Fin.last (r + 1) := Fin.castSucc_ne_last j
    simp [hne, htop j]

private lemma toLaurent_det_charMat {R : Subring ℝ} {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Polynomial.toLaurent ((1 : Matrix (Fin n) (Fin n) (Polynomial R)) -
        (Polynomial.X : Polynomial R) • M.map Polynomial.C).det =
      (charMatLaurent M).det := by
  have hmap : (((1 : Matrix (Fin n) (Fin n) (Polynomial R)) -
      (Polynomial.X : Polynomial R) • M.map Polynomial.C).map Polynomial.toLaurent) =
      charMatLaurent M := by
    apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij
      simp [charMatLaurent, Polynomial.toLaurent_X]
    · simp [charMatLaurent, hij, Polynomial.toLaurent_X]
  rw [← hmap]
  exact RingHom.map_det (Polynomial.toLaurentAlg (R := R)).toRingHom _

/-- Helper: given any primitive matrix `A` from `proposition_2_6_subdiv_proved` whose reciprocal
matrix is `GL(R[t])`-equivalent to `(bidiagIB ...) ⊕ I`, `laurentCoker A_R` is cyclic. -/
theorem hasCyclicLaurentCoker_of_bidiag_glEquiv (R : Subring ℝ)
    {D r : ℕ} (L : ℕ) (_hL : 1 ≤ L) (ks : Fin r → ℕ) (ws : Fin r → ℝ)
    (a : Polynomial ℝ) (vs : Fin r → Polynomial ℝ) (v0 d0 : Polynomial ℝ)
    (A : Matrix (Fin D) (Fin D) ℝ)
    (A_R : Matrix (Fin D) (Fin D) R)
    (hAR : ∀ i j, (A_R i j : ℝ) = A i j)
    (A_poly : Matrix (Fin D) (Fin D) (Polynomial R))
    (IB_R : Matrix (Fin (r + 2)) (Fin (r + 2)) (Polynomial R))
    (hD : (r + 2) + (D - (r + 2)) = D)
    (hAp : ∀ i j, (A_poly i j).map R.subtype = charMatRecip A i j)
    (hIB : ∀ i j, (IB_R i j).map R.subtype = bidiagIB L ks ws a vs v0 d0 i j)
    (hGL : IsGLEquiv R (A_poly.reindex (finCongr hD.symm) (finCongr hD.symm))
      (padWithId (D - (r + 2)) IB_R)) :
    HasCyclicLaurentCoker A_R := by
  have hA_poly_eq : A_poly = (1 : Matrix (Fin D) (Fin D) (Polynomial R)) -
      (Polynomial.X : Polynomial R) • A_R.map Polynomial.C := by
    apply Matrix.ext; intro i j
    apply Polynomial.map_injective R.subtype Subtype.val_injective
    rw [hAp i j]
    by_cases hij : i = j
    · subst hij
      simp [charMatRecip, hAR i i, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C]
    · simp [charMatRecip, hij, hAR i j, Polynomial.map_mul, Polynomial.map_C]
  let IB_L : Matrix (Fin (r + 2)) (Fin (r + 2)) (LaurentPolynomial R) := IB_R.map Polynomial.toLaurent
  have hU₀_det_poly : (deleteLastRowFirstCol IB_R).det =
      (-1 : Polynomial R) ^ (r + 1) * Polynomial.X ^ ((L - 1) + ∑ j : Fin r, ks j) := by
    apply Polynomial.map_injective R.subtype Subtype.val_injective
    have hdet_map : (deleteLastRowFirstCol IB_R).det.map R.subtype =
        ((deleteLastRowFirstCol IB_R).map (Polynomial.mapRingHom R.subtype)).det :=
      RingHom.map_det (Polynomial.mapRingHom R.subtype) (deleteLastRowFirstCol IB_R)
    rw [hdet_map]
    have hsub : (deleteLastRowFirstCol IB_R).map (Polynomial.mapRingHom R.subtype) =
        deleteLastRowFirstCol (bidiagIB L ks ws a vs v0 d0) := by
      apply Matrix.ext; intro i j
      exact hIB i.castSucc j.succ
    rw [hsub]
    have hdet := section_6_cyclic_cokernel_submatrix_det_proved L ks ws a vs v0 d0
    simpa [Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_one,
      Polynomial.map_X] using hdet
  have hU₀_unit : IsUnit (deleteLastRowFirstCol IB_L).det := by
    have hmap : (deleteLastRowFirstCol IB_L).det = Polynomial.toLaurent (deleteLastRowFirstCol IB_R).det := by
      exact (RingHom.map_det Polynomial.toLaurent (deleteLastRowFirstCol IB_R)).symm
    rw [hmap, hU₀_det_poly, map_mul, map_pow, map_pow, map_neg, map_one,
      Polynomial.toLaurent_X]
    have hneg1 : IsUnit ((-1 : LaurentPolynomial R) ^ (r + 1)) :=
      (isUnit_iff_exists_inv.mpr ⟨-1, by ring⟩).pow (r + 1)
    have hT1 : IsUnit ((LaurentPolynomial.T 1 : LaurentPolynomial R) ^ ((L - 1) + ∑ j : Fin r, ks j)) :=
      (isUnit_iff_exists_inv.mpr ⟨LaurentPolynomial.T (-1 : ℤ), by
        rw [← LaurentPolynomial.T_add]; simp [LaurentPolynomial.T_zero]⟩).pow _
    exact hneg1.mul hT1
  obtain ⟨gIB, hgIB⟩ := coker_cyclic_of_deleteLastRowFirstCol_unit IB_L hU₀_unit
  obtain ⟨e_pad⟩ := coker_padWithId_equiv (D - (r + 2)) IB_L
  rcases hGL with ⟨U, V, hU, hV, hUV⟩
  let U_L := U.map Polynomial.toLaurent
  let V_L := V.map Polynomial.toLaurent
  have hU_L : IsUnit U_L.det := by
    rw [show U_L.det = Polynomial.toLaurent U.det from (RingHom.map_det _ U).symm]
    exact hU.map Polynomial.toLaurent
  have hV_L : IsUnit V_L.det := by
    rw [show V_L.det = Polynomial.toLaurent V.det from (RingHom.map_det _ V).symm]
    exact hV.map Polynomial.toLaurent
  have hUV_L : U_L * ((A_poly.reindex (finCongr hD.symm) (finCongr hD.symm)).map Polynomial.toLaurent) * V_L =
      padWithId (D - (r + 2)) IB_L := by
    have h1 : (U * (A_poly.reindex (finCongr hD.symm) (finCongr hD.symm)) * V).map Polynomial.toLaurent =
        (padWithId (D - (r + 2)) IB_R).map Polynomial.toLaurent :=
      congrArg (Matrix.map · Polynomial.toLaurent) hUV
    rw [Matrix.map_mul, Matrix.map_mul] at h1
    have hpad : (padWithId (D - (r + 2)) IB_R).map Polynomial.toLaurent =
        padWithId (D - (r + 2)) IB_L := by
      apply Matrix.ext; intro i j
      simp only [Matrix.map_apply, padWithId, IB_L]
      split_ifs <;> simp
    rwa [hpad] at h1
  obtain ⟨e_gl⟩ := coker_equiv_of_isGLEquiv U_L V_L hU_L hV_L hUV_L
  let A_L : Matrix (Fin D) (Fin D) (LaurentPolynomial R) := charMatLaurent A_R
  have hA_L_eq : A_poly.map Polynomial.toLaurent = A_L := by
    rw [hA_poly_eq]
    apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij; simp [A_L, charMatLaurent, Polynomial.toLaurent_X]
    · simp [A_L, charMatLaurent, hij, Polynomial.toLaurent_X]
  let e_reidx_vec : (Fin D → LaurentPolynomial R) ≃ₗ[LaurentPolynomial R]
      (Fin ((r + 2) + (D - (r + 2))) → LaurentPolynomial R) :=
    LinearEquiv.funCongrLeft (LaurentPolynomial R) (LaurentPolynomial R) (finCongr hD)
  have hreidx_map : Submodule.map e_reidx_vec.toLinearMap (LinearMap.range (Matrix.mulVecLin A_L)) =
      LinearMap.range (Matrix.mulVecLin ((A_poly.reindex (finCongr hD.symm) (finCongr hD.symm)).map Polynomial.toLaurent)) := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨e_reidx_vec x, ?_⟩
      funext i
      change ∑ j, ((A_poly.reindex (finCongr hD.symm) (finCongr hD.symm)).map Polynomial.toLaurent) i j *
          (e_reidx_vec x) j = ∑ j, A_L (finCongr hD i) j * x j
      rw [← Equiv.sum_comp (finCongr hD)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ((A_poly.reindex (finCongr hD.symm) (finCongr hD.symm)).map Polynomial.toLaurent) i j =
          A_L (finCongr hD i) (finCongr hD j) := by
        rw [← hA_L_eq]; rfl
      rw [h1]; rfl
    · rintro ⟨x, rfl⟩
      refine ⟨A_L.mulVec (e_reidx_vec.symm x), ⟨e_reidx_vec.symm x, rfl⟩, ?_⟩
      funext i
      change ∑ j, A_L (finCongr hD i) j * (e_reidx_vec.symm x) j =
        ∑ j, ((A_poly.reindex (finCongr hD.symm) (finCongr hD.symm)).map Polynomial.toLaurent) i j * x j
      rw [← Equiv.sum_comp (finCongr hD)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ((A_poly.reindex (finCongr hD.symm) (finCongr hD.symm)).map Polynomial.toLaurent) i j =
          A_L (finCongr hD i) (finCongr hD j) := by
        rw [← hA_L_eq]; rfl
      rw [h1]
      have h2 : (e_reidx_vec.symm x) (finCongr hD j) = x j := by
        change x ((finCongr hD).symm (finCongr hD j)) = x j
        rw [Equiv.symm_apply_apply]
      rw [h2]
  let e_reidx := Submodule.Quotient.equiv _ _ e_reidx_vec hreidx_map
  let e_tot : laurentCoker A_R ≃ₗ[LaurentPolynomial R]
      ((Fin (r + 2) → LaurentPolynomial R) ⧸ LinearMap.range (Matrix.mulVecLin IB_L)) :=
    e_reidx.trans (e_gl.trans e_pad)
  refine ⟨e_tot.symm gIB, fun x => ?_⟩
  rcases hgIB (e_tot x) with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  rw [← map_smul, hs, e_tot.symm_apply_apply]

/-- **C01 — Theorem 1 (Section 2):**
Cyclic-cokernel Weak GSC over all dense unital subrings `R \ne \mathbb{Z}` (and Strong GSC with
`K`-similarity of nonsingular parts over every subfield `K \subseteq \mathbb{R}`). -/
theorem theorem_1_cyclic_cokernel_gsc_proved (R : Subring ℝ) (hR : R ≠ ⊥)
    {n k : ℕ} (B : Matrix (Fin n) (Fin n) R) (Λ : Fin k → ℂ)
    (hk : 1 ≤ k) (hspec : HasNonzeroSpectrum (B.map R.subtype) Λ)
    (hBH : SatisfiesBH R Λ) (hcyc : HasCyclicLaurentCoker B) :
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverRNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ ∧
      IsShiftEquiv R (B.map R.subtype) A ∧
      (∀ A_R : Matrix (Fin D) (Fin D) R, (∀ i j, (A_R i j : ℝ) = A i j) →
        Nonempty (laurentCoker A_R ≃ₗ[LaurentPolynomial R] laurentCoker B)) ∧
      (∀ K : Subfield ℝ, K.toSubring = R →
        IsStrongShiftEquiv R (B.map R.subtype) A ∧
        ∀ (B_K : Matrix (Fin n) (Fin n) K) (A_K : Matrix (Fin D) (Fin D) K),
          (∀ i j, (B_K i j : ℝ) = (B i j : ℝ)) → (∀ i j, (A_K i j : ℝ) = A i j) →
          NonsingularPartsSimilar B_K A_K) := by
  have hbuild : ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverRNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ ∧
      ∀ A_R : Matrix (Fin D) (Fin D) R, (∀ i j, (A_R i j : ℝ) = A i j) →
        HasCyclicLaurentCoker A_R := by
    by_cases hk1 : k = 1
    · subst hk1
      rcases hBH with ⟨h_nz, hPerron, hCoeffs, _⟩
      rcases hPerron with ⟨i₀, r, hr, hi₀, _⟩
      have hi0 : i₀ = 0 := Subsingleton.elim i₀ 0
      subst hi0
      have hp : pPoly Λ = Polynomial.X - Polynomial.C (r : ℂ) := by simp [pPoly, hi₀]
      rcases hCoeffs 0 with ⟨c, hcR, hc_eq⟩
      rw [hp] at hc_eq
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub] at hc_eq
      have hr_eq : r = -c := by
        have h1 : (-r : ℝ) = c := Complex.ofReal_injective (by simpa using hc_eq)
        linarith
      have hrR : r ∈ R := by rw [hr_eq]; exact R.neg_mem hcR
      refine ⟨1, !![r], ?_, ?_, ?_, ?_⟩
      · intro i j; fin_cases i; fin_cases j; exact ⟨hrR, hr.le⟩
      · refine ⟨by omega, ?_, ⟨1, le_rfl, ?_⟩⟩
        · intro i j; fin_cases i; fin_cases j; exact hr.le
        · intro i j; fin_cases i; fin_cases j; simp [hr]
      · refine ⟨h_nz, le_rfl, ?_⟩
        have hmap : (!![r] : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofReal = !![(r : ℂ)] := by
          ext i j; fin_cases i; fin_cases j; simp
        rw [hmap, Matrix.charpoly, Matrix.charmatrix, hp]; simp
      · intro A_R _
        let q := Submodule.mkQ (LinearMap.range (Matrix.mulVecLin (charMatLaurent A_R)))
        refine ⟨q (fun _ => 1), fun x => ?_⟩
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
        refine ⟨y 0, ?_⟩
        rw [← map_smul]; congr 1; ext i; fin_cases i; simp
    · have hk2 : 2 ≤ k := by omega
      rcases hBH with ⟨h_nz, hPerron, hCoeffs, hTrace⟩
      obtain ⟨hq0_C, hqR_ex⟩ := (section_1_coeffs_equiv_qPoly_proved R Λ).mp hCoeffs
      choose qc hqc_R hqc_eq using hqR_ex
      let qR : Polynomial ℝ :=
        ∑ m ∈ Finset.range ((qPoly Λ).natDegree + 1), Polynomial.C (qc m) * Polynomial.X ^ m
      have hqR_coeff : ∀ m : ℕ, qR.coeff m = qc m := by
        intro m
        by_cases hm : m < (qPoly Λ).natDegree + 1
        · simp [qR, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hm]
        · have hzero : (qPoly Λ).coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hqc0 : qc m = 0 := by
            have := hqc_eq m; rw [hzero] at this; exact Complex.ofReal_injective this.symm
          simp [qR, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hm, hqc0]
      have hqR_map : qR.map Complex.ofRealHom = qPoly Λ := by
        ext m; rw [Polynomial.coeff_map, hqR_coeff m, Complex.ofRealHom_eq_coe, ← hqc_eq m]
      have hqR_0 : qR.coeff 0 = 1 := by
        apply Complex.ofReal_injective
        rw [hqR_coeff 0, ← hqc_eq 0, hq0_C]; rfl
      have hqR_deg : qR.natDegree = k := by
        have h1 : (qPoly Λ).natDegree = k := qPoly_natDegree_of_ne_zero h_nz
        rw [← h1, ← hqR_map]
        exact (Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective qR).symm
      have hqR_R : ∀ m : ℕ, qR.coeff m ∈ R := fun m => by rw [hqR_coeff m]; exact hqc_R m
      obtain ⟨N, hN10, hc1, hc2, hc3⟩ := exists_N_for_prop24 R Λ hk2 ⟨h_nz, hPerron, hCoeffs, hTrace⟩
      obtain ⟨r, ks, ws, F₀, hks, hws, hF₀_mul, hF₀_0, hF₀_van, hF₀_R, h_tr⟩ :=
        lemma_2_2_cycle_peeling_proved R hR Λ hk2 ⟨h_nz, hPerron, hCoeffs, hTrace⟩ qR hqR_map N (by omega)
      obtain ⟨hb_pos, hd0_prop⟩ :=
        proposition_2_4_positivity_proved R Λ hk2 ⟨h_nz, hPerron, hCoeffs, hTrace⟩ qR hqR_map
          N hN10 hc1 hc2 hc3 r ks ws F₀ hks hws hF₀_mul hF₀_0 hF₀_van hF₀_R h_tr
      have hd0c_ex : ∀ m : ℕ, ∃ x : ℝ,
          (m < N + 1 ∨ 2 * N < m → x = 0) ∧
          (N + 1 ≤ m → m ≤ 2 * N →
            RPos R x ∧ (2 / 5 : ℝ) * (-PowerSeries.coeff m F₀) < x ∧
            x < (1 / 2 : ℝ) * (-PowerSeries.coeff m F₀)) := by
        intro m
        by_cases hm : N + 1 ≤ m ∧ m ≤ 2 * N
        · have hbm : 0 < -PowerSeries.coeff m F₀ := (hb_pos m hm.1 hm.2).2
          obtain ⟨x, hxR, hlo, hhi⟩ := lemma_2_1_dense_proved R hR
            ((2 / 5 : ℝ) * (-PowerSeries.coeff m F₀)) ((1 / 2 : ℝ) * (-PowerSeries.coeff m F₀))
            (by linarith) (by linarith)
          exact ⟨x, fun h => by omega, fun _ _ => ⟨hxR, hlo, hhi⟩⟩
        · exact ⟨0, fun _ => rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hm⟩
      choose d0c hd0c_out hd0c_in using hd0c_ex
      obtain ⟨hgcd, ⟨μ, hρ_lt_σ, hσ_lt_exp, hexp_lt_μ, hμ_lt_lam, hd0_root, hd0_simple,
          hd0_uniq, hq_neg, hws_lt⟩,
        ⟨Gser, hG_mul, hG_0, hG_van, hG_pos⟩⟩ := hd0_prop d0c hd0c_out hd0c_in
      let d0 : Polynomial ℝ :=
        ∑ m ∈ Finset.Icc (N + 1) (2 * N), Polynomial.C (d0c m) * Polynomial.X ^ m
      have hd0_coeff : ∀ m : ℕ, d0.coeff m = d0c m := by
        intro m
        simp only [d0, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hm : m ∈ Finset.Icc (N + 1) (2 * N)
        · rw [Finset.sum_eq_single m]
          · simp
          · intro b _ hbm; simp [Ne.symm hbm]
          · intro h; exact absurd hm h
        · rw [Finset.sum_eq_zero (fun b hb => by
            have : m ≠ b := fun h => hm (h ▸ hb)
            simp [this])]
          rw [Finset.mem_Icc] at hm
          exact (hd0c_out m (by omega)).symm
      have hd0_0 : d0.coeff 0 = 0 := by rw [hd0_coeff 0]; exact hd0c_out 0 (by omega)
      have hd0_top : 0 < d0.coeff (2 * N) := by
        rw [hd0_coeff (2 * N)]; exact (hd0c_in (2 * N) (by omega) le_rfl).1.2
      have hd0_deg_le : ∀ m : ℕ, 2 * N < m → d0.coeff m = 0 := fun m hm => by
        rw [hd0_coeff m]; exact hd0c_out m (Or.inr hm)
      have hd0_deg : d0.natDegree = 2 * N := by
        refine le_antisymm ?_ ?_
        · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; exact hd0_deg_le
        · exact Polynomial.le_natDegree_of_ne_zero (ne_of_gt hd0_top)
      have hd0_R : ∀ m : ℕ, RNonneg R (d0.coeff m) := by
        intro m; rw [hd0_coeff m]
        by_cases hm : N + 1 ≤ m ∧ m ≤ 2 * N
        · have h := (hd0c_in m hm.1 hm.2).1; exact ⟨h.1, le_of_lt h.2⟩
        · rw [hd0c_out m (by omega)]; exact ⟨R.zero_mem, le_refl 0⟩
      have hμ_pos : 0 < μ := by
        have ⟨hρ_pos, _⟩ := secondaryRadius_pos_and_lt_perronRoot R Λ hk2 ⟨h_nz, hPerron, hCoeffs, hTrace⟩
        linarith
      have hG_nonneg : ∀ m : ℕ, 1 ≤ m → RNonneg R (-PowerSeries.coeff m Gser) := by
        intro m hm
        by_cases hmN : m ≤ N
        · rw [hG_van m hm hmN, neg_zero]; exact ⟨R.zero_mem, le_refl 0⟩
        · have h := hG_pos m (by omega); exact ⟨h.1, le_of_lt h.2⟩
      obtain ⟨L₀, hL₀_ge, hbidiag⟩ :=
        lemma_2_5_bidiag_proved R qR hqR_0 hqR_R r ks ws
          (fun j => (hks j).1) (fun j => (hws j).1) (2 * N) (by omega) d0
          hd0_0 hd0_deg hd0_R hd0_top μ hμ_pos hd0_root hd0_simple hd0_uniq hq_neg hws_lt
          Gser hG_mul hG_0 hG_nonneg
      let L : ℕ := max L₀ (2 * N + 1)
      have hL_ge : L₀ ≤ L := le_max_left _ _
      obtain ⟨vs, v0, ha_top_pos, hvs_props, hv0_deg, hv0_pos, hv0_zero, _, hdet_IB⟩ :=
        hbidiag L hL_ge
      let a : Polynomial ℝ :=
        ∑ m ∈ Finset.Icc 1 (L - 1), Polynomial.C (-PowerSeries.coeff m Gser) * Polynomial.X ^ m
      have ha_coeff : ∀ m : ℕ, a.coeff m =
          if 1 ≤ m ∧ m ≤ L - 1 then -PowerSeries.coeff m Gser else 0 := by
        intro m
        simp only [a, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hm : 1 ≤ m ∧ m ≤ L - 1
        · rw [Finset.sum_eq_single m]
          · simp [hm]
          · intro b _ hbm; simp [Ne.symm hbm]
          · intro h; exact absurd (Finset.mem_Icc.mpr hm) h
        · rw [Finset.sum_eq_zero (fun b hb => by
            have : m ≠ b := fun h => hm (Finset.mem_Icc.mp (h ▸ hb))
            simp [this])]
          simp [hm]
      have hd0_prim : ∀ g : ℕ, (∀ d : ℕ, 0 < d0.coeff d → g ∣ d) → g ∣ 1 := by
        intro g hg
        have h1 : g ∣ N + 1 := hg (N + 1) (by
          rw [hd0_coeff]; exact (hd0c_in (N + 1) le_rfl (by omega)).1.2)
        have h2 : g ∣ N + 2 := hg (N + 2) (by
          rw [hd0_coeff]; exact (hd0c_in (N + 2) (by omega) (by omega)).1.2)
        rw [← hgcd]; exact Nat.dvd_gcd h1 h2
      have h_max_edge : (max (L - 1) (2 * N) = L - 1 ∧ 0 < a.coeff (L - 1)) ∨
          (max (L - 1) (2 * N) = 2 * N ∧ 0 < v0.coeff (2 * N - 1)) := by
        left
        refine ⟨max_eq_left (by omega), ?_⟩
        rw [ha_coeff (L - 1)]
        have hcond : 1 ≤ L - 1 ∧ L - 1 ≤ L - 1 := ⟨by omega, le_rfl⟩
        simp only [hcond, and_self, ↓reduceIte]
        exact ha_top_pos
      obtain ⟨A, hAR, hAprim, hAdet, hGL_ex, _⟩ :=
        proposition_2_6_subdiv_proved R qR r L (hL₀_ge.trans hL_ge) ks ws (2 * N) (by omega)
          (fun j => (hks j).1) (fun j => (hks j).2.1.trans (by omega)) (fun j => (hws j).1)
          a vs v0 d0
          (by rw [ha_coeff 0]; simp)
          (fun m hm => by rw [ha_coeff m]; simp [show ¬(1 ≤ m ∧ m ≤ L - 1) by omega])
          (fun m => by
            rw [ha_coeff m]
            split_ifs with hm
            · exact hG_nonneg m hm.1
            · exact ⟨R.zero_mem, le_refl 0⟩)
          (fun j m hm => (hvs_props j).2.2 m hm)
          (fun j m => by
            by_cases hm : m < ks j
            · have h := (hvs_props j).2.1 m hm; exact ⟨h.1, le_of_lt h.2⟩
            · rw [(hvs_props j).2.2 m (by omega)]; exact ⟨R.zero_mem, le_refl 0⟩)
          hv0_zero
          (fun m => by
            by_cases hm : m < 2 * N
            · have h := hv0_pos m hm; exact ⟨h.1, le_of_lt h.2⟩
            · rw [hv0_zero m (by omega)]; exact ⟨R.zero_mem, le_refl 0⟩)
          (hv0_pos 0 (by omega)).2
          hd0_0 hd0_deg_le hd0_R hd0_top hd0_prim h_max_edge hdet_IB
      have hAspec : HasNonzeroSpectrum A Λ := by
        rw [hasNonzeroSpectrum_iff_det_charMatRecip A Λ h_nz, hAdet, hqR_map]
      rcases hGL_ex with ⟨A_poly, IB_R, hD, hAp, hIB, hGL⟩
      refine ⟨_, A, hAR, hAprim, hAspec, fun A_R hA_R => ?_⟩
      exact hasCyclicLaurentCoker_of_bidiag_glEquiv R L (by omega) ks ws a vs v0 d0 A A_R hA_R
        A_poly IB_R hD hAp hIB hGL
  rcases hbuild with ⟨D, A, hAR, hAprim, hAspec, hAcyc⟩
  let A_R0 : Matrix (Fin D) (Fin D) R := fun i j => ⟨A i j, (hAR i j).1⟩
  have hdet_eq : ∀ (A_R : Matrix (Fin D) (Fin D) R), (∀ i j, (A_R i j : ℝ) = A i j) →
      (charMatLaurent A_R).det = (charMatLaurent B).det := by
    intro A_R hA_R
    have hpoly_eq : ((1 : Matrix (Fin D) (Fin D) (Polynomial R)) -
        (Polynomial.X : Polynomial R) • A_R.map Polynomial.C).det =
        ((1 : Matrix (Fin n) (Fin n) (Polynomial R)) -
        (Polynomial.X : Polynomial R) • B.map Polynomial.C).det := by
      apply Polynomial.map_injective (Complex.ofRealHom.comp R.subtype)
        (Complex.ofReal_injective.comp Subtype.val_injective)
      have hL : (((1 : Matrix (Fin D) (Fin D) (Polynomial R)) -
          (Polynomial.X : Polynomial R) • A_R.map Polynomial.C).det).map
          (Complex.ofRealHom.comp R.subtype) = (charMatRecip A).det.map Complex.ofRealHom := by
        rw [← Polynomial.map_map]
        congr 1
        have hdm : (((1 : Matrix (Fin D) (Fin D) (Polynomial R)) -
            (Polynomial.X : Polynomial R) • A_R.map Polynomial.C).det).map R.subtype =
            ((((1 : Matrix (Fin D) (Fin D) (Polynomial R)) -
              (Polynomial.X : Polynomial R) • A_R.map Polynomial.C)).map (Polynomial.mapRingHom R.subtype)).det :=
          RingHom.map_det (Polynomial.mapRingHom R.subtype) _
        rw [hdm]
        congr 1; apply Matrix.ext; intro i j
        by_cases hij : i = j
        · subst hij; simp [charMatRecip, hA_R i i, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C]
        · simp [charMatRecip, hij, hA_R i j, Polynomial.map_mul, Polynomial.map_C]
      have hR' : (((1 : Matrix (Fin n) (Fin n) (Polynomial R)) -
          (Polynomial.X : Polynomial R) • B.map Polynomial.C).det).map
          (Complex.ofRealHom.comp R.subtype) = (charMatRecip (B.map R.subtype)).det.map Complex.ofRealHom := by
        rw [← Polynomial.map_map]
        congr 1
        have hdm : (((1 : Matrix (Fin n) (Fin n) (Polynomial R)) -
            (Polynomial.X : Polynomial R) • B.map Polynomial.C).det).map R.subtype =
            ((((1 : Matrix (Fin n) (Fin n) (Polynomial R)) -
              (Polynomial.X : Polynomial R) • B.map Polynomial.C)).map (Polynomial.mapRingHom R.subtype)).det :=
          RingHom.map_det (Polynomial.mapRingHom R.subtype) _
        rw [hdm]
        congr 1; apply Matrix.ext; intro i j
        by_cases hij : i = j
        · subst hij; simp [charMatRecip, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C]
        · simp [charMatRecip, hij, Polynomial.map_mul, Polynomial.map_C]
      rw [hL, hR', (hasNonzeroSpectrum_iff_det_charMatRecip A Λ hBH.1).mp hAspec,
        (hasNonzeroSpectrum_iff_det_charMatRecip (B.map R.subtype) Λ hBH.1).mp hspec]
    rw [← toLaurent_det_charMat A_R, ← toLaurent_det_charMat B, hpoly_eq]
  have hcoker_iso : ∀ A_R : Matrix (Fin D) (Fin D) R, (∀ i j, (A_R i j : ℝ) = A i j) →
      Nonempty (laurentCoker A_R ≃ₗ[LaurentPolynomial R] laurentCoker B) := by
    intro A_R hA_R
    rcases hAcyc A_R hA_R with ⟨gA, hgA⟩
    rcases hcyc with ⟨gB, hgB⟩
    obtain ⟨eA⟩ := coker_cyclic_equiv_quot_det (charMatLaurent A_R) gA hgA
    obtain ⟨eB⟩ := coker_cyclic_equiv_quot_det (charMatLaurent B) gB hgB
    have hd := hdet_eq A_R hA_R
    let eQ : (LaurentPolynomial R ⧸ Ideal.span ({(charMatLaurent A_R).det} : Set (LaurentPolynomial R))) ≃ₗ[LaurentPolynomial R]
        (LaurentPolynomial R ⧸ Ideal.span ({(charMatLaurent B).det} : Set (LaurentPolynomial R))) :=
      Submodule.quotEquivOfEq _ _ (by rw [hd])
    exact ⟨eA.trans (eQ.trans eB.symm)⟩
  obtain ⟨e0⟩ := hcoker_iso A_R0 (fun _ _ => rfl)
  have hSE : IsShiftEquiv R (B.map R.subtype) A := by
    have h1 := laurentCoker_equiv_imp_isShiftEquiv B A_R0 e0.symm
    have hA_map : A_R0.map R.subtype = A := by ext i j; rfl
    rwa [hA_map] at h1
  refine ⟨D, A, hAR, hAprim, hAspec, hSE, hcoker_iso, ?_⟩
  intro K hKR
  subst hKR
  let B_K0 : Matrix (Fin n) (Fin n) K := B
  let A_K0 : Matrix (Fin D) (Fin D) K := A_R0
  have hSE_K : IsShiftEquiv K.toSubring (B_K0.map (algebraMap K ℝ)) (A_K0.map (algebraMap K ℝ)) := by
    have h1 : B_K0.map (algebraMap K ℝ) = B.map K.toSubring.subtype := rfl
    have h2 : A_K0.map (algebraMap K ℝ) = A := by ext i j; rfl
    rw [h1, h2]; exact hSE
  obtain ⟨hNS0, hSSE0⟩ := isShiftEquiv_imp_nonsingularPartsSimilar_and_sse hSE_K
  refine ⟨?_, ?_⟩
  · have h1 : B_K0.map (algebraMap K ℝ) = B.map K.toSubring.subtype := rfl
    have h2 : A_K0.map (algebraMap K ℝ) = A := by ext i j; rfl
    rwa [h1, h2] at hSSE0
  · intro B_K A_K hBK hAK
    have hBeq : B_K = B_K0 := by apply Matrix.ext; intro i j; exact Subtype.ext (hBK i j)
    have hAeq : A_K = A_K0 := by apply Matrix.ext; intro i j; exact Subtype.ext (hAK i j)
    rw [hBeq, hAeq]; exact hNS0

end BoyleHandelmanGSC.Proofs
