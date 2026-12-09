/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
public import BoyleHandelmanGSC.Defs.Construction
public import BoyleHandelmanGSC.Companion.DenseRing
public import BoyleHandelmanGSC.Companion.PerronFrobenius
public import BoyleHandelmanGSC.Companion.Positivity
public import BoyleHandelmanGSC.Companion.Bidiag
public import BoyleHandelmanGSC.Companion.Subdivision
public import BoyleHandelmanGSC.Proofs.VertexReplace
public import Mathlib.Algebra.Polynomial.Eval.Subring
public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section

namespace BoyleHandelmanGSC

open BoyleHandelmanGSC.Companion

/-! ### Algebraic helpers for `ringPow`, `elemSymm`, and spectrum rescaling -/

lemma qPoly_coeff_zero {k : ℕ} (Λ : Fin k → ℂ) : (qPoly Λ).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, qPoly, Polynomial.eval_prod]
  simp

lemma qPoly_natDegree_le {k : ℕ} (Λ : Fin k → ℂ) : (qPoly Λ).natDegree ≤ k := by
  have hlin : ∀ j : Fin k, (1 - Polynomial.C (Λ j) * Polynomial.X).natDegree ≤ 1 := by
    intro j
    have h1 : (Polynomial.C (Λ j) * Polynomial.X).natDegree ≤ 1 :=
      le_trans Polynomial.natDegree_mul_le (by simp [Polynomial.natDegree_C, Polynomial.natDegree_X])
    exact le_trans (Polynomial.natDegree_sub_le 1 (Polynomial.C (Λ j) * Polynomial.X))
      (max_le (by simp) h1)
  unfold qPoly
  have hprod := Polynomial.natDegree_prod_le (Finset.univ : Finset (Fin k))
    (fun j => 1 - Polynomial.C (Λ j) * Polynomial.X)
  have hsum : ∑ j : Fin k, (1 - Polynomial.C (Λ j) * Polynomial.X).natDegree ≤ ∑ _j : Fin k, 1 :=
    Finset.sum_le_sum fun j _ => hlin j
  have hcard : (∑ _j : Fin k, (1 : ℕ)) = k := by simp
  omega

lemma qPoly_coeff_eq_pPoly_coeff {k : ℕ} (Λ : Fin k → ℂ) (m : ℕ) (hm : m ≤ k) :
    (qPoly Λ).coeff m = (pPoly Λ).coeff (k - m) := by
  have hrev : qPoly Λ = (pPoly Λ).reverse := by
    have hprod : ∀ (s : Finset (Fin k)),
        ∏ j ∈ s, (1 - Polynomial.C (Λ j) * Polynomial.X) =
          (∏ j ∈ s, (Polynomial.X - Polynomial.C (Λ j))).reverse := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        ext n
        rw [Finset.prod_empty, Finset.prod_empty, Polynomial.coeff_reverse, Polynomial.natDegree_one]
        rcases n with _ | n
        · simp [Polynomial.revAt]
        · have : Polynomial.revAt 0 (n + 1) = n + 1 := Polynomial.revAt_eq_self_of_lt (by omega)
          rw [this]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ih]
        have hlin : (Polynomial.X - Polynomial.C (Λ a)).reverse =
            1 - Polynomial.C (Λ a) * Polynomial.X := by
          have hdeg : (Polynomial.X - Polynomial.C (Λ a)).natDegree = 1 :=
            Polynomial.natDegree_X_sub_C (Λ a)
          ext n
          rw [Polynomial.coeff_reverse, hdeg]
          rcases n with _ | _ | n
          · rw [Polynomial.revAt_le (show 0 ≤ 1 by omega)]; simp
          · rw [Polynomial.revAt_le (show 1 ≤ 1 by omega)]; simp [Polynomial.coeff_one]
          · have hr : Polynomial.revAt 1 (n + 2) = n + 2 := Polynomial.revAt_eq_self_of_lt (by omega)
            rw [hr]; simp [Polynomial.coeff_X, Polynomial.coeff_one]
        rw [← hlin, Polynomial.reverse_mul_of_domain]
    simpa [qPoly, pPoly] using hprod Finset.univ
  have hdeg : (pPoly Λ).natDegree = k := by
    have h1 := Polynomial.natDegree_prod_of_monic (Finset.univ : Finset (Fin k))
      (fun j => Polynomial.X - Polynomial.C (Λ j)) (fun j _ => Polynomial.monic_X_sub_C (Λ j))
    simp [pPoly, h1]
  rw [hrev, Polynomial.coeff_reverse, hdeg, Polynomial.revAt_le hm]

lemma ringPow_addSubgroup (R : NonUnitalRealSubring) (m : ℕ) :
    ∃ G : AddSubgroup ℝ, (G : Set ℝ) = ringPow R m :=
  ⟨AddSubgroup.closure { x : ℝ | ∃ f : Fin m → ℝ, (∀ i, f i ∈ R.carrier) ∧ x = ∏ i, f i }, rfl⟩

lemma ringPow_zero_mem (R : NonUnitalRealSubring) (m : ℕ) : (0 : ℝ) ∈ ringPow R m :=
  (AddSubgroup.closure _).zero_mem

lemma ringPow_add_mem (R : NonUnitalRealSubring) (m : ℕ) {a b : ℝ}
    (ha : a ∈ ringPow R m) (hb : b ∈ ringPow R m) : a + b ∈ ringPow R m :=
  (AddSubgroup.closure _).add_mem ha hb

lemma ringPow_neg_mem (R : NonUnitalRealSubring) (m : ℕ) {a : ℝ}
    (ha : a ∈ ringPow R m) : -a ∈ ringPow R m :=
  (AddSubgroup.closure _).neg_mem ha

lemma ringPow_sub_mem (R : NonUnitalRealSubring) (m : ℕ) {a b : ℝ}
    (ha : a ∈ ringPow R m) (hb : b ∈ ringPow R m) : a - b ∈ ringPow R m :=
  (AddSubgroup.closure _).sub_mem ha hb

lemma ringPow_one_eq (R : NonUnitalRealSubring) : ringPow R 1 = R.carrier := by
  let G : AddSubgroup ℝ :=
    { carrier := R.carrier
      zero_mem' := R.zero_mem
      add_mem' := R.add_mem
      neg_mem' := R.neg_mem }
  ext x
  constructor
  · intro hx
    have hle : AddSubgroup.closure { y : ℝ | ∃ f : Fin 1 → ℝ, (∀ i, f i ∈ R.carrier) ∧ y = ∏ i, f i } ≤ G := by
      rw [AddSubgroup.closure_le]
      rintro y ⟨f, hf, rfl⟩
      change (∏ i : Fin 1, f i) ∈ R.carrier
      simpa using hf 0
    exact hle hx
  · intro hx
    exact AddSubgroup.subset_closure ⟨fun _ => x, fun _ => hx, by simp⟩

lemma ringPow_mul_mem (R : NonUnitalRealSubring) {a b : ℕ} {x y : ℝ}
    (hx : x ∈ ringPow R a) (hy : y ∈ ringPow R b) : x * y ∈ ringPow R (a + b) := by
  let Gab : AddSubgroup ℝ :=
    AddSubgroup.closure { z : ℝ | ∃ f : Fin (a + b) → ℝ, (∀ i, f i ∈ R.carrier) ∧ z = ∏ i, f i }
  have hgen : ∀ x₀ ∈ { z : ℝ | ∃ f : Fin a → ℝ, (∀ i, f i ∈ R.carrier) ∧ z = ∏ i, f i },
      ∀ y₀ ∈ ringPow R b, x₀ * y₀ ∈ Gab := by
    rintro x₀ ⟨fx, hfx, rfl⟩ y₀ hy₀
    refine AddSubgroup.closure_induction
      (p := fun w _ => (∏ i : Fin a, fx i) * w ∈ Gab)
      ?_ ?_ ?_ ?_ hy₀
    · rintro y₁ ⟨fy, hfy, rfl⟩
      apply AddSubgroup.subset_closure
      refine ⟨Fin.append fx fy, ?_, ?_⟩
      · intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa using hfx j
        · simpa using hfy j
      · rw [Fin.prod_univ_add]
        simp
    · rw [mul_zero]; exact Gab.zero_mem
    · intro u v _ _ hu hv; rw [mul_add]; exact Gab.add_mem hu hv
    · intro u _ hu; rw [mul_neg]; exact Gab.neg_mem hu
  refine AddSubgroup.closure_induction
    (p := fun w _ => w * y ∈ Gab)
    (fun z hz => hgen z hz y hy)
    (by rw [zero_mul]; exact Gab.zero_mem)
    (fun u v _ _ hu hv => by rw [add_mul]; exact Gab.add_mem hu hv)
    (fun u _ hu => by rw [neg_mul]; exact Gab.neg_mem hu)
    hx

lemma ringPow_succ_subset (R : NonUnitalRealSubring) {m : ℕ} (hm : 1 ≤ m) :
    ringPow R (m + 1) ⊆ ringPow R m := by
  let Gm : AddSubgroup ℝ :=
    AddSubgroup.closure { z : ℝ | ∃ f : Fin m → ℝ, (∀ i, f i ∈ R.carrier) ∧ z = ∏ i, f i }
  have hle : AddSubgroup.closure
      { z : ℝ | ∃ f : Fin (m + 1) → ℝ, (∀ i, f i ∈ R.carrier) ∧ z = ∏ i, f i } ≤ Gm := by
    rw [AddSubgroup.closure_le]
    rintro z ⟨f, hf, rfl⟩
    apply AddSubgroup.subset_closure
    let g : Fin m → ℝ := fun i =>
      if i.val = 0 then f 0 * f ⟨1, by omega⟩ else f i.succ
    refine ⟨g, ?_, ?_⟩
    · intro i
      dsimp only [g]
      split_ifs
      · exact R.mul_mem (hf 0) (hf ⟨1, by omega⟩)
      · exact hf i.succ
    · rw [Fin.prod_univ_succ]
      cases m with
      | zero => omega
      | succ m' =>
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
        exact congrArg₂ (· * ·) (by simp [g]) (Finset.prod_congr rfl fun j _ => by simp [g])
  exact fun x hx => hle hx

lemma ringPow_scaledSubring (O : Subring ℝ) (u : ℝ) (hu : u ∈ O) (m : ℕ) (hm : 1 ≤ m) :
    ringPow (scaledSubring O u hu) m = { x : ℝ | ∃ r : ℝ, r ∈ O ∧ x = u ^ m * r } := by
  let S : AddSubgroup ℝ :=
    { carrier := { x : ℝ | ∃ r : ℝ, r ∈ O ∧ x = u ^ m * r }
      zero_mem' := ⟨0, O.zero_mem, by ring⟩
      add_mem' := by
        rintro _ _ ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩
        exact ⟨r₁ + r₂, O.add_mem hr₁ hr₂, by ring⟩
      neg_mem' := by
        rintro _ ⟨r, hr, rfl⟩
        exact ⟨-r, O.neg_mem hr, by ring⟩ }
  ext x
  constructor
  · intro hx
    have hle : AddSubgroup.closure
        { z : ℝ | ∃ f : Fin m → ℝ, (∀ i, f i ∈ (scaledSubring O u hu).carrier) ∧ z = ∏ i, f i } ≤ S := by
      rw [AddSubgroup.closure_le]
      rintro z ⟨f, hf, rfl⟩
      choose g hg_O hfg using hf
      refine ⟨∏ i : Fin m, g i, O.prod_mem fun i _ => hg_O i, ?_⟩
      simp_rw [hfg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact hle hx
  · rintro ⟨r, hr, rfl⟩
    apply AddSubgroup.subset_closure
    let f : Fin m → ℝ := fun i => if i.val = 0 then u * r else u
    refine ⟨f, ?_, ?_⟩
    · intro i
      dsimp only [f]
      split_ifs
      · exact ⟨r, hr, rfl⟩
      · exact ⟨1, O.one_mem, (mul_one u).symm⟩
    · cases m with
      | zero => omega
      | succ m' =>
        rw [Fin.prod_univ_succ]
        have hrest : ∏ j : Fin m', f j.succ = u ^ m' := by
          simp [f]
        simp only [f, Fin.val_zero, ↓reduceIte, hrest, pow_succ']
        ring

lemma hasNonzeroSpectrum_smul {D k : ℕ} (c : ℝ) (hc : c ≠ 0)
    (B : Matrix (Fin D) (Fin D) ℝ) (Λ : Fin k → ℂ) :
    HasNonzeroSpectrum (c • B) Λ ↔ HasNonzeroSpectrum B (fun j => Λ j / (c : ℂ)) := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hmap : (c • B).map Complex.ofReal = (c : ℂ) • B.map Complex.ofReal := by
    refine Matrix.ext fun i j => by simp
  have hchar_scale : ∀ (M : Matrix (Fin D) (Fin D) ℂ),
      Matrix.charpoly ((c : ℂ) • M) =
        (Polynomial.C ((c : ℂ) ^ D)) * (Matrix.charpoly M).comp (Polynomial.C ((c : ℂ)⁻¹) * Polynomial.X) := by
    intro M
    rw [Matrix.charpoly, Matrix.charpoly]
    have hcomp_det : (Matrix.charmatrix M).det.comp (Polynomial.C ((c : ℂ)⁻¹) * Polynomial.X) =
        ((Matrix.charmatrix M).map (Polynomial.compRingHom (Polynomial.C ((c : ℂ)⁻¹) * Polynomial.X))).det := by
      simpa using (RingHom.map_det (Polynomial.compRingHom (Polynomial.C ((c : ℂ)⁻¹) * Polynomial.X))
        (Matrix.charmatrix M))
    rw [hcomp_det]
    have hsmul : Matrix.charmatrix ((c : ℂ) • M) =
        Polynomial.C (c : ℂ) • ((Matrix.charmatrix M).map
          (Polynomial.compRingHom (Polynomial.C ((c : ℂ)⁻¹) * Polynomial.X))) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul,
        Polynomial.coe_compRingHom]
      split_ifs with h
      · simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hcC, map_one, one_mul, map_mul]
      · simp only [zero_sub, Polynomial.neg_comp, Polynomial.C_comp, mul_neg, map_mul]
    rw [hsmul, Matrix.det_smul, Fintype.card_fin, ← map_pow]
  have hp_scale : pPoly Λ =
      Polynomial.C ((c : ℂ) ^ k) *
        (pPoly (fun j => Λ j / (c : ℂ))).comp (Polynomial.C ((c : ℂ)⁻¹) * Polynomial.X) := by
    simp only [pPoly]
    rw [Polynomial.prod_comp]
    have hterm : ∀ j : Fin k, Polynomial.X - Polynomial.C (Λ j) =
        Polynomial.C (c : ℂ) * ((Polynomial.X - Polynomial.C (Λ j / (c : ℂ))).comp
          (Polynomial.C ((c : ℂ)⁻¹) * Polynomial.X)) := by
      intro j
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub,
        ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcC, map_one, one_mul]
      rw [mul_div_cancel₀ _ hcC]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← map_pow]
  have hX_scale : ∀ m : ℕ, (Polynomial.X : Polynomial ℂ) ^ m =
      Polynomial.C ((c : ℂ) ^ m) *
        ((Polynomial.X : Polynomial ℂ) ^ m).comp (Polynomial.C ((c : ℂ)⁻¹) * Polynomial.X) := by
    intro m
    rw [Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← mul_assoc, ← map_pow, ← map_mul,
      ← mul_pow, mul_inv_cancel₀ hcC, one_pow, map_one, one_mul]
  constructor
  · rintro ⟨hnz, hkD, hcp⟩
    refine ⟨fun j => div_ne_zero (hnz j) hcC, hkD, ?_⟩
    rw [hmap, hchar_scale, hp_scale, hX_scale (D - k)] at hcp
    have hpow : (Polynomial.C ((c : ℂ) ^ (D - k)) : Polynomial ℂ) * Polynomial.C ((c : ℂ) ^ k) =
        Polynomial.C ((c : ℂ) ^ D) := by
      rw [← map_mul, ← pow_add, Nat.sub_add_cancel hkD]
    have hcomp_eq : (Matrix.charpoly (B.map Complex.ofReal)).comp (Polynomial.C ((c : ℂ)⁻¹) * Polynomial.X) =
        ((Polynomial.X ^ (D - k) * pPoly (fun j => Λ j / (c : ℂ)))).comp
          (Polynomial.C ((c : ℂ)⁻¹) * Polynomial.X) := by
      rw [Polynomial.mul_comp]
      have hcD_ne : (Polynomial.C ((c : ℂ) ^ D) : Polynomial ℂ) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (pow_ne_zero D hcC)
      apply mul_left_cancel₀ hcD_ne
      calc Polynomial.C ((c : ℂ) ^ D) *
              (Matrix.charpoly (B.map Complex.ofReal)).comp (Polynomial.C ((c : ℂ)⁻¹) * Polynomial.X)
          = Polynomial.C ((c : ℂ) ^ (D - k)) * (Polynomial.X ^ (D - k)).comp (Polynomial.C ((c : ℂ)⁻¹) * Polynomial.X) *
            (Polynomial.C ((c : ℂ) ^ k) * (pPoly (fun j => Λ j / (c : ℂ))).comp (Polynomial.C ((c : ℂ)⁻¹) * Polynomial.X)) := hcp
        _ = (Polynomial.C ((c : ℂ) ^ (D - k)) * Polynomial.C ((c : ℂ) ^ k)) *
            ((Polynomial.X ^ (D - k)).comp (Polynomial.C ((c : ℂ)⁻¹) * Polynomial.X) *
             (pPoly (fun j => Λ j / (c : ℂ))).comp (Polynomial.C ((c : ℂ)⁻¹) * Polynomial.X)) := by ring
        _ = Polynomial.C ((c : ℂ) ^ D) *
            ((Polynomial.X ^ (D - k)).comp (Polynomial.C ((c : ℂ)⁻¹) * Polynomial.X) *
             (pPoly (fun j => Λ j / (c : ℂ))).comp (Polynomial.C ((c : ℂ)⁻¹) * Polynomial.X)) := by rw [hpow]
    have hinv_comp : ∀ P : Polynomial ℂ,
        (P.comp (Polynomial.C ((c : ℂ)⁻¹) * Polynomial.X)).comp (Polynomial.C (c : ℂ) * Polynomial.X) = P := by
      intro P
      rw [Polynomial.comp_assoc]
      have harg : (Polynomial.C ((c : ℂ)⁻¹) * Polynomial.X).comp (Polynomial.C (c : ℂ) * Polynomial.X) =
          Polynomial.X := by
        simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc,
          ← map_mul, inv_mul_cancel₀ hcC, map_one, one_mul]
      rw [harg, Polynomial.comp_X]
    have h := congrArg (fun P => P.comp (Polynomial.C (c : ℂ) * Polynomial.X)) hcomp_eq
    simpa only [hinv_comp] using h
  · rintro ⟨hnz, hkD, hcp⟩
    refine ⟨fun j h0 => hnz j (by dsimp only; rw [h0, zero_div]), hkD, ?_⟩
    rw [hmap, hchar_scale, hcp, Polynomial.mul_comp]
    have hpow : (Polynomial.C ((c : ℂ) ^ (D - k)) : Polynomial ℂ) * Polynomial.C ((c : ℂ) ^ k) =
        Polynomial.C ((c : ℂ) ^ D) := by
      rw [← map_mul, ← pow_add, Nat.sub_add_cancel hkD]
    rw [← hpow]
    calc Polynomial.C ((c : ℂ) ^ (D - k)) * Polynomial.C ((c : ℂ) ^ k) *
            ((Polynomial.X ^ (D - k)).comp (Polynomial.C (c : ℂ)⁻¹ * Polynomial.X) *
              (pPoly fun j => Λ j / (c : ℂ)).comp (Polynomial.C (c : ℂ)⁻¹ * Polynomial.X))
        = (Polynomial.C ((c : ℂ) ^ (D - k)) *
            (Polynomial.X ^ (D - k)).comp (Polynomial.C (c : ℂ)⁻¹ * Polynomial.X)) *
          (Polynomial.C ((c : ℂ) ^ k) *
            (pPoly fun j => Λ j / (c : ℂ)).comp (Polynomial.C (c : ℂ)⁻¹ * Polynomial.X)) := by ring
      _ = Polynomial.X ^ (D - k) * pPoly Λ := by rw [← hX_scale (D - k), ← hp_scale]

/-! ### C17 — Proposition 5.1 (Graded necessity & counterexample over `2ℤ[√2]`) -/

theorem proposition_5_1_graded_necessity_proved :
    (∀ (R : NonUnitalRealSubring) {D k : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (Λ : Fin k → ℂ),
      (∀ i j : Fin D, A i j ∈ R.carrier) → HasNonzeroSpectrum A Λ → GradedCoeffs R Λ) ∧
    (let s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
     let Λ : Fin 2 → ℂ := ![1 + s3, 1 - s3]
     SatisfiesPerron Λ ∧
     ((-2 : ℝ) ∈ twoZSqrt2Subring.carrier) ∧
     (pPoly Λ = Polynomial.X ^ 2 - Polynomial.C (2 : ℂ) * Polynomial.X - Polynomial.C (2 : ℂ)) ∧
     (∀ n : ℕ, 1 ≤ n → ∃ r : ℝ, 0 < r ∧ powerTrace Λ n = (r : ℂ)) ∧
     (∀ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
       (∀ i j : Fin D, A i j ∈ twoZSqrt2Subring.carrier) → ¬ HasNonzeroSpectrum A Λ)) := by
  constructor
  · intro R D k A Λ hA ⟨_, hkD, hcp⟩ m hm1 hmk
    have hmD : m ≤ D := le_trans hmk hkD
    have hmem := section_6_nonunital_graded_necessity_proved R.carrier
      R.zero_mem (fun x y hx hy => R.add_mem hx hy) (fun x hx => R.neg_mem hx)
      (fun x y hx hy => R.mul_mem hx hy) A hA m hm1 hmD
    -- Relate (Matrix.charpoly A).coeff (D - m) to elemSymm Λ m
    have hcoeff_eq : (qPoly Λ).coeff m = (((Matrix.charpoly A).coeff (D - m) : ℝ) : ℂ) := by
      rw [qPoly_coeff_eq_pPoly_coeff Λ m hmk]
      have hmap_cp : (Matrix.charpoly A).map Complex.ofRealHom = Matrix.charpoly (A.map Complex.ofReal) := by
        have hEq : A.map ⇑Complex.ofRealHom = A.map Complex.ofReal := rfl
        rw [← hEq]
        exact (Matrix.charpoly_map A Complex.ofRealHom).symm
      have h1 := congrArg (fun P => P.coeff (D - m)) (hmap_cp.trans hcp)
      rw [Polynomial.coeff_map, Polynomial.coeff_X_pow_mul'] at h1
      have hge : D - k ≤ D - m := by omega
      have hsub : D - m - (D - k) = k - m := by omega
      simp only [hge, ↓reduceIte, hsub] at h1
      exact h1.symm
    refine ⟨(-1 : ℝ) ^ m * (Matrix.charpoly A).coeff (D - m), ?_, ?_⟩
    · rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hev : Even (r + r) := ⟨r, rfl⟩
        rw [hev.neg_one_pow, one_mul]
        exact hmem
      · have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
        rw [hodd.neg_one_pow, neg_one_mul]
        exact ringPow_neg_mem R _ hmem
    · unfold elemSymm
      rw [hcoeff_eq]
      push_cast; ring
  · rcases section_6_nonunital_counterexample_proved with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h3, h2, h4, h5⟩

/-! ### C18 — Lemma 5.2 (Dense positive-product decomposition) -/

private lemma posProd_add {R : NonUnitalRealSubring} {m : ℕ} {x y : ℝ}
    (hx : x ∈ posProdSemigroup R m) (hy : y ∈ posProdSemigroup R m) :
    x + y ∈ posProdSemigroup R m := by
  rcases hx with ⟨L₁, f₁, hL₁, hf₁, rfl⟩
  rcases hy with ⟨L₂, f₂, hL₂, hf₂, rfl⟩
  refine ⟨L₁ + L₂, Fin.append f₁ f₂, by omega, ?_, ?_⟩
  · intro ℓ i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) ℓ
    · simpa using hf₁ a i
    · simpa using hf₂ b i
  · rw [Fin.sum_univ_add]
    simp

private lemma posProd_mul_left {R : NonUnitalRealSubring} {m : ℕ} {a y : ℝ}
    (haR : a ∈ R.carrier) (ha0 : 0 < a) (hy : y ∈ posProdSemigroup R m) :
    a * y ∈ posProdSemigroup R (m + 1) := by
  rcases hy with ⟨L, f, hL, hf, rfl⟩
  refine ⟨L, fun ℓ => Fin.cons a (f ℓ), hL, ?_, ?_⟩
  · intro ℓ i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨haR, ha0⟩
    · exact hf ℓ j
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Fin.prod_univ_succ]
    simp

private lemma ringPow_succ_decomp (R : NonUnitalRealSubring) {m : ℕ} (z : ℝ)
    (hz : z ∈ ringPow R (m + 1)) :
    ∃ (s t : ℕ) (a : Fin s → ℝ) (b : Fin s → ℝ) (c : Fin t → ℝ) (d : Fin t → ℝ),
      (∀ i, a i ∈ R.carrier ∧ 0 < a i) ∧
      (∀ i, b i ∈ ringPow R m ∧ 0 < b i) ∧
      (∀ j, c j ∈ R.carrier ∧ 0 < c j) ∧
      (∀ j, d j ∈ ringPow R m ∧ 0 < d j) ∧
      z = (∑ i : Fin s, a i * b i) - (∑ j : Fin t, c j * d j) := by
  refine AddSubgroup.closure_induction
    (p := fun w _ =>
      ∃ (s t : ℕ) (a : Fin s → ℝ) (b : Fin s → ℝ) (c : Fin t → ℝ) (d : Fin t → ℝ),
        (∀ i, a i ∈ R.carrier ∧ 0 < a i) ∧
        (∀ i, b i ∈ ringPow R m ∧ 0 < b i) ∧
        (∀ j, c j ∈ R.carrier ∧ 0 < c j) ∧
        (∀ j, d j ∈ ringPow R m ∧ 0 < d j) ∧
        w = (∑ i : Fin s, a i * b i) - (∑ j : Fin t, c j * d j))
    ?_ ?_ ?_ ?_ hz
  · rintro w ⟨f, hf, rfl⟩
    rw [Fin.prod_univ_succ]
    set u := f 0
    set v := ∏ i : Fin m, f i.succ
    have hv_mem : v ∈ ringPow R m :=
      AddSubgroup.subset_closure ⟨fun i => f i.succ, fun i => hf i.succ, rfl⟩
    by_cases huv : u * v = 0
    · refine ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
      simp [huv]
    · have hu_ne : u ≠ 0 := left_ne_zero_of_mul huv
      have hv_ne : v ≠ 0 := right_ne_zero_of_mul huv
      have habsu : |u| ∈ R.carrier ∧ 0 < |u| := by
        refine ⟨?_, abs_pos.mpr hu_ne⟩
        rcases le_or_gt 0 u with h | h
        · rw [abs_of_nonneg h]; exact hf 0
        · rw [abs_of_neg h]; exact R.neg_mem (hf 0)
      have habsv : |v| ∈ ringPow R m ∧ 0 < |v| := by
        refine ⟨?_, abs_pos.mpr hv_ne⟩
        rcases le_or_gt 0 v with h | h
        · rw [abs_of_nonneg h]; exact hv_mem
        · rw [abs_of_neg h]; exact ringPow_neg_mem R m hv_mem
      rcases lt_or_gt_of_ne huv with hneg | hpos
      · refine ⟨0, 1, Fin.elim0, Fin.elim0, fun _ => |u|, fun _ => |v|,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ => habsu, fun _ => habsv, ?_⟩
        simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.sum_univ_one, zero_sub]
        rw [← abs_mul, abs_of_neg hneg, neg_neg]
      · refine ⟨1, 0, fun _ => |u|, fun _ => |v|, Fin.elim0, Fin.elim0,
          fun _ => habsu, fun _ => habsv, fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
        simp only [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
        rw [← abs_mul, abs_of_pos hpos]
  · refine ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun j => Fin.elim0 j, fun j => Fin.elim0 j, by simp⟩
  · rintro w₁ w₂ _ _ ⟨s₁, t₁, a₁, b₁, c₁, d₁, ha₁, hb₁, hc₁, hd₁, hw₁⟩
      ⟨s₂, t₂, a₂, b₂, c₂, d₂, ha₂, hb₂, hc₂, hd₂, hw₂⟩
    refine ⟨s₁ + s₂, t₁ + t₂, Fin.append a₁ a₂, Fin.append b₁ b₂, Fin.append c₁ c₂, Fin.append d₁ d₂,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro i; refine Fin.addCases (fun j => by simpa using ha₁ j) (fun j => by simpa using ha₂ j) i
    · intro i; refine Fin.addCases (fun j => by simpa using hb₁ j) (fun j => by simpa using hb₂ j) i
    · intro j; refine Fin.addCases (fun i => by simpa using hc₁ i) (fun i => by simpa using hc₂ i) j
    · intro j; refine Fin.addCases (fun i => by simpa using hd₁ i) (fun i => by simpa using hd₂ i) j
    · rw [Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      linarith
  · rintro w _ ⟨s, t, a, b, c, d, ha, hb, hc, hd, hw⟩
    refine ⟨t, s, c, d, a, b, hc, hd, ha, hb, ?_⟩
    linarith

theorem lemma_5_2_posprod_proved (R : NonUnitalRealSubring) (hR : IsDenseNonUnitalSubring R)
    (m : ℕ) (hm : 1 ≤ m) :
    (∀ a b : ℝ, 0 < a → a < b → ∃ x : ℝ, x ∈ ringPow R m ∧ a < x ∧ x < b) ∧
    { x : ℝ | x ∈ ringPow R m ∧ 0 < x } = posProdSemigroup R m := by
  constructor
  · intro a b ha hab
    rcases hR 0 1 zero_lt_one with ⟨r, hrR, hr0, _⟩
    have hp_pos : 0 < r ^ (m - 1) := pow_pos hr0 (m - 1)
    rcases hR (a / r ^ (m - 1)) (b / r ^ (m - 1)) (div_lt_div_of_pos_right hab hp_pos) with
      ⟨y, hyR, hya, hyb⟩
    refine ⟨r ^ (m - 1) * y, ?_, ?_, ?_⟩
    · apply AddSubgroup.subset_closure
      refine ⟨fun i : Fin m => if i.val = 0 then y else r, ?_, ?_⟩
      · intro i; dsimp only; split_ifs <;> assumption
      · cases m with
        | zero => omega
        | succ m' =>
          rw [Fin.prod_univ_succ]
          simp [mul_comm]
    · exact (div_lt_iff₀' hp_pos).mp hya
    · exact (lt_div_iff₀' hp_pos).mp hyb
  · ext x
    constructor
    · rintro ⟨hx_mem, hx_pos⟩
      induction m, hm using Nat.le_induction generalizing x with
      | base =>
        rw [ringPow_one_eq] at hx_mem
        exact ⟨1, fun _ _ => x, le_rfl, fun _ _ => ⟨hx_mem, hx_pos⟩, by simp⟩
      | succ m hm ih =>
        rcases ringPow_succ_decomp R x hx_mem with ⟨s, t, a, b, c, d, ha, hb, hc, hd, hx_eq⟩
        -- Eliminate negative terms by induction on t
        have helim : ∀ t : ℕ, ∀ (s : ℕ) (a b : Fin s → ℝ) (c d : Fin t → ℝ),
            (∀ i, a i ∈ R.carrier ∧ 0 < a i) →
            (∀ i, b i ∈ ringPow R m ∧ 0 < b i) →
            (∀ j, c j ∈ R.carrier ∧ 0 < c j) →
            (∀ j, d j ∈ ringPow R m ∧ 0 < d j) →
            0 < (∑ i : Fin s, a i * b i) - (∑ j : Fin t, c j * d j) →
            (∑ i : Fin s, a i * b i) - (∑ j : Fin t, c j * d j) ∈ posProdSemigroup R (m + 1) := by
          intro t
          induction t with
          | zero =>
            intro s a b _ _ ha hb _ _ hpos
            simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hpos ⊢
            have hs : 1 ≤ s := by
              by_contra h0
              have hs0 : s = 0 := by omega
              subst hs0; simp at hpos
            -- Induction on s ≥ 1 to sum elements of posProdSemigroup
            have hsum_mem : ∀ (k : ℕ) (hk : 1 ≤ k) (u v : Fin k → ℝ),
                (∀ i, u i ∈ R.carrier ∧ 0 < u i) → (∀ i, v i ∈ ringPow R m ∧ 0 < v i) →
                ∑ i : Fin k, u i * v i ∈ posProdSemigroup R (m + 1) := by
              intro k hk
              induction k, hk using Nat.le_induction with
              | base =>
                intro u v hu hv
                simp only [Fin.sum_univ_one]
                exact posProd_mul_left (hu 0).1 (hu 0).2 (ih (v 0) (hv 0).1 (hv 0).2)
              | succ k hk ihk =>
                intro u v hu hv
                rw [Fin.sum_univ_succ]
                exact posProd_add
                  (posProd_mul_left (hu 0).1 (hu 0).2 (ih (v 0) (hv 0).1 (hv 0).2))
                  (ihk (fun j => u j.succ) (fun j => v j.succ) (fun j => hu j.succ) (fun j => hv j.succ))
            exact hsum_mem s hs a b ha hb
          | succ t iht =>
            intro s a b c d ha hb hc hd hpos
            rw [Fin.sum_univ_succ] at hpos ⊢
            set c0 := c 0
            set d0 := d 0
            have hc0 : c0 ∈ R.carrier ∧ 0 < c0 := hc 0
            have hd0 : d0 ∈ ringPow R m ∧ 0 < d0 := hd 0
            have hrest_nn : 0 ≤ ∑ j : Fin t, c j.succ * d j.succ :=
              Finset.sum_nonneg fun j _ => mul_nonneg (le_of_lt (hc j.succ).2) (le_of_lt (hd j.succ).2)
            have hgt : c0 * d0 < ∑ i : Fin s, a i * b i := by linarith
            have hs : 1 ≤ s := by
              by_contra h0
              have hs0 : s = 0 := by omega
              subst hs0
              have : 0 < c0 * d0 := mul_pos hc0.2 hd0.2
              simp at hgt; linarith
            have hgt_div : d0 < ∑ i : Fin s, (a i / c0) * b i := by
              have h1 : ∑ i : Fin s, (a i / c0) * b i = (∑ i : Fin s, a i * b i) / c0 := by
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun i _ => by ring
              rw [h1, lt_div_iff₀ hc0.2]; linarith
            set δ : ℝ := (∑ i : Fin s, (a i / c0) * b i) - d0
            have hδ : 0 < δ := sub_pos.mpr hgt_div
            have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
            have hex_r : ∀ i : Fin s, ∃ r : ℝ, r ∈ R.carrier ∧ 0 < r ∧ r < a i / c0 ∧
                (a i / c0 - r) * b i < δ / (s : ℝ) := by
              intro i
              have ha_div : 0 < a i / c0 := div_pos (ha i).2 hc0.2
              have hlo_lt : max 0 (a i / c0 - δ / ((s : ℝ) * b i)) < a i / c0 := by
                rw [max_lt_iff]
                exact ⟨ha_div, sub_lt_self _ (div_pos hδ (mul_pos hs_pos (hb i).2))⟩
              rcases hR _ _ hlo_lt with ⟨r, hrR, hr_gt, hr_lt⟩
              rw [max_lt_iff] at hr_gt
              refine ⟨r, hrR, hr_gt.1, hr_lt, ?_⟩
              have h1 : a i / c0 - r < δ / ((s : ℝ) * b i) := by linarith [hr_gt.2]
              calc (a i / c0 - r) * b i < (δ / ((s : ℝ) * b i)) * b i :=
                    mul_lt_mul_of_pos_right h1 (hb i).2
                _ = δ / (s : ℝ) := by field_simp [ne_of_gt (hb i).2, ne_of_gt hs_pos]
            choose r hrR hr_pos hr_lt hr_err using hex_r
            set d_new : ℝ := (∑ i : Fin s, r i * b i) - d0
            have hd_new_pos : 0 < d_new := by
              have hsum_err : ∑ i : Fin s, (a i / c0 - r i) * b i < δ := by
                have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin s)))
                  ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i _ => hr_err i)
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
                rwa [mul_div_cancel₀ _ (ne_of_gt hs_pos)] at hlt
              have hdiff : ∑ i : Fin s, (a i / c0 - r i) * b i =
                  (∑ i : Fin s, (a i / c0) * b i) - ∑ i : Fin s, r i * b i := by
                simp_rw [sub_mul, Finset.sum_sub_distrib]
              linarith
            have hd_new_mem : d_new ∈ ringPow R m := by
              refine ringPow_sub_mem R m ?_ hd0.1
              let Gm : AddSubgroup ℝ :=
                AddSubgroup.closure { z : ℝ | ∃ f : Fin m → ℝ, (∀ i, f i ∈ R.carrier) ∧ z = ∏ i, f i }
              change (∑ i : Fin s, r i * b i) ∈ Gm
              refine Gm.sum_mem fun i _ => ?_
              have h1 : r i ∈ ringPow R 1 := by rw [ringPow_one_eq]; exact hrR i
              have h1m : r i * b i ∈ ringPow R (1 + m) := ringPow_mul_mem R h1 (hb i).1
              have h1m' : r i * b i ∈ ringPow R (m + 1) := by simpa [add_comm] using h1m
              exact ringPow_succ_subset R hm h1m'
            -- Form new arrays of length s + 1
            let a' : Fin (s + 1) → ℝ := Fin.cons c0 (fun i => a i - r i * c0)
            let b' : Fin (s + 1) → ℝ := Fin.cons d_new b
            have ha' : ∀ i : Fin (s + 1), a' i ∈ R.carrier ∧ 0 < a' i := by
              intro i
              refine Fin.cases hc0 (fun j => ?_) i
              refine ⟨R.add_mem (ha j).1 (R.neg_mem (R.mul_mem (hrR j) hc0.1)), ?_⟩
              have hlt' := (lt_div_iff₀ hc0.2).mp (hr_lt j)
              change 0 < a j - r j * c0
              linarith
            have hb' : ∀ i : Fin (s + 1), b' i ∈ ringPow R m ∧ 0 < b' i := by
              intro i
              exact Fin.cases ⟨hd_new_mem, hd_new_pos⟩ hb i
            have hid : (∑ i : Fin s, a i * b i) - (c0 * d0 + ∑ j : Fin t, c j.succ * d j.succ) =
                (∑ i : Fin (s + 1), a' i * b' i) - (∑ j : Fin t, c j.succ * d j.succ) := by
              rw [Fin.sum_univ_succ]
              simp only [a', b', Fin.cons_zero, Fin.cons_succ, d_new, sub_mul, mul_sub,
                Finset.sum_sub_distrib, Finset.mul_sum]
              have hcancel : ∑ i : Fin s, r i * c0 * b i = ∑ i : Fin s, c0 * (r i * b i) :=
                Finset.sum_congr rfl fun i _ => by ring
              linarith
            rw [hid]
            exact iht (s + 1) a' b' (fun j => c j.succ) (fun j => d j.succ)
              ha' hb' (fun j => hc j.succ) (fun j => hd j.succ) (by linarith)
        rw [hx_eq] at hx_pos ⊢
        exact helim t s a b c d ha hb hc hd hx_pos
    · rintro ⟨L, f, hL, hf, rfl⟩
      refine ⟨?_, ?_⟩
      · let Gm : AddSubgroup ℝ :=
          AddSubgroup.closure { z : ℝ | ∃ g : Fin m → ℝ, (∀ i, g i ∈ R.carrier) ∧ z = ∏ i, g i }
        change (∑ ℓ : Fin L, ∏ i : Fin m, f ℓ i) ∈ Gm
        refine Gm.sum_mem fun ℓ _ => AddSubgroup.subset_closure ⟨f ℓ, fun i => (hf ℓ i).1, rfl⟩
      · exact Finset.sum_pos
          (fun ℓ _ => Finset.prod_pos fun i _ => (hf ℓ i).2)
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

/-! ### C19 — Theorem 4(1) (Discrete nonzero subrings & Möbius net-trace necessity) -/

/-- Combinatorial closed-walk count for a nonnegative integer matrix `B : Matrix (Fin D) (Fin D) ℕ`:
`∑ d ∈ n.divisors, μ(n / d) * tr(B^d)` is a nonnegative integer (the number of primitive closed walks). -/
private lemma mobius_trace_pow_nat {D : ℕ} (B : Matrix (Fin D) (Fin D) ℕ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ z : ℕ, ∑ d ∈ Nat.divisors n,
      ((ArithmeticFunction.moebius (n / d) : ℤ) : ℂ) * ((Matrix.trace (B ^ d) : ℕ) : ℂ) = (z : ℂ) := by
  classical
  -- Edge multigraph of B
  let E := Σ p : Fin D × Fin D, Fin (B p.1 p.2)
  let src : E → Fin D := fun e => e.1.1
  let tgt : E → Fin D := fun e => e.1.2
  -- Open walks of length k from i to j
  let Walk (k : ℕ) (i j : Fin D) :=
    { w : Fin k → E //
      (∀ t : Fin k, ∀ ht : t.val + 1 < k, tgt (w t) = src (w ⟨t.val + 1, ht⟩)) ∧
      (∀ h0 : 0 < k, src (w ⟨0, h0⟩) = i) ∧
      (∀ hk : 0 < k, tgt (w ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) = j) }
  -- Closed walks of length k (for k ≥ 1)
  let ClosedWalk (k : ℕ) :=
    { w : Fin k → E //
      ∀ t : Fin k, tgt (w t) = src (w ⟨(t.val + 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
        intro hk0; exact absurd t.isLt (by omega)))⟩) }
  -- Count closed walks of length k ≥ 1 = trace (B ^ k)
  have hwalk_card : ∀ k : ℕ, 1 ≤ k → ∀ i j : Fin D, Fintype.card (Walk k i j) = (B ^ k) i j := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro i j
      rw [pow_one]
      let e : Walk 1 i j ≃ Fin (B i j) :=
        { toFun := fun ⟨w, _, h0, h1⟩ =>
            have hs : (w 0).1.1 = i := h0 Nat.one_pos
            have ht : (w 0).1.2 = j := h1 Nat.one_pos
            have hp : B (w 0).1.1 (w 0).1.2 = B i j := by rw [hs, ht]
            (w 0).2.cast hp
          invFun := fun idx =>
            ⟨fun _ => ⟨(i, j), idx⟩,
             fun t ht => by omega,
             fun _ => rfl,
             fun _ => rfl⟩
          left_inv := by
            rintro ⟨w, hadj, h0, h1⟩
            apply Subtype.ext; funext t
            have ht0 : t = 0 := Subsingleton.elim t 0
            subst ht0
            have hs : (w 0).1.1 = i := h0 Nat.one_pos
            have ht : (w 0).1.2 = j := h1 Nat.one_pos
            have hw0 : ∀ (x : E) (hxs : x.1.1 = i) (hxt : x.1.2 = j),
                (⟨(i, j), x.2.cast (by rw [hxs, hxt])⟩ : E) = x := by
              rintro ⟨⟨a, b⟩, idx⟩ rfl rfl; rfl
            exact hw0 (w 0) hs ht
          right_inv := fun idx => rfl }
      rw [Fintype.card_congr e, Fintype.card_fin]
    | succ k hk ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      let e : Walk (k + 1) i j ≃ Σ mid : Fin D, Walk k i mid × Fin (B mid j) :=
        { toFun := fun ⟨w, hadj, h0, h1⟩ =>
            let lastE := w ⟨k, Nat.lt_succ_self k⟩
            let mid := src lastE
            have hmid : tgt (w ⟨k - 1, by omega⟩) = mid := by
              have hstep := hadj ⟨k - 1, by omega⟩ (by show k - 1 + 1 < k + 1; omega)
              have hidx : (⟨(⟨k - 1, by omega⟩ : Fin (k + 1)).val + 1, by show k - 1 + 1 < k + 1; omega⟩ : Fin (k + 1)) =
                  ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by show k - 1 + 1 = k; omega)
              simpa [hidx, lastE, mid] using hstep
            have hlast_tgt : tgt lastE = j := by
              have h := h1 (Nat.succ_pos k)
              have hidx : (⟨k + 1 - 1, Nat.sub_lt (Nat.succ_pos k) Nat.one_pos⟩ : Fin (k + 1)) =
                  ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by show k + 1 - 1 = k; omega)
              rw [hidx] at h; exact h
            have hp : B lastE.1.1 lastE.1.2 = B mid j := by
              change B mid (tgt lastE) = B mid j; rw [hlast_tgt]
            ⟨mid,
             ⟨fun t => w t.castSucc,
              fun t ht => hadj t.castSucc (by show t.val + 1 < k + 1; omega),
              fun _ => h0 (Nat.succ_pos k),
              fun _ => hmid⟩,
             lastE.2.cast hp⟩
          invFun := fun ⟨mid, ⟨w, hadj, h0, h1⟩, idx⟩ =>
            ⟨fun t => if h : t.val < k then w ⟨t.val, h⟩ else ⟨(mid, j), idx⟩,
             fun t ht => by
               by_cases h1' : t.val + 1 < k
               · have h0' : t.val < k := by omega
                 simp only [h0', h1', ↓reduceDIte]
                 exact hadj ⟨t.val, h0'⟩ h1'
               · have ht_eq : t.val = k - 1 := by omega
                 have h0' : t.val < k := by omega
                 simp only [h0', h1', ↓reduceDIte]
                 have heq : (⟨t.val, h0'⟩ : Fin k) = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ :=
                   Fin.ext ht_eq
                 rw [heq]
                 exact h1 (by omega),
             fun _ => by
               have h0' : (0 : ℕ) < k := by omega
               simp only [h0', ↓reduceDIte]
               exact h0 (by omega),
             fun _ => by
               simp [tgt]⟩
          left_inv := by
            rintro ⟨w, hadj, h0, h1⟩
            apply Subtype.ext; funext t
            by_cases ht : t.val < k
            · simp [ht]
            · have htk : t = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; have := t.isLt; omega)
              subst htk
              simp only [lt_irrefl, ↓reduceDIte]
              have hlast_tgt : tgt (w ⟨k, Nat.lt_succ_self k⟩) = j := by
                have h := h1 (Nat.succ_pos k)
                have hidx : (⟨k + 1 - 1, Nat.sub_lt (Nat.succ_pos k) Nat.one_pos⟩ : Fin (k + 1)) =
                    ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by show k + 1 - 1 = k; omega)
                rw [hidx] at h; exact h
              have hEq : ∀ (x : E) (hx : tgt x = j),
                  (⟨(src x, j), x.2.cast (by change B (src x) (tgt x) = B (src x) j; rw [hx])⟩ : E) = x := by
                rintro ⟨⟨a, b⟩, idx⟩ rfl; rfl
              exact hEq (w ⟨k, Nat.lt_succ_self k⟩) hlast_tgt
          right_inv := by
            rintro ⟨mid, ⟨w, hadj, h0, h1⟩, idx⟩
            have hmid : src (if h : k < k then w ⟨k, h⟩ else ⟨(mid, j), idx⟩) = mid := by simp [src]
            refine Sigma.ext hmid ?_
            have hheq : ∀ (m' : Fin D) (hm' : m' = mid)
                (w' : Walk k i m') (idx' : Fin (B m' j)),
                w'.1 = w → idx'.val = idx.val →
                HEq (w', idx') ((⟨w, hadj, h0, h1⟩ : Walk k i mid), idx) := by
              rintro _ rfl ⟨w', _, _, _⟩ idx' hw' hidx'
              simp only at hw'
              subst hw'
              exact heq_of_eq (Prod.ext rfl (Fin.ext hidx'))
            refine hheq _ hmid _ _ ?_ ?_
            · funext t; simp [t.isLt]
            · rw [Fin.val_cast]
              dsimp only
              rw [dite_eq_right_iff.mpr (fun h => absurd h (Nat.lt_irrefl k))] }
      rw [Fintype.card_congr e, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun mid _ => ?_
      rw [Fintype.card_prod, ih i mid, Fintype.card_fin]
  have hclosed_card : ∀ k : ℕ, 1 ≤ k → Fintype.card (ClosedWalk k) = Matrix.trace (B ^ k) := by
    intro k hk
    rw [Matrix.trace]
    dsimp only [Matrix.diag]
    let e : ClosedWalk k ≃ Σ i : Fin D, Walk k i i :=
      { toFun := fun ⟨w, hcyc⟩ =>
          let i := src (w ⟨0, by omega⟩)
          ⟨i, ⟨w,
            fun t ht => by
              have h := hcyc t
              have hmod : (t.val + 1) % k = t.val + 1 := Nat.mod_eq_of_lt ht
              simpa [hmod] using h,
            fun _ => rfl,
            fun _ => by
              have h := hcyc ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
              have hmod : (k - 1 + 1) % k = 0 := by rw [Nat.sub_add_cancel hk, Nat.mod_self]
              have hidx : (⟨(k - 1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
                Fin.ext hmod
              rw [hidx] at h; exact h⟩⟩
        invFun := fun ⟨i, ⟨w, hadj, h0, h1⟩⟩ =>
          ⟨w, fun t => by
            by_cases ht : t.val + 1 < k
            · have hmod : (t.val + 1) % k = t.val + 1 := Nat.mod_eq_of_lt ht
              have hidx : (⟨(t.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨t.val + 1, ht⟩ :=
                Fin.ext hmod
              rw [hidx]; exact hadj t ht
            · have ht_eq : t = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := Fin.ext (by dsimp only; have := t.isLt; omega)
              subst ht_eq
              have hmod : (k - 1 + 1) % k = 0 := by rw [Nat.sub_add_cancel hk, Nat.mod_self]
              have hidx : (⟨(k - 1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
                Fin.ext hmod
              rw [hidx, h1 (by omega), h0 (by omega)]⟩
        left_inv := fun ⟨w, _⟩ => rfl
        right_inv := by
          rintro ⟨i, ⟨w, hadj, h0, h1⟩⟩
          have hs : src (w ⟨0, by omega⟩) = i := h0 (by omega)
          refine Sigma.ext hs ?_
          subst hs; rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun i _ => hwalk_card k hk i i
  -- Define primitive closed walks of length d ≥ 1: no strictly smaller divisor period
  let IsPeriod (k : ℕ) (w : ClosedWalk k) (d : ℕ) : Prop :=
    1 ≤ d ∧ d ∣ k ∧ ∀ t : Fin k, w.1 ⟨(t.val + d) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
      intro hk0; exact absurd t.isLt (by omega)))⟩ = w.1 t
  let PrimWalk (d : ℕ) :=
    { w : ClosedWalk d // ∀ d' : ℕ, IsPeriod d w d' → d' = d }
  let a : ℕ → ℕ := fun d => if d = 0 then 0 else Fintype.card (PrimWalk d)
  -- Helper: if d₁ and d₂ are periods of w ∈ ClosedWalk k, then gcd d₁ d₂ is a period!
  have hper_gcd : ∀ {k : ℕ} (hk : 1 ≤ k) (w : ClosedWalk k) {d₁ d₂ : ℕ},
      IsPeriod k w d₁ → IsPeriod k w d₂ → IsPeriod k w (Nat.gcd d₁ d₂) := by
    intro k hk w d₁ d₂ ⟨hd1, hdiv1, hp1⟩ ⟨hd2, hdiv2, hp2⟩
    have hg_pos : 1 ≤ Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd1
    have hg_dvd : Nat.gcd d₁ d₂ ∣ k := Nat.dvd_trans (Nat.gcd_dvd_left d₁ d₂) hdiv1
    refine ⟨hg_pos, hg_dvd, ?_⟩
    -- Shift by any integer multiple of d₁ or d₂ preserves w
    have hshift : ∀ (d : ℕ), (∀ t : Fin k, w.1 ⟨(t.val + d) % k, Nat.mod_lt _ (by omega)⟩ = w.1 t) →
        ∀ (m : ℕ) (t : Fin k), w.1 ⟨(t.val + m * d) % k, Nat.mod_lt _ (by omega)⟩ = w.1 t := by
      intro d hpd m
      induction m with
      | zero =>
        intro t
        have hidx : (⟨(t.val + 0 * d) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = t :=
          Fin.ext (by simp [Nat.mod_eq_of_lt t.isLt])
        rw [hidx]
      | succ m ihm =>
        intro t
        have hstep := hpd ⟨(t.val + m * d) % k, Nat.mod_lt _ (by omega)⟩
        have hmod : ((t.val + m * d) % k + d) % k = (t.val + (m + 1) * d) % k := by
          rw [Nat.mod_add_mod]; congr 1; ring
        have hidx : (⟨((t.val + m * d) % k + d) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
            ⟨(t.val + (m + 1) * d) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
        rw [← hidx, hstep, ihm t]
    -- Use Nat.gcd_eq_gcd_ab: gcd d₁ d₂ = a * d₁ + b * d₂ in ℤ, lift modulo k
    have hbez := Nat.gcd_eq_gcd_ab d₁ d₂
    -- Find natural numbers u, v such that u * d₁ + v * d₂ ≡ gcd d₁ d₂ (mod k)
    let u : ℕ := ((Nat.gcdA d₁ d₂) % (k : ℤ)).toNat
    let v : ℕ := ((Nat.gcdB d₁ d₂) % (k : ℤ)).toNat
    have hu_mod : ((u : ℤ) ≡ Nat.gcdA d₁ d₂ [ZMOD (k : ℤ)]) := by
      have hnn : 0 ≤ (Nat.gcdA d₁ d₂) % (k : ℤ) := Int.emod_nonneg _ (by omega)
      have htu : (u : ℤ) = (Nat.gcdA d₁ d₂) % (k : ℤ) := Int.toNat_of_nonneg hnn
      rw [htu]; exact Int.mod_modEq _ _
    have hv_mod : ((v : ℤ) ≡ Nat.gcdB d₁ d₂ [ZMOD (k : ℤ)]) := by
      have hnn : 0 ≤ (Nat.gcdB d₁ d₂) % (k : ℤ) := Int.emod_nonneg _ (by omega)
      have htv : (v : ℤ) = (Nat.gcdB d₁ d₂) % (k : ℤ) := Int.toNat_of_nonneg hnn
      rw [htv]; exact Int.mod_modEq _ _
    have hcong : (u * d₁ + v * d₂) % k = (Nat.gcd d₁ d₂) % k := by
      have hZ : ((u * d₁ + v * d₂ : ℕ) : ℤ) ≡ ((Nat.gcd d₁ d₂ : ℕ) : ℤ) [ZMOD (k : ℤ)] := by
        push_cast
        rw [hbez]
        have h1 := hu_mod.mul_left (d₁ : ℤ)
        have h2 := hv_mod.mul_left (d₂ : ℤ)
        have h3 := h1.add h2
        simpa [mul_comm] using h3
      exact_mod_cast hZ
    intro t
    have h1 := hshift d₁ hp1 u ⟨(t.val + v * d₂) % k, Nat.mod_lt _ (by omega)⟩
    have h2 := hshift d₂ hp2 v t
    have hmod : ((t.val + v * d₂) % k + u * d₁) % k = (t.val + Nat.gcd d₁ d₂) % k := by
      rw [Nat.mod_add_mod, add_assoc, add_comm (v * d₂), Nat.add_mod, hcong, ← Nat.add_mod]
    have hidx : (⟨((t.val + v * d₂) % k + u * d₁) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
        ⟨(t.val + Nat.gcd d₁ d₂) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
    rw [← hidx, h1, h2]
  -- Prove for every m ≥ 1: trace (B ^ m) = ∑ d ∈ m.divisors, a d
  have hsum_eq : ∀ m : ℕ, 1 ≤ m → Matrix.trace (B ^ m) = ∑ d ∈ Nat.divisors m, a d := by
    intro m hm
    rw [← hclosed_card m hm]
    -- Partition ClosedWalk m by minimal period d ∈ m.divisors
    let minPer (w : ClosedWalk m) : ℕ :=
      Nat.find (⟨m, hm, dvd_rfl, fun t => by
        have : (t.val + m) % m = t.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
        simp [this]⟩ : ∃ d, IsPeriod m w d)
    have hmin_spec : ∀ w : ClosedWalk m, IsPeriod m w (minPer w) := fun w => Nat.find_spec _
    have hmin_le : ∀ w : ClosedWalk m, ∀ d, IsPeriod m w d → minPer w ≤ d := fun w d hd =>
      Nat.find_min' _ hd
    have hmin_dvd : ∀ w : ClosedWalk m, ∀ d, IsPeriod m w d → minPer w ∣ d := by
      intro w d hd
      have hg := hper_gcd hm w (hmin_spec w) hd
      have hle := hmin_le w _ hg
      have hge : Nat.gcd (minPer w) d ≤ minPer w := Nat.gcd_le_left d (hmin_spec w).1
      have heq : Nat.gcd (minPer w) d = minPer w := le_antisymm hge hle
      rw [← heq]; exact Nat.gcd_dvd_right _ _
    let e : ClosedWalk m ≃ Σ d : { d // d ∈ Nat.divisors m }, PrimWalk d.1 :=
      { toFun := fun w =>
          let d := minPer w
          have hd_spec := hmin_spec w
          have hd_mem : d ∈ Nat.divisors m := Nat.mem_divisors.mpr ⟨hd_spec.2.1, by omega⟩
          have hd_pos : 1 ≤ d := hd_spec.1
          have hdm : d ≤ m := Nat.le_of_dvd (by omega) hd_spec.2.1
          let u : ClosedWalk d :=
            ⟨fun t => w.1 ⟨t.val, lt_of_lt_of_le t.isLt hdm⟩, fun t => by
              have hstep := w.2 ⟨t.val, lt_of_lt_of_le t.isLt hdm⟩
              by_cases hlt : t.val + 1 < d
              · have hm1 : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hdm)
                have hd1 : (t.val + 1) % d = t.val + 1 := Nat.mod_eq_of_lt hlt
                simpa [hm1, hd1] using hstep
              · have htd : t.val + 1 = d := by omega
                have hd0 : (t.val + 1) % d = 0 := by rw [htd, Nat.mod_self]
                have hper0 := hd_spec.2.2 ⟨0, by omega⟩
                have hidx1 : (⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
                    ⟨(0 + d) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp [htd])
                have hidx2 : (⟨(t.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨0, by omega⟩ :=
                  Fin.ext hd0
                rw [hidx2]; rw [hidx1, hper0] at hstep; exact hstep⟩
          ⟨⟨d, hd_mem⟩, ⟨u, fun d' hd' => by
            have hd'_dvd_m : d' ∣ m := Nat.dvd_trans hd'.2.1 hd_spec.2.1
            have hd'_per : IsPeriod m w d' := by
              refine ⟨hd'.1, hd'_dvd_m, fun t => ?_⟩
              have hmod_eq : ∀ s : Fin m, w.1 ⟨s.val % d, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hdm⟩ = w.1 s := by
                intro s
                have hdiv : ∀ (q r : ℕ) (hqr : q * d + r < m),
                    w.1 ⟨q * d + r, hqr⟩ = w.1 ⟨r, lt_of_le_of_lt (Nat.le_add_left r (q * d)) hqr⟩ := by
                  intro q; induction q with
                  | zero => intro r hr; simp
                  | succ q ihq =>
                    intro r hr
                    have hlt_prev : q * d + r < m := by nlinarith [Nat.succ_mul q d]
                    have hstep := hd_spec.2.2 ⟨q * d + r, hlt_prev⟩
                    have hmod : (q * d + r + d) % m = (q + 1) * d + r := by
                      rw [Nat.mod_eq_of_lt (by linarith [Nat.succ_mul q d])]; ring
                    have hidx : (⟨(q * d + r + d) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨(q + 1) * d + r, hr⟩ :=
                      Fin.ext hmod
                    rw [hidx] at hstep
                    rw [hstep, ihq r hlt_prev]
                have hqr : s.val / d * d + s.val % d < m := by
                  have := Nat.div_add_mod s.val d; rw [mul_comm]; omega
                have hq := hdiv (s.val / d) (s.val % d) hqr
                have hidx : (⟨s.val / d * d + s.val % d, hqr⟩ : Fin m) = s :=
                  Fin.ext (by dsimp only; rw [mul_comm]; exact Nat.div_add_mod s.val d)
                rw [hidx] at hq
                exact hq.symm
              have h1 := hmod_eq ⟨(t.val + d') % m, Nat.mod_lt _ (by omega)⟩
              have h2 := hmod_eq t
              have hm_mod : (t.val + d') % m % d = (t.val % d + d') % d := by
                rw [Nat.mod_mod_of_dvd _ hd_spec.2.1, Nat.mod_add_mod]
              have hu_step := hd'.2.2 ⟨t.val % d, Nat.mod_lt _ (by omega)⟩
              rw [← h1, ← h2]
              have hidx : (⟨(t.val + d') % m % d, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hdm⟩ : Fin m) =
                  ⟨(t.val % d + d') % d, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hdm⟩ := Fin.ext hm_mod
              exact (congrArg w.1 hidx).trans hu_step
            have hle1 : d ≤ d' := hmin_le w d' hd'_per
            have hle2 : d' ≤ d := Nat.le_of_dvd (by omega) hd'.2.1
            exact le_antisymm hle2 hle1⟩⟩
        invFun := fun ⟨⟨d, hd_mem⟩, ⟨u, hu_prim⟩⟩ =>
          have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd_mem).1
          have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
          ⟨fun t => u.1 ⟨t.val % d, Nat.mod_lt _ (by omega)⟩, fun t => by
            have hstep := u.2 ⟨t.val % d, Nat.mod_lt _ (by omega)⟩
            have hmod : (t.val + 1) % m % d = (t.val % d + 1) % d := by
              rw [Nat.mod_mod_of_dvd _ hd_dvd, Nat.mod_add_mod]
            have hidx : (⟨(t.val + 1) % m % d, Nat.mod_lt _ (by omega)⟩ : Fin d) =
                ⟨(t.val % d + 1) % d, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
            dsimp only; rw [hidx]; exact hstep⟩
        left_inv := by
          intro w
          apply Subtype.ext; funext t
          have hd_spec := hmin_spec w
          have hdm : minPer w ≤ m := Nat.le_of_dvd (by omega) hd_spec.2.1
          have hdiv : ∀ (q r : ℕ) (hqr : q * minPer w + r < m),
              w.1 ⟨q * minPer w + r, hqr⟩ = w.1 ⟨r, lt_of_le_of_lt (Nat.le_add_left r (q * minPer w)) hqr⟩ := by
            intro q; induction q with
            | zero => intro r hr; simp
            | succ q ihq =>
              intro r hr
              have hlt_prev : q * minPer w + r < m := by nlinarith [Nat.succ_mul q (minPer w)]
              have hstep := hd_spec.2.2 ⟨q * minPer w + r, hlt_prev⟩
              have hmod : (q * minPer w + r + minPer w) % m = (q + 1) * minPer w + r := by
                rw [Nat.mod_eq_of_lt (by linarith [Nat.succ_mul q (minPer w)])]; ring
              have hidx : (⟨(q * minPer w + r + minPer w) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
                  ⟨(q + 1) * minPer w + r, hr⟩ := Fin.ext hmod
              rw [hidx] at hstep
              rw [hstep, ihq r hlt_prev]
          have hqr : t.val / minPer w * minPer w + t.val % minPer w < m := by
            have := Nat.div_add_mod t.val (minPer w); rw [mul_comm]; omega
          have hq := hdiv (t.val / minPer w) (t.val % minPer w) hqr
          have hidx : (⟨t.val / minPer w * minPer w + t.val % minPer w, hqr⟩ : Fin m) = t :=
            Fin.ext (by dsimp only; rw [mul_comm]; exact Nat.div_add_mod t.val (minPer w))
          rw [hidx] at hq
          exact hq.symm
        right_inv := by
          rintro ⟨⟨d, hd_mem⟩, ⟨u, hu_prim⟩⟩
          have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd_mem).1
          have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
          let w : ClosedWalk m :=
            ⟨fun t => u.1 ⟨t.val % d, Nat.mod_lt _ (by omega)⟩, fun t => by
              have hstep := u.2 ⟨t.val % d, Nat.mod_lt _ (by omega)⟩
              have hmod : (t.val + 1) % m % d = (t.val % d + 1) % d := by
                rw [Nat.mod_mod_of_dvd _ hd_dvd, Nat.mod_add_mod]
              have hidx : (⟨(t.val + 1) % m % d, Nat.mod_lt _ (by omega)⟩ : Fin d) =
                  ⟨(t.val % d + 1) % d, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
              dsimp only; rw [hidx]; exact hstep⟩
          -- Show minPer w = d
          have hd_per_w : IsPeriod m w d := by
            refine ⟨hd_pos, hd_dvd, fun t => ?_⟩
            have hmod : (t.val + d) % m % d = t.val % d := by
              rw [Nat.mod_mod_of_dvd _ hd_dvd, Nat.add_mod_right]
            simp [w, hmod]
          have hmin_dvd_d : minPer w ∣ d := hmin_dvd w d hd_per_w
          have hmin_per_u : IsPeriod d u (minPer w) := by
            have hms := hmin_spec w
            refine ⟨hms.1, hmin_dvd_d, fun t => ?_⟩
            have hdm : d ≤ m := Nat.le_of_dvd (by omega) hd_dvd
            have h1 := hms.2.2 ⟨t.val, lt_of_lt_of_le t.isLt hdm⟩
            have hm1 : (t.val + minPer w) % m % d = (t.val + minPer w) % d :=
              Nat.mod_mod_of_dvd _ hd_dvd
            have ht_mod : t.val % d = t.val := Nat.mod_eq_of_lt t.isLt
            simpa [w, hm1, ht_mod] using h1
          have hmin_eq : minPer w = d := hu_prim (minPer w) hmin_per_u
          have hsub_eq : (⟨minPer w, Nat.mem_divisors.mpr ⟨(hmin_spec w).2.1, by omega⟩⟩ :
              { d // d ∈ Nat.divisors m }) = ⟨d, hd_mem⟩ := Subtype.ext hmin_eq
          refine Sigma.ext hsub_eq ?_
          have hfun : ∀ (x : { d // d ∈ Nat.divisors m }) (hx : x = ⟨d, hd_mem⟩)
              (y : PrimWalk x.1) (z : PrimWalk d),
              (∀ t : Fin d, y.1.1 ⟨t.val, by rw [hx]; exact t.isLt⟩ = z.1.1 t) →
              HEq y z := by
            rintro _ rfl ⟨⟨y, _⟩, _⟩ ⟨⟨z, _⟩, _⟩ hyz
            exact heq_of_eq (Subtype.ext (Subtype.ext (funext hyz)))
          refine hfun _ hsub_eq _ ⟨u, hu_prim⟩ fun t => ?_
          have ht_mod : t.val % d = t.val := Nat.mod_eq_of_lt t.isLt
          simp [ht_mod] }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    rw [← Finset.sum_coe_sort (Nat.divisors m)]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hd_ne : d.1 ≠ 0 := by
      have hdvd := (Nat.mem_divisors.mp d.2).1
      intro h0; rw [h0] at hdvd; exact absurd (zero_dvd_iff.mp hdvd) (by omega)
    simp [a, hd_ne]
  -- Apply Möbius inversion in ℂ
  let fC : ℕ → ℂ := fun d => (a d : ℂ)
  let gC : ℕ → ℂ := fun d => ((Matrix.trace (B ^ d) : ℕ) : ℂ)
  have hfg : ∀ m > 0, ∑ d ∈ m.divisors, fC d = gC m := by
    intro m hm
    have h := hsum_eq m hm
    simp only [fC, gC, ← Nat.cast_sum, h]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ)).mp hfg n (by omega)
  refine ⟨a n, ?_⟩
  have hinv' : ∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℂ) * gC x.2 = (a n : ℂ) := by
    simpa [fC] using hinv
  rw [← hinv']
  refine Finset.sum_bij (fun d _ => (n / d, d)) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Nat.mem_divisorsAntidiagonal]
    rcases Nat.mem_divisors.mp hd with ⟨hdvd, hn0⟩
    exact ⟨Nat.div_mul_cancel hdvd, hn0⟩
  · intro d₁ _ d₂ _ h
    exact (Prod.mk.inj h).2
  · intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have hdvd : x.2 ∣ n := ⟨x.1, by rw [mul_comm]; exact hx.1.symm⟩
    have hx2_pos : 0 < x.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
    refine ⟨x.2, Nat.mem_divisors.mpr ⟨hdvd, hx.2⟩, Prod.ext ?_ rfl⟩
    have hmul : x.1 * x.2 = n := hx.1
    exact Nat.div_eq_of_eq_mul_left hx2_pos hmul.symm
  · intro d _
    simp [gC]

theorem theorem_4_1_discrete_subrings_proved :
    (∀ R : NonUnitalRealSubring, IsDiscreteNonUnitalSubring R →
      ∃ c : ℕ, 1 ≤ c ∧ R.carrier = (intMultipleSubring c).carrier) ∧
    (∀ (c : ℕ), 1 ≤ c → ∀ {k : ℕ} (Λ : Fin k → ℂ),
      (∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
        MatrixOverNonUnitalNonneg (intMultipleSubring c) A ∧
        IsPrimitive A ∧ HasNonzeroSpectrum A Λ) ↔
      (∃ (D : ℕ) (B : Matrix (Fin D) (Fin D) ℝ),
        MatrixOverRNonneg (⊥ : Subring ℝ) B ∧
        IsPrimitive B ∧ HasNonzeroSpectrum B (fun j => Λ j / (c : ℂ)))) ∧
    (∀ (c : ℕ), 1 ≤ c → ∀ {k D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (Λ : Fin k → ℂ),
      1 ≤ k → MatrixOverNonUnitalNonneg (intMultipleSubring c) A →
      IsPrimitive A → HasNonzeroSpectrum A Λ →
      SatisfiesPerron Λ ∧ GradedCoeffs (intMultipleSubring c) Λ ∧
      ∀ n : ℕ, 1 ≤ n → ∃ z : ℕ, scaledMobiusNetTrace Λ c n = (z : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part (a): Every discrete nonzero subring equals cℤ for some c ≥ 1
    rintro R ⟨⟨x₀, hx₀R, hx₀_ne⟩, ε, hε, hdisc⟩
    let S : Set ℝ := { x : ℝ | x ∈ R.carrier ∧ 0 < x }
    have hS_ne : S.Nonempty := by
      rcases lt_or_gt_of_ne hx₀_ne with hneg | hpos
      · exact ⟨-x₀, R.neg_mem hx₀R, neg_pos.mpr hneg⟩
      · exact ⟨x₀, hx₀R, hpos⟩
    have hS_bdd : BddBelow S := ⟨ε, fun x ⟨hxR, hxpos⟩ => by
      have h := hdisc x hxR (ne_of_gt hxpos)
      rwa [abs_of_pos hxpos] at h⟩
    set c_r : ℝ := sInf S
    have hcr_ge : ε ≤ c_r := le_csInf hS_ne fun x ⟨hxR, hxpos⟩ => by
      have h := hdisc x hxR (ne_of_gt hxpos)
      rwa [abs_of_pos hxpos] at h
    have hcr_pos : 0 < c_r := lt_of_lt_of_le hε hcr_ge
    have hcr_mem : c_r ∈ S := by
      rcases Real.lt_sInf_add_pos hS_ne hε with ⟨x₁, hx₁S, hx₁_lt⟩
      have hcr_le : c_r ≤ x₁ := csInf_le hS_bdd hx₁S
      by_cases heq : c_r = x₁
      · rwa [heq]
      · have hlt : c_r < x₁ := lt_of_le_of_ne hcr_le heq
        rcases (csInf_lt_iff hS_bdd hS_ne).mp hlt with ⟨x₂, hx₂S, hx₂_lt⟩
        have hdiff_R : x₁ - x₂ ∈ R.carrier := R.add_mem hx₁S.1 (R.neg_mem hx₂S.1)
        have hdiff_pos : 0 < x₁ - x₂ := sub_pos.mpr hx₂_lt
        have hdiff_ge := hdisc (x₁ - x₂) hdiff_R (ne_of_gt hdiff_pos)
        rw [abs_of_pos hdiff_pos] at hdiff_ge
        have hcr_le2 : c_r ≤ x₂ := csInf_le hS_bdd hx₂S
        linarith
    -- Every element of R is an integer multiple of c_r
    have hR_eq_mul : ∀ x : ℝ, x ∈ R.carrier ↔ ∃ m : ℤ, x = c_r * (m : ℝ) := by
      have hmul_mem : ∀ m : ℤ, c_r * (m : ℝ) ∈ R.carrier := by
        let G : AddSubgroup ℝ :=
          { carrier := R.carrier, zero_mem' := R.zero_mem, add_mem' := R.add_mem, neg_mem' := R.neg_mem }
        intro m
        have h1 : m • c_r ∈ G := G.zsmul_mem hcr_mem.1 m
        change m • c_r ∈ R.carrier at h1
        simpa [zsmul_eq_mul, mul_comm] using h1
      intro x
      constructor
      · intro hxR
        let m : ℤ := ⌊x / c_r⌋
        refine ⟨m, ?_⟩
        have hrem_R : x - c_r * (m : ℝ) ∈ R.carrier := R.add_mem hxR (R.neg_mem (hmul_mem m))
        have hfl_le : (m : ℝ) ≤ x / c_r := Int.floor_le (x / c_r)
        have hfl_lt : x / c_r < (m : ℝ) + 1 := Int.lt_floor_add_one (x / c_r)
        have hrem_nn : 0 ≤ x - c_r * (m : ℝ) := by
          have := (le_div_iff₀ hcr_pos).mp hfl_le; linarith
        have hrem_lt : x - c_r * (m : ℝ) < c_r := by
          have := (div_lt_iff₀ hcr_pos).mp hfl_lt; linarith
        by_contra hne
        have hrem_pos : 0 < x - c_r * (m : ℝ) := lt_of_le_of_ne hrem_nn (fun h0 => hne (by linarith))
        have hle := csInf_le hS_bdd ⟨hrem_R, hrem_pos⟩
        linarith
      · rintro ⟨m, rfl⟩
        exact hmul_mem m
    -- Multiplicative closure gives c_r * c_r = c_r * k for some k : ℤ, so c_r ∈ ℤ_{≥ 1}
    rcases (hR_eq_mul (c_r * c_r)).mp (R.mul_mem hcr_mem.1 hcr_mem.1) with ⟨k, hk⟩
    have hcr_int : c_r = (k : ℝ) := mul_left_cancel₀ (ne_of_gt hcr_pos) hk
    have hk_pos : (0 : ℤ) < k := by
      have : (0 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨k.toNat, by omega, ?_⟩
    have hcnat : (k.toNat : ℝ) = c_r := by
      rw [hcr_int]
      have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (le_of_lt hk_pos)
      exact_mod_cast this
    ext x
    rw [hR_eq_mul x]
    simp only [intMultipleSubring, Set.mem_ofPred_eq, hcnat]
  · -- Part (b): Exact scaling equivalence A = c • B ↔ B = c⁻¹ • A
    intro c hc k Λ
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
    have hc_ne : (c : ℝ) ≠ 0 := ne_of_gt hc_pos
    have hpow_smul : ∀ {D : ℕ} (a : ℝ) (M : Matrix (Fin D) (Fin D) ℝ) (m : ℕ),
        (a • M) ^ m = a ^ m • M ^ m := by
      intro D a M m; induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ]
    constructor
    · rintro ⟨D, A, hA_cZ, hA_prim, hA_spec⟩
      let B : Matrix (Fin D) (Fin D) ℝ := (c : ℝ)⁻¹ • A
      have hA_eq : A = (c : ℝ) • B := by
        simp [B, smul_smul, mul_inv_cancel₀ hc_ne]
      refine ⟨D, B, ?_, ?_, ?_⟩
      · intro i j
        rcases (hA_cZ i j).1 with ⟨m, hm⟩
        refine ⟨?_, mul_nonneg (inv_nonneg.mpr (le_of_lt hc_pos)) (hA_cZ i j).2⟩
        rw [mem_bot_iff_exists_int]
        refine ⟨m, ?_⟩
        simp only [B, Matrix.smul_apply, smul_eq_mul, hm]
        field_simp [hc_ne]
      · rcases hA_prim with ⟨hD, hA_nn, m, hm1, hAm⟩
        refine ⟨hD, fun i j => mul_nonneg (inv_nonneg.mpr (le_of_lt hc_pos)) (hA_nn i j),
          m, hm1, fun i j => ?_⟩
        rw [hpow_smul]
        exact mul_pos (pow_pos (inv_pos.mpr hc_pos) m) (hAm i j)
      · rw [hA_eq] at hA_spec
        exact (hasNonzeroSpectrum_smul (c : ℝ) hc_ne B Λ).mp hA_spec
    · rintro ⟨D, B, hB_Z, hB_prim, hB_spec⟩
      let A : Matrix (Fin D) (Fin D) ℝ := (c : ℝ) • B
      refine ⟨D, A, ?_, ?_, ?_⟩
      · intro i j
        rcases (mem_bot_iff_exists_int (B i j)).mp (hB_Z i j).1 with ⟨m, hm⟩
        refine ⟨⟨m, ?_⟩, mul_nonneg (le_of_lt hc_pos) (hB_Z i j).2⟩
        simp [A, hm]
      · rcases hB_prim with ⟨hD, hB_nn, m, hm1, hBm⟩
        refine ⟨hD, fun i j => mul_nonneg (le_of_lt hc_pos) (hB_nn i j), m, hm1, fun i j => ?_⟩
        rw [hpow_smul]
        exact mul_pos (pow_pos hc_pos m) (hBm i j)
      · exact (hasNonzeroSpectrum_smul (c : ℝ) hc_ne B Λ).mpr hB_spec
  · -- Part (c): Necessity of Perron, GradedCoeffs, and Möbius net traces ∈ ℕ
    intro c hc k D A Λ hk hA_cZ hA_prim hA_spec
    have hPerron : SatisfiesPerron Λ := satisfiesPerron_of_isPrimitive A Λ hA_prim hA_spec
    have hGraded : GradedCoeffs (intMultipleSubring c) Λ :=
      proposition_5_1_graded_necessity_proved.1 (intMultipleSubring c) A Λ (fun i j => (hA_cZ i j).1) hA_spec
    refine ⟨hPerron, hGraded, ?_⟩
    -- Build B_nat : Matrix (Fin D) (Fin D) ℕ such that A = c • B_nat
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
    have hc_ne : (c : ℝ) ≠ 0 := ne_of_gt hc_pos
    have hex_nat : ∀ i j : Fin D, ∃ m : ℕ, A i j = (c : ℝ) * (m : ℝ) := by
      intro i j
      rcases (hA_cZ i j).1 with ⟨m, hm⟩
      have hm_nn : (0 : ℤ) ≤ m := by
        have h1 : (0 : ℝ) ≤ (c : ℝ) * (m : ℝ) := by rw [← hm]; exact (hA_cZ i j).2
        have h2 : (0 : ℝ) ≤ (m : ℝ) := nonneg_of_mul_nonneg_right h1 hc_pos
        exact_mod_cast h2
      refine ⟨m.toNat, ?_⟩
      rw [hm]
      have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_nn
      have : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast this
      rw [this]
    choose Bnat hBnat using hex_nat
    let BnatM : Matrix (Fin D) (Fin D) ℕ := Bnat
    let B : Matrix (Fin D) (Fin D) ℝ := BnatM.map (Nat.cast : ℕ → ℝ)
    have hA_eq : A = (c : ℝ) • B := Matrix.ext fun i j => hBnat i j
    have hB_spec : HasNonzeroSpectrum B (fun j => Λ j / (c : ℂ)) := by
      rw [hA_eq] at hA_spec
      exact (hasNonzeroSpectrum_smul (c : ℝ) hc_ne B Λ).mp hA_spec
    have htr_eq : ∀ d : ℕ, 1 ≤ d →
        powerTrace Λ d / ((c : ℂ) ^ d) = ((Matrix.trace (BnatM ^ d) : ℕ) : ℂ) := by
      intro d hd
      have h1 : powerTrace Λ d / ((c : ℂ) ^ d) = powerTrace (fun j => Λ j / (c : ℂ)) d := by
        simp only [powerTrace, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => (div_pow (Λ j) (c : ℂ) d).symm
      rw [h1, ← pf_trace_pow_eq_powerTrace B _ hB_spec d hd]
      have hpow_map : ∀ k : ℕ, B ^ k = (BnatM ^ k).map (Nat.cast : ℕ → ℝ) := by
        intro k; induction k with
        | zero => refine Matrix.ext fun i j => by by_cases h : i = j <;> simp [h]
        | succ k ih =>
          rw [pow_succ, pow_succ, ih]
          refine Matrix.ext fun i j => by simp [B, Matrix.mul_apply]
      rw [hpow_map d]
      simp [Matrix.trace, Matrix.diag]
    intro n hn
    rcases mobius_trace_pow_nat BnatM n hn with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [← hz]
    unfold scaledMobiusNetTrace
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
    rw [htr_eq d hd_pos]

/-! ### C20 — Theorem 4(2) (Principal scaled dense non-unital subrings `u O`) -/

theorem theorem_4_2_principal_scaled_nonunital_proved (O : Subring ℝ) (hO : O ≠ ⊥)
    (u : ℝ) (hu : RPos O u)
    {k : ℕ} (Λ : Fin k → ℂ) (hk : 1 ≤ k) (h_nz : ∀ j : Fin k, Λ j ≠ 0) :
    (∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverNonUnitalNonneg (scaledSubring O u hu.1) A ∧
      IsPrimitive A ∧ HasNonzeroSpectrum A Λ) ↔
    (SatisfiesPerron Λ ∧ GradedCoeffs (scaledSubring O u hu.1) Λ ∧ SatisfiesTrace Λ) := by
  have hu_pos : 0 < u := hu.2
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  have huC_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_ne
  let Λ' : Fin k → ℂ := fun j => Λ j / (u : ℂ)
  constructor
  · rintro ⟨D, A, hA_R, hA_prim, hA_spec⟩
    exact ⟨satisfiesPerron_of_isPrimitive A Λ hA_prim hA_spec,
      proposition_5_1_graded_necessity_proved.1 (scaledSubring O u hu.1) A Λ (fun i j => (hA_R i j).1) hA_spec,
      satisfiesTrace_of_nonneg A Λ hA_prim.2.1 hA_spec⟩
  · rintro ⟨hPerron, hGraded, hTrace⟩
    -- Build SatisfiesBH O Λ'
    have hnz' : ∀ j : Fin k, Λ' j ≠ 0 := fun j => div_ne_zero (h_nz j) huC_ne
    have hPerron' : SatisfiesPerron Λ' := by
      rcases hPerron with ⟨i₀, r, hr, hi₀, hdom⟩
      refine ⟨i₀, r / u, div_pos hr hu_pos, ?_, ?_⟩
      · simp only [Λ', hi₀]; push_cast; rfl
      · intro j hj
        simp only [Λ', norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos]
        exact div_lt_div_of_pos_right (hdom j hj) hu_pos
    have hCoeffs' : SatisfiesCoeffs O Λ' := by
      rw [section_1_coeffs_equiv_qPoly_proved O Λ']
      refine ⟨qPoly_coeff_zero Λ', ?_⟩
      intro m
      by_cases hm0 : m = 0
      · subst hm0
        exact ⟨1, O.one_mem, qPoly_coeff_zero Λ'⟩
      · by_cases hmk : m ≤ k
        · rcases hGraded m (by omega) hmk with ⟨c, hc_mem, hc_eq⟩
          rw [ringPow_scaledSubring O u hu.1 m (by omega)] at hc_mem
          rcases hc_mem with ⟨r, hrO, rfl⟩
          have hq_scale : (qPoly Λ').coeff m = (qPoly Λ).coeff m / ((u : ℂ) ^ m) := by
            have hq_eq : qPoly Λ' = (qPoly Λ).comp (Polynomial.C ((u : ℂ)⁻¹) * Polynomial.X) := by
              simp only [qPoly, Polynomial.prod_comp]
              refine Finset.prod_congr rfl fun j _ => ?_
              simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
                Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul, Λ', div_eq_mul_inv]
            rw [hq_eq]
            have hcomp_coeff : ∀ (P : Polynomial ℂ) (a : ℂ) (n : ℕ),
                (P.comp (Polynomial.C a * Polynomial.X)).coeff n = a ^ n * P.coeff n := by
              intro P a n
              induction P using Polynomial.induction_on' with
              | add p q ihp ihq =>
                rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, mul_add]
              | monomial d b =>
                rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← map_mul,
                  Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
                by_cases h : n = d
                · subst h; simp [mul_comm]
                · simp [h, Ne.symm h]
            rw [hcomp_coeff, inv_pow, div_eq_inv_mul]
          have hq_val : (qPoly Λ).coeff m = (-1 : ℂ) ^ m * (((u ^ m * r : ℝ) : ℂ)) := by
            have h1 := hc_eq
            unfold elemSymm at h1
            calc (qPoly Λ).coeff m = (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m * (qPoly Λ).coeff m) := by
                  rw [← mul_assoc, ← mul_pow]; norm_num
              _ = (-1 : ℂ) ^ m * (((u ^ m * r : ℝ) : ℂ)) := by rw [h1]
          refine ⟨(-1 : ℝ) ^ m * r, ?_, ?_⟩
          · rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · have hev : Even (t + t) := ⟨t, rfl⟩
              rw [hev.neg_one_pow, one_mul]; exact hrO
            · have hodd : Odd (2 * t + 1) := ⟨t, rfl⟩
              rw [hodd.neg_one_pow, neg_one_mul]; exact O.neg_mem hrO
          · rw [hq_scale, hq_val]
            push_cast
            field_simp [pow_ne_zero m huC_ne]
        · refine ⟨0, O.zero_mem, ?_⟩
          have hdeg : (qPoly Λ').natDegree ≤ k := qPoly_natDegree_le Λ'
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp
    have hTrace' : SatisfiesTrace Λ' := by
      have hpow_tr : ∀ n : ℕ, powerTrace Λ' n = powerTrace Λ n / ((u : ℂ) ^ n) := by
        intro n
        simp only [powerTrace, Λ', Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => div_pow (Λ j) (u : ℂ) n
      constructor
      · intro n hn
        rcases hTrace.1 n hn with ⟨s, hs, hsn⟩
        refine ⟨s / u ^ n, div_nonneg hs (le_of_lt (pow_pos hu_pos n)), ?_⟩
        rw [hpow_tr n, hsn]; push_cast; rfl
      · intro n m hn hm ⟨s, hs, hsn⟩
        have hpos_n : ∃ s₁ : ℝ, 0 < s₁ ∧ powerTrace Λ n = (s₁ : ℂ) := by
          refine ⟨s * u ^ n, mul_pos hs (pow_pos hu_pos n), ?_⟩
          rw [hpow_tr n] at hsn
          have hmul := congrArg (· * (u : ℂ) ^ n) hsn
          rw [div_mul_cancel₀ _ (pow_ne_zero n huC_ne)] at hmul
          simpa using hmul
        rcases hTrace.2 n m hn hm hpos_n with ⟨s', hs', hsnm⟩
        refine ⟨s' / u ^ (n * m), div_pos hs' (pow_pos hu_pos (n * m)), ?_⟩
        rw [hpow_tr (n * m), hsnm]; push_cast; rfl
    -- Apply Companion Theorem 1 sufficiency to Λ' over O
    have hBH' : SatisfiesBH O Λ' := ⟨hnz', hPerron', hCoeffs', hTrace'⟩
    have hB_ex : ∃ (D : ℕ) (B : Matrix (Fin D) (Fin D) ℝ),
        MatrixOverRNonneg O B ∧ IsPrimitive B ∧ HasNonzeroSpectrum B Λ' :=
      theorem_1_sufficiency_of_prop24 (@proposition_2_4_positivity_proved) O hO Λ' hk hnz' hPerron' hCoeffs' hTrace'
    rcases hB_ex with ⟨D, B, hB_O, hB_prim, hB_spec⟩
    let A : Matrix (Fin D) (Fin D) ℝ := u • B
    refine ⟨D, A, ?_, ?_, ?_⟩
    · intro i j
      exact ⟨⟨B i j, (hB_O i j).1, rfl⟩, mul_nonneg (le_of_lt hu_pos) (hB_O i j).2⟩
    · rcases hB_prim with ⟨hD, hB_nn, m, hm1, hBm⟩
      have hpow_smul : ∀ n : ℕ, (u • B) ^ n = u ^ n • B ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ]
      refine ⟨hD, fun i j => mul_nonneg (le_of_lt hu_pos) (hB_nn i j), m, hm1, fun i j => ?_⟩
      rw [hpow_smul]
      exact mul_pos (pow_pos hu_pos m) (hBm i j)
    · exact (hasNonzeroSpectrum_smul u hu_ne B Λ).mpr hB_spec

/-! ### Unified Weighted-Path Subdivision for Theorem 4(3a) and 4(3b) (NO weight-1 edges!) -/

section WeightedPathSubdiv

/-- Data for a single weighted directed path of length `len ≥ 2` from `src` to `tgt`. -/
structure WPath (B : ℕ) where
  src : Fin B
  tgt : Fin B
  len : ℕ
  hlen : 2 ≤ len
  wts : Fin len → ℝ
  hwts_pos : ∀ k, 0 < wts k

/-- Auxiliary vertex type for a finite family of weighted paths. -/
abbrev WPathAux {B P : ℕ} (ps : Fin P → WPath B) : Type :=
  Σ p : Fin P, Fin ((ps p).len - 1)

/-- Adjacency matrix on `Fin B ⊕ WPathAux ps` with direct base edges `M₀` and internally disjoint paths `ps`. -/
def wPathMat {B P : ℕ} (M₀ : Matrix (Fin B) (Fin B) ℝ) (ps : Fin P → WPath B) :
    Matrix (Fin B ⊕ WPathAux ps) (Fin B ⊕ WPathAux ps) ℝ :=
  fun x y =>
    match x, y with
    | Sum.inl i, Sum.inl j => M₀ i j
    | Sum.inl i, Sum.inr ⟨p, a⟩ =>
      if i = (ps p).src ∧ a.val = 0 then (ps p).wts ⟨0, by have := (ps p).hlen; omega⟩ else 0
    | Sum.inr ⟨p, a⟩, Sum.inl j =>
      if j = (ps p).tgt ∧ a.val + 1 = (ps p).len - 1 then
        (ps p).wts ⟨(ps p).len - 1, by have := (ps p).hlen; omega⟩
      else 0
    | Sum.inr ⟨p, a⟩, Sum.inr ⟨p', b⟩ =>
      if p = p' ∧ a.val + 1 = b.val then
        (ps p).wts ⟨a.val + 1, by have := (ps p).hlen; omega⟩
      else 0

lemma wPathMat_nonneg {B P : ℕ} {M₀ : Matrix (Fin B) (Fin B) ℝ}
    (hM₀ : ∀ i j, 0 ≤ M₀ i j) (ps : Fin P → WPath B) :
    ∀ x y, 0 ≤ wPathMat M₀ ps x y := by
  intro x y
  cases x <;> cases y <;> simp only [wPathMat]
  · exact hM₀ _ _
  · split_ifs
    · exact le_of_lt ((ps _).hwts_pos _)
    · exact le_rfl
  · split_ifs
    · exact le_of_lt ((ps _).hwts_pos _)
    · exact le_rfl
  · split_ifs
    · exact le_of_lt ((ps _).hwts_pos _)
    · exact le_rfl

lemma wPathMat_mem {B P : ℕ} (R : NonUnitalRealSubring)
    {M₀ : Matrix (Fin B) (Fin B) ℝ} (hM₀ : ∀ i j, M₀ i j ∈ R.carrier)
    (ps : Fin P → WPath B) (hps : ∀ p k, (ps p).wts k ∈ R.carrier) :
    ∀ x y, wPathMat M₀ ps x y ∈ R.carrier := by
  intro x y
  cases x <;> cases y <;> simp only [wPathMat]
  · exact hM₀ _ _
  · split_ifs
    · exact hps _ _
    · exact R.zero_mem
  · split_ifs
    · exact hps _ _
    · exact R.zero_mem
  · split_ifs
    · exact hps _ _
    · exact R.zero_mem

/-- Each path `p` gives a positive walk of length `(ps p).len` from `src` to `tgt`, and reaches/exits
every auxiliary vertex `(p, a)`. -/
lemma wPathMat_walk_aux_from_src {B P : ℕ} {M₀ : Matrix (Fin B) (Fin B) ℝ}
    (hM₀ : ∀ i j, 0 ≤ M₀ i j) (ps : Fin P → WPath B) (p : Fin P) :
    ∀ (t : ℕ) (ht : t < (ps p).len - 1),
      0 < ((wPathMat M₀ ps) ^ (t + 1)) (Sum.inl (ps p).src) (Sum.inr ⟨p, ⟨t, ht⟩⟩) := by
  intro t
  induction t with
  | zero =>
    intro ht
    rw [pow_one]
    simp [wPathMat, (ps p).hwts_pos]
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    have hstep : 0 < wPathMat M₀ ps (Sum.inr ⟨p, ⟨t, by omega⟩⟩) (Sum.inr ⟨p, ⟨t + 1, ht⟩⟩) := by
      simp [wPathMat, (ps p).hwts_pos]
    exact matrix_pow_succ_pos_of_step (wPathMat M₀ ps) (wPathMat_nonneg hM₀ ps) hprev hstep

lemma wPathMat_walk_aux_to_tgt {B P : ℕ} {M₀ : Matrix (Fin B) (Fin B) ℝ}
    (hM₀ : ∀ i j, 0 ≤ M₀ i j) (ps : Fin P → WPath B) (p : Fin P) :
    ∀ (d : ℕ) (a : Fin ((ps p).len - 1)), a.val + d = (ps p).len - 1 → 1 ≤ d →
      0 < ((wPathMat M₀ ps) ^ d) (Sum.inr ⟨p, a⟩) (Sum.inl (ps p).tgt) := by
  intro d
  induction d with
  | zero => intro _ _ hd; omega
  | succ d ih =>
    intro a ha _
    cases d with
    | zero =>
      rw [pow_one]
      simp [wPathMat, ha, (ps p).hwts_pos]
    | succ d' =>
      have ha1 : a.val + 1 < (ps p).len - 1 := by omega
      have hstep : 0 < wPathMat M₀ ps (Sum.inr ⟨p, a⟩) (Sum.inr ⟨p, ⟨a.val + 1, ha1⟩⟩) := by
        simp [wPathMat, (ps p).hwts_pos]
      have hrest := ih ⟨a.val + 1, ha1⟩ (by dsimp only; omega) (by omega)
      rw [pow_succ', Matrix.mul_apply]
      have hnn := wPathMat_nonneg hM₀ ps
      have hle : wPathMat M₀ ps (Sum.inr ⟨p, a⟩) (Sum.inr ⟨p, ⟨a.val + 1, ha1⟩⟩) *
            ((wPathMat M₀ ps) ^ (d' + 1)) (Sum.inr ⟨p, ⟨a.val + 1, ha1⟩⟩) (Sum.inl (ps p).tgt) ≤
          ∑ z, wPathMat M₀ ps (Sum.inr ⟨p, a⟩) z * ((wPathMat M₀ ps) ^ (d' + 1)) z (Sum.inl (ps p).tgt) :=
        Finset.single_le_sum
          (fun z _ => mul_nonneg (hnn _ z) (matrix_pow_nonneg_gen _ hnn (d' + 1) z _))
          (Finset.mem_univ _)
      exact lt_of_lt_of_le (mul_pos hstep hrest) hle

lemma wPathMat_walk_src_tgt {B P : ℕ} {M₀ : Matrix (Fin B) (Fin B) ℝ}
    (hM₀ : ∀ i j, 0 ≤ M₀ i j) (ps : Fin P → WPath B) (p : Fin P) :
    0 < ((wPathMat M₀ ps) ^ (ps p).len) (Sum.inl (ps p).src) (Sum.inl (ps p).tgt) := by
  have hlen := (ps p).hlen
  have hsub : (ps p).len - 2 + 1 = (ps p).len - 1 := by omega
  have hsub2 : (ps p).len - 1 + 1 = (ps p).len := by omega
  have h1 := wPathMat_walk_aux_from_src hM₀ ps p ((ps p).len - 2) (by omega)
  have h2 : 0 < wPathMat M₀ ps (Sum.inr ⟨p, ⟨(ps p).len - 2, by omega⟩⟩) (Sum.inl (ps p).tgt) := by
    simp [wPathMat, hsub, (ps p).hwts_pos]
  rw [← hsub2, ← hsub]
  exact matrix_pow_succ_pos_of_step (wPathMat M₀ ps) (wPathMat_nonneg hM₀ ps) h1 h2

/-- Determinant of a block-diagonal matrix over `Sigma` equals the product of block determinants. -/
private lemma det_sigma_blockDiag {P : ℕ} {dims : Fin P → ℕ} {α : Type*} [CommRing α]
    (blocks : (p : Fin P) → Matrix (Fin (dims p)) (Fin (dims p)) α) :
    (Matrix.of fun (x y : Σ p : Fin P, Fin (dims p)) =>
      if h : x.1 = y.1 then blocks x.1 x.2 (h ▸ y.2) else 0).det =
      ∏ p : Fin P, (blocks p).det := by
  induction P with
  | zero =>
    have : IsEmpty (Σ p : Fin 0, Fin (dims p)) := ⟨fun x => Fin.elim0 x.1⟩
    simp [Matrix.det_isEmpty]
  | succ P ih =>
    let S_all := Σ p : Fin (P + 1), Fin (dims p)
    let S_tail := Σ p : Fin P, Fin (dims p.succ)
    let e : Fin (dims 0) ⊕ S_tail ≃ S_all :=
      { toFun := fun x => match x with
          | Sum.inl a => ⟨0, a⟩
          | Sum.inr ⟨p, a⟩ => ⟨p.succ, a⟩
        invFun := fun ⟨p, a⟩ => Fin.cases (motive := fun q => Fin (dims q) → Fin (dims 0) ⊕ S_tail)
          (fun a₀ => Sum.inl a₀) (fun q aq => Sum.inr ⟨q, aq⟩) p a
        left_inv := fun x => by cases x with | inl a => rfl | inr y => rcases y with ⟨p, a⟩; rfl
        right_inv := fun ⟨p, a⟩ => by
          refine Fin.cases (motive := fun q => ∀ aq : Fin (dims q),
            (match Fin.cases (motive := fun q' => Fin (dims q') → Fin (dims 0) ⊕ S_tail)
                (fun a₀ => Sum.inl a₀) (fun q' aq' => Sum.inr ⟨q', aq'⟩) q aq with
              | Sum.inl a₀ => (⟨0, a₀⟩ : S_all)
              | Sum.inr ⟨q', aq'⟩ => ⟨q'.succ, aq'⟩) = ⟨q, aq⟩)
            (fun _ => rfl) (fun _ _ => rfl) p a }
    let M : Matrix S_all S_all α :=
      Matrix.of fun x y => if h : x.1 = y.1 then blocks x.1 x.2 (h ▸ y.2) else 0
    let M_tail : Matrix S_tail S_tail α :=
      Matrix.of fun x y => if h : x.1 = y.1 then blocks x.1.succ x.2 (h ▸ y.2) else 0
    have hre : M.reindex e.symm e.symm = Matrix.fromBlocks (blocks 0) 0 0 M_tail := by
      refine Matrix.ext fun x y => ?_
      cases x with
      | inl a =>
        cases y with
        | inl b => simp [M, e, Matrix.reindex_apply, Matrix.submatrix_apply]
        | inr y =>
          rcases y with ⟨p, b⟩
          simp [M, e, Matrix.reindex_apply, Matrix.submatrix_apply, Ne.symm (Fin.succ_ne_zero p)]
      | inr x =>
        rcases x with ⟨p, a⟩
        cases y with
        | inl b => simp [M, e, Matrix.reindex_apply, Matrix.submatrix_apply, Fin.succ_ne_zero]
        | inr y =>
          rcases y with ⟨q, b⟩
          simp only [M, M_tail, e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
          by_cases h : p = q
          · subst h; simp
          · have h' : p.succ ≠ q.succ := fun hs => h (Fin.succ_injective _ hs)
            simp [h, h']
    have hdet : M.det = (M.reindex e.symm e.symm).det := (Matrix.det_reindex_self e.symm M).symm
    rw [hdet, hre, Matrix.det_fromBlocks_zero₁₂, ih (fun p => blocks p.succ), Fin.prod_univ_succ]

/-- Exact reciprocal characteristic polynomial of `wPathMat M₀ ps`:
`\det(I - t \cdot \text{wPathMat}) = \det(I - t M₀ - \sum_p (\prod w_k) t^{\text{len } p} E_{\text{src}, \text{tgt}})`. -/
lemma det_charMatRecip_wPathMat {B P : ℕ} (M₀ : Matrix (Fin B) (Fin B) ℝ) (ps : Fin P → WPath B) :
    let V := Fin B ⊕ WPathAux ps
    let D := Fintype.card V
    let eV : V ≃ Fin D := Fintype.equivFin V
    let A : Matrix (Fin D) (Fin D) ℝ := (wPathMat M₀ ps).reindex eV eV
    (charMatRecip A).det =
      ((1 : Matrix (Fin B) (Fin B) (Polynomial ℝ)) -
        (Polynomial.X : Polynomial ℝ) • M₀.map Polynomial.C -
        Matrix.of fun i j => ∑ p : Fin P,
          if (ps p).src = i ∧ (ps p).tgt = j then
            Polynomial.C (∏ k : Fin (ps p).len, (ps p).wts k) * Polynomial.X ^ (ps p).len
          else 0).det := by
  intro V D eV A
  -- Reindex charMatRecip A back to Fin B ⊕ WPathAux ps
  let M_V : Matrix V V (Polynomial ℝ) :=
    (1 : Matrix V V (Polynomial ℝ)) - (Polynomial.X : Polynomial ℝ) • (wPathMat M₀ ps).map Polynomial.C
  have hre_char : charMatRecip A = M_V.reindex eV eV := by
    refine Matrix.ext fun i j => ?_
    simp only [charMatRecip, A, M_V, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h; simp
    · have h' : eV.symm i ≠ eV.symm j := fun heq => h (eV.symm.injective heq)
      simp [h, h']
  rw [hre_char, Matrix.det_reindex_self]
  -- Split M_V into 2×2 blocks (M₁₁, M₁₂; M₂₁, M₂₂)
  let M₁₁ : Matrix (Fin B) (Fin B) (Polynomial ℝ) := fun i j => M_V (Sum.inl i) (Sum.inl j)
  let M₁₂ : Matrix (Fin B) (WPathAux ps) (Polynomial ℝ) := fun i y => M_V (Sum.inl i) (Sum.inr y)
  let M₂₁ : Matrix (WPathAux ps) (Fin B) (Polynomial ℝ) := fun x j => M_V (Sum.inr x) (Sum.inl j)
  let M₂₂ : Matrix (WPathAux ps) (WPathAux ps) (Polynomial ℝ) := fun x y => M_V (Sum.inr x) (Sum.inr y)
  have hM_blocks : M_V = Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ := by
    refine Matrix.ext fun x y => ?_
    cases x <;> cases y <;> rfl
  -- Explicit polynomial inverse of M₂₂
  let M₂₂_inv : Matrix (WPathAux ps) (WPathAux ps) (Polynomial ℝ) := fun x y =>
    if h : x.1 = y.1 ∧ x.2.val ≤ y.2.val then
      ∏ r ∈ Finset.Ico x.2.val y.2.val,
        if hr : r + 1 < (ps x.1).len then Polynomial.X * Polynomial.C ((ps x.1).wts ⟨r + 1, hr⟩) else 1
    else 0
  -- Verify M₂₂ * M₂₂_inv = 1
  have hM₂₂_mul : M₂₂ * M₂₂_inv = 1 := by
    refine Matrix.ext fun x y => ?_
    rcases x with ⟨p, a⟩; rcases y with ⟨q, b⟩
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply]
    -- Only p' = p survives in M₂₂
    rw [Finset.sum_eq_single p]
    · -- In M₂₂ ⟨p, a⟩ ⟨p, c⟩, only c = a or c.val = a.val + 1 survives
      by_cases hpq : p = q
      · subst hpq
        by_cases hab : a.val ≤ b.val
        · by_cases heq : a = b
          · subst heq
            rw [Finset.sum_eq_single a]
            · simp [M₂₂, M₂₂_inv, M_V, wPathMat]
            · intro c _ hca
              by_cases hlt : a.val < c.val
              · have hnot : ¬ c.val ≤ a.val := by omega
                simp [M₂₂_inv, hnot]
              · have hne1 : a.val + 1 ≠ c.val := by omega
                simp [M₂₂, M_V, wPathMat, Ne.symm hca, hne1]
            · intro hmem; exact absurd (Finset.mem_univ a) hmem
          · -- a.val < b.val: exact cancellation between c = a and c = a + 1
            have hab_lt : a.val < b.val := lt_of_le_of_ne hab (fun h => heq (Fin.ext h))
            have ha1_lt : a.val + 1 < (ps p).len - 1 := by have := b.isLt; omega
            let a1 : Fin ((ps p).len - 1) := ⟨a.val + 1, ha1_lt⟩
            have hne_pair : a ≠ a1 := fun h => by have := congrArg Fin.val h; simp [a1] at this
            have hsum2 : ∑ c : Fin ((ps p).len - 1), M₂₂ ⟨p, a⟩ ⟨p, c⟩ * M₂₂_inv ⟨p, c⟩ ⟨p, b⟩ =
                M₂₂ ⟨p, a⟩ ⟨p, a⟩ * M₂₂_inv ⟨p, a⟩ ⟨p, b⟩ +
                M₂₂ ⟨p, a⟩ ⟨p, a1⟩ * M₂₂_inv ⟨p, a1⟩ ⟨p, b⟩ := by
              rw [← Finset.sum_subset (Finset.subset_univ ({a, a1} : Finset _))]
              · rw [Finset.sum_pair hne_pair]
              · intro c _ hc
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
                have hne_a : a ≠ c := Ne.symm hc.1
                have hne_a1 : a.val + 1 ≠ c.val := fun hv => hc.2 (Fin.ext (by simp [a1, hv]))
                simp [M₂₂, M_V, wPathMat, hne_a, hne_a1]
            rw [hsum2]
            have h1 : M₂₂ ⟨p, a⟩ ⟨p, a⟩ = 1 := by
              simp [M₂₂, M_V, wPathMat]
            have h2 : M₂₂ ⟨p, a⟩ ⟨p, a1⟩ = -(Polynomial.X * Polynomial.C ((ps p).wts ⟨a.val + 1, by
                have := (ps p).hlen; omega⟩)) := by
              simp [M₂₂, M_V, wPathMat, hne_pair, a1]
            have hIco : Finset.Ico a.val b.val = insert a.val (Finset.Ico (a.val + 1) b.val) := by
              ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            have hnotmem : a.val ∉ Finset.Ico (a.val + 1) b.val := by simp
            have ha1_len : a.val + 1 < (ps p).len := by have := b.isLt; omega
            have hinv1 : M₂₂_inv ⟨p, a⟩ ⟨p, b⟩ =
                (Polynomial.X * Polynomial.C ((ps p).wts ⟨a.val + 1, ha1_len⟩)) *
                  M₂₂_inv ⟨p, a1⟩ ⟨p, b⟩ := by
              simp only [M₂₂_inv, a1, hab, show a.val + 1 ≤ b.val by omega, and_self, ↓reduceDIte]
              rw [hIco, Finset.prod_insert hnotmem]
              simp only [ha1_len, ↓reduceDIte]
            rw [h1, one_mul, h2, hinv1]
            have hne_sig : (⟨p, a⟩ : WPathAux ps) ≠ ⟨p, b⟩ := fun h => heq (by cases h; rfl)
            simp [hne_sig]
        · -- b.val < a.val: every term is 0
          have hne_sig : (⟨p, a⟩ : WPathAux ps) ≠ ⟨p, b⟩ := fun h => by cases h; omega
          simp only [hne_sig, ↓reduceIte]
          refine Finset.sum_eq_zero fun c _ => ?_
          by_cases hc : c.val ≤ b.val
          · have hne1 : a ≠ c := fun h => by subst h; omega
            have hne2 : a.val + 1 ≠ c.val := by omega
            simp [M₂₂, M_V, wPathMat, hne1, hne2]
          · simp [M₂₂_inv, hc]
      · have hne_sig : (⟨p, a⟩ : WPathAux ps) ≠ ⟨q, b⟩ := fun h => hpq (congrArg Sigma.fst h)
        simp only [hne_sig, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ => by simp [M₂₂_inv, hpq]
    · intro p' _ hp'
      refine Finset.sum_eq_zero fun c _ => ?_
      have hne_sig : (⟨p, a⟩ : WPathAux ps) ≠ ⟨p', c⟩ := fun h => hp' (congrArg Sigma.fst h).symm
      simp [M₂₂, M_V, wPathMat, hne_sig, Ne.symm hp']
    · intro hmem; exact absurd (Finset.mem_univ p) hmem
  -- Verify M₂₂.det = 1 via block-diagonal upper-triangular determinant
  have hM₂₂_det : M₂₂.det = 1 := by
    let blocks : (p : Fin P) → Matrix (Fin ((ps p).len - 1)) (Fin ((ps p).len - 1)) (Polynomial ℝ) :=
      fun p a b => M₂₂ ⟨p, a⟩ ⟨p, b⟩
    have hM₂₂_eq : M₂₂ = Matrix.of fun x y : WPathAux ps =>
        if h : x.1 = y.1 then blocks x.1 x.2 (h ▸ y.2) else 0 := by
      refine Matrix.ext fun x y => ?_
      rcases x with ⟨p, a⟩; rcases y with ⟨q, b⟩
      by_cases h : p = q
      · subst h; simp [blocks]
      · have hne : (⟨p, a⟩ : WPathAux ps) ≠ ⟨q, b⟩ := fun hs => h (congrArg Sigma.fst hs)
        simp [M₂₂, M_V, wPathMat, h, hne]
    rw [hM₂₂_eq, det_sigma_blockDiag]
    refine Finset.prod_eq_one fun p _ => ?_
    have hUT : (blocks p).BlockTriangular id := by
      intro a b hab
      have hne1 : a ≠ b := ne_of_gt hab
      have hne_sig : (⟨p, a⟩ : WPathAux ps) ≠ ⟨p, b⟩ := fun h => hne1 (by cases h; rfl)
      have hne2 : a.val + 1 ≠ b.val := by have : b.val < a.val := hab; omega
      simp [blocks, M₂₂, M_V, wPathMat, hne_sig, hne2]
    rw [Matrix.det_of_isUpperTriangular hUT]
    refine Finset.prod_eq_one fun a _ => ?_
    simp [blocks, M₂₂, M_V, wPathMat]
  -- Eliminate M₂₁ using column operation E = fromBlocks 1 0 (-M₂₂_inv * M₂₁) 1
  let E : Matrix V V (Polynomial ℝ) := Matrix.fromBlocks 1 0 (-(M₂₂_inv * M₂₁)) 1
  have hE_det : E.det = 1 := by
    change (Matrix.fromBlocks (1 : Matrix (Fin B) (Fin B) (Polynomial ℝ)) 0 (-(M₂₂_inv * M₂₁)) 1).det = 1
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hprod : M_V * E = Matrix.fromBlocks (M₁₁ - M₁₂ * M₂₂_inv * M₂₁) M₁₂ 0 M₂₂ := by
    rw [hM_blocks]
    change Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ * Matrix.fromBlocks 1 0 (-(M₂₂_inv * M₂₁)) 1 = _
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.mul_neg, zero_add]
    congr 1
    · rw [← Matrix.mul_assoc, sub_eq_add_neg]
    · rw [← Matrix.mul_assoc, hM₂₂_mul, Matrix.one_mul, add_neg_cancel]
  have hdet_schur : M_V.det = (M₁₁ - M₁₂ * M₂₂_inv * M₂₁).det := by
    calc M_V.det = M_V.det * E.det := by rw [hE_det, mul_one]
      _ = (M_V * E).det := (Matrix.det_mul M_V E).symm
      _ = (M₁₁ - M₁₂ * M₂₂_inv * M₂₁).det * M₂₂.det := by rw [hprod, Matrix.det_fromBlocks_zero₂₁]
      _ = (M₁₁ - M₁₂ * M₂₂_inv * M₂₁).det := by rw [hM₂₂_det, mul_one]
  rw [hdet_schur]
  congr 1
  refine Matrix.ext fun i j => ?_
  have h11 : M₁₁ i j = ((1 : Matrix (Fin B) (Fin B) (Polynomial ℝ)) -
      (Polynomial.X : Polynomial ℝ) • M₀.map Polynomial.C) i j := by
    simp [M₁₁, M_V, wPathMat, Matrix.one_apply]
  have hschur_ij : (M₁₂ * M₂₂_inv * M₂₁) i j =
      ∑ p : Fin P,
        if (ps p).src = i ∧ (ps p).tgt = j then
          Polynomial.C (∏ k : Fin (ps p).len, (ps p).wts k) * Polynomial.X ^ (ps p).len
        else 0 := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hlen := (ps p).hlen
    let a0 : Fin ((ps p).len - 1) := ⟨0, by omega⟩
    let alast : Fin ((ps p).len - 1) := ⟨(ps p).len - 2, by omega⟩
    -- In outer sum over a : Fin (len - 1), only a = a0 survives (from M₁₂)
    rw [Finset.sum_eq_single a0]
    · -- In inner sum over (q, b), only q = p and b = alast survive (from M₂₂_inv and M₂₁)
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single alast]
        · by_cases hst : (ps p).src = i ∧ (ps p).tgt = j
          · rcases hst with ⟨hs, ht⟩
            simp only [hs, ht, and_self, ↓reduceIte]
            have h12 : M₁₂ i ⟨p, a0⟩ = -(Polynomial.X * Polynomial.C ((ps p).wts ⟨0, by omega⟩)) := by
              simp [M₁₂, M_V, wPathMat, hs, a0]
            have h21 : M₂₁ ⟨p, alast⟩ j = -(Polynomial.X * Polynomial.C ((ps p).wts ⟨(ps p).len - 1, by omega⟩)) := by
              have hlast_eq : alast.val + 1 = (ps p).len - 1 := by simp [alast]; omega
              simp [M₂₁, M_V, wPathMat, ht, hlast_eq]
            have hinv : M₂₂_inv ⟨p, a0⟩ ⟨p, alast⟩ =
                Polynomial.C (∏ r ∈ Finset.Ico 0 ((ps p).len - 2),
                  if hr : r + 1 < (ps p).len then (ps p).wts ⟨r + 1, hr⟩ else 1) *
                  Polynomial.X ^ ((ps p).len - 2) := by
              have hle : a0.val ≤ alast.val := Nat.zero_le _
              simp only [M₂₂_inv, hle, and_self, ↓reduceDIte]
              have hsplit : ∏ r ∈ Finset.Ico a0.val alast.val,
                  (if hr : r + 1 < (ps p).len then Polynomial.X * Polynomial.C ((ps p).wts ⟨r + 1, hr⟩) else 1) =
                  ∏ r ∈ Finset.Ico 0 ((ps p).len - 2),
                    (Polynomial.X * Polynomial.C (if hr : r + 1 < (ps p).len then (ps p).wts ⟨r + 1, hr⟩ else 1)) := by
                refine Finset.prod_congr rfl fun r hr => ?_
                have hr' : r + 1 < (ps p).len := by rw [Finset.mem_Ico] at hr; omega
                simp [hr']
              rw [hsplit, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, Nat.sub_zero,
                ← map_prod, mul_comm]
            rw [h12, h21, hinv]
            -- Combine all len factors into ∏ k : Fin (ps p).len, (ps p).wts k and X^(len)
            have hprod_wts : (ps p).wts ⟨0, by omega⟩ *
                (∏ r ∈ Finset.Ico 0 ((ps p).len - 2),
                  if hr : r + 1 < (ps p).len then (ps p).wts ⟨r + 1, hr⟩ else 1) *
                (ps p).wts ⟨(ps p).len - 1, by omega⟩ =
                ∏ k : Fin (ps p).len, (ps p).wts k := by
              have hmid : ∏ r ∈ Finset.Ico 0 ((ps p).len - 2),
                  (if hr : r + 1 < (ps p).len then (ps p).wts ⟨r + 1, hr⟩ else 1) =
                  ∏ r ∈ Finset.Ico 1 ((ps p).len - 1),
                    if hr : r < (ps p).len then (ps p).wts ⟨r, hr⟩ else 1 := by
                refine Finset.prod_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
                · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
                · intro r₁ _ r₂ _ h; omega
                · intro s hs; rw [Finset.mem_Ico] at hs; exact ⟨s - 1, Finset.mem_Ico.mpr (by omega), by omega⟩
                · intro r _; rfl
              rw [hmid]
              -- Full product over Fin (len) = Finset.range len
              have hfin : ∏ k : Fin (ps p).len, (ps p).wts k =
                  ∏ r ∈ Finset.range (ps p).len, if hr : r < (ps p).len then (ps p).wts ⟨r, hr⟩ else 1 := by
                rw [← Fin.prod_univ_eq_prod_range (fun r => if hr : r < (ps p).len then (ps p).wts ⟨r, hr⟩ else 1)]
                refine Finset.prod_congr rfl fun k _ => by simp [k.isLt]
              rw [hfin]
              have hrange : Finset.range (ps p).len =
                  insert 0 (insert ((ps p).len - 1) (Finset.Ico 1 ((ps p).len - 1))) := by
                ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
              rw [hrange, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp)]
              simp only [show 0 < (ps p).len by omega, show (ps p).len - 1 < (ps p).len by omega, ↓reduceDIte]
              ring
            have hXpow : (Polynomial.X : Polynomial ℝ) * Polynomial.X ^ ((ps p).len - 2) * Polynomial.X =
                Polynomial.X ^ (ps p).len := by
              rw [mul_comm Polynomial.X (Polynomial.X ^ ((ps p).len - 2)), ← pow_succ, ← pow_succ]
              congr 1; omega
            rw [← hprod_wts, map_mul, map_mul]
            linear_combination (Polynomial.C ((ps p).wts ⟨0, by omega⟩) *
              Polynomial.C (∏ r ∈ Finset.Ico 0 ((ps p).len - 2),
                if hr : r + 1 < (ps p).len then (ps p).wts ⟨r + 1, hr⟩ else 1) *
              Polynomial.C ((ps p).wts ⟨(ps p).len - 1, by omega⟩)) * hXpow
          · simp only [hst, ↓reduceIte]
            by_cases hs : i = (ps p).src
            · have ht : j ≠ (ps p).tgt := fun h => hst ⟨hs.symm, h.symm⟩
              simp [M₂₁, M_V, wPathMat, ht]
            · simp [M₁₂, M_V, wPathMat, hs]
        · intro b _ hb
          have hne : b.val + 1 ≠ (ps p).len - 1 := by
            intro heq; exact hb (Fin.ext (by simp [alast]; omega))
          simp [M₂₁, M_V, wPathMat, hne]
        · intro hmem; exact absurd (Finset.mem_univ alast) hmem
      · intro q _ hqp
        refine Finset.sum_eq_zero fun b _ => by simp [M₂₂_inv, Ne.symm hqp]
      · intro hmem; exact absurd (Finset.mem_univ p) hmem
    · intro a _ ha
      have ha0 : a.val ≠ 0 := fun hv => ha (Fin.ext hv)
      simp [M₁₂, M_V, wPathMat, ha0]
    · intro hmem; exact absurd (Finset.mem_univ a0) hmem
  simp only [Matrix.sub_apply, Matrix.of_apply, h11, hschur_ij]

end WeightedPathSubdiv

/-! ### C21 — Theorem 4(3a)–(3b) (Arbitrary dense non-unital subrings) -/

private lemma list_sum_eq_fin_sum {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → β) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    change (∑ i : Fin (tl.length + 1), f ((hd :: tl).get i)) = f hd + ∑ i : Fin tl.length, f (tl.get i)
    rw [Fin.sum_univ_succ]
    rfl

private lemma list_sum_flatMap {α β γ : Type*} [AddCommMonoid γ] (l : List α) (g : α → List β) (f : β → γ) :
    ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private lemma list_finRange_map_sum {α : Type*} [AddCommMonoid α] (n : ℕ) (g : Fin n → α) :
    ((List.finRange n).map g).sum = ∑ ℓ : Fin n, g ℓ := by
  rw [← list_sum_eq_fin_sum (List.finRange n) g]
  refine Finset.sum_bij (fun i _ => (List.finRange n).get i) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ _ i₂ _ h
    have hv := congrArg Fin.val h
    simp only [List.get_eq_getElem, List.getElem_finRange, Fin.val_cast] at hv
    exact Fin.ext hv
  · intro ℓ _
    refine ⟨⟨ℓ.val, by simp [ℓ.isLt]⟩, Finset.mem_univ _, ?_⟩
    simp [List.get_eq_getElem]
  · intro _ _; rfl

theorem theorem_4_3_dense_nonunital_realization_proved (R : NonUnitalRealSubring)
    (hR : IsDenseNonUnitalSubring R)
    {k : ℕ} (Λ : Fin k → ℂ) (hk : 1 ≤ k) (h_nz : ∀ j : Fin k, Λ j ≠ 0) :
    ((∃ c : ℕ → ℝ,
        (∀ m : ℕ, 1 ≤ m → m ≤ k → c m = 0 ∨ (c m ∈ ringPow R m ∧ 0 < c m)) ∧
        (qPoly Λ = 1 - ∑ m ∈ Finset.Icc 1 k, Polynomial.C (c m : ℂ) * Polynomial.X ^ m) ∧
        (∃ m ∈ Finset.Icc 1 k, 0 < c m) ∧
        (∀ g : ℕ, (∀ m ∈ Finset.Icc 1 k, 0 < c m → g ∣ m) → g ∣ 1)) →
      ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
        MatrixOverNonUnitalNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ) ∧
    ((GradedCoeffs R Λ ∧
      ∃ (u : ℝ) (d0 : Polynomial ℝ) (μ : ℝ) (α : ℕ → ℝ),
        u ∈ R.carrier ∧ 0 < u ∧
        2 ≤ d0.natDegree ∧ d0.coeff 0 = 0 ∧ d0.coeff 1 = 0 ∧ 0 < d0.coeff d0.natDegree ∧
        (∀ j : ℕ, 2 ≤ j → j ≤ d0.natDegree →
          d0.coeff j = 0 ∨ ∃ r ∈ ringPow R (j - 1), 0 < r ∧ d0.coeff j = u * r) ∧
        (∀ g : ℕ, (∀ j : ℕ, 0 < d0.coeff j → g ∣ j) → g ∣ 1) ∧
        0 < μ ∧ d0.eval (1 / μ) = 1 ∧ d0.derivative.eval (1 / μ) ≠ 0 ∧
        (∀ z : ℂ, (d0.map Complex.ofRealHom).eval z = 1 → z ≠ ((1 / μ : ℝ) : ℂ) → (1 / μ) < ‖z‖) ∧
        (∃ qv : ℝ, qv < 0 ∧ (qPoly Λ).eval ((1 / μ : ℝ) : ℂ) = (qv : ℂ)) ∧
        α 0 = 0 ∧ (∀ n : ℕ, 1 ≤ n → 0 ≤ α n) ∧
        ((1 - d0.map Complex.ofRealHom : Polynomial ℂ) : PowerSeries ℂ) *
          (1 - PowerSeries.mk (fun n => (α n : ℂ))) = (qPoly Λ : PowerSeries ℂ)) →
      ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
        MatrixOverNonUnitalNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ) := by
  classical
  constructor
  · -- Part (3a): Bouquet of positive-product cycles at hub vertex 0
    rintro ⟨c, hc_mem, hq_eq, ⟨m_ex, hm_ex_Icc, hm_ex_pos⟩, hgcd⟩
    -- Decompose each positive c m (2 ≤ m ≤ k) into posProdSemigroup R m
    have hdecomp : ∀ m : ℕ, 2 ≤ m → m ≤ k → 0 < c m →
        ∃ (L : ℕ) (f : Fin L → Fin m → ℝ),
          1 ≤ L ∧ (∀ ℓ i, f ℓ i ∈ R.carrier ∧ 0 < f ℓ i) ∧
          c m = ∑ ℓ : Fin L, ∏ i : Fin m, f ℓ i := by
      intro m hm2 hmk hcm_pos
      have hmem : c m ∈ ringPow R m := by
        rcases hc_mem m (by omega) hmk with h0 | ⟨h1, _⟩
        · linarith
        · exact h1
      have hpp := (lemma_5_2_posprod_proved R hR m (by omega)).2
      have : c m ∈ posProdSemigroup R m := by rw [← hpp]; exact ⟨hmem, hcm_pos⟩
      exact this
    -- Build finite list of WPath 1 for all m ∈ Icc 2 k with 0 < c m
    let pathsList : List (WPath 1) :=
      (List.range (k + 1)).flatMap fun m =>
        if h : 2 ≤ m ∧ m ≤ k ∧ 0 < c m then
          let hdec := hdecomp m h.1 h.2.1 h.2.2
          let L := Classical.choose hdec
          let f := Classical.choose (Classical.choose_spec hdec)
          let hf := (Classical.choose_spec (Classical.choose_spec hdec)).2.1
          (List.finRange L).map fun ℓ =>
            { src := 0, tgt := 0, len := m, hlen := h.1, wts := f ℓ, hwts_pos := fun i => (hf ℓ i).2 }
        else []
    let P := pathsList.length
    let ps : Fin P → WPath 1 := fun p => pathsList.get p
    have hps_mem : ∀ p i, (ps p).wts i ∈ R.carrier := by
      intro p i
      have hmem : ps p ∈ pathsList := List.get_mem pathsList p
      have hall : ∀ w ∈ pathsList, ∀ j, w.wts j ∈ R.carrier := by
        intro w hw j
        simp only [pathsList, List.mem_flatMap] at hw
        rcases hw with ⟨m, _, hm_in⟩
        split_ifs at hm_in with h
        · rw [List.mem_map] at hm_in
          rcases hm_in with ⟨ℓ, _, rfl⟩
          exact ((Classical.choose_spec (Classical.choose_spec (hdecomp m h.1 h.2.1 h.2.2))).2.1 ℓ j).1
        · simp at hm_in
      exact hall (ps p) hmem i
    -- Direct base matrix M₀ : Matrix (Fin 1) (Fin 1) ℝ with M₀ 0 0 = c 1
    let M₀ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => c 1
    have hc1_R : c 1 ∈ R.carrier ∧ 0 ≤ c 1 := by
      rcases hc_mem 1 le_rfl hk with h0 | ⟨h1, hpos⟩
      · rw [h0]; exact ⟨R.zero_mem, le_rfl⟩
      · rw [ringPow_one_eq] at h1; exact ⟨h1, le_of_lt hpos⟩
    let V := Fin 1 ⊕ WPathAux ps
    let D := Fintype.card V
    let eV : V ≃ Fin D := Fintype.equivFin V
    let A : Matrix (Fin D) (Fin D) ℝ := (wPathMat M₀ ps).reindex eV eV
    have hA_R : MatrixOverNonUnitalNonneg R A := fun i j =>
      ⟨wPathMat_mem R (fun _ _ => hc1_R.1) ps hps_mem _ _,
       wPathMat_nonneg (fun _ _ => hc1_R.2) ps _ _⟩
    -- Compute det(I - tA) = 1 - ∑ m ∈ Icc 1 k, c m * t^m
    have hsum_paths : ∑ p : Fin P, Polynomial.C (∏ i : Fin (ps p).len, (ps p).wts i) * Polynomial.X ^ (ps p).len =
        ∑ m ∈ Finset.Icc 2 k, Polynomial.C (c m) * Polynomial.X ^ m := by
      have hlist : (∑ p : Fin P, Polynomial.C (∏ i : Fin (ps p).len, (ps p).wts i) * Polynomial.X ^ (ps p).len) =
          (pathsList.map fun w => Polynomial.C (∏ i : Fin w.len, w.wts i) * Polynomial.X ^ w.len).sum :=
        list_sum_eq_fin_sum pathsList (fun w => Polynomial.C (∏ i : Fin w.len, w.wts i) * Polynomial.X ^ w.len)
      rw [hlist]
      dsimp only [pathsList]
      rw [list_sum_flatMap]
      have hterm : ∀ m ∈ List.range (k + 1),
          (List.map (fun w : WPath 1 => Polynomial.C (∏ i : Fin w.len, w.wts i) * Polynomial.X ^ w.len)
            (if h : 2 ≤ m ∧ m ≤ k ∧ 0 < c m then
              let hdec := hdecomp m h.1 h.2.1 h.2.2
              let L := Classical.choose hdec
              let f := Classical.choose (Classical.choose_spec hdec)
              let hf := (Classical.choose_spec (Classical.choose_spec hdec)).2.1
              (List.finRange L).map fun ℓ =>
                { src := 0, tgt := 0, len := m, hlen := h.1, wts := f ℓ, hwts_pos := fun i => (hf ℓ i).2 }
            else [])).sum =
          if 2 ≤ m ∧ m ≤ k then Polynomial.C (c m) * Polynomial.X ^ m else 0 := by
        intro m _
        by_cases h : 2 ≤ m ∧ m ≤ k ∧ 0 < c m
        · have h2k : 2 ≤ m ∧ m ≤ k := ⟨h.1, h.2.1⟩
          simp only [h2k, and_self, ↓reduceIte]
          simp only [h, and_true, ↓reduceDIte, List.map_map]
          rw [list_finRange_map_sum]
          simp only [Function.comp_apply]
          have hspec := Classical.choose_spec (Classical.choose_spec (hdecomp m h.1 h.2.1 h.2.2))
          rw [← Finset.sum_mul, ← map_sum, ← hspec.2.2]
        · by_cases h2k : 2 ≤ m ∧ m ≤ k
          · have hpos : ¬ (0 < c m) := fun hp => h ⟨h2k.1, h2k.2, hp⟩
            have hc0 : c m = 0 := by
              rcases hc_mem m (by omega) h2k.2 with h0 | ⟨_, hp⟩
              · exact h0
              · exact absurd hp hpos
            simp [h2k, hc0]
          · simp [h, h2k]
      have hlist_sum : ((List.range (k + 1)).map fun m =>
          (List.map (fun w : WPath 1 => Polynomial.C (∏ i : Fin w.len, w.wts i) * Polynomial.X ^ w.len)
            (if h : 2 ≤ m ∧ m ≤ k ∧ 0 < c m then
              let hdec := hdecomp m h.1 h.2.1 h.2.2
              let L := Classical.choose hdec
              let f := Classical.choose (Classical.choose_spec hdec)
              let hf := (Classical.choose_spec (Classical.choose_spec hdec)).2.1
              (List.finRange L).map fun ℓ =>
                { src := 0, tgt := 0, len := m, hlen := h.1, wts := f ℓ, hwts_pos := fun i => (hf ℓ i).2 }
            else [])).sum).sum =
          ((List.range (k + 1)).map fun m => if 2 ≤ m ∧ m ≤ k then Polynomial.C (c m) * Polynomial.X ^ m else 0).sum := by
        congr 1; exact List.map_congr_left hterm
      rw [hlist_sum]
      have hrange_sum : ∀ (n : ℕ) (g : ℕ → Polynomial ℝ), ((List.range n).map g).sum = ∑ m ∈ Finset.range n, g m := by
        intro n g; induction n with
        | zero => simp
        | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
      rw [hrange_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    have hdet_A : (charMatRecip A).det = 1 - ∑ m ∈ Finset.Icc 1 k, Polynomial.C (c m) * Polynomial.X ^ m := by
      rw [det_charMatRecip_wPathMat M₀ ps]
      rw [Matrix.det_fin_one]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
        Matrix.of_apply, smul_eq_mul]
      dsimp only [M₀]
      have hif : ∀ p : Fin P, (ps p).src = 0 ∧ (ps p).tgt = 0 := fun p =>
        ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      simp only [hif, and_self, ↓reduceIte, hsum_paths]
      have hIcc : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), pow_one, mul_comm Polynomial.X (Polynomial.C (c 1))]
      ring
    have hspec_A : HasNonzeroSpectrum A Λ := by
      rw [hasNonzeroSpectrum_iff_det_charMatRecip A Λ h_nz, hdet_A, hq_eq]
      simp [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_sum, Polynomial.map_mul,
        Polynomial.map_pow]
    -- Prove IsPrimitive A via isPrimitive_of_hub at hub = eV (Sum.inl 0)
    have hA_prim : IsPrimitive A := by
      have hD_pos : 0 < D := Fintype.card_pos_iff.mpr ⟨Sum.inl 0⟩
      let hub : Fin D := eV (Sum.inl 0)
      have hA_eq_map : A = (wPathMat M₀ ps).reindex eV eV := rfl
      -- Every vertex is reachable from hub and reaches hub
      have hreach_from : ∀ v : Fin D, ∃ t : ℕ, 0 < (A ^ t) hub v := by
        intro v
        cases hv : eV.symm v with
        | inl b =>
          have hb : b = 0 := Subsingleton.elim b 0
          subst hb
          refine ⟨0, ?_⟩
          rw [pow_zero]
          have : hub = v := by apply eV.symm.injective; simp [hub, hv]
          rw [this, Matrix.one_apply_eq]; norm_num
        | inr y =>
          rcases y with ⟨p, a⟩
          refine ⟨a.val + 1, ?_⟩
          rw [hA_eq_map, reindex_pow_eq]
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hub, Equiv.symm_apply_apply, hv]
          have hsrc : (0 : Fin 1) = (ps p).src := Subsingleton.elim _ _
          rw [hsrc]
          exact wPathMat_walk_aux_from_src (fun _ _ => hc1_R.2) ps p a.val a.isLt
      have hreach_to : ∀ v : Fin D, ∃ t : ℕ, 0 < (A ^ t) v hub := by
        intro v
        cases hv : eV.symm v with
        | inl b =>
          have hb : b = 0 := Subsingleton.elim b 0
          subst hb
          refine ⟨0, ?_⟩
          rw [pow_zero]
          have : v = hub := by apply eV.symm.injective; simp [hub, hv]
          rw [this, Matrix.one_apply_eq]; norm_num
        | inr y =>
          rcases y with ⟨p, a⟩
          refine ⟨(ps p).len - 1 - a.val, ?_⟩
          rw [hA_eq_map, reindex_pow_eq]
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hub, Equiv.symm_apply_apply, hv]
          have htgt : (0 : Fin 1) = (ps p).tgt := Subsingleton.elim _ _
          rw [htgt]
          exact wPathMat_walk_aux_to_tgt (fun _ _ => hc1_R.2) ps p ((ps p).len - 1 - a.val) a
            (by have := a.isLt; omega) (by have := a.isLt; omega)
      have hS_cm : ∀ m ∈ Finset.Icc 1 k, 0 < c m → 1 ≤ m ∧ 0 < (A ^ m) hub hub := by
        intro m hm hcm_pos
        rw [Finset.mem_Icc] at hm
        by_cases hm1 : m = 1
        · subst hm1
          refine ⟨le_rfl, ?_⟩
          rw [pow_one, hA_eq_map]
          simp [Matrix.reindex_apply, Matrix.submatrix_apply, hub, wPathMat, M₀, hcm_pos]
        · have hm2 : 2 ≤ m := by omega
          have h : 2 ≤ m ∧ m ≤ k ∧ 0 < c m := ⟨hm2, hm.2, hcm_pos⟩
          have hspec := Classical.choose_spec (Classical.choose_spec (hdecomp m h.1 h.2.1 h.2.2))
          let L := Classical.choose (hdecomp m h.1 h.2.1 h.2.2)
          let f := Classical.choose (Classical.choose_spec (hdecomp m h.1 h.2.1 h.2.2))
          let w0 : WPath 1 :=
            { src := 0, tgt := 0, len := m, hlen := h.1,
              wts := f ⟨0, by omega⟩, hwts_pos := fun i => (hspec.2.1 ⟨0, by omega⟩ i).2 }
          have hw0_mem : w0 ∈ pathsList := by
            simp only [pathsList, List.mem_flatMap, List.mem_range]
            refine ⟨m, by omega, ?_⟩
            simp only [h, ↓reduceDIte, List.mem_map, List.mem_finRange, true_and]
            exact ⟨⟨0, by omega⟩, rfl⟩
          rcases List.mem_iff_get.mp hw0_mem with ⟨p, hp⟩
          refine ⟨by omega, ?_⟩
          rw [hA_eq_map, reindex_pow_eq]
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hub, Equiv.symm_apply_apply]
          have hlen_p : (ps p).len = m := by change (pathsList.get p).len = m; rw [hp]
          have hsrc_p : (ps p).src = 0 := Subsingleton.elim _ _
          have htgt_p : (ps p).tgt = 0 := Subsingleton.elim _ _
          have hw := wPathMat_walk_src_tgt (fun _ _ => hc1_R.2) ps p
          rw [hlen_p, hsrc_p, htgt_p] at hw
          exact hw
      have hret_ex : ∃ d : ℕ, 1 ≤ d ∧ 0 < (A ^ d) hub hub := ⟨m_ex, hS_cm m_ex hm_ex_Icc hm_ex_pos⟩
      rcases hret_ex with ⟨d_ret, hd_ret1, hd_ret_pos⟩
      have hreach_from1 : ∀ v : Fin D, ∃ t : ℕ, 1 ≤ t ∧ 0 < (A ^ t) hub v := by
        intro v
        rcases hreach_from v with ⟨t, ht⟩
        refine ⟨d_ret + t, by omega, ?_⟩
        rw [pow_add, Matrix.mul_apply]
        exact lt_of_lt_of_le (mul_pos hd_ret_pos ht)
          (Finset.single_le_sum (fun w _ => mul_nonneg
            (matrix_pow_nonneg_gen A (fun x y => (hA_R x y).2) d_ret hub w)
            (matrix_pow_nonneg_gen A (fun x y => (hA_R x y).2) t w v)) (Finset.mem_univ hub))
      have hreach_to1 : ∀ v : Fin D, ∃ t : ℕ, 1 ≤ t ∧ 0 < (A ^ t) v hub := by
        intro v
        rcases hreach_to v with ⟨t, ht⟩
        refine ⟨t + d_ret, by omega, ?_⟩
        rw [pow_add, Matrix.mul_apply]
        exact lt_of_lt_of_le (mul_pos ht hd_ret_pos)
          (Finset.single_le_sum (fun w _ => mul_nonneg
            (matrix_pow_nonneg_gen A (fun x y => (hA_R x y).2) t v w)
            (matrix_pow_nonneg_gen A (fun x y => (hA_R x y).2) d_ret w hub)) (Finset.mem_univ hub))
      exact isPrimitive_of_hub hD_pos A (fun i j => (hA_R i j).2) hub
        hreach_to1 hreach_from1 ⟨d_ret, hd_ret1, hd_ret_pos⟩
        (fun g hg => hgcd g fun m hm hpos => by
          rcases hS_cm m hm hpos with ⟨hm1, hmp⟩; exact hg m hm1 hmp)
    exact ⟨D, A, hA_R, hA_prim, hspec_A⟩
  · -- Part (3b): Direct u-Divisible Denominator Criterion
    rintro ⟨hGraded, u, d0, μ, α, huR, hu_pos, hd0_deg, hd0_0, hd0_1, hd0_top,
      hd0_coeff, hd0_prim, hμ_pos, hd0_root, hd0_simple, hd0_uniq, ⟨qv, hqv_neg, hq_eval⟩,
      hα0, hα_nn, hseries⟩
    set D0 := d0.natDegree
    -- Real polynomial qR with qR.map ℂ = qPoly Λ
    have hq_real : ∀ n : ℕ, ∃ c : ℝ, (qPoly Λ).coeff n = (c : ℂ) ∧
        (1 ≤ n → n ≤ k → c ∈ ringPow R n) := by
      intro n
      by_cases hn0 : n = 0
      · subst hn0; exact ⟨1, qPoly_coeff_zero Λ, fun h _ => by omega⟩
      · by_cases hnk : n ≤ k
        · rcases hGraded n (by omega) hnk with ⟨c, hc_mem, hc_eq⟩
          have hq_val : (qPoly Λ).coeff n = ((-1 : ℝ) ^ n * c : ℝ) := by
            unfold elemSymm at hc_eq
            have h1 : (qPoly Λ).coeff n = (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * (qPoly Λ).coeff n) := by
              rw [← mul_assoc, ← mul_pow]; norm_num
            rw [h1, hc_eq]; push_cast; ring
          refine ⟨(-1 : ℝ) ^ n * c, hq_val, fun _ _ => ?_⟩
          rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · have hev : Even (t + t) := ⟨t, rfl⟩
            rw [hev.neg_one_pow, one_mul]; exact hc_mem
          · have hodd : Odd (2 * t + 1) := ⟨t, rfl⟩
            rw [hodd.neg_one_pow, neg_one_mul]; exact ringPow_neg_mem R _ hc_mem
        · refine ⟨0, ?_, fun _ hle => absurd hle hnk⟩
          have hdeg : (qPoly Λ).natDegree ≤ k := qPoly_natDegree_le Λ
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    choose qc hqc_eq hqc_mem using hq_real
    let qR : Polynomial ℝ := ∑ n ∈ Finset.range (k + 1), Polynomial.C (qc n) * Polynomial.X ^ n
    have hqR_map : qR.map Complex.ofRealHom = qPoly Λ := by
      ext n
      rw [Polynomial.coeff_map]
      simp only [qR, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hnk : n < k + 1
      · rw [Finset.sum_eq_single n]
        · simp [hqc_eq n]
        · intro b _ hbn; simp [Ne.symm hbn]
        · intro hm; exact absurd (Finset.mem_range.mpr hnk) hm
      · have h0 : ∑ b ∈ Finset.range (k + 1), (if n = b then qc b else 0) = 0 :=
          Finset.sum_eq_zero fun b hb => by
            have : n ≠ b := by rw [Finset.mem_range] at hb; omega
            simp [this]
        rw [h0, map_zero]
        have hdeg : (qPoly Λ).natDegree ≤ k := qPoly_natDegree_le Λ
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    have hqR_coeff : ∀ n : ℕ, qR.coeff n = qc n := by
      intro n
      have h := congrArg (fun P => P.coeff n) hqR_map
      rw [Polynomial.coeff_map, hqc_eq n] at h
      exact Complex.ofReal_injective h
    -- Real power-series identity F * (1 - d0) = qR where F = 1 - PowerSeries.mk α
    let F : PowerSeries ℝ := 1 - PowerSeries.mk α
    have hF_coeff : ∀ n : ℕ, 1 ≤ n → PowerSeries.coeff n F = -α n := by
      intro n hn
      simp [F, show n ≠ 0 by omega]
    have hF_mul : F * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) = (qR : PowerSeries ℝ) := by
      ext n
      have h1 := congrArg (PowerSeries.coeff n) hseries
      apply Complex.ofReal_injective
      have hmap_lhs : (((PowerSeries.coeff n (F * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ))) : ℝ) : ℂ) =
          PowerSeries.coeff n (((1 - d0.map Complex.ofRealHom : Polynomial ℂ) : PowerSeries ℂ) *
            (1 - PowerSeries.mk (fun m => (α m : ℂ)))) := by
        rw [mul_comm (F : PowerSeries ℝ), PowerSeries.coeff_mul, PowerSeries.coeff_mul, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Complex.ofReal_mul]
        congr 1
        · simp only [Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_map]
          by_cases hp : p.1 = 0 <;> simp [hp]
        · by_cases hp : p.2 = 0 <;> simp [F, hp]
      rw [hmap_lhs, h1, Polynomial.coeff_coe, Polynomial.coeff_coe, ← hqR_map, Polynomial.coeff_map]
      rfl
    -- Extract the exact recurrence for α n from F * (1 - d0) = qR
    have hrec : ∀ n : ℕ, 1 ≤ n →
        α n = -qR.coeff n - d0.coeff n + ∑ j ∈ Finset.Icc 2 (min D0 (n - 1)), d0.coeff j * α (n - j) := by
      intro n hn
      have h := congrArg (PowerSeries.coeff n) hF_mul
      rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at h
      have hF0 : PowerSeries.coeff 0 F = 1 := by simp [F, hα0]
      have h1d0_0 : PowerSeries.coeff 0 ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) = 1 := by
        simp [hd0_0]
      have hanti : ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 F *
          PowerSeries.coeff p.2 ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) =
          -α n - d0.coeff n + ∑ j ∈ Finset.Icc 2 (min D0 (n - 1)), d0.coeff j * α (n - j) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
          PowerSeries.coeff a F * PowerSeries.coeff b ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ))]
        rw [Finset.sum_range_succ, show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.sub_self, hF0, h1d0_0, one_mul, mul_one,
          show (n - 1) + 1 = n by omega, hF_coeff n hn]
        have hterm0 : PowerSeries.coeff n ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) = -d0.coeff n := by
          simp [Polynomial.coeff_coe, show n ≠ 0 by omega]
        rw [hterm0]
        have hmid : ∑ a ∈ Finset.range (n - 1),
            PowerSeries.coeff (a + 1) F *
              PowerSeries.coeff (n - (a + 1)) ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) =
            ∑ j ∈ Finset.Icc 2 (min D0 (n - 1)), d0.coeff j * α (n - j) := by
          have hbij : ∑ a ∈ Finset.range (n - 1),
              PowerSeries.coeff (a + 1) F *
                PowerSeries.coeff (n - (a + 1)) ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) =
              ∑ j ∈ Finset.Icc 1 (n - 1), d0.coeff j * α (n - j) := by
            refine Finset.sum_bij (fun a _ => n - (a + 1)) ?_ ?_ ?_ ?_
            · intro a ha; rw [Finset.mem_range] at ha; rw [Finset.mem_Icc]; omega
            · intro a₁ ha₁ a₂ ha₂ heq
              rw [Finset.mem_range] at ha₁ ha₂; omega
            · intro j hj; rw [Finset.mem_Icc] at hj
              exact ⟨n - j - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intro a ha
              rw [Finset.mem_range] at ha
              have ha1 : 1 ≤ a + 1 := by omega
              have hjne : n - (a + 1) ≠ 0 := by omega
              rw [hF_coeff (a + 1) ha1, Polynomial.coeff_coe, Polynomial.coeff_sub,
                Polynomial.coeff_one]
              simp only [hjne, ↓reduceIte, zero_sub]
              have hsub : n - (n - (a + 1)) = a + 1 := by omega
              rw [hsub]; ring
          rw [hbij]
          symm
          refine Finset.sum_subset (fun j hj => by
            rw [Finset.mem_Icc] at hj ⊢; omega) ?_
          intro j hj hnot
          rw [Finset.mem_Icc] at hj hnot
          by_cases hj1 : j = 1
          · subst hj1; simp [hd0_1]
          · have hgt : D0 < j := by omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        rw [hmid]; ring
      rw [hanti] at h
      linarith
    -- Nonnegativity of all d0.coeff j
    have hd0_nn : ∀ j : ℕ, 0 ≤ d0.coeff j := by
      intro j
      by_cases hj0 : j = 0
      · subst hj0; simp [hd0_0]
      by_cases hj1 : j = 1
      · subst hj1; simp [hd0_1]
      by_cases hjD : j ≤ D0
      · rcases hd0_coeff j (by omega) hjD with h0 | ⟨r, _, hr, hEq⟩
        · linarith
        · rw [hEq]; exact mul_nonneg (le_of_lt hu_pos) (le_of_lt hr)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    -- Graded membership: ∀ n ≥ 1, α n ∈ ringPow R n
    have hα_mem : ∀ n : ℕ, 1 ≤ n → α n ∈ ringPow R n := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn
        rw [hrec n hn]
        have h1 : -qR.coeff n ∈ ringPow R n := by
          rw [hqR_coeff n]
          by_cases hnk : n ≤ k
          · exact ringPow_neg_mem R n (hqc_mem n hn hnk)
          · have h0 : qc n = 0 := by
              have hdeg : (qPoly Λ).natDegree ≤ k := qPoly_natDegree_le Λ
              have hq0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (qPoly Λ).natDegree < n)
              rw [hqc_eq n] at hq0
              exact Complex.ofReal_eq_zero.mp hq0
            rw [h0, neg_zero]; exact ringPow_zero_mem R n
        have h2 : d0.coeff n ∈ ringPow R n := by
          by_cases hn1 : n = 1
          · subst hn1; rw [hd0_1]; exact ringPow_zero_mem R 1
          · by_cases hnD : n ≤ D0
            · rcases hd0_coeff n (by omega) hnD with h0 | ⟨r, hr, _, hEq⟩
              · rw [h0]; exact ringPow_zero_mem R n
              · rw [hEq]
                have hu1 : u ∈ ringPow R 1 := by rw [ringPow_one_eq]; exact huR
                have hprod := ringPow_mul_mem R hu1 hr
                simpa [show 1 + (n - 1) = n by omega] using hprod
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact ringPow_zero_mem R n
        have h3 : ∑ j ∈ Finset.Icc 2 (min D0 (n - 1)), d0.coeff j * α (n - j) ∈ ringPow R n := by
          let Gn : AddSubgroup ℝ :=
            AddSubgroup.closure { z : ℝ | ∃ f : Fin n → ℝ, (∀ i, f i ∈ R.carrier) ∧ z = ∏ i, f i }
          change (∑ j ∈ Finset.Icc 2 (min D0 (n - 1)), d0.coeff j * α (n - j)) ∈ Gn
          refine Gn.sum_mem fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          have hj_mem : d0.coeff j ∈ ringPow R j := by
            rcases hd0_coeff j hj.1 (le_trans hj.2 (min_le_left _ _)) with h0 | ⟨r, hr, _, hEq⟩
            · rw [h0]; exact ringPow_zero_mem R j
            · rw [hEq]
              have hu1 : u ∈ ringPow R 1 := by rw [ringPow_one_eq]; exact huR
              simpa [show 1 + (j - 1) = j by omega] using ringPow_mul_mem R hu1 hr
          have hα_sub : α (n - j) ∈ ringPow R (n - j) := ih (n - j) (by omega) (by omega)
          have hprod := ringPow_mul_mem R hj_mem hα_sub
          exact show d0.coeff j * α (n - j) ∈ ringPow R n by
            simpa [show j + (n - j) = n by omega] using hprod
        exact ringPow_add_mem R n (ringPow_sub_mem R n h1 h2) h3
    -- For n > max k D0, α n ∈ u * ringPow R (n - 1)
    have hα_u : ∀ n : ℕ, max k D0 < n → ∃ r ∈ ringPow R (n - 1), α n = u * r := by
      intro n hn
      rw [hrec n (by omega)]
      have hq0 : qR.coeff n = 0 := by
        rw [hqR_coeff n]
        have hdeg : (qPoly Λ).natDegree ≤ k := qPoly_natDegree_le Λ
        have h0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (qPoly Λ).natDegree < n)
        rw [hqc_eq n] at h0
        exact Complex.ofReal_eq_zero.mp h0
      have hd0_n : d0.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hq0, hd0_n, neg_zero, sub_zero, zero_add]
      have hterm : ∀ j ∈ Finset.Icc 2 (min D0 (n - 1)),
          ∃ r ∈ ringPow R (n - 1), d0.coeff j * α (n - j) = u * r := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        rcases hd0_coeff j hj.1 (le_trans hj.2 (min_le_left _ _)) with h0 | ⟨r, hr, _, hEq⟩
        · exact ⟨0, ringPow_zero_mem R (n - 1), by simp [h0]⟩
        · have hα_sub := hα_mem (n - j) (by omega)
          refine ⟨r * α (n - j), ?_, by rw [hEq]; ring⟩
          simpa [show j - 1 + (n - j) = n - 1 by omega] using ringPow_mul_mem R hr hα_sub
      let r_of : ℕ → ℝ := fun j =>
        if hj : j ∈ Finset.Icc 2 (min D0 (n - 1)) then Classical.choose (hterm j hj) else 0
      refine ⟨∑ j ∈ Finset.Icc 2 (min D0 (n - 1)), r_of j, ?_, ?_⟩
      · let Gn1 : AddSubgroup ℝ :=
          AddSubgroup.closure { z : ℝ | ∃ f : Fin (n - 1) → ℝ, (∀ i, f i ∈ R.carrier) ∧ z = ∏ i, f i }
        change (∑ j ∈ Finset.Icc 2 (min D0 (n - 1)), r_of j) ∈ Gn1
        refine Gn1.sum_mem fun j hj => ?_
        simp only [r_of, hj, ↓reduceDIte]
        exact (Classical.choose_spec (hterm j hj)).1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [r_of, hj, ↓reduceDIte]
        exact (Classical.choose_spec (hterm j hj)).2
    -- Apply Companion.Bidiag.bidiag_asymptotics with r = 0 to get α n = C μ^n + O(θ'^n)
    have hqR_neg : qR.eval μ⁻¹ < 0 := by
      have h1 : (qPoly Λ).eval ((1 / μ : ℝ) : ℂ) = ((qR.eval μ⁻¹ : ℝ) : ℂ) := by
        rw [← hqR_map]
        simp only [one_div]
        exact Polynomial.eval_map_apply Complex.ofRealHom μ⁻¹
      rw [h1] at hq_eval
      have := Complex.ofReal_injective hq_eval
      linarith
    have hF_mul_bidiag : F * (cyclePoly (Fin.elim0 : Fin 0 → ℕ) (Fin.elim0 : Fin 0 → ℝ) : PowerSeries ℝ) *
        ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) = (qR : PowerSeries ℝ) := by
      have hcyc1 : cyclePoly (Fin.elim0 : Fin 0 → ℕ) (Fin.elim0 : Fin 0 → ℝ) = 1 := by simp [cyclePoly]
      rw [hcyc1, Polynomial.coe_one, mul_one]
      exact hF_mul
    have hd0_uniq' : ∀ z : ℂ, (1 - d0.map Complex.ofRealHom).eval z = 0 → z ≠ (μ⁻¹ : ℂ) → μ⁻¹ < ‖z‖ := by
      intro z hz hne
      have hev : (d0.map Complex.ofRealHom).eval z = 1 := by
        simp only [Polynomial.eval_sub, Polynomial.eval_one] at hz; linear_combination -hz
      simpa [one_div] using hd0_uniq z hev (by simpa [one_div] using hne)
    rcases bidiag_asymptotics qR 0 Fin.elim0 Fin.elim0
        (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) D0 hd0_deg d0 hd0_0 rfl hd0_nn hd0_top
        μ hμ_pos (by simpa [one_div] using hd0_root) (by simpa [one_div] using hd0_simple)
        hd0_uniq' hqR_neg (fun j => Fin.elim0 j) F hF_mul_bidiag with
      ⟨C, θ', B_err, hC_pos, hθ'_pos, hθ'_lt, hB_nn, hasymp⟩
    -- Pick L large enough that the error term is strictly smaller than C * (d0.coeff D0 * μ⁻¹^D0) * μ^(L+m)
    have hratio_lt : θ' / μ < 1 := (div_lt_one hμ_pos).mpr hθ'_lt
    have hratio_nn : 0 ≤ θ' / μ := div_nonneg (le_of_lt hθ'_pos) (le_of_lt hμ_pos)
    set c_min : ℝ := C * (d0.coeff D0 * μ⁻¹ ^ D0)
    have hc_min_pos : 0 < c_min := mul_pos hC_pos (mul_pos hd0_top (pow_pos (inv_pos.mpr hμ_pos) D0))
    set K_err : ℝ := B_err * (1 + ∑ j ∈ Finset.Icc 2 D0, d0.coeff j * θ'⁻¹ ^ j)
    have hK_nn : 0 ≤ K_err := mul_nonneg hB_nn (add_nonneg zero_le_one
      (Finset.sum_nonneg fun j _ => mul_nonneg (hd0_nn j) (pow_nonneg (inv_nonneg.mpr (le_of_lt hθ'_pos)) j)))
    have hex_L : ∃ L : ℕ, max k D0 + 2 ≤ L ∧ K_err * (θ' / μ) ^ L < c_min := by
      have htend : Filter.Tendsto (fun n : ℕ => K_err * (θ' / μ) ^ n) Filter.atTop (nhds (K_err * 0)) :=
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt)
      rw [mul_zero] at htend
      rcases (Metric.tendsto_atTop.mp htend c_min hc_min_pos) with ⟨N₁, hN₁⟩
      refine ⟨max (max k D0 + 2) N₁, le_max_left _ _, ?_⟩
      have h := hN₁ (max (max k D0 + 2) N₁) (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK_nn (pow_nonneg hratio_nn _))] at h
      exact h
    rcases hex_L with ⟨L, hL_ge, hL_err⟩
    let v0c : ℕ → ℝ := fun m => α (L + m) - ∑ j ∈ Finset.Icc 2 m, d0.coeff j * α (L + m - j)
    have hv0c_pos : ∀ m : ℕ, m < D0 → 0 < v0c m := by
      intro m hm
      have hmain : c_min ≤ C * (1 - ∑ j ∈ Finset.Icc 2 m, d0.coeff j * μ⁻¹ ^ j) := by
        have h1 : d0.eval μ⁻¹ = ∑ j ∈ Finset.range (D0 + 1), d0.coeff j * μ⁻¹ ^ j :=
          Polynomial.eval_eq_sum_range μ⁻¹
        have hd0_1_eq : ∑ j ∈ Finset.range (D0 + 1), d0.coeff j * μ⁻¹ ^ j = 1 := by
          rw [← h1]; simpa [one_div] using hd0_root
        have hsub : Finset.Icc 2 m ⊆ (Finset.range (D0 + 1)).erase D0 := by
          intro j hj; rw [Finset.mem_Icc] at hj
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
        have hle : ∑ j ∈ Finset.Icc 2 m, d0.coeff j * μ⁻¹ ^ j ≤
            ∑ j ∈ (Finset.range (D0 + 1)).erase D0, d0.coeff j * μ⁻¹ ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
            mul_nonneg (hd0_nn j) (pow_nonneg (inv_nonneg.mpr (le_of_lt hμ_pos)) j)
        have hsplit : ∑ j ∈ (Finset.range (D0 + 1)).erase D0, d0.coeff j * μ⁻¹ ^ j +
            d0.coeff D0 * μ⁻¹ ^ D0 = 1 := by
          rw [Finset.sum_erase_add _ _ (Finset.mem_range.mpr (Nat.lt_succ_self D0)), hd0_1_eq]
        exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hC_pos)
      have hα_err : ∀ n : ℕ, 1 ≤ n → |α n - C * μ ^ n| ≤ B_err * θ' ^ n := by
        intro n hn
        have h := hasymp n
        rw [hF_coeff n hn, neg_neg] at h
        exact h
      have hdiff_eq : v0c m - C * μ ^ (L + m) * (1 - ∑ j ∈ Finset.Icc 2 m, d0.coeff j * μ⁻¹ ^ j) =
          (α (L + m) - C * μ ^ (L + m)) -
            ∑ j ∈ Finset.Icc 2 m, d0.coeff j * (α (L + m - j) - C * μ ^ (L + m - j)) := by
        simp only [v0c, mul_sub, mul_one, Finset.mul_sum, Finset.sum_sub_distrib]
        have hterm_eq : ∀ j ∈ Finset.Icc 2 m,
            C * μ ^ (L + m) * (d0.coeff j * μ⁻¹ ^ j) = d0.coeff j * (C * μ ^ (L + m - j)) := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          have hpow : μ ^ (L + m) * μ⁻¹ ^ j = μ ^ (L + m - j) := by
            calc μ ^ (L + m) * μ⁻¹ ^ j
                = μ ^ ((L + m - j) + j) * μ⁻¹ ^ j := by rw [Nat.sub_add_cancel (by omega)]
              _ = μ ^ (L + m - j) * (μ * μ⁻¹) ^ j := by rw [pow_add, mul_assoc, ← mul_pow]
              _ = μ ^ (L + m - j) := by rw [mul_inv_cancel₀ (ne_of_gt hμ_pos), one_pow, mul_one]
          linear_combination (C * d0.coeff j) * hpow
        have hsum_eq : ∑ j ∈ Finset.Icc 2 m, C * μ ^ (L + m) * (d0.coeff j * μ⁻¹ ^ j) =
            ∑ j ∈ Finset.Icc 2 m, d0.coeff j * (C * μ ^ (L + m - j)) :=
          Finset.sum_congr rfl hterm_eq
        linarith
      have herr_le : |v0c m - C * μ ^ (L + m) * (1 - ∑ j ∈ Finset.Icc 2 m, d0.coeff j * μ⁻¹ ^ j)| ≤
          K_err * θ' ^ (L + m) := by
        rw [hdiff_eq]
        calc |(α (L + m) - C * μ ^ (L + m)) -
                ∑ j ∈ Finset.Icc 2 m, d0.coeff j * (α (L + m - j) - C * μ ^ (L + m - j))|
            ≤ |α (L + m) - C * μ ^ (L + m)| +
              |∑ j ∈ Finset.Icc 2 m, d0.coeff j * (α (L + m - j) - C * μ ^ (L + m - j))| := abs_sub _ _
          _ ≤ B_err * θ' ^ (L + m) +
              ∑ j ∈ Finset.Icc 2 m, |d0.coeff j * (α (L + m - j) - C * μ ^ (L + m - j))| :=
              add_le_add (hα_err (L + m) (by omega)) (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ B_err * θ' ^ (L + m) +
              ∑ j ∈ Finset.Icc 2 m, d0.coeff j * (B_err * θ' ^ (L + m - j)) :=
              add_le_add le_rfl (Finset.sum_le_sum fun j hj => by
                rw [Finset.mem_Icc] at hj
                rw [abs_mul, abs_of_nonneg (hd0_nn j)]
                exact mul_le_mul_of_nonneg_left (hα_err (L + m - j) (by omega)) (hd0_nn j))
          _ = B_err * θ' ^ (L + m) * (1 + ∑ j ∈ Finset.Icc 2 m, d0.coeff j * θ'⁻¹ ^ j) := by
              rw [mul_add, mul_one, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mem_Icc] at hj
              have hpow : θ' ^ (L + m) * θ'⁻¹ ^ j = θ' ^ (L + m - j) := by
                calc θ' ^ (L + m) * θ'⁻¹ ^ j
                    = θ' ^ ((L + m - j) + j) * θ'⁻¹ ^ j := by rw [Nat.sub_add_cancel (by omega)]
                  _ = θ' ^ (L + m - j) * (θ' * θ'⁻¹) ^ j := by rw [pow_add, mul_assoc, ← mul_pow]
                  _ = θ' ^ (L + m - j) := by rw [mul_inv_cancel₀ (ne_of_gt hθ'_pos), one_pow, mul_one]
              linear_combination (B_err * d0.coeff j) * hpow.symm
          _ ≤ B_err * θ' ^ (L + m) * (1 + ∑ j ∈ Finset.Icc 2 D0, d0.coeff j * θ'⁻¹ ^ j) := by
              refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
                (fun j hj => by rw [Finset.mem_Icc] at hj ⊢; omega)
                (fun j _ _ => mul_nonneg (hd0_nn j) (pow_nonneg (inv_nonneg.mpr (le_of_lt hθ'_pos)) j))))
                (mul_nonneg hB_nn (pow_nonneg (le_of_lt hθ'_pos) _))
          _ = K_err * θ' ^ (L + m) := by simp only [K_err]; ring
      have hpow_lt : K_err * θ' ^ (L + m) < c_min * μ ^ (L + m) := by
        have h1 : K_err * (θ' / μ) ^ (L + m) ≤ K_err * (θ' / μ) ^ L := by
          refine mul_le_mul_of_nonneg_left ?_ hK_nn
          exact pow_le_pow_of_le_one hratio_nn (le_of_lt hratio_lt) (Nat.le_add_right L m)
        have h2 : K_err * (θ' / μ) ^ (L + m) < c_min := lt_of_le_of_lt h1 hL_err
        have h3 := mul_lt_mul_of_pos_right h2 (pow_pos hμ_pos (L + m))
        rw [mul_assoc, div_pow, div_mul_cancel₀ _ (ne_of_gt (pow_pos hμ_pos (L + m)))] at h3
        exact h3
      have hmain_mul : c_min * μ ^ (L + m) ≤ C * μ ^ (L + m) * (1 - ∑ j ∈ Finset.Icc 2 m, d0.coeff j * μ⁻¹ ^ j) := by
        have := mul_le_mul_of_nonneg_right hmain (pow_nonneg (le_of_lt hμ_pos) (L + m))
        linarith
      have habs_l := neg_le_of_abs_le herr_le
      linarith
    -- Check u⁻¹ * v0c m ∈ ringPow R (L + m - 1) and > 0 for every m < D0
    have hv0_u_mem : ∀ m : ℕ, m < D0 → u⁻¹ * v0c m ∈ ringPow R (L + m - 1) ∧ 0 < u⁻¹ * v0c m := by
      intro m hm
      refine ⟨?_, mul_pos (inv_pos.mpr hu_pos) (hv0c_pos m hm)⟩
      rcases hα_u (L + m) (by omega) with ⟨r0, hr0_mem, hr0_eq⟩
      have hterm : ∀ j ∈ Finset.Icc 2 m, ∃ r ∈ ringPow R (L + m - 1),
          d0.coeff j * α (L + m - j) = u * r := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        rcases hd0_coeff j hj.1 (by omega) with h0 | ⟨r, hr, _, hEq⟩
        · exact ⟨0, ringPow_zero_mem R _, by simp [h0]⟩
        · have hα_sub := hα_mem (L + m - j) (by omega)
          refine ⟨r * α (L + m - j), ?_, by rw [hEq]; ring⟩
          simpa [show j - 1 + (L + m - j) = L + m - 1 by omega] using ringPow_mul_mem R hr hα_sub
      let r_of : ℕ → ℝ := fun j =>
        if hj : j ∈ Finset.Icc 2 m then Classical.choose (hterm j hj) else 0
      have hsum_eq : ∑ j ∈ Finset.Icc 2 m, d0.coeff j * α (L + m - j) =
          u * ∑ j ∈ Finset.Icc 2 m, r_of j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [r_of, hj, ↓reduceDIte]
        exact (Classical.choose_spec (hterm j hj)).2
      have hsum_mem : ∑ j ∈ Finset.Icc 2 m, r_of j ∈ ringPow R (L + m - 1) := by
        let G : AddSubgroup ℝ :=
          AddSubgroup.closure { z : ℝ | ∃ f : Fin (L + m - 1) → ℝ, (∀ i, f i ∈ R.carrier) ∧ z = ∏ i, f i }
        change (∑ j ∈ Finset.Icc 2 m, r_of j) ∈ G
        refine G.sum_mem fun j hj => ?_
        simp only [r_of, hj, ↓reduceDIte]
        exact (Classical.choose_spec (hterm j hj)).1
      have hv0_eq : u⁻¹ * v0c m = r0 - ∑ j ∈ Finset.Icc 2 m, r_of j := by
        simp only [v0c, hr0_eq, hsum_eq]
        field_simp [ne_of_gt hu_pos]
      rw [hv0_eq]
      exact ringPow_sub_mem R _ hr0_mem hsum_mem
    -- Polynomial identity (1 - a(t))(1 - d0(t)) - t^L v0(t) = qR(t)
    let aPoly : Polynomial ℝ := ∑ n ∈ Finset.Icc 1 (L - 1), Polynomial.C (α n) * Polynomial.X ^ n
    let v0Poly : Polynomial ℝ := ∑ m ∈ Finset.range D0, Polynomial.C (v0c m) * Polynomial.X ^ m
    have hpoly_id : (1 - aPoly) * (1 - d0) - Polynomial.X ^ L * v0Poly = qR := by
      suffices hps : (((1 - aPoly) * (1 - d0) - Polynomial.X ^ L * v0Poly : Polynomial ℝ) : PowerSeries ℝ) =
          (qR : PowerSeries ℝ) by
        ext n
        have h := congrArg (PowerSeries.coeff n) hps
        rwa [Polynomial.coeff_coe, Polynomial.coeff_coe] at h
      let Rtail : PowerSeries ℝ := PowerSeries.mk fun m => α (L + m)
      have hF_split : ((1 - aPoly : Polynomial ℝ) : PowerSeries ℝ) = F + PowerSeries.X ^ L * Rtail := by
        ext n
        rw [Polynomial.coeff_coe, map_add, PowerSeries.coeff_X_pow_mul']
        simp only [aPoly, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff,
          Polynomial.coeff_C_mul_X_pow]
        by_cases hn0 : n = 0
        · subst hn0
          have h0 : ∑ x ∈ Finset.Icc 1 (L - 1), (if (0 : ℕ) = x then α x else 0) = 0 :=
            Finset.sum_eq_zero fun x hx => by rw [Finset.mem_Icc] at hx; simp [show (0 : ℕ) ≠ x by omega]
          simp [h0, F, hα0, show ¬ L ≤ 0 by omega]
        · by_cases hnL : n < L
          · have hsum : ∑ x ∈ Finset.Icc 1 (L - 1), (if n = x then α x else 0) = α n := by
              rw [Finset.sum_eq_single n]
              · simp
              · intro x _ hxn; simp [Ne.symm hxn]
              · intro hm; exact absurd (Finset.mem_Icc.mpr (by omega)) hm
            simp [hn0, hsum, F, show ¬ L ≤ n by omega]
          · have hsum : ∑ x ∈ Finset.Icc 1 (L - 1), (if n = x then α x else 0) = 0 :=
              Finset.sum_eq_zero fun x hx => by rw [Finset.mem_Icc] at hx; simp [show n ≠ x by omega]
            have hle : L ≤ n := by omega
            simp [hn0, hsum, F, hle, Rtail, Nat.add_sub_cancel' hle]
      have hRtail_mul : Rtail * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) = (v0Poly : PowerSeries ℝ) := by
        ext m
        rw [PowerSeries.coeff_mul, Polynomial.coeff_coe]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
          PowerSeries.coeff a Rtail * PowerSeries.coeff b ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ))]
        have hrev : ∑ a ∈ Finset.range (m + 1),
            PowerSeries.coeff a Rtail * PowerSeries.coeff (m - a) ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) =
            α (L + m) - ∑ j ∈ Finset.Icc 2 (min D0 m), d0.coeff j * α (L + m - j) := by
          rw [Finset.sum_range_succ]
          have hlast : PowerSeries.coeff m Rtail *
              PowerSeries.coeff (m - m) ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) = α (L + m) := by
            simp [Rtail, hd0_0]
          rw [hlast]
          have hrest : ∑ a ∈ Finset.range m,
              PowerSeries.coeff a Rtail * PowerSeries.coeff (m - a) ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) =
              -(∑ j ∈ Finset.Icc 2 (min D0 m), d0.coeff j * α (L + m - j)) := by
            have hbij : ∑ a ∈ Finset.range m,
                PowerSeries.coeff a Rtail * PowerSeries.coeff (m - a) ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) =
                -(∑ j ∈ Finset.Icc 1 m, d0.coeff j * α (L + m - j)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_bij (fun a _ => m - a) ?_ ?_ ?_ ?_
              · intro a ha; rw [Finset.mem_range] at ha; rw [Finset.mem_Icc]; omega
              · intro a₁ ha₁ a₂ ha₂ heq; rw [Finset.mem_range] at ha₁ ha₂; omega
              · intro j hj; rw [Finset.mem_Icc] at hj
                exact ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩
              · intro a ha
                rw [Finset.mem_range] at ha
                have hne : m - a ≠ 0 := by omega
                rw [PowerSeries.coeff_mk, Polynomial.coeff_coe, Polynomial.coeff_sub,
                  Polynomial.coeff_one]
                simp only [hne, ↓reduceIte, zero_sub]
                have hsub : L + m - (m - a) = L + a := by omega
                rw [hsub]; ring
            rw [hbij]; congr 1
            symm
            refine Finset.sum_subset (fun j hj => by rw [Finset.mem_Icc] at hj ⊢; omega) ?_
            intro j hj hnot
            rw [Finset.mem_Icc] at hj hnot
            by_cases hj1 : j = 1
            · subst hj1; simp [hd0_1]
            · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : D0 < j)]
          rw [hrest]; ring
        rw [hrev]
        simp only [v0Poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        by_cases hm : m < D0
        · have hrhs : ∑ b ∈ Finset.range D0, (if m = b then v0c b else 0) = v0c m := by
            rw [Finset.sum_eq_single m]
            · simp
            · intro b _ hbm; simp [Ne.symm hbm]
            · intro hmem; exact absurd (Finset.mem_range.mpr hm) hmem
          rw [hrhs]
          simp [v0c, min_eq_right (le_of_lt hm)]
        · have h0 : ∑ b ∈ Finset.range D0, (if m = b then v0c b else 0) = 0 :=
            Finset.sum_eq_zero fun b hb => by rw [Finset.mem_range] at hb; simp [show m ≠ b by omega]
          rw [h0]
          have hrec_m := hrec (L + m) (by omega)
          have hq0 : qR.coeff (L + m) = 0 := by
            rw [hqR_coeff (L + m)]
            have hdeg : (qPoly Λ).natDegree ≤ k := qPoly_natDegree_le Λ
            have h0' := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (qPoly Λ).natDegree < L + m)
            rw [hqc_eq (L + m)] at h0'
            exact Complex.ofReal_eq_zero.mp h0'
          have hd0_lm : d0.coeff (L + m) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hmin1 : min D0 (L + m - 1) = D0 := min_eq_left (by omega)
          have hmin2 : min D0 m = D0 := min_eq_left (by omega)
          rw [hq0, hd0_lm, hmin1] at hrec_m
          rw [hmin2]
          linarith
      rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_X, hF_split, add_mul, mul_assoc, hRtail_mul, hF_mul]
      ring
    -- Build the 2-base weighted path list for I - B(t) = [[1 - a(t), -u t], [-t^(L-1) (u⁻¹ v0(t)), 1 - d0(t)]]
    have hdecomp_gen : ∀ (m : ℕ) (hm : 2 ≤ m) (x : ℝ), x ∈ ringPow R m → 0 < x →
        ∃ (Lp : ℕ) (f : Fin Lp → Fin m → ℝ),
          1 ≤ Lp ∧ (∀ ℓ i, f ℓ i ∈ R.carrier ∧ 0 < f ℓ i) ∧
          x = ∑ ℓ : Fin Lp, ∏ i : Fin m, f ℓ i := by
      intro m hm x hx hpos
      have hpp := (lemma_5_2_posprod_proved R hR m (by omega)).2
      have : x ∈ posProdSemigroup R m := by rw [← hpp]; exact ⟨hx, hpos⟩
      exact this
    let mkPaths : Fin 2 → Fin 2 → (m : ℕ) → 2 ≤ m → (x : ℝ) → x ∈ ringPow R m → 0 < x → List (WPath 2) :=
      fun src tgt m hm x hx hpos =>
        let hdec := hdecomp_gen m hm x hx hpos
        let Lp := Classical.choose hdec
        let f := Classical.choose (Classical.choose_spec hdec)
        let hf := (Classical.choose_spec (Classical.choose_spec hdec)).2.1
        (List.finRange Lp).map fun ℓ =>
          { src := src, tgt := tgt, len := m, hlen := hm, wts := f ℓ, hwts_pos := fun i => (hf ℓ i).2 }
    -- 1. Self-loops at vertex 0 from aPoly (degrees 2..L-1)
    let paths00 : List (WPath 2) :=
      (List.range L).flatMap fun n =>
        if h : 2 ≤ n ∧ n ≤ L - 1 ∧ 0 < α n then
          mkPaths 0 0 n h.1 (α n) (hα_mem n (by omega)) h.2.2
        else []
    -- 2. Self-loops at vertex 1 from d0 (degrees 2..D0)
    have hd0_mem : ∀ j : ℕ, 2 ≤ j → j ≤ D0 → d0.coeff j ∈ ringPow R j := by
      intro j hj2 hjD
      rcases hd0_coeff j hj2 hjD with h0 | ⟨r, hr, _, hEq⟩
      · rw [h0]; exact ringPow_zero_mem R j
      · rw [hEq]
        have hu1 : u ∈ ringPow R 1 := by rw [ringPow_one_eq]; exact huR
        simpa [show 1 + (j - 1) = j by omega] using ringPow_mul_mem R hu1 hr
    let paths11 : List (WPath 2) :=
      (List.range (D0 + 1)).flatMap fun j =>
        if h : 2 ≤ j ∧ j ≤ D0 ∧ 0 < d0.coeff j then
          mkPaths 1 1 j h.1 (d0.coeff j) (hd0_mem j h.1 h.2.1) h.2.2
        else []
    -- 3. Return paths from vertex 1 to vertex 0 of length L - 1 + m (0 ≤ m < D0)
    let paths10 : List (WPath 2) :=
      (List.range D0).flatMap fun m =>
        if hm : m < D0 then
          mkPaths 1 0 (L - 1 + m) (by omega) (u⁻¹ * v0c m)
            (by simpa [show L - 1 + m = L + m - 1 by omega] using (hv0_u_mem m hm).1)
            (hv0_u_mem m hm).2
        else []
    let pathsAll : List (WPath 2) := paths00 ++ paths11 ++ paths10
    let P := pathsAll.length
    let ps : Fin P → WPath 2 := fun p => pathsAll.get p
    -- Check all path weights lie in R.carrier
    have hmk_mem : ∀ src tgt m hm x hx hpos w, w ∈ mkPaths src tgt m hm x hx hpos →
        ∀ i, w.wts i ∈ R.carrier := by
      intro src tgt m hm x hx hpos w hw i
      simp only [mkPaths, List.mem_map] at hw
      rcases hw with ⟨ℓ, _, rfl⟩
      exact ((Classical.choose_spec (Classical.choose_spec (hdecomp_gen m hm x hx hpos))).2.1 ℓ i).1
    have hps_mem : ∀ p i, (ps p).wts i ∈ R.carrier := by
      intro p i
      have hmem : pathsAll.get p ∈ pathsAll := List.get_mem pathsAll p
      simp only [pathsAll, List.mem_append] at hmem
      rcases hmem with (h00 | h11) | h10
      · simp only [paths00, List.mem_flatMap] at h00
        rcases h00 with ⟨n, _, hn⟩
        split_ifs at hn with h
        · exact hmk_mem 0 0 n h.1 (α n) (hα_mem n (by omega)) h.2.2 _ hn i
        · simp at hn
      · simp only [paths11, List.mem_flatMap] at h11
        rcases h11 with ⟨j, _, hj⟩
        split_ifs at hj with h
        · exact hmk_mem 1 1 j h.1 (d0.coeff j) (hd0_mem j h.1 h.2.1) h.2.2 _ hj i
        · simp at hj
      · simp only [paths10, List.mem_flatMap] at h10
        rcases h10 with ⟨m, _, hm⟩
        split_ifs at hm with h
        · exact hmk_mem 1 0 (L - 1 + m) (by omega) (u⁻¹ * v0c m)
            (by simpa [show L - 1 + m = L + m - 1 by omega] using (hv0_u_mem m h).1)
            (hv0_u_mem m h).2 _ hm i
        · simp at hm
    let M₀ : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
      if i = 0 ∧ j = 0 then α 1 else if i = 0 ∧ j = 1 then u else 0
    have hM₀_R : ∀ i j : Fin 2, M₀ i j ∈ R.carrier := by
      intro i j; dsimp only [M₀]; split_ifs
      · simpa [ringPow_one_eq] using hα_mem 1 le_rfl
      · exact huR
      · exact R.zero_mem
    have hM₀_nn : ∀ i j : Fin 2, 0 ≤ M₀ i j := by
      intro i j; dsimp only [M₀]; split_ifs
      · exact hα_nn 1 le_rfl
      · exact le_of_lt hu_pos
      · exact le_rfl
    let V := Fin 2 ⊕ WPathAux ps
    let D := Fintype.card V
    let eV : V ≃ Fin D := Fintype.equivFin V
    let A : Matrix (Fin D) (Fin D) ℝ := (wPathMat M₀ ps).reindex eV eV
    have hA_R : MatrixOverNonUnitalNonneg R A := fun i j =>
      ⟨wPathMat_mem R hM₀_R ps hps_mem _ _, wPathMat_nonneg hM₀_nn ps _ _⟩
    -- Compute each of the 4 entries of the path-sum matrix!
    have hmk_sum : ∀ (src tgt i j : Fin 2) (m : ℕ) (hm : 2 ≤ m) (x : ℝ) (hx : x ∈ ringPow R m) (hpos : 0 < x),
        ((mkPaths src tgt m hm x hx hpos).map fun w =>
          if w.src = i ∧ w.tgt = j then Polynomial.C (∏ t : Fin w.len, w.wts t) * Polynomial.X ^ w.len else 0).sum =
        if src = i ∧ tgt = j then Polynomial.C x * Polynomial.X ^ m else 0 := by
      intro src tgt i j m hm x hx hpos
      simp only [mkPaths, List.map_map]
      rw [list_finRange_map_sum]
      simp only [Function.comp_apply]
      by_cases hst : src = i ∧ tgt = j
      · simp only [hst, and_self, ↓reduceIte]
        have hspec := Classical.choose_spec (Classical.choose_spec (hdecomp_gen m hm x hx hpos))
        rw [← Finset.sum_mul, ← map_sum, ← hspec.2.2]
      · simp only [hst, ↓reduceIte, Finset.sum_const_zero]
    let pathEntry (i j : Fin 2) : Polynomial ℝ :=
      ∑ p : Fin P,
        if (ps p).src = i ∧ (ps p).tgt = j then
          Polynomial.C (∏ t : Fin (ps p).len, (ps p).wts t) * Polynomial.X ^ (ps p).len
        else 0
    have hpathEntry_split : ∀ i j : Fin 2, pathEntry i j =
        (paths00.map fun w => if w.src = i ∧ w.tgt = j then Polynomial.C (∏ t : Fin w.len, w.wts t) * Polynomial.X ^ w.len else 0).sum +
        (paths11.map fun w => if w.src = i ∧ w.tgt = j then Polynomial.C (∏ t : Fin w.len, w.wts t) * Polynomial.X ^ w.len else 0).sum +
        (paths10.map fun w => if w.src = i ∧ w.tgt = j then Polynomial.C (∏ t : Fin w.len, w.wts t) * Polynomial.X ^ w.len else 0).sum := by
      intro i j
      have hlist : pathEntry i j =
          (pathsAll.map fun w => if w.src = i ∧ w.tgt = j then Polynomial.C (∏ t : Fin w.len, w.wts t) * Polynomial.X ^ w.len else 0).sum :=
        list_sum_eq_fin_sum pathsAll (fun w => if w.src = i ∧ w.tgt = j then Polynomial.C (∏ t : Fin w.len, w.wts t) * Polynomial.X ^ w.len else 0)
      rw [hlist]
      simp only [pathsAll, List.map_append, List.sum_append, add_assoc]
    have hrange_sum : ∀ (n : ℕ) (g : ℕ → Polynomial ℝ), ((List.range n).map g).sum = ∑ m ∈ Finset.range n, g m := by
      intro n g; induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
    have h00_eval : ∀ i j : Fin 2,
        (paths00.map fun w => if w.src = i ∧ w.tgt = j then Polynomial.C (∏ t : Fin w.len, w.wts t) * Polynomial.X ^ w.len else 0).sum =
        if i = 0 ∧ j = 0 then ∑ n ∈ Finset.Icc 2 (L - 1), Polynomial.C (α n) * Polynomial.X ^ n else 0 := by
      intro i j
      dsimp only [paths00]
      rw [list_sum_flatMap]
      have hterm : ∀ n ∈ List.range L,
          (List.map (fun w : WPath 2 => if w.src = i ∧ w.tgt = j then Polynomial.C (∏ t : Fin w.len, w.wts t) * Polynomial.X ^ w.len else 0)
            (if h : 2 ≤ n ∧ n ≤ L - 1 ∧ 0 < α n then mkPaths 0 0 n h.1 (α n) (hα_mem n (by omega)) h.2.2 else [])).sum =
          if i = 0 ∧ j = 0 ∧ 2 ≤ n ∧ n ≤ L - 1 then Polynomial.C (α n) * Polynomial.X ^ n else 0 := by
        intro n _
        by_cases h : 2 ≤ n ∧ n ≤ L - 1 ∧ 0 < α n
        · simp only [h, and_true, ↓reduceDIte]
          rw [hmk_sum 0 0 i j n h.1 (α n) (hα_mem n (by omega)) h.2.2]
          by_cases hij : i = 0 ∧ j = 0
          · simp [hij]
          · have hne : ¬ ((0 : Fin 2) = i ∧ (0 : Fin 2) = j) := fun ⟨a, b⟩ => hij ⟨a.symm, b.symm⟩
            simp [hij, hne]
        · by_cases h2 : i = 0 ∧ j = 0 ∧ 2 ≤ n ∧ n ≤ L - 1
          · have hpos : ¬ (0 < α n) := fun hp => h ⟨h2.2.2.1, h2.2.2.2, hp⟩
            have hα0' : α n = 0 := le_antisymm (not_lt.mp hpos) (hα_nn n (by omega))
            simp [h2, hα0']
          · simp [h, h2]
      rw [List.map_congr_left hterm, hrange_sum]
      by_cases hij : i = 0 ∧ j = 0
      · simp only [hij, true_and, ↓reduceIte, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun m _ => ?_
        have hnot : ¬ (i = 0 ∧ j = 0 ∧ 2 ≤ m ∧ m ≤ L - 1) := fun h => hij ⟨h.1, h.2.1⟩
        simp [hnot]
    have h11_eval : ∀ i j : Fin 2,
        (paths11.map fun w => if w.src = i ∧ w.tgt = j then Polynomial.C (∏ t : Fin w.len, w.wts t) * Polynomial.X ^ w.len else 0).sum =
        if i = 1 ∧ j = 1 then d0 else 0 := by
      intro i j
      dsimp only [paths11]
      rw [list_sum_flatMap]
      have hterm : ∀ m ∈ List.range (D0 + 1),
          (List.map (fun w : WPath 2 => if w.src = i ∧ w.tgt = j then Polynomial.C (∏ t : Fin w.len, w.wts t) * Polynomial.X ^ w.len else 0)
            (if h : 2 ≤ m ∧ m ≤ D0 ∧ 0 < d0.coeff m then mkPaths 1 1 m h.1 (d0.coeff m) (hd0_mem m h.1 h.2.1) h.2.2 else [])).sum =
          if i = 1 ∧ j = 1 ∧ 2 ≤ m ∧ m ≤ D0 then Polynomial.C (d0.coeff m) * Polynomial.X ^ m else 0 := by
        intro m _
        by_cases h : 2 ≤ m ∧ m ≤ D0 ∧ 0 < d0.coeff m
        · simp only [h, and_true, ↓reduceDIte]
          rw [hmk_sum 1 1 i j m h.1 (d0.coeff m) (hd0_mem m h.1 h.2.1) h.2.2]
          by_cases hij : i = 1 ∧ j = 1
          · simp [hij]
          · have hne : ¬ ((1 : Fin 2) = i ∧ (1 : Fin 2) = j) := fun ⟨a, b⟩ => hij ⟨a.symm, b.symm⟩
            simp [hij, hne]
        · by_cases h2 : i = 1 ∧ j = 1 ∧ 2 ≤ m ∧ m ≤ D0
          · have hpos : ¬ (0 < d0.coeff m) := fun hp => h ⟨h2.2.2.1, h2.2.2.2, hp⟩
            have h0 : d0.coeff m = 0 := le_antisymm (not_lt.mp hpos) (hd0_nn m)
            simp [h2, h0]
          · simp [h, h2]
      rw [List.map_congr_left hterm, hrange_sum]
      by_cases hij : i = 1 ∧ j = 1
      · simp only [hij, true_and, ↓reduceIte]
        ext n
        simp only [Polynomial.finsetSum_coeff]
        by_cases hn : n < D0 + 1
        · rw [Finset.sum_eq_single n]
          · by_cases hn2 : 2 ≤ n
            · simp [hn2, show n ≤ D0 by omega]
            · have hn01 : n = 0 ∨ n = 1 := by omega
              rcases hn01 with rfl | rfl <;> simp [hd0_0, hd0_1]
          · intro b _ hbn
            split_ifs <;> simp [Ne.symm hbn]
          · intro hm; exact absurd (Finset.mem_range.mpr hn) hm
        · rw [Finset.sum_eq_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : D0 < n)]
          intro b hb
          rw [Finset.mem_range] at hb
          split_ifs <;> simp [show n ≠ b by omega]
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun m _ => ?_
        have hnot : ¬ (i = 1 ∧ j = 1 ∧ 2 ≤ m ∧ m ≤ D0) := fun h => hij ⟨h.1, h.2.1⟩
        simp [hnot]
    have h10_eval : ∀ i j : Fin 2,
        (paths10.map fun w => if w.src = i ∧ w.tgt = j then Polynomial.C (∏ t : Fin w.len, w.wts t) * Polynomial.X ^ w.len else 0).sum =
        if i = 1 ∧ j = 0 then Polynomial.C u⁻¹ * Polynomial.X ^ (L - 1) * v0Poly else 0 := by
      intro i j
      dsimp only [paths10]
      rw [list_sum_flatMap]
      have hterm : ∀ m ∈ List.range D0,
          (List.map (fun w : WPath 2 => if w.src = i ∧ w.tgt = j then Polynomial.C (∏ t : Fin w.len, w.wts t) * Polynomial.X ^ w.len else 0)
            (if hm : m < D0 then
              mkPaths 1 0 (L - 1 + m) (by omega) (u⁻¹ * v0c m)
                (by simpa [show L - 1 + m = L + m - 1 by omega] using (hv0_u_mem m hm).1)
                (hv0_u_mem m hm).2 else [])).sum =
          if i = 1 ∧ j = 0 then Polynomial.C (u⁻¹ * v0c m) * Polynomial.X ^ (L - 1 + m) else 0 := by
        intro m hm
        have hm' : m < D0 := List.mem_range.mp hm
        simp only [hm', ↓reduceDIte, hmk_sum]
        by_cases hij : i = 1 ∧ j = 0
        · simp [hij]
        · have hne : ¬ ((1 : Fin 2) = i ∧ (0 : Fin 2) = j) := fun ⟨a, b⟩ => hij ⟨a.symm, b.symm⟩
          simp [hij, hne]
      rw [List.map_congr_left hterm, hrange_sum]
      by_cases hij : i = 1 ∧ j = 0
      · simp only [hij, and_self, ↓reduceIte, v0Poly, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_mul, pow_add]; ring
      · simp [hij]
    have hdet_A : (charMatRecip A).det = qR := by
      rw [det_charMatRecip_wPathMat M₀ ps, Matrix.det_fin_two]
      change (((1 : Matrix (Fin 2) (Fin 2) (Polynomial ℝ)) -
        Polynomial.X • M₀.map Polynomial.C - Matrix.of fun i j => pathEntry i j) 0 0) *
        (((1 : Matrix (Fin 2) (Fin 2) (Polynomial ℝ)) -
        Polynomial.X • M₀.map Polynomial.C - Matrix.of fun i j => pathEntry i j) 1 1) -
        (((1 : Matrix (Fin 2) (Fin 2) (Polynomial ℝ)) -
        Polynomial.X • M₀.map Polynomial.C - Matrix.of fun i j => pathEntry i j) 0 1) *
        (((1 : Matrix (Fin 2) (Fin 2) (Polynomial ℝ)) -
        Polynomial.X • M₀.map Polynomial.C - Matrix.of fun i j => pathEntry i j) 1 0) = qR
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.of_apply, smul_eq_mul, hpathEntry_split, h00_eval, h11_eval, h10_eval]
      dsimp only [M₀]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, and_false, false_and, and_self, add_zero, zero_add,
        sub_zero, mul_zero, zero_sub, map_zero]
      have ha_split : Polynomial.X * Polynomial.C (α 1) +
          ∑ n ∈ Finset.Icc 2 (L - 1), Polynomial.C (α n) * Polynomial.X ^ n = aPoly := by
        simp only [aPoly]
        have hIcc : Finset.Icc 1 (L - 1) = insert 1 (Finset.Icc 2 (L - 1)) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), pow_one, mul_comm Polynomial.X]
      have hu_cancel : Polynomial.X * Polynomial.C u * (Polynomial.C u⁻¹ * Polynomial.X ^ (L - 1) * v0Poly) =
          Polynomial.X ^ L * v0Poly := by
        have h1 : Polynomial.C u * Polynomial.C u⁻¹ = (1 : Polynomial ℝ) := by
          rw [← map_mul, mul_inv_cancel₀ (ne_of_gt hu_pos), map_one]
        have h2 : Polynomial.X * Polynomial.X ^ (L - 1) = (Polynomial.X : Polynomial ℝ) ^ L := by
          rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
        calc Polynomial.X * Polynomial.C u * (Polynomial.C u⁻¹ * Polynomial.X ^ (L - 1) * v0Poly)
            = (Polynomial.C u * Polynomial.C u⁻¹) * (Polynomial.X * Polynomial.X ^ (L - 1)) * v0Poly := by ring
          _ = Polynomial.X ^ L * v0Poly := by rw [h1, h2, one_mul]
      calc (1 - Polynomial.X * Polynomial.C (α 1) -
              ∑ n ∈ Finset.Icc 2 (L - 1), Polynomial.C (α n) * Polynomial.X ^ n) * (1 - d0) -
            -(Polynomial.X * Polynomial.C u) * -(Polynomial.C u⁻¹ * Polynomial.X ^ (L - 1) * v0Poly)
          = (1 - (Polynomial.X * Polynomial.C (α 1) +
              ∑ n ∈ Finset.Icc 2 (L - 1), Polynomial.C (α n) * Polynomial.X ^ n)) * (1 - d0) -
            (Polynomial.X * Polynomial.C u * (Polynomial.C u⁻¹ * Polynomial.X ^ (L - 1) * v0Poly)) := by ring
        _ = (1 - aPoly) * (1 - d0) - Polynomial.X ^ L * v0Poly := by rw [ha_split, hu_cancel]
        _ = qR := hpoly_id
    have hspec_A : HasNonzeroSpectrum A Λ := by
      rw [hasNonzeroSpectrum_iff_det_charMatRecip A Λ h_nz, hdet_A, hqR_map]
    -- Prove IsPrimitive A via isPrimitive_of_hub at hub = eV (Sum.inl 1)
    have hA_prim : IsPrimitive A := by
      have hD_pos : 0 < D := Fintype.card_pos_iff.mpr ⟨Sum.inl 1⟩
      let hub : Fin D := eV (Sum.inl 1)
      have hA_eq : A = (wPathMat M₀ ps).reindex eV eV := rfl
      -- Edge 0 → 1 has length 1 (weight u > 0)
      have h01 : 0 < ((wPathMat M₀ ps) ^ 1) (Sum.inl 0) (Sum.inl 1) := by
        rw [pow_one]; simp [wPathMat, M₀, hu_pos]
      -- Return path 1 → 0 of length L - 1 from m = 0 in paths10
      have h10 : ∃ t : ℕ, 0 < ((wPathMat M₀ ps) ^ t) (Sum.inl 1) (Sum.inl 0) := by
        have hm0 : 0 < D0 := by omega
        have hspec := Classical.choose_spec (Classical.choose_spec (hdecomp_gen (L - 1 + 0) (by omega)
          (u⁻¹ * v0c 0) (by simpa [show L - 1 + 0 = L + 0 - 1 by omega] using (hv0_u_mem 0 hm0).1)
          (hv0_u_mem 0 hm0).2))
        let w0 : WPath 2 :=
          { src := 1, tgt := 0, len := L - 1 + 0, hlen := by omega,
            wts := Classical.choose (Classical.choose_spec (hdecomp_gen (L - 1 + 0) (by omega)
              (u⁻¹ * v0c 0) (by simpa [show L - 1 + 0 = L + 0 - 1 by omega] using (hv0_u_mem 0 hm0).1)
              (hv0_u_mem 0 hm0).2)) ⟨0, by omega⟩,
            hwts_pos := fun i => (hspec.2.1 ⟨0, by omega⟩ i).2 }
        have hw0_mem : w0 ∈ pathsAll := by
          simp only [pathsAll, List.mem_append]
          right
          simp only [paths10, List.mem_flatMap, List.mem_range]
          refine ⟨0, hm0, ?_⟩
          simp only [hm0, ↓reduceDIte, mkPaths, List.mem_map, List.mem_finRange, true_and]
          exact ⟨⟨0, by omega⟩, rfl⟩
        rcases List.mem_iff_get.mp hw0_mem with ⟨p, hp⟩
        refine ⟨(ps p).len, ?_⟩
        have hsrc : (ps p).src = 1 := by change (pathsAll.get p).src = 1; rw [hp]
        have htgt : (ps p).tgt = 0 := by change (pathsAll.get p).tgt = 0; rw [hp]
        simpa [hsrc, htgt] using wPathMat_walk_src_tgt hM₀_nn ps p
      rcases h10 with ⟨t10, ht10⟩
      -- Helper: any base vertex i reaches hub=1 and is reached from hub=1
      have hbase_from : ∀ b : Fin 2, ∃ t : ℕ, 0 < ((wPathMat M₀ ps) ^ t) (Sum.inl 1) (Sum.inl b) := by
        intro b; fin_cases b
        · exact ⟨t10, ht10⟩
        · exact ⟨0, by rw [pow_zero]; simp [Matrix.one_apply]⟩
      have hbase_to : ∀ b : Fin 2, ∃ t : ℕ, 0 < ((wPathMat M₀ ps) ^ t) (Sum.inl b) (Sum.inl 1) := by
        intro b; fin_cases b
        · exact ⟨1, h01⟩
        · exact ⟨0, by rw [pow_zero]; simp [Matrix.one_apply]⟩
      have hcomp_walk : ∀ {a b c : V} {t₁ t₂ : ℕ},
          0 < ((wPathMat M₀ ps) ^ t₁) a b → 0 < ((wPathMat M₀ ps) ^ t₂) b c →
          0 < ((wPathMat M₀ ps) ^ (t₁ + t₂)) a c := by
        intro a b c t₁ t₂ h1 h2
        rw [pow_add, Matrix.mul_apply]
        exact lt_of_lt_of_le (mul_pos h1 h2)
          (Finset.single_le_sum (fun w _ => mul_nonneg
            (matrix_pow_nonneg_gen _ (wPathMat_nonneg hM₀_nn ps) t₁ a w)
            (matrix_pow_nonneg_gen _ (wPathMat_nonneg hM₀_nn ps) t₂ w c)) (Finset.mem_univ b))
      have hreach_from : ∀ v : Fin D, ∃ t : ℕ, 0 < (A ^ t) hub v := by
        intro v
        cases hv : eV.symm v with
        | inl b =>
          rcases hbase_from b with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          rw [hA_eq, reindex_pow_eq]
          simpa [Matrix.reindex_apply, Matrix.submatrix_apply, hub, hv] using ht
        | inr y =>
          rcases y with ⟨p, a⟩
          rcases hbase_from (ps p).src with ⟨t₁, ht₁⟩
          have ht₂ := wPathMat_walk_aux_from_src hM₀_nn ps p a.val a.isLt
          refine ⟨t₁ + (a.val + 1), ?_⟩
          rw [hA_eq, reindex_pow_eq]
          simpa [Matrix.reindex_apply, Matrix.submatrix_apply, hub, hv] using hcomp_walk ht₁ ht₂
      have hreach_to : ∀ v : Fin D, ∃ t : ℕ, 0 < (A ^ t) v hub := by
        intro v
        cases hv : eV.symm v with
        | inl b =>
          rcases hbase_to b with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          rw [hA_eq, reindex_pow_eq]
          simpa [Matrix.reindex_apply, Matrix.submatrix_apply, hub, hv] using ht
        | inr y =>
          rcases y with ⟨p, a⟩
          have ht₁ := wPathMat_walk_aux_to_tgt hM₀_nn ps p ((ps p).len - 1 - a.val) a
            (by have := a.isLt; omega) (by have := a.isLt; omega)
          rcases hbase_to (ps p).tgt with ⟨t₂, ht₂⟩
          refine ⟨((ps p).len - 1 - a.val) + t₂, ?_⟩
          rw [hA_eq, reindex_pow_eq]
          simpa [Matrix.reindex_apply, Matrix.submatrix_apply, hub, hv] using hcomp_walk ht₁ ht₂
      have hS_d0 : ∀ j : ℕ, 0 < d0.coeff j → 1 ≤ j ∧ 0 < (A ^ j) hub hub := by
        intro j hj_pos
        have hj2 : 2 ≤ j := by
          by_contra hlt
          have : j = 0 ∨ j = 1 := by omega
          rcases this with rfl | rfl <;> linarith [hd0_0, hd0_1]
        have hjD : j ≤ D0 := by
          by_contra hgt
          linarith [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : D0 < j)]
        have h : 2 ≤ j ∧ j ≤ D0 ∧ 0 < d0.coeff j := ⟨hj2, hjD, hj_pos⟩
        have hspec := Classical.choose_spec (Classical.choose_spec (hdecomp_gen j h.1 (d0.coeff j)
          (hd0_mem j h.1 h.2.1) h.2.2))
        let w0 : WPath 2 :=
          { src := 1, tgt := 1, len := j, hlen := h.1,
            wts := Classical.choose (Classical.choose_spec (hdecomp_gen j h.1 (d0.coeff j)
              (hd0_mem j h.1 h.2.1) h.2.2)) ⟨0, by omega⟩,
            hwts_pos := fun i => (hspec.2.1 ⟨0, by omega⟩ i).2 }
        have hw0_mem : w0 ∈ pathsAll := by
          simp only [pathsAll, List.mem_append]
          left; right
          simp only [paths11, List.mem_flatMap, List.mem_range]
          refine ⟨j, by omega, ?_⟩
          simp only [h, ↓reduceDIte, mkPaths, List.mem_map, List.mem_finRange, true_and]
          exact ⟨⟨0, by omega⟩, rfl⟩
        rcases List.mem_iff_get.mp hw0_mem with ⟨p, hp⟩
        refine ⟨by omega, ?_⟩
        rw [hA_eq, reindex_pow_eq]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hub, Equiv.symm_apply_apply]
        have hlen_p : (ps p).len = j := by change (pathsAll.get p).len = j; rw [hp]
        have hsrc_p : (ps p).src = 1 := by change (pathsAll.get p).src = 1; rw [hp]
        have htgt_p : (ps p).tgt = 1 := by change (pathsAll.get p).tgt = 1; rw [hp]
        have hw := wPathMat_walk_src_tgt hM₀_nn ps p
        rw [hlen_p, hsrc_p, htgt_p] at hw
        exact hw
      rcases hS_d0 D0 hd0_top with ⟨hD0_1, hD0_ret⟩
      have hreach_from1 : ∀ v : Fin D, ∃ t : ℕ, 1 ≤ t ∧ 0 < (A ^ t) hub v := by
        intro v
        rcases hreach_from v with ⟨t, ht⟩
        refine ⟨D0 + t, by omega, ?_⟩
        rw [pow_add, Matrix.mul_apply]
        exact lt_of_lt_of_le (mul_pos hD0_ret ht)
          (Finset.single_le_sum (fun w _ => mul_nonneg
            (matrix_pow_nonneg_gen A (fun x y => (hA_R x y).2) D0 hub w)
            (matrix_pow_nonneg_gen A (fun x y => (hA_R x y).2) t w v)) (Finset.mem_univ hub))
      have hreach_to1 : ∀ v : Fin D, ∃ t : ℕ, 1 ≤ t ∧ 0 < (A ^ t) v hub := by
        intro v
        rcases hreach_to v with ⟨t, ht⟩
        refine ⟨t + D0, by omega, ?_⟩
        rw [pow_add, Matrix.mul_apply]
        exact lt_of_lt_of_le (mul_pos ht hD0_ret)
          (Finset.single_le_sum (fun w _ => mul_nonneg
            (matrix_pow_nonneg_gen A (fun x y => (hA_R x y).2) t v w)
            (matrix_pow_nonneg_gen A (fun x y => (hA_R x y).2) D0 w hub)) (Finset.mem_univ hub))
      exact isPrimitive_of_hub hD_pos A (fun i j => (hA_R i j).2) hub
        hreach_to1 hreach_from1 ⟨D0, hD0_1, hD0_ret⟩
        (fun g hg => hd0_prim g fun j hj => by rcases hS_d0 j hj with ⟨hj1, hjp⟩; exact hg j hj1 hjp)
    exact ⟨D, A, hA_R, hA_prim, hspec_A⟩

/-! ### C22 — Example 5.3 (Non-principal Dedekind ideal `I = (2, √10)`) -/

private lemma irrational_sqrt_ten : Irrational (Real.sqrt 10) := by
  have h10 : ¬ IsSquare (10 : ℕ) := by
    rintro ⟨k, hk⟩
    have hk4 : k < 4 := by nlinarith
    interval_cases k <;> omega
  exact irrational_sqrt_natCast_iff.mpr h10

private lemma dedekindIdealI_dense : IsDenseNonUnitalSubring dedekindIdealI := by
  intro a b hab
  have hO_ne : zSqrt10 ≠ ⊥ := by
    intro hbot
    have hmem : Real.sqrt 10 ∈ (⊥ : Subring ℝ) := by
      rw [← hbot]; exact Subring.subset_closure (Set.mem_singleton _)
    rcases (mem_bot_iff_exists_int (Real.sqrt 10)).mp hmem with ⟨m, hm⟩
    exact irrational_sqrt_ten ⟨m, by exact_mod_cast hm⟩
  -- Shift by 2*n (n : ℤ) so that a + 2*n > 0
  let n : ℤ := max 0 (⌊-a / 2⌋ + 1)
  have hn_pos : 0 < (a + 2 * (n : ℝ)) / 2 := by
    have h1 : (⌊-a / 2⌋ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (le_max_right 0 (⌊-a / 2⌋ + 1))
    have h2 : -a / 2 < (⌊-a / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (-a / 2)
    linarith
  rcases lemma_2_1_dense_proved zSqrt10 hO_ne ((a + 2 * (n : ℝ)) / 2) ((b + 2 * (n : ℝ)) / 2)
      hn_pos (by linarith) with ⟨y, hyO, hya, hyb⟩
  have h2y_mem : 2 * y - 2 * (n : ℝ) ∈ dedekindIdealI.carrier := by
    let S : Subring ℝ :=
      { carrier := { z : ℝ | ∃ c d : ℤ, z = (c : ℝ) + (d : ℝ) * Real.sqrt 10 }
        zero_mem' := ⟨0, 0, by norm_num⟩
        one_mem' := ⟨1, 0, by norm_num⟩
        add_mem' := by rintro _ _ ⟨c₁, d₁, rfl⟩ ⟨c₂, d₂, rfl⟩; exact ⟨c₁ + c₂, d₁ + d₂, by push_cast; ring⟩
        neg_mem' := by rintro _ ⟨c, d, rfl⟩; exact ⟨-c, -d, by push_cast; ring⟩
        mul_mem' := by
          rintro _ _ ⟨c₁, d₁, rfl⟩ ⟨c₂, d₂, rfl⟩
          refine ⟨c₁ * c₂ + 10 * d₁ * d₂, c₁ * d₂ + d₁ * c₂, ?_⟩
          have h10 : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
          push_cast; linear_combination ((d₁ : ℝ) * (d₂ : ℝ)) * h10 }
    have hle : zSqrt10 ≤ S := Subring.closure_le.mpr (by
      rintro z rfl; exact ⟨0, 1, by norm_num⟩)
    rcases hle hyO.1 with ⟨c, d, rfl⟩
    exact ⟨c - n, 2 * d, by push_cast; ring⟩
  exact ⟨2 * y - 2 * (n : ℝ), h2y_mem, by linarith, by linarith⟩

private lemma example_5_3_part1 :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      !![2, 16 - 5 * Real.sqrt 10, 2;
         Real.sqrt 10, 0, 0;
         26 - 8 * Real.sqrt 10, 0, 0]
    MatrixOverNonUnitalNonneg dedekindIdealI A ∧
    IsPrimitive A ∧ HasExactPrimitivityExp A 2 ∧
    (charMatRecip A).det = 1 - Polynomial.C 2 * Polynomial.X - Polynomial.C 2 * Polynomial.X ^ 2 := by
  dsimp only
  have h10_sq : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  have h10_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have h16_pos : 0 < 16 - 5 * Real.sqrt 10 := by nlinarith [h10_sq, h10_pos]
  have h26_pos : 0 < 26 - 8 * Real.sqrt 10 := by nlinarith [h10_sq, h10_pos]
  set A : Matrix (Fin 3) (Fin 3) ℝ :=
    !![2, 16 - 5 * Real.sqrt 10, 2;
       Real.sqrt 10, 0, 0;
       26 - 8 * Real.sqrt 10, 0, 0]
  have hA00 : A 0 0 = 2 := rfl
  have hA01 : A 0 1 = 16 - 5 * Real.sqrt 10 := rfl
  have hA02 : A 0 2 = 2 := rfl
  have hA10 : A 1 0 = Real.sqrt 10 := rfl
  have hA11 : A 1 1 = 0 := rfl
  have hA12 : A 1 2 = 0 := rfl
  have hA20 : A 2 0 = 26 - 8 * Real.sqrt 10 := rfl
  have hA21 : A 2 1 = 0 := rfl
  have hA22 : A 2 2 = 0 := rfl
  have hA_R : MatrixOverNonUnitalNonneg dedekindIdealI A := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨⟨1, 0, by simp [A]⟩, by simp [A]⟩
    · exact ⟨⟨8, -5, by simp [A]; ring⟩, by simpa [A] using le_of_lt h16_pos⟩
    · exact ⟨⟨1, 0, by simp [A]⟩, by simp [A]⟩
    · exact ⟨⟨0, 1, by simp [A]⟩, by simp [A]⟩
    · exact ⟨by simpa [A] using dedekindIdealI.zero_mem, by simp [A]⟩
    · exact ⟨by simpa [A] using dedekindIdealI.zero_mem, by simp [A]⟩
    · exact ⟨⟨13, -8, by simp [A]; ring⟩, by simpa [A] using le_of_lt h26_pos⟩
    · exact ⟨by simpa [A] using dedekindIdealI.zero_mem, by simp [A]⟩
    · exact ⟨by simpa [A] using dedekindIdealI.zero_mem, by simp [A]⟩
  have hA2_pos : ∀ i j : Fin 3, 0 < (A ^ 2) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, A, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [h10_sq, h10_pos, h16_pos, h26_pos]
  have hA1_zero : ∃ i j : Fin 3, (A ^ 1) i j = 0 := ⟨1, 1, by simp [A]⟩
  have hdet : (charMatRecip A).det =
      1 - Polynomial.C 2 * Polynomial.X - Polynomial.C 2 * Polynomial.X ^ 2 := by
    dsimp only [charMatRecip]
    rw [Matrix.det_fin_three]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hA00, hA01, hA02, hA10, hA11, hA12, hA20, hA21, hA22]
    simp only [map_zero, mul_zero, zero_sub, sub_zero, zero_mul, add_zero]
    have hcomb : (16 - 5 * Real.sqrt 10) * Real.sqrt 10 + 2 * (26 - 8 * Real.sqrt 10) = 2 := by
      linear_combination (-5 : ℝ) * h10_sq
    have hCcomb : Polynomial.C (16 - 5 * Real.sqrt 10) * Polynomial.C (Real.sqrt 10) +
        Polynomial.C 2 * Polynomial.C (26 - 8 * Real.sqrt 10) = Polynomial.C 2 := by
      rw [← map_mul, ← map_mul, ← map_add, hcomb]
    linear_combination -(Polynomial.X ^ 2) * hCcomb
  exact ⟨hA_R, ⟨by norm_num, fun i j => (hA_R i j).2, 2, by omega, hA2_pos⟩,
    ⟨by omega, hA2_pos, fun _ => hA1_zero⟩, hdet⟩

private def ex53_alpha : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 6
  | 3 => 0
  | 4 => 16
  | n + 5 => 4 * ex53_alpha (n + 3) + 4 * ex53_alpha (n + 2)

private lemma ex53_alpha_nonneg : ∀ n : ℕ, 0 ≤ ex53_alpha n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [ex53_alpha]
    | 1 => simp [ex53_alpha]
    | 2 => simp [ex53_alpha]
    | 3 => simp [ex53_alpha]
    | 4 => simp [ex53_alpha]
    | m + 5 =>
      simp only [ex53_alpha]
      linarith [ih (m + 3) (by omega), ih (m + 2) (by omega)]

private noncomputable def ex53_d0 : Polynomial ℝ :=
  Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X ^ 3

private lemma ex53_d0_coeff (j : ℕ) :
    ex53_d0.coeff j = if j = 2 then 4 else if j = 3 then 4 else 0 := by
  simp only [ex53_d0, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
  by_cases h2 : j = 2
  · subst h2; norm_num
  · by_cases h3 : j = 3
    · subst h3; norm_num
    · simp [h2, h3]

private lemma ex53_d0_natDegree : ex53_d0.natDegree = 3 := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [ex53_d0_coeff n]
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    simp [h2, h3]
  · exact Polynomial.le_natDegree_of_ne_zero (by rw [ex53_d0_coeff 3]; norm_num)

private lemma ex53_d0_IVT : ∃ t₀ ∈ Set.Icc (2 / 5 : ℝ) (1 / 2), ex53_d0.eval t₀ = 1 := by
  have hcont : ContinuousOn (fun t : ℝ => ex53_d0.eval t) (Set.Icc (2 / 5) (1 / 2)) :=
    ex53_d0.continuous.continuousOn
  have hlo : ex53_d0.eval (2 / 5) ≤ 1 := by simp [ex53_d0]; norm_num
  have hhi : 1 ≤ ex53_d0.eval (1 / 2) := by simp [ex53_d0]; norm_num
  exact intermediate_value_Icc (by norm_num) hcont ⟨hlo, hhi⟩

private lemma example_5_3_part2_realize
    (Λ : Fin 4 → ℂ)
    (hq_eq : qPoly Λ = 1 - Polynomial.C 10 * Polynomial.X ^ 2 -
      Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C 8 * Polynomial.X ^ 4)
    (hnz : ∀ j : Fin 4, Λ j ≠ 0)
    (hGraded : GradedCoeffs dedekindIdealI Λ)
    (h2_in_I : (2 : ℝ) ∈ dedekindIdealI.carrier)
    (h2_in_I2 : (2 : ℝ) ∈ ringPow dedekindIdealI 2) :
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverNonUnitalNonneg dedekindIdealI A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ := by
  let d0 : Polynomial ℝ := ex53_d0
  have hd0_c : ∀ j : ℕ, d0.coeff j = if j = 2 then 4 else if j = 3 then 4 else 0 := ex53_d0_coeff
  have hd0_deg : d0.natDegree = 3 := ex53_d0_natDegree
  have hIVT : ∃ t₀ ∈ Set.Icc (2 / 5 : ℝ) (1 / 2), d0.eval t₀ = 1 := ex53_d0_IVT
  rcases hIVT with ⟨t₀, ⟨ht₀_ge, ht₀_le⟩, ht₀_root⟩
  have ht₀_pos : 0 < t₀ := by linarith
  have ht₀_lt : t₀ < 1 / 2 := lt_of_le_of_ne ht₀_le (fun h => by rw [h] at ht₀_root; simp [d0, ex53_d0] at ht₀_root; norm_num at ht₀_root)
  have ht₀_gt : 2 / 5 < t₀ := lt_of_le_of_ne ht₀_ge (fun h => by rw [← h] at ht₀_root; simp [d0, ex53_d0] at ht₀_root; norm_num at ht₀_root)
  let μ : ℝ := t₀⁻¹
  have hμ_pos : 0 < μ := inv_pos.mpr ht₀_pos
  have h1divμ : 1 / μ = t₀ := by simp [μ]
  have hd0_uniq : ∀ z : ℂ, (d0.map Complex.ofRealHom).eval z = 1 → z ≠ ((1 / μ : ℝ) : ℂ) → (1 / μ) < ‖z‖ := by
    intro z hz hne
    rw [h1divμ] at hne ⊢
    have hz_eq : (4 : ℂ) * z ^ 2 + 4 * z ^ 3 = 1 := by simpa [d0, ex53_d0] using hz
    have hnorm_ge : t₀ ≤ ‖z‖ := by
      by_contra hlt
      push Not at hlt
      have h1 : (1 : ℝ) = ‖(4 : ℂ) * z ^ 2 + 4 * z ^ 3‖ := by rw [hz_eq]; simp
      have h2 : ‖(4 : ℂ) * z ^ 2 + 4 * z ^ 3‖ ≤ 4 * ‖z‖ ^ 2 + 4 * ‖z‖ ^ 3 := by
        calc ‖(4 : ℂ) * z ^ 2 + 4 * z ^ 3‖ ≤ ‖(4 : ℂ) * z ^ 2‖ + ‖(4 : ℂ) * z ^ 3‖ := norm_add_le _ _
          _ = 4 * ‖z‖ ^ 2 + 4 * ‖z‖ ^ 3 := by simp [norm_pow]
      have h3 : 4 * ‖z‖ ^ 2 + 4 * ‖z‖ ^ 3 < 4 * t₀ ^ 2 + 4 * t₀ ^ 3 := by
        have hn2 : ‖z‖ ^ 2 < t₀ ^ 2 := by nlinarith [norm_nonneg z]
        have hn3 : ‖z‖ ^ 3 < t₀ ^ 3 := by nlinarith [norm_nonneg z]
        linarith
      have ht0_ev : 4 * t₀ ^ 2 + 4 * t₀ ^ 3 = 1 := by simpa [d0, ex53_d0] using ht₀_root
      linarith
    refine lt_of_le_of_ne hnorm_ge ?_
    intro heq
    have ht0_ev : 4 * t₀ ^ 2 + 4 * t₀ ^ 3 = 1 := by simpa [d0, ex53_d0] using ht₀_root
    have hre : 4 * (z ^ 2).re + 4 * (z ^ 3).re = 1 := by
      have := congrArg Complex.re hz_eq
      simpa using this
    have hre2 : (z ^ 2).re ≤ t₀ ^ 2 := by
      calc (z ^ 2).re ≤ ‖z ^ 2‖ := Complex.re_le_norm _
        _ = ‖z‖ ^ 2 := norm_pow z 2
        _ = t₀ ^ 2 := by rw [← heq]
    have hre3 : (z ^ 3).re ≤ t₀ ^ 3 := by
      calc (z ^ 3).re ≤ ‖z ^ 3‖ := Complex.re_le_norm _
        _ = ‖z‖ ^ 3 := norm_pow z 3
        _ = t₀ ^ 3 := by rw [← heq]
    have hre2_eq : (z ^ 2).re = t₀ ^ 2 := by linarith
    have hre3_eq : (z ^ 3).re = t₀ ^ 3 := by linarith
    have hz2_im : (z ^ 2).im = 0 := by
      have hn : ‖z ^ 2‖ ^ 2 = (z ^ 2).re ^ 2 + (z ^ 2).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hn2 : ‖z ^ 2‖ = t₀ ^ 2 := by rw [norm_pow, ← heq]
      rw [hn2, hre2_eq] at hn
      nlinarith
    have hz3_im : (z ^ 3).im = 0 := by
      have hn : ‖z ^ 3‖ ^ 2 = (z ^ 3).re ^ 2 + (z ^ 3).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hn3 : ‖z ^ 3‖ = t₀ ^ 3 := by rw [norm_pow, ← heq]
      rw [hn3, hre3_eq] at hn
      nlinarith
    have hz2 : z ^ 2 = ((t₀ ^ 2 : ℝ) : ℂ) :=
      Complex.ext (by rw [hre2_eq, Complex.ofReal_re]) (by rw [hz2_im, Complex.ofReal_im])
    have hz3 : z ^ 3 = ((t₀ ^ 3 : ℝ) : ℂ) :=
      Complex.ext (by rw [hre3_eq, Complex.ofReal_re]) (by rw [hz3_im, Complex.ofReal_im])
    have hz_eq_t0 : z = (t₀ : ℂ) := by
      have hmul : z * ((t₀ ^ 2 : ℝ) : ℂ) = (t₀ : ℂ) * ((t₀ ^ 2 : ℝ) : ℂ) := by
        calc z * ((t₀ ^ 2 : ℝ) : ℂ) = z * z ^ 2 := by rw [hz2]
          _ = z ^ 3 := by ring
          _ = ((t₀ ^ 3 : ℝ) : ℂ) := hz3
          _ = (t₀ : ℂ) * ((t₀ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      exact mul_right_cancel₀ (by exact_mod_cast (ne_of_gt (pow_pos ht₀_pos 2))) hmul
    exact hne hz_eq_t0
  have hseries : ((1 - d0.map Complex.ofRealHom : Polynomial ℂ) : PowerSeries ℂ) *
      (1 - PowerSeries.mk (fun n => (ex53_alpha n : ℂ))) = (qPoly Λ : PowerSeries ℂ) := by
    ext n
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe, hq_eq]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      PowerSeries.coeff a ((1 - d0.map Complex.ofRealHom : Polynomial ℂ) : PowerSeries ℂ) *
        PowerSeries.coeff b (1 - PowerSeries.mk (fun j => (ex53_alpha j : ℂ))))]
    have hd0C : ∀ j : ℕ, PowerSeries.coeff j ((1 - d0.map Complex.ofRealHom : Polynomial ℂ) : PowerSeries ℂ) =
        if j = 0 then 1 else if j = 2 then -4 else if j = 3 then -4 else 0 := by
      intro j
      rw [Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_map, hd0_c j]
      by_cases h0 : j = 0
      · subst h0; simp
      · by_cases h2 : j = 2
        · subst h2; simp
        · by_cases h3 : j = 3
          · subst h3; simp
          · simp [h0, h2, h3]
    have hF : ∀ m : ℕ, PowerSeries.coeff m (1 - PowerSeries.mk (fun j => (ex53_alpha j : ℂ))) =
        if m = 0 then 1 else -(ex53_alpha m : ℂ) := by
      intro m; by_cases h0 : m = 0
      · subst h0; simp [ex53_alpha]
      · simp [h0]
    match n with
    | 0 =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hd0C, hF]
      simp [Polynomial.coeff_one]
    | 1 =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hd0C, hF]
      simp [ex53_alpha, Polynomial.coeff_one]
    | 2 =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hd0C, hF]
      simp [ex53_alpha, Polynomial.coeff_one]; norm_num
    | 3 =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hd0C, hF]
      simp [ex53_alpha, Polynomial.coeff_one]
    | 4 =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hd0C, hF]
      simp [ex53_alpha, Polynomial.coeff_one]; norm_num
    | m + 5 =>
      have hsub : ({0, 2, 3} : Finset ℕ) ⊆ Finset.range (m + 6) := by
        intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rw [Finset.mem_range]; omega
      rw [← Finset.sum_subset hsub]
      · simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({2, 3} : Finset ℕ)),
          Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), hd0C, ↓reduceIte, hF]
        simp only [show m + 5 - 0 = m + 5 by omega, show m + 5 - 2 = m + 3 by omega,
          show m + 5 - 3 = m + 2 by omega, show m + 5 ≠ 0 by omega, show m + 3 ≠ 0 by omega,
          show m + 2 ≠ 0 by omega, ↓reduceIte, ex53_alpha, Polynomial.coeff_add, Polynomial.coeff_sub,
          Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow]
        simp only [show m + 5 ≠ 2 by omega, show m + 5 ≠ 3 by omega, show m + 5 ≠ 4 by omega,
          ↓reduceIte]
        push_cast; ring
      · intro a _ ha
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        simp only [hd0C, ha.1, ha.2.1, ha.2.2, ↓reduceIte, zero_mul]
  refine (theorem_4_3_dense_nonunital_realization_proved dedekindIdealI dedekindIdealI_dense Λ
    (by omega) hnz).2 ⟨hGraded, 2, d0, μ, ex53_alpha, h2_in_I, by norm_num, by rw [hd0_deg]; omega,
    by rw [hd0_c 0]; norm_num, by rw [hd0_c 1]; norm_num, by rw [hd0_deg, hd0_c 3]; norm_num,
    ?_, ?_, hμ_pos, by rw [h1divμ]; exact ht₀_root, ?_, hd0_uniq, ?_, rfl, fun n _ => ex53_alpha_nonneg n, hseries⟩
  · intro j hj2 hjD
    rw [hd0_deg] at hjD
    have hj : j = 2 ∨ j = 3 := by omega
    rcases hj with rfl | rfl
    · right; refine ⟨2, ?_, by norm_num, by rw [hd0_c 2]; norm_num⟩
      rw [ringPow_one_eq]; exact h2_in_I
    · right; exact ⟨2, h2_in_I2, by norm_num, by rw [hd0_c 3]; norm_num⟩
  · intro g hg
    have h2 := hg 2 (by rw [hd0_c 2]; norm_num)
    have h3 := hg 3 (by rw [hd0_c 3]; norm_num)
    exact Nat.dvd_sub h3 h2
  · rw [h1divμ]
    have hder : d0.derivative = Polynomial.C 8 * Polynomial.X + Polynomial.C 12 * Polynomial.X ^ 2 := by
      ext n
      rw [Polynomial.coeff_derivative, hd0_c (n + 1)]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
      rcases n with _ | _ | _ | n <;> norm_num
    rw [hder]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    nlinarith [ht₀_pos]
  · refine ⟨1 - 10 * t₀ ^ 2 - 4 * t₀ ^ 3 + 8 * t₀ ^ 4, ?_, ?_⟩
    · have ht0_ev : 4 * t₀ ^ 2 + 4 * t₀ ^ 3 = 1 := by simpa [d0, ex53_d0] using ht₀_root
      nlinarith [ht₀_gt, ht₀_lt]
    · rw [hq_eq, h1divμ]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      push_cast; ring

private lemma example_5_3_part2 :
    let Λ : Fin 4 → ℂ :=
      ![1 + ((Real.sqrt 5 : ℝ) : ℂ), -1 + ((Real.sqrt 3 : ℝ) : ℂ),
        1 - ((Real.sqrt 5 : ℝ) : ℂ), -1 - ((Real.sqrt 3 : ℝ) : ℂ)]
    qPoly Λ = 1 - Polynomial.C 10 * Polynomial.X ^ 2 -
      Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C 8 * Polynomial.X ^ 4 ∧
    powerTrace Λ 1 = 0 ∧
    (∀ n : ℕ, 2 ≤ n → ∃ r : ℝ, 0 < r ∧ powerTrace Λ n = (r : ℂ)) ∧
    (∀ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      (∀ i j : Fin D, A i j ∈ twoZSqrt10Subring.carrier) → ¬ HasNonzeroSpectrum A Λ) ∧
    GradedCoeffs dedekindIdealI Λ ∧
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverNonUnitalNonneg dedekindIdealI A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ := by
  dsimp only
  have h10_sq : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  set Λ : Fin 4 → ℂ :=
    ![1 + ((Real.sqrt 5 : ℝ) : ℂ), -1 + ((Real.sqrt 3 : ℝ) : ℂ),
      1 - ((Real.sqrt 5 : ℝ) : ℂ), -1 - ((Real.sqrt 3 : ℝ) : ℂ)]
  have h5_sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hq_eq : qPoly Λ = 1 - Polynomial.C 10 * Polynomial.X ^ 2 -
      Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C 8 * Polynomial.X ^ 4 := by
    simp only [qPoly, Λ, Fin.prod_univ_four, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have h5C : (Polynomial.C ((Real.sqrt 5 : ℝ) : ℂ) : Polynomial ℂ) ^ 2 = Polynomial.C 5 := by
      rw [← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h3C : (Polynomial.C ((Real.sqrt 3 : ℝ) : ℂ) : Polynomial ℂ) ^ 2 = Polynomial.C 3 := by
      rw [← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_neg, map_one]
    have hfac1 : (1 - (1 + Polynomial.C ((Real.sqrt 5 : ℝ) : ℂ)) * Polynomial.X) *
        (1 - (1 - Polynomial.C ((Real.sqrt 5 : ℝ) : ℂ)) * Polynomial.X) =
        1 - Polynomial.C 2 * Polynomial.X - Polynomial.C 4 * Polynomial.X ^ 2 := by
      have hC5 : (Polynomial.C (5 : ℂ) : Polynomial ℂ) = 5 := map_ofNat Polynomial.C 5
      have hC4 : (Polynomial.C (4 : ℂ) : Polynomial ℂ) = 4 := map_ofNat Polynomial.C 4
      have hC2 : (Polynomial.C (2 : ℂ) : Polynomial ℂ) = 2 := map_ofNat Polynomial.C 2
      rw [hC5] at h5C
      rw [hC2, hC4]; linear_combination -(Polynomial.X ^ 2) * h5C
    have hfac2 : (1 - (-1 + Polynomial.C ((Real.sqrt 3 : ℝ) : ℂ)) * Polynomial.X) *
        (1 - (-1 - Polynomial.C ((Real.sqrt 3 : ℝ) : ℂ)) * Polynomial.X) =
        1 + Polynomial.C 2 * Polynomial.X - Polynomial.C 2 * Polynomial.X ^ 2 := by
      have hC3 : (Polynomial.C (3 : ℂ) : Polynomial ℂ) = 3 := map_ofNat Polynomial.C 3
      have hC2 : (Polynomial.C (2 : ℂ) : Polynomial ℂ) = 2 := map_ofNat Polynomial.C 2
      rw [hC3] at h3C
      rw [hC2]; linear_combination -(Polynomial.X ^ 2) * h3C
    have hreord : (1 - (1 + Polynomial.C ((Real.sqrt 5 : ℝ) : ℂ)) * Polynomial.X) *
        (1 - (-1 + Polynomial.C ((Real.sqrt 3 : ℝ) : ℂ)) * Polynomial.X) *
        (1 - (1 - Polynomial.C ((Real.sqrt 5 : ℝ) : ℂ)) * Polynomial.X) *
        (1 - (-1 - Polynomial.C ((Real.sqrt 3 : ℝ) : ℂ)) * Polynomial.X) =
        ((1 - (1 + Polynomial.C ((Real.sqrt 5 : ℝ) : ℂ)) * Polynomial.X) *
         (1 - (1 - Polynomial.C ((Real.sqrt 5 : ℝ) : ℂ)) * Polynomial.X)) *
        ((1 - (-1 + Polynomial.C ((Real.sqrt 3 : ℝ) : ℂ)) * Polynomial.X) *
         (1 - (-1 - Polynomial.C ((Real.sqrt 3 : ℝ) : ℂ)) * Polynomial.X)) := by ring
    rw [hreord, hfac1, hfac2]
    have hC10 : (Polynomial.C (10 : ℂ) : Polynomial ℂ) =
        Polynomial.C 4 + Polynomial.C 2 + Polynomial.C 2 * Polynomial.C 2 := by
      rw [← map_mul, ← map_add, ← map_add]; norm_num
    have hC4' : (Polynomial.C (4 : ℂ) : Polynomial ℂ) =
        Polynomial.C 4 * Polynomial.C 2 - Polynomial.C 2 * Polynomial.C 2 := by
      rw [← map_mul, ← map_mul, ← map_sub]; norm_num
    have hC8 : (Polynomial.C (8 : ℂ) : Polynomial ℂ) = Polynomial.C 4 * Polynomial.C 2 := by
      rw [← map_mul]; norm_num
    rw [hC10, hC8]; linear_combination (Polynomial.X ^ 3) * hC4'
  have htr1 : powerTrace Λ 1 = 0 := by
    simp [powerTrace, Λ, Fin.sum_univ_four]; ring
  have htr_pos : ∀ n : ℕ, 2 ≤ n → ∃ r : ℝ, 0 < r ∧ powerTrace Λ n = (r : ℂ) := by
    intro n hn
    refine ⟨(1 + Real.sqrt 5) ^ n + (-1 + Real.sqrt 3) ^ n + (1 - Real.sqrt 5) ^ n + (-1 - Real.sqrt 3) ^ n, ?_, ?_⟩
    · have h5_gt : (22 / 10 : ℝ) < Real.sqrt 5 := by nlinarith [h5_sq, h5_pos]
      have h5_lt : Real.sqrt 5 < 23 / 10 := by nlinarith [h5_sq, h5_pos]
      have h3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by nlinarith [h3_sq, h3_pos]
      have h3_lt : Real.sqrt 3 < 18 / 10 := by nlinarith [h3_sq, h3_pos]
      by_cases hn2 : n = 2
      · subst hn2; nlinarith [h5_sq, h3_sq]
      by_cases hn3 : n = 3
      · subst hn3
        have hval : (1 + Real.sqrt 5) ^ 3 + (-1 + Real.sqrt 3) ^ 3 +
            (1 - Real.sqrt 5) ^ 3 + (-1 - Real.sqrt 3) ^ 3 = 12 := by
          linear_combination 6 * h5_sq - 6 * h3_sq
        linarith
      have hn4 : 4 ≤ n := by omega
      have hbound : ∀ m : ℕ, 4 ≤ m → (28 / 10 : ℝ) ^ m + (13 / 10 : ℝ) ^ m < (32 / 10 : ℝ) ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          rw [pow_succ, pow_succ, pow_succ]
          have h1 : 0 < (28 / 10 : ℝ) ^ m := by positivity
          have h2 : 0 < (13 / 10 : ℝ) ^ m := by positivity
          nlinarith
      have h1 : (32 / 10 : ℝ) ^ n ≤ (1 + Real.sqrt 5) ^ n :=
        pow_le_pow_left₀ (by norm_num) (by linarith) n
      have h2 : 0 ≤ (-1 + Real.sqrt 3) ^ n := pow_nonneg (by linarith) n
      have h3 : -((13 / 10 : ℝ) ^ n) ≤ (1 - Real.sqrt 5) ^ n := by
        have ha : |(1 - Real.sqrt 5) ^ n| ≤ (13 / 10 : ℝ) ^ n := by
          rw [abs_pow]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ n
          rw [abs_of_neg (by linarith)]; linarith
        linarith [neg_abs_le ((1 - Real.sqrt 5) ^ n)]
      have h4 : -((28 / 10 : ℝ) ^ n) ≤ (-1 - Real.sqrt 3) ^ n := by
        have ha : |(-1 - Real.sqrt 3) ^ n| ≤ (28 / 10 : ℝ) ^ n := by
          rw [abs_pow]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ n
          rw [abs_of_neg (by linarith)]; linarith
        linarith [neg_abs_le ((-1 - Real.sqrt 3) ^ n)]
      linarith [hbound n hn4]
    · simp only [powerTrace, Λ, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      push_cast; ring
  have hno_twoO : ∀ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      (∀ i j : Fin D, A i j ∈ twoZSqrt10Subring.carrier) → ¬ HasNonzeroSpectrum A Λ := by
    intro D A hA hspec
    have hgrad := proposition_5_1_graded_necessity_proved.1 twoZSqrt10Subring A Λ hA hspec
    rcases hgrad 3 (by omega) (by omega) with ⟨c, hc_mem, hc_eq⟩
    have he3 : elemSymm Λ 3 = (4 : ℂ) := by
      unfold elemSymm
      rw [hq_eq]
      have hcoeff3 : (1 - Polynomial.C (10 : ℂ) * Polynomial.X ^ 2 -
          Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C 8 * Polynomial.X ^ 4).coeff 3 = -4 := by
        simp [Polynomial.coeff_one]
      rw [hcoeff3]; norm_num
    rw [he3] at hc_eq
    have hc4 : c = 4 := Complex.ofReal_injective hc_eq.symm
    rw [hc4] at hc_mem
    have h2O : (2 : ℝ) ∈ zSqrt10 := by
      have : (2 : ℝ) = 1 + 1 := by norm_num
      rw [this]; exact zSqrt10.add_mem zSqrt10.one_mem zSqrt10.one_mem
    have hring3 := ringPow_scaledSubring zSqrt10 2 h2O 3 (by omega)
    change (4 : ℝ) ∈ ringPow (scaledSubring zSqrt10 2 h2O) 3 at hc_mem
    rw [hring3] at hc_mem
    rcases hc_mem with ⟨r, hrO, hr_eq⟩
    let S : Subring ℝ :=
      { carrier := { z : ℝ | ∃ a b : ℤ, z = (a : ℝ) + (b : ℝ) * Real.sqrt 10 }
        zero_mem' := ⟨0, 0, by norm_num⟩
        one_mem' := ⟨1, 0, by norm_num⟩
        add_mem' := by rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩; exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
        neg_mem' := by rintro _ ⟨a, b, rfl⟩; exact ⟨-a, -b, by push_cast; ring⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          refine ⟨a₁ * a₂ + 10 * b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
          push_cast; linear_combination ((b₁ : ℝ) * (b₂ : ℝ)) * h10_sq }
    have hle : zSqrt10 ≤ S := Subring.closure_le.mpr (by rintro z rfl; exact ⟨0, 1, by norm_num⟩)
    rcases hle hrO with ⟨a, b, rfl⟩
    by_cases hb : b = 0
    · subst hb
      have h1 : (4 : ℝ) = 8 * (a : ℝ) := by norm_num at hr_eq; linarith
      have h2 : (4 : ℤ) = 8 * a := by exact_mod_cast h1
      omega
    · have hrat : Real.sqrt 10 = ((4 - 8 * a : ℤ) : ℝ) / ((8 * b : ℤ) : ℝ) := by
        have hbR : ((8 * b : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (8 * b : ℤ) ≠ 0 by omega)
        field_simp [hbR]
        norm_num at hr_eq
        push_cast; linarith
      exact irrational_sqrt_ten ⟨((4 - 8 * a : ℤ) : ℚ) / ((8 * b : ℤ) : ℚ), by
        push_cast at hrat ⊢; exact hrat.symm⟩
  have h2_in_I : (2 : ℝ) ∈ dedekindIdealI.carrier := ⟨1, 0, by norm_num⟩
  have hs10_in_I : Real.sqrt 10 ∈ dedekindIdealI.carrier := ⟨0, 1, by norm_num⟩
  have h2_in_I2 : (2 : ℝ) ∈ ringPow dedekindIdealI 2 := by
    have h10_I2 : (10 : ℝ) ∈ ringPow dedekindIdealI 2 := by
      apply AddSubgroup.subset_closure
      refine ⟨fun _ => Real.sqrt 10, fun _ => hs10_in_I, ?_⟩
      simp
    have h4_I2 : (4 : ℝ) ∈ ringPow dedekindIdealI 2 := by
      apply AddSubgroup.subset_closure
      refine ⟨fun _ => 2, fun _ => h2_in_I, ?_⟩
      norm_num
    have h2_eq : (2 : ℝ) = 10 - (4 + 4) := by norm_num
    rw [h2_eq]
    exact ringPow_sub_mem dedekindIdealI 2 h10_I2 (ringPow_add_mem dedekindIdealI 2 h4_I2 h4_I2)
  have hGraded : GradedCoeffs dedekindIdealI Λ := by
    intro m hm1 hm4
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl
    · refine ⟨0, ringPow_zero_mem _ _, ?_⟩
      unfold elemSymm; rw [hq_eq]; simp [Polynomial.coeff_one]
    · refine ⟨-10, ?_, ?_⟩
      · apply ringPow_neg_mem
        apply AddSubgroup.subset_closure
        exact ⟨fun _ => Real.sqrt 10, fun _ => hs10_in_I, by simp⟩
      · unfold elemSymm; rw [hq_eq]; simp [Polynomial.coeff_one]
    · refine ⟨4, ?_, ?_⟩
      · have h2_I1 : (2 : ℝ) ∈ ringPow dedekindIdealI 1 := by rw [ringPow_one_eq]; exact h2_in_I
        have h4 : (2 : ℝ) * 2 ∈ ringPow dedekindIdealI (1 + 2) := ringPow_mul_mem dedekindIdealI h2_I1 h2_in_I2
        have h4' : (4 : ℝ) = 2 * 2 := by norm_num
        rw [h4']; exact h4
      · unfold elemSymm; rw [hq_eq]; simp [Polynomial.coeff_one]; norm_num
    · refine ⟨8, ?_, ?_⟩
      · have h4 : (2 : ℝ) * 2 ∈ ringPow dedekindIdealI (2 + 2) := ringPow_mul_mem dedekindIdealI h2_in_I2 h2_in_I2
        have h8 : (8 : ℝ) = 2 * 2 + 2 * 2 := by norm_num
        rw [h8]; exact ringPow_add_mem dedekindIdealI 4 h4 h4
      · unfold elemSymm; rw [hq_eq]; simp [Polynomial.coeff_one]; norm_num
  have hex_A : ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverNonUnitalNonneg dedekindIdealI A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ := by
    have hnz : ∀ j : Fin 4, Λ j ≠ 0 := by
      intro j; fin_cases j
      · intro h; have := congrArg Complex.re h; simp [Λ] at this; nlinarith [h5_sq, h5_pos]
      · intro h; have := congrArg Complex.re h; simp [Λ] at this; nlinarith [h3_sq, h3_pos]
      · intro h; have := congrArg Complex.re h; simp [Λ] at this; nlinarith [h5_sq, h5_pos]
      · intro h; have := congrArg Complex.re h; simp [Λ] at this; nlinarith [h3_sq, h3_pos]
    exact example_5_3_part2_realize Λ hq_eq hnz hGraded h2_in_I h2_in_I2
  exact ⟨hq_eq, htr1, htr_pos, hno_twoO, hGraded, hex_A⟩

theorem example_5_3_dedekind_ideal_proved :
    (let A : Matrix (Fin 3) (Fin 3) ℝ :=
       !![2, 16 - 5 * Real.sqrt 10, 2;
          Real.sqrt 10, 0, 0;
          26 - 8 * Real.sqrt 10, 0, 0]
     MatrixOverNonUnitalNonneg dedekindIdealI A ∧
     IsPrimitive A ∧ HasExactPrimitivityExp A 2 ∧
     (charMatRecip A).det = 1 - Polynomial.C 2 * Polynomial.X - Polynomial.C 2 * Polynomial.X ^ 2) ∧
    (let Λ : Fin 4 → ℂ :=
       ![1 + ((Real.sqrt 5 : ℝ) : ℂ), -1 + ((Real.sqrt 3 : ℝ) : ℂ),
         1 - ((Real.sqrt 5 : ℝ) : ℂ), -1 - ((Real.sqrt 3 : ℝ) : ℂ)]
     qPoly Λ = 1 - Polynomial.C 10 * Polynomial.X ^ 2 -
       Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C 8 * Polynomial.X ^ 4 ∧
     powerTrace Λ 1 = 0 ∧
     (∀ n : ℕ, 2 ≤ n → ∃ r : ℝ, 0 < r ∧ powerTrace Λ n = (r : ℂ)) ∧
     (∀ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
       (∀ i j : Fin D, A i j ∈ twoZSqrt10Subring.carrier) → ¬ HasNonzeroSpectrum A Λ) ∧
     GradedCoeffs dedekindIdealI Λ ∧
     ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
       MatrixOverNonUnitalNonneg dedekindIdealI A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ) :=
  ⟨example_5_3_part1, example_5_3_part2⟩

end BoyleHandelmanGSC

