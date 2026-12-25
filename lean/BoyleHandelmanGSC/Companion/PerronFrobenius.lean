/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
public import BoyleHandelmanGSC.Defs.Construction
public import BoyleHandelmanGSC.Companion.DenseRing
public import BoyleHandelmanGSC.Companion.CyclePeeling
public import BoyleHandelmanGSC.Companion.Bidiag
public import BoyleHandelmanGSC.Companion.Subdivision
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact

public section

namespace BoyleHandelmanGSC.Companion

open BoyleHandelmanGSC Matrix Polynomial BigOperators

/-! ### Part 1: Reciprocal characteristic matrix & characteristic polynomial bridges -/

lemma eval_det_charMatRecip_real {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (z : ℝ) (hz : z ≠ 0) :
    (charMatRecip A).det.eval z = z ^ D * A.charpoly.eval z⁻¹ := by
  have h1 : (charMatRecip A).det.eval z =
      ((charMatRecip A).map (Polynomial.evalRingHom z)).det := by
    change (Polynomial.evalRingHom z) (charMatRecip A).det = _
    rw [RingHom.map_det]
    rfl
  rw [h1]
  have hmat : (charMatRecip A).map (Polynomial.evalRingHom z) =
      z • (Matrix.scalar (Fin D) z⁻¹ - A) := by
    ext i j
    simp only [charMatRecip, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Polynomial.coe_evalRingHom, smul_eq_mul, Matrix.scalar_apply,
      Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C, mul_sub, mul_inv_cancel₀ hz]
    · simp only [h, ↓reduceIte, zero_sub, Polynomial.eval_neg, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C, mul_neg]
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
  congr 1
  exact (Matrix.eval_charpoly A z⁻¹).symm

lemma eval_det_charMatRecip_complex {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (z : ℂ) (hz : z ≠ 0) :
    ((charMatRecip A).det.map Complex.ofRealHom).eval z =
      z ^ D * (A.map Complex.ofReal).charpoly.eval z⁻¹ := by
  have h1 : ((charMatRecip A).det.map Complex.ofRealHom).eval z =
      (((charMatRecip A).map (Polynomial.mapRingHom Complex.ofRealHom)).map
        (Polynomial.evalRingHom z)).det := by
    change (Polynomial.evalRingHom z) ((Polynomial.mapRingHom Complex.ofRealHom) (charMatRecip A).det) = _
    rw [RingHom.map_det, RingHom.map_det]
    rfl
  rw [h1]
  have hmat : ((charMatRecip A).map (Polynomial.mapRingHom Complex.ofRealHom)).map
      (Polynomial.evalRingHom z) =
      z • (Matrix.scalar (Fin D) z⁻¹ - A.map Complex.ofReal) := by
    ext i j
    simp only [charMatRecip, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom,
      smul_eq_mul, Matrix.scalar_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Complex.ofRealHom_eq_coe,
        mul_sub, mul_inv_cancel₀ hz]
    · simp only [h, ↓reduceIte, zero_sub, Polynomial.map_neg, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_neg, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C, Complex.ofRealHom_eq_coe, mul_neg]
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
  congr 1
  exact (Matrix.eval_charpoly (A.map Complex.ofReal) z⁻¹).symm

lemma det_charMatRecip_coeff_zero {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    (charMatRecip A).det.coeff 0 = 1 := by
  have h : (charMatRecip A).det.eval 0 = 1 := by
    change (Polynomial.evalRingHom (0 : ℝ)) (charMatRecip A).det = 1
    rw [RingHom.map_det]
    have hmat : (Polynomial.evalRingHom (0 : ℝ)).mapMatrix (charMatRecip A) = 1 := by
      ext i j
      simp only [RingHom.mapMatrix_apply, charMatRecip, Matrix.map_apply, Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, Polynomial.coe_evalRingHom, smul_eq_mul]
      by_cases h : i = j <;> simp [h]
    rw [hmat, Matrix.det_one]
  rwa [← Polynomial.coeff_zero_eq_eval_zero] at h

lemma det_charMatRecip_natDegree_le {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    (charMatRecip A).det.natDegree ≤ D := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i : Fin D, ((charMatRecip A) (σ i) i).natDegree
      ≤ ∑ _i : Fin D, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [charMatRecip, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
          smul_eq_mul]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · simp only [Matrix.one_apply]
          split_ifs <;> simp
        · refine (Polynomial.natDegree_mul_le).trans ?_
          simp [Polynomial.natDegree_X, Polynomial.natDegree_C]
    _ = D := by simp

lemma det_charMatRecip_mul_comm {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin b) (Fin a) ℝ) :
    (charMatRecip (A * B)).det = (charMatRecip (B * A)).det := by
  apply Polynomial.funext
  intro z
  by_cases hz : z = 0
  · subst hz
    simp only [← Polynomial.coeff_zero_eq_eval_zero, det_charMatRecip_coeff_zero]
  · rw [eval_det_charMatRecip_real (A * B) z hz, eval_det_charMatRecip_real (B * A) z hz]
    have hcp := Matrix.charpoly_mul_comm' A B
    have hev := congr_arg (Polynomial.eval z⁻¹) hcp
    simp only [Fintype.card_fin, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hev
    have hmul : z ^ (a + b) * ((z⁻¹) ^ b * (A * B).charpoly.eval z⁻¹) =
        z ^ (a + b) * ((z⁻¹) ^ a * (B * A).charpoly.eval z⁻¹) := by rw [hev]
    have hL : z ^ (a + b) * ((z⁻¹) ^ b * (A * B).charpoly.eval z⁻¹) =
        z ^ a * (A * B).charpoly.eval z⁻¹ := by
      rw [pow_add, mul_assoc, ← mul_assoc (z ^ b), ← mul_pow, mul_inv_cancel₀ hz, one_pow, one_mul]
    have hR : z ^ (a + b) * ((z⁻¹) ^ a * (B * A).charpoly.eval z⁻¹) =
        z ^ b * (B * A).charpoly.eval z⁻¹ := by
      rw [pow_add, mul_comm (z ^ a) (z ^ b), mul_assoc, ← mul_assoc (z ^ a), ← mul_pow,
        mul_inv_cancel₀ hz, one_pow, one_mul]
    linarith

lemma qPoly_natDegree_of_ne_zero {k : ℕ} {Λ : Fin k → ℂ} (h_nz : ∀ j : Fin k, Λ j ≠ 0) :
    (qPoly Λ).natDegree = k := by
  unfold qPoly
  rw [Polynomial.natDegree_prod _ _ (fun j _ => by
    intro h0
    have h1 := congr_arg (fun p => p.coeff 0) h0
    simp at h1)]
  calc ∑ j : Fin k, (1 - Polynomial.C (Λ j) * Polynomial.X).natDegree
      = ∑ _j : Fin k, 1 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
        · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
          refine (Polynomial.natDegree_mul_le).trans (by simp)
        · simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
            Polynomial.coeff_X]
          simp [h_nz j]
    _ = k := by simp

lemma eval_qPoly_eq_pow_mul_eval_pPoly {D k : ℕ} (hk : k ≤ D) (Λ : Fin k → ℂ)
    (z : ℂ) (hz : z ≠ 0) :
    (qPoly Λ).eval z = z ^ D * ((Polynomial.X ^ (D - k) * pPoly Λ).eval z⁻¹) := by
  simp only [qPoly, pPoly, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
  have h1 : z ^ D * (z⁻¹) ^ (D - k) = z ^ k := by
    rw [show z ^ D = z ^ (D - k) * z ^ k from by rw [← pow_add, Nat.sub_add_cancel hk]]
    calc z ^ (D - k) * z ^ k * (z⁻¹) ^ (D - k)
        = (z ^ (D - k) * (z⁻¹) ^ (D - k)) * z ^ k := by ring
      _ = z ^ k := by rw [← mul_pow, mul_inv_cancel₀ hz, one_pow, one_mul]
  rw [← mul_assoc, h1]
  have h2 : z ^ k = ∏ _j : Fin k, z := by simp
  rw [h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_sub, mul_inv_cancel₀ hz, mul_comm z (Λ j)]

/-- Fundamental equivalence between `HasNonzeroSpectrum A Λ` and the reciprocal determinant
identity `(charMatRecip A).det = qPoly Λ` when all entries of `Λ` are nonzero. -/
theorem hasNonzeroSpectrum_iff_det_charMatRecip {D k : ℕ}
    (A : Matrix (Fin D) (Fin D) ℝ) (Λ : Fin k → ℂ) (h_nz : ∀ j : Fin k, Λ j ≠ 0) :
    HasNonzeroSpectrum A Λ ↔
      (charMatRecip A).det.map Complex.ofRealHom = qPoly Λ := by
  constructor
  · rintro ⟨_, hk, hcp⟩
    apply Polynomial.funext
    intro z
    by_cases hz : z = 0
    · subst hz
      simp only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
        det_charMatRecip_coeff_zero, map_one]
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [qPoly, Polynomial.eval_prod]
    · rw [eval_det_charMatRecip_complex A z hz, hcp,
        eval_qPoly_eq_pow_mul_eval_pPoly hk Λ z hz]
  · intro hdet
    have hk : k ≤ D := by
      have h1 : (qPoly Λ).natDegree = k := qPoly_natDegree_of_ne_zero h_nz
      have h2 : ((charMatRecip A).det.map Complex.ofRealHom).natDegree ≤ D :=
        Polynomial.natDegree_map_le.trans (det_charMatRecip_natDegree_le A)
      rw [hdet, h1] at h2
      exact h2
    refine ⟨h_nz, hk, ?_⟩
    have heq_nz : ∀ w : ℂ, w ≠ 0 →
        (A.map Complex.ofReal).charpoly.eval w = (Polynomial.X ^ (D - k) * pPoly Λ).eval w := by
      intro w hw
      have hw' : w⁻¹ ≠ 0 := inv_ne_zero hw
      have h1 := eval_det_charMatRecip_complex A w⁻¹ hw'
      rw [hdet, inv_inv, eval_qPoly_eq_pow_mul_eval_pPoly hk Λ w⁻¹ hw', inv_inv] at h1
      exact mul_left_cancel₀ (pow_ne_zero D hw') h1.symm
    set P := (A.map Complex.ofReal).charpoly - Polynomial.X ^ (D - k) * pPoly Λ
    have hP0 : P = 0 := by
      by_contra hP
      have hfin : (P.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
      have hinf : (Set.univ \ ({0} : Set ℂ)).Infinite :=
        Set.infinite_univ.sdiff (Set.finite_singleton 0)
      have hsub : (Set.univ \ ({0} : Set ℂ)) ⊆ (P.roots.toFinset : Set ℂ) := by
        intro w hw
        have hw0 : w ≠ 0 := hw.2
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP,
          Polynomial.IsRoot.def, P, Polynomial.eval_sub, heq_nz w hw0, sub_self]
      exact hinf (hfin.subset hsub)
    exact sub_eq_zero.mp hP0

/-- Every real `D × D` matrix has some nonzero spectrum `Λ : Fin k → ℂ` with `k ≤ D`. -/
theorem exists_nonzeroSpectrum_of_matrix {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    ∃ (k : ℕ) (Λ : Fin k → ℂ), HasNonzeroSpectrum A Λ := by
  set M := A.map Complex.ofReal
  have hmonic : M.charpoly.Monic := M.charpoly_monic
  have hsplits : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
  have hprod : M.charpoly = (M.charpoly.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
    hsplits.eq_prod_roots_of_monic hmonic
  let nzRoots : Multiset ℂ := M.charpoly.roots.filter (· ≠ 0)
  let zRoots : Multiset ℂ := M.charpoly.roots.filter (· = 0)
  have hpart : M.charpoly.roots = zRoots + nzRoots := by
    rw [add_comm]
    have h := (Multiset.filter_add_not (fun x : ℂ => x ≠ 0) M.charpoly.roots).symm
    refine h.trans ?_
    congr 1
    simp [zRoots]
  have hcard : Multiset.card M.charpoly.roots = D := by
    rw [hsplits.natDegree_eq_card_roots.symm, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hcard_sum : Multiset.card zRoots + Multiset.card nzRoots = D := by
    rw [← Multiset.card_add, ← hpart, hcard]
  let L : List ℂ := nzRoots.toList
  have hLlen : L.length = Multiset.card nzRoots := Multiset.length_toList nzRoots
  refine ⟨L.length, fun j => L.get j, ?_, ?_, ?_⟩
  · intro j
    have hmem : L.get j ∈ nzRoots := by
      rw [← Multiset.mem_toList]
      exact List.get_mem L j
    exact (Multiset.mem_filter.mp hmem).2
  · omega
  · have hz_prod : (zRoots.map (fun r => Polynomial.X - Polynomial.C r)).prod =
        Polynomial.X ^ (D - L.length) := by
      have hlenz : Multiset.card zRoots = D - L.length := by omega
      have hmap : zRoots.map (fun r => Polynomial.X - Polynomial.C r) =
          Multiset.replicate (Multiset.card zRoots) Polynomial.X := by
        refine Multiset.eq_replicate.mpr ⟨by simp, fun p hp => ?_⟩
        rcases Multiset.mem_map.mp hp with ⟨r, hr, rfl⟩
        have hr0 : r = 0 := (Multiset.mem_filter.mp hr).2
        simp [hr0]
      rw [hmap, Multiset.prod_replicate, hlenz]
    have hnz_prod : (nzRoots.map (fun r => Polynomial.X - Polynomial.C r)).prod =
        pPoly (fun j : Fin L.length => L.get j) := by
      have h1 : (nzRoots.map (fun r => Polynomial.X - Polynomial.C r)).prod =
          (L.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
      rw [h1]
      unfold pPoly
      rw [Fin.prod_univ_def, ← List.ofFn_eq_map]
      congr 1
      refine List.ext_get (by simp) fun i hi1 hi2 => ?_
      simp
    rw [hprod, hpart, Multiset.map_add, Multiset.prod_add, hz_prod, hnz_prod]

/-! ### Part 2: Power-matrix spectrum & power-trace identity -/

private lemma prod_rootsOfUnity_X_sub (n : ℕ) (hn : 1 ≤ n) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
    ∏ r : Fin n, (Polynomial.X - Polynomial.C (ζ ^ (r : ℕ))) = Polynomial.X ^ n - 1 := by
  intro ζ
  have hn0 : n ≠ 0 := by omega
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0
  set P : Polynomial ℂ := ∏ r : Fin n, (Polynomial.X - Polynomial.C (ζ ^ (r : ℕ)))
  set Q : Polynomial ℂ := Polynomial.X ^ n - 1
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
  have hQ_monic : Q.Monic := Polynomial.monic_X_pow_sub_C 1 hn0
  have hP_deg : P.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hQ_deg : Q.natDegree = n := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    · simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_one]
      simp [hn0]
  have hinj : Function.Injective (fun r : Fin n => ζ ^ (r : ℕ)) := by
    intro a b hab
    exact Fin.ext (hprim.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr b.isLt)) hab)
  have hdvd : P ∣ Q := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i _ j _ hij
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hij (hinj h))))
    · intro r _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
  rcases hdvd with ⟨C, hC⟩
  have hC_ne : C ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hC; exact hQ_monic.ne_zero hC
  have hC_deg : C.natDegree = 0 := by
    have hdeg := congr_arg Polynomial.natDegree hC
    rw [hQ_deg, Polynomial.natDegree_mul hP_monic.ne_zero hC_ne, hP_deg] at hdeg
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hC_deg] at hC
  have hlc := congr_arg Polynomial.leadingCoeff hC
  rw [hQ_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, one_mul,
    Polynomial.leadingCoeff_C] at hlc
  rw [← hlc, map_one, mul_one] at hC
  exact hC.symm

private lemma prod_rootsOfUnity_sub_X (n : ℕ) (hn : 1 ≤ n) (u : ℂ) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
    ∏ r : Fin n, (Polynomial.C u - Polynomial.C (ζ ^ (r : ℕ)) * Polynomial.X) =
      Polynomial.C (u ^ n) - Polynomial.X ^ n := by
  intro ζ
  have hbase := prod_rootsOfUnity_X_sub n hn
  have hev_base : ∀ w : ℂ, ∏ r : Fin n, (w - ζ ^ (r : ℕ)) = w ^ n - 1 := by
    intro w
    have h := congr_arg (Polynomial.eval w) hbase
    simpa [Polynomial.eval_prod] using h
  set L : Polynomial ℂ := ∏ r : Fin n, (Polynomial.C u - Polynomial.C (ζ ^ (r : ℕ)) * Polynomial.X)
  set R : Polynomial ℂ := Polynomial.C (u ^ n) - Polynomial.X ^ n
  have heq_nz : ∀ t : ℂ, t ≠ 0 → L.eval t = R.eval t := by
    intro t ht
    simp only [L, R, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    have h1 : ∏ r : Fin n, (u - ζ ^ (r : ℕ) * t) =
        t ^ n * ∏ r : Fin n, (u * t⁻¹ - ζ ^ (r : ℕ)) := by
      have ht_prod : t ^ n = ∏ _r : Fin n, t := by simp
      rw [ht_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [mul_sub, ← mul_assoc, mul_comm t u, mul_assoc, mul_inv_cancel₀ ht, mul_one, mul_comm]
    rw [h1, hev_base (u * t⁻¹), mul_sub, mul_one, mul_pow, ← mul_assoc,
      mul_comm (t ^ n) (u ^ n), mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]
  set P := L - R
  have hP0 : P = 0 := by
    by_contra hP
    have hfin : (P.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    have hinf : (Set.univ \ ({0} : Set ℂ)).Infinite :=
      Set.infinite_univ.sdiff (Set.finite_singleton 0)
    have hsub : (Set.univ \ ({0} : Set ℂ)) ⊆ (P.roots.toFinset : Set ℂ) := by
      intro t ht
      have ht0 : t ≠ 0 := ht.2
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP,
        Polynomial.IsRoot.def, P, Polynomial.eval_sub, heq_nz t ht0, sub_self]
    exact hinf (hfin.subset hsub)
  exact sub_eq_zero.mp hP0

/-- For any `n ≥ 1`, if `A` has nonzero spectrum `Λ`, then `A ^ n` has nonzero spectrum
`fun j => (Λ j) ^ n`. -/
theorem hasNonzeroSpectrum_pow {D k : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (Λ : Fin k → ℂ)
    (hspec : HasNonzeroSpectrum A Λ) (n : ℕ) (hn : 1 ≤ n) :
    HasNonzeroSpectrum (A ^ n) (fun j => (Λ j) ^ n) := by
  rcases hspec with ⟨h_nz, hk, hcp⟩
  refine ⟨fun j => pow_ne_zero n (h_nz j), hk, ?_⟩
  set M : Matrix (Fin D) (Fin D) ℂ := A.map Complex.ofReal
  have hpow_map : (A ^ n).map Complex.ofReal = M ^ n := by
    change (A ^ n).map Complex.ofRealHom = (A.map Complex.ofRealHom) ^ n
    exact Complex.ofRealHom.mapMatrix.map_pow A n
  rw [hpow_map]
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hζ_ne : ∀ r : Fin n, ζ ^ (r : ℕ) ≠ 0 := fun r =>
    pow_ne_zero _ (Complex.exp_ne_zero _)
  have heval : ∀ u : ℂ, (M ^ n).charpoly.eval (u ^ n) =
      (Polynomial.X ^ (D - k) * pPoly (fun j => (Λ j) ^ n)).eval (u ^ n) := by
    intro u
    rw [Matrix.eval_charpoly]
    have hpoly : ((List.finRange n).map
        (fun r : Fin n => Polynomial.C u - Polynomial.C (ζ ^ (r : ℕ)) * Polynomial.X)).prod =
        Polynomial.C (u ^ n) - Polynomial.X ^ n := by
      have := prod_rootsOfUnity_sub_X n hn u
      dsimp only at this
      rwa [Fin.prod_univ_def] at this
    have haeval := congr_arg (Polynomial.aeval M) hpoly
    rw [map_list_prod, map_sub, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      Algebra.algebraMap_eq_smul_one] at haeval
    have hmat_eq : Matrix.scalar (Fin D) (u ^ n) - M ^ n =
        ((List.finRange n).map (fun r : Fin n =>
          u • (1 : Matrix (Fin D) (Fin D) ℂ) - (ζ ^ (r : ℕ)) • M)).prod := by
      have hsc : Matrix.scalar (Fin D) (u ^ n) = (u ^ n) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
        ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
      rw [hsc, ← haeval, List.map_map]
      congr 1
      refine List.map_congr_left fun r _ => ?_
      simp [Function.comp_apply, Algebra.algebraMap_eq_smul_one, smul_pow]
    rw [hmat_eq]
    have hdet_list : (((List.finRange n).map (fun r : Fin n =>
        u • (1 : Matrix (Fin D) (Fin D) ℂ) - (ζ ^ (r : ℕ)) • M)).prod).det =
        ∏ r : Fin n, (u • (1 : Matrix (Fin D) (Fin D) ℂ) - (ζ ^ (r : ℕ)) • M).det := by
      change Matrix.detMonoidHom (((List.finRange n).map _).prod) = _
      rw [map_list_prod, List.map_map, Fin.prod_univ_def]
      rfl
    rw [hdet_list]
    have hterm : ∀ r : Fin n,
        (u • (1 : Matrix (Fin D) (Fin D) ℂ) - (ζ ^ (r : ℕ)) • M).det =
          u ^ (D - k) * ∏ j : Fin k, (u - ζ ^ (r : ℕ) * Λ j) := by
      intro r
      have hzr := hζ_ne r
      have hfac : u • (1 : Matrix (Fin D) (Fin D) ℂ) - (ζ ^ (r : ℕ)) • M =
          (ζ ^ (r : ℕ)) • (Matrix.scalar (Fin D) (u * (ζ ^ (r : ℕ))⁻¹) - M) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply, smul_eq_mul]
        split_ifs with h
        · rw [mul_sub, ← mul_assoc, mul_comm (ζ ^ (r : ℕ)) u, mul_assoc,
            mul_inv_cancel₀ hzr, mul_one]
        · ring
      rw [hfac, Matrix.det_smul, Fintype.card_fin]
      have hevM : (Matrix.scalar (Fin D) (u * (ζ ^ (r : ℕ))⁻¹) - M).det =
          M.charpoly.eval (u * (ζ ^ (r : ℕ))⁻¹) := (Matrix.eval_charpoly M _).symm
      rw [hevM, hcp]
      simp only [pPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C]
      have hD : (ζ ^ (r : ℕ)) ^ D = (ζ ^ (r : ℕ)) ^ (D - k) * (ζ ^ (r : ℕ)) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      have hcancel : (ζ ^ (r : ℕ)) ^ (D - k) * ((ζ ^ (r : ℕ))⁻¹) ^ (D - k) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hzr, one_pow]
      have hpref : (ζ ^ (r : ℕ)) ^ D * (u * (ζ ^ (r : ℕ))⁻¹) ^ (D - k) =
          u ^ (D - k) * (ζ ^ (r : ℕ)) ^ k := by
        rw [hD, mul_pow]
        calc (ζ ^ (r : ℕ)) ^ (D - k) * (ζ ^ (r : ℕ)) ^ k * (u ^ (D - k) * (ζ ^ (r : ℕ))⁻¹ ^ (D - k))
            = ((ζ ^ (r : ℕ)) ^ (D - k) * (ζ ^ (r : ℕ))⁻¹ ^ (D - k)) * (u ^ (D - k) * (ζ ^ (r : ℕ)) ^ k) := by ring
          _ = u ^ (D - k) * (ζ ^ (r : ℕ)) ^ k := by rw [hcancel, one_mul]
      rw [← mul_assoc, hpref, mul_assoc]
      congr 1
      have hk_prod : (ζ ^ (r : ℕ)) ^ k = ∏ _j : Fin k, (ζ ^ (r : ℕ)) := by simp
      rw [hk_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_sub, ← mul_assoc, mul_comm (ζ ^ (r : ℕ)) u, mul_assoc, mul_inv_cancel₀ hzr, mul_one]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm (D - k) n, pow_mul, Finset.prod_comm]
    simp only [pPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hpoly_ev := congr_arg (Polynomial.eval (Λ j)) (prod_rootsOfUnity_sub_X n hn u)
    simpa [Polynomial.eval_prod] using hpoly_ev
  set P := (M ^ n).charpoly - Polynomial.X ^ (D - k) * pPoly (fun j => (Λ j) ^ n)
  have hP0 : P = 0 := by
    by_contra hP
    have hfin : (P.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    have hinj_nat : Function.Injective (fun m : ℕ => ((m : ℂ) ^ n)) := by
      intro a b hab
      have hnat : a ^ n = b ^ n := by
        have h1 : ((a ^ n : ℕ) : ℂ) = ((b ^ n : ℕ) : ℂ) := by simpa using hab
        exact Nat.cast_injective h1
      exact (Nat.pow_left_inj (by omega : n ≠ 0)).mp hnat
    have hinf : (Set.range (fun m : ℕ => ((m : ℂ) ^ n))).Infinite :=
      Set.infinite_range_of_injective hinj_nat
    have hsub : Set.range (fun m : ℕ => ((m : ℂ) ^ n)) ⊆ (P.roots.toFinset : Set ℂ) := by
      rintro _ ⟨m, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP,
        Polynomial.IsRoot.def, P, Polynomial.eval_sub, heval (m : ℂ), sub_self]
    exact hinf (hfin.subset hsub)
  exact sub_eq_zero.mp hP0

private lemma nextCoeff_X_pow_mul_pPoly {D k : ℕ} (hk : k ≤ D) (μ : Fin k → ℂ) :
    (Polynomial.X ^ (D - k) * pPoly μ).nextCoeff = -∑ j : Fin k, μ j := by
  by_cases hD : D = 0
  · subst hD
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simp [pPoly, Polynomial.nextCoeff]
  · have hmonic_p : (pPoly μ).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
    have hdeg_p : (pPoly μ).natDegree = k := by
      unfold pPoly
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp_rw [Polynomial.natDegree_X_sub_C]
      simp
    have hdeg_tot : (Polynomial.X ^ (D - k) * pPoly μ).natDegree = D := by
      rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hmonic_p.ne_zero,
        Polynomial.natDegree_X_pow, hdeg_p, Nat.sub_add_cancel hk]
    have hmonic_tot : (Polynomial.X ^ (D - k) * pPoly μ).Monic :=
      (Polynomial.monic_X_pow (D - k)).mul hmonic_p
    have hsplits_tot : (Polynomial.X ^ (D - k) * pPoly μ).Splits :=
      (Polynomial.Splits.X_pow (D - k)).mul
        (Polynomial.Splits.prod fun j _ => Polynomial.Splits.X_sub_C (μ j))
    rw [hsplits_tot.nextCoeff_eq_neg_sum_roots_of_monic hmonic_tot]
    congr 1
    rw [Polynomial.roots_mul hmonic_tot.ne_zero, Multiset.sum_add, Polynomial.roots_X_pow]
    simp only [Multiset.sum_nsmul, Multiset.sum_singleton, smul_zero, zero_add]
    unfold pPoly
    rw [Polynomial.roots_prod _ _ hmonic_p.ne_zero]
    simp [Polynomial.roots_X_sub_C, Finset.sum_eq_multiset_sum]

/-- Power-trace identity: if `A` has nonzero spectrum `Λ`, then for every `n ≥ 1`,
`(Matrix.trace (A ^ n) : ℂ) = powerTrace Λ n`. -/
theorem pf_trace_pow_eq_powerTrace {D k : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (Λ : Fin k → ℂ)
    (hspec : HasNonzeroSpectrum A Λ) (n : ℕ) (hn : 1 ≤ n) :
    ((Matrix.trace (A ^ n) : ℝ) : ℂ) = powerTrace Λ n := by
  have hpow := hasNonzeroSpectrum_pow A Λ hspec n hn
  rcases hpow with ⟨_, hk, hcp⟩
  have htr : ((Matrix.trace (A ^ n) : ℝ) : ℂ) = Matrix.trace ((A ^ n).map Complex.ofReal) := by
    simp [Matrix.trace, Matrix.diag]
  rw [htr, Matrix.trace_eq_neg_charpoly_nextCoeff ((A ^ n).map Complex.ofReal),
    hcp, nextCoeff_X_pow_mul_pPoly hk, neg_neg]
  rfl

/-! ### Part 3: Wielandt's Elementary Perron–Frobenius Theorem for Primitive Matrices -/

private lemma exists_pos_in_row_of_isPrimitive {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}
    (hprim : IsPrimitive A) (i : Fin D) : ∃ j : Fin D, 0 < A i j := by
  rcases hprim with ⟨hD, hnonneg, m, hm1, hpos⟩
  by_contra h
  push Not at h
  have hrow0 : ∀ j : Fin D, A i j = 0 := fun j => le_antisymm (h j) (hnonneg i j)
  have hm_eq : m = 1 + (m - 1) := by omega
  have h0 : (A ^ m) i i = 0 := by
    rw [hm_eq, pow_add, pow_one, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ => by rw [hrow0 l, zero_mul]
  linarith [hpos i i]

private lemma mulVec_pos_of_pos_matrix {D : ℕ} {B : Matrix (Fin D) (Fin D) ℝ}
    (hB : ∀ i j : Fin D, 0 < B i j) {x : Fin D → ℝ}
    (hx_nn : ∀ j : Fin D, 0 ≤ x j) (hx_pos : ∃ j : Fin D, 0 < x j) :
    ∀ i : Fin D, 0 < (B.mulVec x) i := by
  rcases hx_pos with ⟨j₀, hj₀⟩
  intro i
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (le_of_lt (hB i j)) (hx_nn j))
    ⟨j₀, Finset.mem_univ j₀, mul_pos (hB i j₀) hj₀⟩

private lemma mulVec_nonneg_of_nonneg {D : ℕ} {B : Matrix (Fin D) (Fin D) ℝ}
    (hB : ∀ i j : Fin D, 0 ≤ B i j) {x : Fin D → ℝ} (hx : ∀ j : Fin D, 0 ≤ x j) :
    ∀ i : Fin D, 0 ≤ (B.mulVec x) i := by
  intro i
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hB i j) (hx j)

private lemma mulVec_pow_comm_mulVec {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (m : ℕ)
    (v : Fin D → ℝ) :
    A.mulVec ((A ^ m).mulVec v) = (A ^ m).mulVec (A.mulVec v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_succ', ← pow_succ]

/-- Complex triangle-inequality equality characterization: if positive weights `a j > 0`
satisfy `‖∑ j, (a j : ℂ) * z j‖ = ∑ j, a j * ‖z j‖`, then all `z j` share a single unit phase. -/
private lemma complex_sum_norm_eq_phase {D : ℕ} {a : Fin D → ℝ} (ha : ∀ j, 0 < a j)
    {z : Fin D → ℂ} (hz_ne : ∃ j, z j ≠ 0)
    (heq : ‖∑ j : Fin D, (a j : ℂ) * z j‖ = ∑ j : Fin D, a j * ‖z j‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ j : Fin D, z j = c * (‖z j‖ : ℂ) := by
  set w : ℂ := ∑ j : Fin D, (a j : ℂ) * z j
  have hw_pos : 0 < ‖w‖ := by
    rw [heq]
    rcases hz_ne with ⟨j₀, hj₀⟩
    exact Finset.sum_pos' (fun j _ => mul_nonneg (le_of_lt (ha j)) (norm_nonneg _))
      ⟨j₀, Finset.mem_univ j₀, mul_pos (ha j₀) (norm_pos_iff.mpr hj₀)⟩
  set c : ℂ := w / (‖w‖ : ℂ)
  have hc_norm : ‖c‖ = 1 := by
    simp only [c, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw_pos,
      div_self (ne_of_gt hw_pos)]
  refine ⟨c, hc_norm, fun j => ?_⟩
  have hcw : (starRingEnd ℂ c * w).re = ‖w‖ := by
    have h1 : starRingEnd ℂ c * w = (‖w‖ : ℂ) := by
      simp only [c, map_div₀, Complex.conj_ofReal]
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hw_pos))]
    rw [h1, Complex.ofReal_re]
  have hsum_re : ∑ j : Fin D, a j * (starRingEnd ℂ c * z j).re = ∑ j : Fin D, a j * ‖z j‖ := by
    rw [← heq, ← hcw]
    simp only [w, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hassoc : starRingEnd ℂ c * ((a j : ℂ) * z j) = (a j : ℂ) * (starRingEnd ℂ c * z j) := by
      ring
    rw [hassoc, Complex.re_ofReal_mul]
  have hle : ∀ i : Fin D, a i * (starRingEnd ℂ c * z i).re ≤ a i * ‖z i‖ := fun i => by
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (ha i))
    calc (starRingEnd ℂ c * z i).re
        ≤ ‖starRingEnd ℂ c * z i‖ := Complex.re_le_norm _
      _ = ‖z i‖ := by rw [norm_mul, Complex.norm_conj, hc_norm, one_mul]
  have heq_i : a j * (starRingEnd ℂ c * z j).re = a j * ‖z j‖ := by
    by_contra hne
    have hlt : a j * (starRingEnd ℂ c * z j).re < a j * ‖z j‖ := lt_of_le_of_ne (hle j) hne
    have hsum_lt : ∑ i : Fin D, a i * (starRingEnd ℂ c * z i).re < ∑ i : Fin D, a i * ‖z i‖ :=
      Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ j, hlt⟩
    linarith
  have hre_eq : (starRingEnd ℂ c * z j).re = ‖z j‖ :=
    mul_left_cancel₀ (ne_of_gt (ha j)) heq_i
  have hnorm_eq : ‖starRingEnd ℂ c * z j‖ = ‖z j‖ := by
    rw [norm_mul, Complex.norm_conj, hc_norm, one_mul]
  have him_zero : (starRingEnd ℂ c * z j).im = 0 := by
    have hsq := Complex.normSq_apply (starRingEnd ℂ c * z j)
    have hns : Complex.normSq (starRingEnd ℂ c * z j) = ‖z j‖ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, hnorm_eq]
    rw [hns, hre_eq] at hsq
    nlinarith
  have hcz : starRingEnd ℂ c * z j = (‖z j‖ : ℂ) := by
    apply Complex.ext
    · simpa using hre_eq
    · simpa using him_zero
  have hcc : c * starRingEnd ℂ c = 1 := by
    rw [Complex.mul_conj', hc_norm]
    norm_num
  calc z j = 1 * z j := (one_mul _).symm
    _ = (c * starRingEnd ℂ c) * z j := by rw [hcc]
    _ = c * (starRingEnd ℂ c * z j) := mul_assoc _ _ _
    _ = c * (‖z j‖ : ℂ) := by rw [hcz]

/-- Wielandt's Perron–Frobenius eigenvector theorem for a primitive real matrix `A`:
produces the positive Perron root `λ₁ > 0`, a strictly positive eigenvector `v > 0`,
strict modulus domination `‖μ‖ < λ₁` for every other eigenvalue `μ ≠ λ₁`, and
1-dimensional eigenspace `ker(A - λ₁ I) = ℂ v`. -/
theorem perron_frobenius_eigenvector {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (hprim : IsPrimitive A) :
    ∃ (lam1 : ℝ) (v : Fin D → ℝ),
      0 < lam1 ∧
      (∀ i : Fin D, 0 < v i) ∧
      A.mulVec v = lam1 • v ∧
      (∀ (μ : ℂ) (z : Fin D → ℂ), z ≠ 0 →
        (A.map Complex.ofReal).mulVec z = μ • z →
        ‖μ‖ ≤ lam1 ∧ (‖μ‖ = lam1 → μ = (lam1 : ℂ))) ∧
      (∀ z : Fin D → ℂ, (A.map Complex.ofReal).mulVec z = (lam1 : ℂ) • z →
        ∃ c : ℂ, z = c • (fun i => (v i : ℂ))) := by
  rcases hprim with ⟨hD, hA_nn, m, hm1, hAm_pos⟩
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  let Δ : Set (Fin D → ℝ) := { x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin D, x i = 1 }
  have hΔ_ne : Δ.Nonempty := by
    refine ⟨fun i => if i = ⟨0, hD⟩ then 1 else 0, fun i => ?_, by simp⟩
    by_cases h : i = ⟨0, hD⟩ <;> simp [h]
  have hΔ_compact : IsCompact Δ := by
    have hsub : Δ ⊆ Set.pi Set.univ (fun _ : Fin D => Set.Icc (0 : ℝ) 1) := by
      intro x hx i _
      refine ⟨hx.1 i, ?_⟩
      calc x i ≤ ∑ j : Fin D, x j :=
            Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
        _ = 1 := hx.2
    have hclosed : IsClosed Δ := by
      have h1 : IsClosed { x : Fin D → ℝ | ∀ i, 0 ≤ x i } := by
        simpa [Set.ofPred_forall] using isClosed_iInter fun i : Fin D =>
          isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed { x : Fin D → ℝ | ∑ i : Fin D, x i = 1 } :=
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      exact h1.inter h2
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  let f : (Fin D → ℝ) → (Fin D → ℝ) := fun x =>
    (∑ j : Fin D, ((A ^ m).mulVec x) j)⁻¹ • ((A ^ m).mulVec x)
  have hf_sum_pos : ∀ x ∈ Δ, 0 < ∑ j : Fin D, ((A ^ m).mulVec x) j := by
    intro x hx
    have hx_pos : ∃ j, 0 < x j := by
      by_contra h
      push Not at h
      have h0 : ∑ j : Fin D, x j = 0 :=
        Finset.sum_eq_zero fun j _ => le_antisymm (h j) (hx.1 j)
      linarith [hx.2]
    have hAmx := mulVec_pos_of_pos_matrix hAm_pos hx.1 hx_pos
    exact Finset.sum_pos (fun j _ => hAmx j) Finset.univ_nonempty
  have hf_pos : ∀ x ∈ Δ, ∀ i : Fin D, 0 < f x i := by
    intro x hx i
    have hx_pos : ∃ j, 0 < x j := by
      by_contra h
      push Not at h
      have h0 : ∑ j : Fin D, x j = 0 :=
        Finset.sum_eq_zero fun j _ => le_antisymm (h j) (hx.1 j)
      linarith [hx.2]
    exact mul_pos (inv_pos.mpr (hf_sum_pos x hx)) (mulVec_pos_of_pos_matrix hAm_pos hx.1 hx_pos i)
  have hf_cont : ContinuousOn f Δ := by
    have hmul : Continuous (fun x : Fin D → ℝ => (A ^ m).mulVec x) := by
      refine continuous_pi fun i => ?_
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
    have hsum : Continuous (fun x : Fin D → ℝ => ∑ j : Fin D, ((A ^ m).mulVec x) j) :=
      continuous_finsetSum _ fun j _ => (continuous_apply j).comp hmul
    exact (hsum.continuousOn.inv₀ (fun x hx => ne_of_gt (hf_sum_pos x hx))).smul hmul.continuousOn
  let K : Set (Fin D → ℝ) := f '' Δ
  have hK_compact : IsCompact K := hΔ_compact.image_of_continuousOn hf_cont
  have hK_ne : K.Nonempty := hΔ_ne.image f
  have hK_pos : ∀ y ∈ K, ∀ i : Fin D, 0 < y i := by
    rintro y ⟨x, hx, rfl⟩ i
    exact hf_pos x hx i
  let ratio : (Fin D → ℝ) → ℝ := fun y =>
    Finset.univ.inf' Finset.univ_nonempty (fun i => (A.mulVec y) i / y i)
  have hratio_cont : ContinuousOn ratio K := by
    have hterm : ∀ i : Fin D, ContinuousOn (fun y : Fin D → ℝ => (A.mulVec y) i / y i) K := by
      intro i
      have hnum : Continuous (fun y : Fin D → ℝ => (A.mulVec y) i) := by
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
      exact hnum.continuousOn.div (continuous_apply i).continuousOn
        (fun y hy => ne_of_gt (hK_pos y hy i))
    have hfin_inf : ∀ (s : Finset (Fin D)) (hs : s.Nonempty),
        ContinuousOn (fun y => s.inf' hs (fun i => (A.mulVec y) i / y i)) K := by
      intro s
      refine Finset.induction_on s (fun hs => (Finset.not_nonempty_empty hs).elim) ?_
      intro a s ha ih hs_ins
      by_cases hs' : s.Nonempty
      · have heq : (fun y => (insert a s).inf' hs_ins (fun i => (A.mulVec y) i / y i)) =
            (fun y => min ((A.mulVec y) a / y a) (s.inf' hs' (fun i => (A.mulVec y) i / y i))) := by
          ext y
          exact Finset.inf'_insert hs' _
        rw [heq]
        exact fun y hy => (hterm a y hy).min (ih hs' y hy)
      · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
        have heq : (fun y => (insert a s).inf' hs_ins (fun i => (A.mulVec y) i / y i)) =
            (fun y => (A.mulVec y) a / y a) := by
          ext y
          subst hs_empty
          simp
        rw [heq]
        exact hterm a
    exact hfin_inf Finset.univ Finset.univ_nonempty
  obtain ⟨v, hvK, hv_max⟩ := hK_compact.exists_isMaxOn hK_ne hratio_cont
  have hv_pos : ∀ i, 0 < v i := hK_pos v hvK
  set lam1 : ℝ := ratio v
  have hdom : ∀ (x : Fin D → ℝ) (t : ℝ),
      (∀ i, 0 ≤ x i) → (∃ j, 0 < x j) → (∀ i, t * x i ≤ (A.mulVec x) i) →
      t ≤ lam1 ∧ (t = lam1 → A.mulVec x = lam1 • x) := by
    intro x t hx_nn hx_pos hle
    have hx_sum : 0 < ∑ i : Fin D, x i := by
      rcases hx_pos with ⟨j₀, hj₀⟩
      exact Finset.sum_pos' (fun i _ => hx_nn i) ⟨j₀, Finset.mem_univ j₀, hj₀⟩
    let x' : Fin D → ℝ := (∑ i : Fin D, x i)⁻¹ • x
    have hx'_mem : x' ∈ Δ := by
      refine ⟨fun i => mul_nonneg (inv_nonneg.mpr (le_of_lt hx_sum)) (hx_nn i), ?_⟩
      simp only [x', Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        inv_mul_cancel₀ (ne_of_gt hx_sum)]
    let y : Fin D → ℝ := f x'
    have hyK : y ∈ K := ⟨x', hx'_mem, rfl⟩
    have hy_pos : ∀ i, 0 < y i := hK_pos y hyK
    have hAm_le : ∀ i, t * ((A ^ m).mulVec x) i ≤ (A.mulVec ((A ^ m).mulVec x)) i := by
      intro i
      rw [mulVec_pow_comm_mulVec]
      have hdiff : ∀ j, 0 ≤ (A.mulVec x) j - t * x j := fun j => sub_nonneg.mpr (hle j)
      have hnonneg_res := mulVec_nonneg_of_nonneg (fun i j => le_of_lt (hAm_pos i j)) hdiff i
      have hlin : ((A ^ m).mulVec (fun j => (A.mulVec x) j - t * x j)) i =
          ((A ^ m).mulVec (A.mulVec x)) i - t * ((A ^ m).mulVec x) i := by
        simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hy_eq : ∃ c : ℝ, 0 < c ∧ y = c • ((A ^ m).mulVec x) := by
      refine ⟨(∑ j : Fin D, ((A ^ m).mulVec x') j)⁻¹ * (∑ i : Fin D, x i)⁻¹,
        mul_pos (inv_pos.mpr (hf_sum_pos x' hx'_mem)) (inv_pos.mpr hx_sum), ?_⟩
      ext i
      simp only [y, f, x', Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rcases hy_eq with ⟨c, hc_pos, hy_c⟩
    have ht_le_y : t ≤ ratio y := by
      rw [Finset.le_inf'_iff]
      intro i _
      rw [le_div_iff₀ (hy_pos i)]
      have h1 := hAm_le i
      rw [hy_c, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      nlinarith
    have ht_le : t ≤ lam1 := ht_le_y.trans (hv_max hyK)
    refine ⟨ht_le, fun ht_eq => ?_⟩
    rw [ht_eq] at hle
    by_contra hne
    have hex : ∃ j, lam1 * x j < (A.mulVec x) j := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      exact le_antisymm (hall i) (hle i)
    have hdiff_nn : ∀ j, 0 ≤ (A.mulVec x) j - lam1 * x j := fun j => sub_nonneg.mpr (hle j)
    have hdiff_pos : ∃ j, 0 < (A.mulVec x) j - lam1 * x j := by
      rcases hex with ⟨j, hj⟩
      exact ⟨j, sub_pos.mpr hj⟩
    have hstrict := mulVec_pos_of_pos_matrix hAm_pos hdiff_nn hdiff_pos
    have hlt_y : lam1 < ratio y := by
      rw [Finset.lt_inf'_iff]
      intro i _
      rw [lt_div_iff₀ (hy_pos i)]
      have hlin : ((A ^ m).mulVec (fun j => (A.mulVec x) j - lam1 * x j)) i =
          ((A ^ m).mulVec (A.mulVec x)) i - lam1 * ((A ^ m).mulVec x) i := by
        simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      have hgt : lam1 * ((A ^ m).mulVec x) i < (A.mulVec ((A ^ m).mulVec x)) i := by
        rw [mulVec_pow_comm_mulVec]
        linarith [hstrict i]
      rw [hy_c, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      nlinarith
    have hmax_y : ratio y ≤ lam1 := hv_max hyK
    linarith
  have hlam1_pos : 0 < lam1 := by
    rw [Finset.lt_inf'_iff]
    intro i _
    refine div_pos ?_ (hv_pos i)
    rcases exists_pos_in_row_of_isPrimitive ⟨hD, hA_nn, m, hm1, hAm_pos⟩ i with ⟨j₀, hj₀⟩
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hA_nn i j) (le_of_lt (hv_pos j)))
      ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (hv_pos j₀)⟩
  have hv_eig : A.mulVec v = lam1 • v := by
    have hle : ∀ i, lam1 * v i ≤ (A.mulVec v) i := fun i => by
      have := Finset.inf'_le (f := fun j => (A.mulVec v) j / v j) (Finset.mem_univ i)
      exact (le_div_iff₀ (hv_pos i)).mp this
    exact (hdom v lam1 (fun i => le_of_lt (hv_pos i)) ⟨⟨0, hD⟩, hv_pos _⟩ hle).2 rfl
  have hmod : ∀ (μ : ℂ) (z : Fin D → ℂ), z ≠ 0 →
      (A.map Complex.ofReal).mulVec z = μ • z →
      ‖μ‖ ≤ lam1 ∧ (‖μ‖ = lam1 → μ = (lam1 : ℂ)) := by
    intro μ z hz_ne heig
    let az : Fin D → ℝ := fun i => ‖z i‖
    have haz_nn : ∀ i, 0 ≤ az i := fun i => norm_nonneg _
    have haz_pos : ∃ j, 0 < az j := by
      have : ∃ j, z j ≠ 0 := by
        by_contra h; push Not at h; exact hz_ne (funext h)
      rcases this with ⟨j, hj⟩
      exact ⟨j, norm_pos_iff.mpr hj⟩
    have hle_az : ∀ i, ‖μ‖ * az i ≤ (A.mulVec az) i := fun i => by
      have hi := congr_fun heig i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply] at hi
      calc ‖μ‖ * az i = ‖μ * z i‖ := (norm_mul _ _).symm
        _ = ‖∑ j : Fin D, (A i j : ℂ) * z j‖ := by rw [hi]
        _ ≤ ∑ j : Fin D, ‖(A i j : ℂ) * z j‖ := norm_sum_le _ _
        _ = (A.mulVec az) i := by
          simp only [Matrix.mulVec, dotProduct, norm_mul, Complex.norm_real, Real.norm_eq_abs, az]
          refine Finset.sum_congr rfl fun j _ => by rw [abs_of_nonneg (hA_nn i j)]
    have hdom_res := hdom az ‖μ‖ haz_nn haz_pos hle_az
    refine ⟨hdom_res.1, fun hnorm_eq => ?_⟩
    have haz_eig : A.mulVec az = lam1 • az := hdom_res.2 hnorm_eq
    have hpow_eig : ∀ r : ℕ, ((A.map Complex.ofReal) ^ r).mulVec z = (μ ^ r) • z := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ]
    have hpow_az : ∀ r : ℕ, (A ^ r).mulVec az = (lam1 ^ r) • az := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, haz_eig, smul_smul, pow_succ]
    have hAm_z : ((A ^ m).map Complex.ofReal).mulVec z = (μ ^ m) • z := by
      have hmap : (A ^ m).map Complex.ofReal = (A.map Complex.ofReal) ^ m := by
        change (A ^ m).map Complex.ofRealHom = (A.map Complex.ofRealHom) ^ m
        exact Complex.ofRealHom.mapMatrix.map_pow A m
      rw [hmap]
      exact hpow_eig m
    let i0 : Fin D := ⟨0, hD⟩
    have htri_eq : ‖∑ j : Fin D, ((A ^ m) i0 j : ℂ) * z j‖ =
        ∑ j : Fin D, (A ^ m) i0 j * ‖z j‖ := by
      have h1 := congr_fun hAm_z i0
      have h2 := congr_fun (hpow_az m) i0
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, norm_mul, norm_pow, hnorm_eq, ← h2]
    have hz_ne_ex : ∃ j, z j ≠ 0 := by
      by_contra h; push Not at h; exact hz_ne (funext h)
    obtain ⟨c, hc_norm, hzc⟩ := complex_sum_norm_eq_phase (fun j => hAm_pos i0 j) hz_ne_ex htri_eq
    have hc_ne : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hc_norm; norm_num at hc_norm
    rcases haz_pos with ⟨j₀, hj₀⟩
    have hj := congr_fun heig j₀
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply] at hj
    have hLHS : ∑ j : Fin D, (A j₀ j : ℂ) * z j = c * ((lam1 * az j₀ : ℝ) : ℂ) := by
      have hsum : ∑ j : Fin D, (A j₀ j : ℂ) * z j =
          c * ∑ j : Fin D, ((A j₀ j * az j : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hzc j, Complex.ofReal_mul]
        ring
      rw [hsum]
      congr 1
      have h2 := congr_fun haz_eig j₀
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
      rw [← h2, Complex.ofReal_sum]
    rw [hLHS, hzc j₀, Complex.ofReal_mul] at hj
    have hj' : c * (az j₀ : ℂ) * (lam1 : ℂ) = c * (az j₀ : ℂ) * μ := by
      calc c * (az j₀ : ℂ) * (lam1 : ℂ) = c * ((lam1 : ℂ) * (az j₀ : ℂ)) := by ring
        _ = μ * (c * (az j₀ : ℂ)) := hj
        _ = c * (az j₀ : ℂ) * μ := by ring
    exact (mul_left_cancel₀ (mul_ne_zero hc_ne (Complex.ofReal_ne_zero.mpr (ne_of_gt hj₀))) hj').symm
  have hgeom_real : ∀ w : Fin D → ℝ, A.mulVec w = lam1 • w → ∃ t : ℝ, w = t • v := by
    intro w hw
    let t : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i => w i / v i)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => w i / v i)
    have hu_nn : ∀ i, 0 ≤ w i - t * v i := fun i => by
      have hle : t ≤ w i / v i := Finset.inf'_le _ (Finset.mem_univ i)
      have := (le_div_iff₀ (hv_pos i)).mp hle
      linarith
    have hu_i0 : w i₀ - t * v i₀ = 0 := by
      have h1 : t = w i₀ / v i₀ := hi₀
      rw [h1, div_mul_cancel₀ _ (ne_of_gt (hv_pos i₀)), sub_self]
    let u : Fin D → ℝ := fun i => w i - t * v i
    have hu_eig : A.mulVec u = lam1 • u := by
      ext i
      have h1 := congr_fun hw i
      have h2 := congr_fun hv_eig i
      simp only [u, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib] at h1 h2 ⊢
      have h3 : ∑ x : Fin D, A i x * (t * v x) = t * ∑ x : Fin D, A i x * v x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [h3, h1, h2]; ring
    have hu_pow : ∀ r : ℕ, (A ^ r).mulVec u = (lam1 ^ r) • u := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hu_eig, smul_smul, pow_succ]
    have h0 : ∑ j : Fin D, (A ^ m) i₀ j * u j = 0 := by
      have h1 := congr_fun (hu_pow m) i₀
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, u] at h1
      rw [h1, hu_i0, mul_zero]
    have hu_zero : ∀ j, u j = 0 := by
      intro j
      have hterm0 : (A ^ m) i₀ j * u j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
          mul_nonneg (le_of_lt (hAm_pos i₀ l)) (hu_nn l))).mp h0 j (Finset.mem_univ j)
      rcases mul_eq_zero.mp hterm0 with hA0 | hu0
      · linarith [hAm_pos i₀ j]
      · exact hu0
    refine ⟨t, funext fun i => ?_⟩
    have := hu_zero i
    simp only [u, Pi.smul_apply, smul_eq_mul] at this ⊢
    linarith
  have hgeom : ∀ z : Fin D → ℂ, (A.map Complex.ofReal).mulVec z = (lam1 : ℂ) • z →
      ∃ c : ℂ, z = c • (fun i => (v i : ℂ)) := by
    intro z hz
    have hre : A.mulVec (fun i => (z i).re) = lam1 • (fun i => (z i).re) := by
      ext i
      have hi := congr_fun hz i
      have hre_hi := congr_arg Complex.re hi
      simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.re_ofReal_mul]
        using hre_hi
    have him : A.mulVec (fun i => (z i).im) = lam1 • (fun i => (z i).im) := by
      ext i
      have hi := congr_fun hz i
      have him_hi := congr_arg Complex.im hi
      simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum, Complex.im_ofReal_mul]
        using him_hi
    obtain ⟨tr, htr⟩ := hgeom_real _ hre
    obtain ⟨ti, hti⟩ := hgeom_real _ him
    refine ⟨⟨tr, ti⟩, funext fun i => ?_⟩
    apply Complex.ext
    · have := congr_fun htr i
      simpa using this
    · have := congr_fun hti i
      simpa using this
  exact ⟨lam1, v, hlam1_pos, hv_pos, hv_eig, hmod, hgeom⟩

/-- Algebraic simplicity and strict spectral domination of the Perron root of a primitive matrix,
proved via an explicit `Q P = I` block-diagonalizing similarity into `ℂ v ⊕ u^⊥`. -/
theorem perron_frobenius_simple {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (hprim : IsPrimitive A) :
    ∃ lam1 : ℝ, 0 < lam1 ∧
      (A.map Complex.ofReal).charpoly.IsRoot (lam1 : ℂ) ∧
      ¬ ((Polynomial.X - Polynomial.C (lam1 : ℂ)) ^ 2 ∣ (A.map Complex.ofReal).charpoly) ∧
      (∀ μ : ℂ, (A.map Complex.ofReal).charpoly.IsRoot μ → μ ≠ (lam1 : ℂ) → ‖μ‖ < lam1) := by
  have hD : 0 < D := hprim.1
  obtain ⟨lam1, v, hlam1_pos, hv_pos, hv_eig, hmod, hgeom⟩ := perron_frobenius_eigenvector A hprim
  have hprimT : IsPrimitive Aᵀ := by
    rcases hprim with ⟨hD', hnn, m, hm1, hpos⟩
    refine ⟨hD', fun i j => hnn j i, m, hm1, fun i j => ?_⟩
    have hTpow : Aᵀ ^ m = (A ^ m)ᵀ := (Matrix.transpose_pow A m).symm
    rw [hTpow, Matrix.transpose_apply]
    exact hpos j i
  obtain ⟨lamT, u, _, hu_pos, hu_eig, _, _⟩ := perron_frobenius_eigenvector Aᵀ hprimT
  have huv_pos : 0 < ∑ i : Fin D, u i * v i :=
    Finset.sum_pos (fun i _ => mul_pos (hu_pos i) (hv_pos i)) ⟨⟨0, hD⟩, Finset.mem_univ _⟩
  have hlamT : lamT = lam1 := by
    have h1 : lamT * ∑ i : Fin D, u i * v i = ∑ i : Fin D, (Aᵀ.mulVec u) i * v i := by
      rw [hu_eig, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
    have h2 : ∑ i : Fin D, (Aᵀ.mulVec u) i * v i = ∑ i : Fin D, u i * (A.mulVec v) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h3 : ∑ i : Fin D, u i * (A.mulVec v) i = lam1 * ∑ i : Fin D, u i * v i := by
      rw [hv_eig, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp; ring
    have heq : lamT * ∑ i : Fin D, u i * v i = lam1 * ∑ i : Fin D, u i * v i := by linarith
    exact mul_right_cancel₀ (ne_of_gt huv_pos) heq
  rw [hlamT] at hu_eig
  have hroot_eig : ∀ μ : ℂ, (A.map Complex.ofReal).charpoly.IsRoot μ ↔
      ∃ z : Fin D → ℂ, z ≠ 0 ∧ (A.map Complex.ofReal).mulVec z = μ • z := by
    intro μ
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
    constructor
    · intro hdet
      obtain ⟨z, hz_ne, hz_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      refine ⟨z, hz_ne, ?_⟩
      have h1 : (Matrix.scalar (Fin D) μ).mulVec z - (A.map Complex.ofReal).mulVec z = 0 := by
        simpa [Matrix.sub_mulVec] using hz_ker
      have h2 : (A.map Complex.ofReal).mulVec z = (Matrix.scalar (Fin D) μ).mulVec z :=
        (sub_eq_zero.mp h1).symm
      simpa [Matrix.scalar_apply, Matrix.mulVec_diagonal] using h2
    · rintro ⟨z, hz_ne, hz_eig⟩
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨z, hz_ne, ?_⟩
      rw [Matrix.sub_mulVec, hz_eig]
      ext i
      simp [Matrix.scalar_apply]
  have hlam1_root : (A.map Complex.ofReal).charpoly.IsRoot (lam1 : ℂ) := by
    rw [hroot_eig]
    refine ⟨fun i => (v i : ℂ), ?_, ?_⟩
    · intro h0
      have := congr_fun h0 ⟨0, hD⟩
      simp only [Pi.zero_apply, Complex.ofReal_eq_zero] at this
      linarith [hv_pos ⟨0, hD⟩]
    · ext i
      have hi := congr_fun hv_eig i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [← Complex.ofReal_mul, ← hi, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => by simp
  have hstrict_dom : ∀ μ : ℂ, (A.map Complex.ofReal).charpoly.IsRoot μ → μ ≠ (lam1 : ℂ) →
      ‖μ‖ < lam1 := by
    intro μ hμ hne
    obtain ⟨z, hz_ne, hz_eig⟩ := (hroot_eig μ).mp hμ
    have ⟨hle, heq⟩ := hmod μ z hz_ne hz_eig
    exact lt_of_le_of_ne hle (fun h => hne (heq h))
  refine ⟨lam1, hlam1_pos, hlam1_root, ?_, hstrict_dom⟩
  set s : ℝ := ∑ i : Fin D, u i * v i
  have hs_ne : s ≠ 0 := ne_of_gt huv_pos
  let i0 : Fin D := ⟨0, hD⟩
  have hu0_ne : u i0 ≠ 0 := ne_of_gt (hu_pos i0)
  let P : Matrix (Fin D) (Fin D) ℝ := fun i j =>
    if j = i0 then v i
    else if i = j then 1
    else if i = i0 then -(u j / u i0)
    else 0
  let Q : Matrix (Fin D) (Fin D) ℝ := fun i j =>
    if i = i0 then u j / s
    else (if i = j then 1 else 0) - (v i / s) * u j
  have huP : ∀ j : Fin D, ∑ l : Fin D, u l * P l j = if j = i0 then s else 0 := by
    intro j
    by_cases hj : j = i0
    · simp only [hj, ↓reduceIte, P, s]
    · simp only [hj, ↓reduceIte, P]
      rw [Finset.sum_eq_add j i0 hj
        (fun l _ hl => by simp [hl.1, hl.2])
        (fun h => absurd (Finset.mem_univ j) h)
        (fun h => absurd (Finset.mem_univ i0) h)]
      simp only [↓reduceIte, mul_one]
      have : i0 ≠ j := Ne.symm hj
      simp only [this, ↓reduceIte]
      field_simp [hu0_ne]
      ring
  have hQP : Q * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i = i0
    · subst hi
      simp only [Q, ↓reduceIte]
      have h1 : ∑ l : Fin D, u l / s * P l j = (∑ l : Fin D, u l * P l j) / s := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [h1, huP j]
      by_cases hj : j = i0
      · simp [hj, div_self hs_ne]
      · simp [hj, Ne.symm hj]
    · simp only [Q, hi, ↓reduceIte, sub_mul, Finset.sum_sub_distrib]
      have hfirst : ∑ l : Fin D, (if i = l then (1 : ℝ) else 0) * P l j = P i j := by
        simp
      have hsecond : ∑ l : Fin D, v i / s * u l * P l j =
          (v i / s) * ∑ l : Fin D, u l * P l j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      rw [hfirst, hsecond, huP j]
      by_cases hj : j = i0
      · subst hj
        simp [P, hi, div_mul_cancel₀ _ hs_ne]
      · simp only [hj, ↓reduceIte, mul_zero, sub_zero, P, hi]
  let M : Matrix (Fin D) (Fin D) ℝ := Q * A * P
  have hM_col0 : ∀ i : Fin D, M i i0 = if i = i0 then lam1 else 0 := by
    intro i
    have hM_eq : M i i0 = ∑ l : Fin D, Q i l * (A * P) l i0 := by
      rw [show M = Q * (A * P) from Matrix.mul_assoc Q A P, Matrix.mul_apply]
    rw [hM_eq]
    have hAP_all : ∀ l, (A * P) l i0 = lam1 * v l := fun l => by
      rw [Matrix.mul_apply]
      have h1 : ∑ x : Fin D, A l x * P x i0 = (A.mulVec v) l := by
        simp [P, Matrix.mulVec, dotProduct]
      rw [h1, hv_eig]; simp
    simp_rw [hAP_all]
    have hfac : ∑ l : Fin D, Q i l * (lam1 * v l) = lam1 * ∑ l : Fin D, Q i l * P l i0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by simp [P]; ring
    rw [hfac, ← Matrix.mul_apply, hQP, Matrix.one_apply]
    split_ifs <;> ring
  have hM_row0 : ∀ j : Fin D, M i0 j = if j = i0 then lam1 else 0 := by
    intro j
    have hQA : ∀ l : Fin D, (Q * A) i0 l = lam1 * (u l / s) := fun l => by
      rw [Matrix.mul_apply]
      have h1 : ∑ x : Fin D, Q i0 x * A x l = (Aᵀ.mulVec u) l / s := by
        simp only [Q, ↓reduceIte, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [h1, hu_eig]
      simp [mul_div_assoc]
    rw [show M = (Q * A) * P from rfl, Matrix.mul_apply]
    simp_rw [hQA]
    have hfac : ∑ l : Fin D, lam1 * (u l / s) * P l j =
        (lam1 / s) * ∑ l : Fin D, u l * P l j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [hfac, huP j]
    by_cases hj : j = i0
    · simp only [hj, ↓reduceIte]; field_simp [hs_ne]
    · simp only [hj, ↓reduceIte, mul_zero]
  have hPQ : P * Q = 1 := mul_eq_one_comm.mp hQP
  have hcp_M : M.charpoly = A.charpoly := by
    have h1 : (Q * (A * P)).charpoly = ((A * P) * Q).charpoly := Matrix.charpoly_mul_comm Q (A * P)
    rw [show M = Q * (A * P) from Matrix.mul_assoc Q A P, h1, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  let D1 : ℕ := D - 1
  let e : Fin 1 ⊕ Fin D1 ≃ Fin D :=
    (finSumFinEquiv.trans (finCongr (by omega : 1 + D1 = D)))
  have he_inl : e (Sum.inl 0) = i0 := by
    ext; simp [e, i0]
  have he_inr_ne : ∀ r : Fin D1, e (Sum.inr r) ≠ i0 := by
    intro r h
    have := congr_arg Fin.val h
    simp [e, i0] at this
  let B : Matrix (Fin D1) (Fin D1) ℝ := fun a b => M (e (Sum.inr a)) (e (Sum.inr b))
  have hM_blocks : M.reindex e.symm e.symm =
      Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) => lam1) 0 0 B := by
    apply Matrix.ext; intro x y
    rcases x with x0 | x1 <;> rcases y with y0 | y1
    · fin_cases x0; fin_cases y0
      change M (e (Sum.inl 0)) (e (Sum.inl 0)) = lam1
      rw [he_inl, hM_row0 i0]
      simp
    · fin_cases x0
      change M (e (Sum.inl 0)) (e (Sum.inr y1)) = 0
      rw [he_inl, hM_row0 (e (Sum.inr y1))]
      simp [he_inr_ne y1]
    · fin_cases y0
      change M (e (Sum.inr x1)) (e (Sum.inl 0)) = 0
      rw [he_inl, hM_col0 (e (Sum.inr x1))]
      simp [he_inr_ne x1]
    · rfl
  have hcp_fac : A.charpoly = (Polynomial.X - Polynomial.C lam1) * B.charpoly := by
    rw [← hcp_M, ← Matrix.charpoly_reindex e.symm M, hM_blocks]
    rw [Matrix.charpoly, Matrix.charmatrix]
    have hcm : Matrix.scalar (Fin 1 ⊕ Fin D1) Polynomial.X -
        Polynomial.C.mapMatrix (Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) => lam1) 0 0 B) =
        Matrix.fromBlocks
          (Matrix.of fun (_ _ : Fin 1) => Polynomial.X - Polynomial.C lam1)
          0 0 (Matrix.charmatrix B) := by
      apply Matrix.ext; intro x y
      rcases x with x0 | x1 <;> rcases y with y0 | y1
      · fin_cases x0; fin_cases y0
        simp [Matrix.scalar_apply, Matrix.fromBlocks_apply₁₁]
      · simp [Matrix.scalar_apply, Matrix.fromBlocks_apply₁₂]
      · simp [Matrix.scalar_apply, Matrix.fromBlocks_apply₂₁]
      · change (if Sum.inr x1 = (Sum.inr y1 : Fin 1 ⊕ Fin D1) then Polynomial.X else 0) -
            Polynomial.C (B x1 y1) =
          (if x1 = y1 then Polynomial.X else 0) - Polynomial.C (B x1 y1)
        simp
    rw [hcm, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one]
    rfl
  intro hdvd2
  have hcp_C : (A.map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (lam1 : ℂ)) * (B.map Complex.ofReal).charpoly := by
    have h1 := congr_arg (Polynomial.map Complex.ofRealHom) hcp_fac
    rw [← Matrix.charpoly_map A Complex.ofRealHom, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      ← Matrix.charpoly_map B Complex.ofRealHom] at h1
    exact h1
  rw [hcp_C, sq] at hdvd2
  have hreg : IsRegular (Polynomial.X - Polynomial.C (lam1 : ℂ)) :=
    (Polynomial.monic_X_sub_C _).isRegular
  have hdvdB : (Polynomial.X - Polynomial.C (lam1 : ℂ)) ∣ (B.map Complex.ofReal).charpoly := by
    rcases hdvd2 with ⟨R, hR⟩
    refine ⟨R, ?_⟩
    have hR' : (Polynomial.X - Polynomial.C (lam1 : ℂ)) * (B.map Complex.ofReal).charpoly =
        (Polynomial.X - Polynomial.C (lam1 : ℂ)) *
          ((Polynomial.X - Polynomial.C (lam1 : ℂ)) * R) := by
      rw [hR]; ring
    exact hreg.left hR'
  have hBroot : (B.map Complex.ofReal).charpoly.IsRoot (lam1 : ℂ) :=
    Polynomial.dvd_iff_isRoot.mp hdvdB
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hBroot
  obtain ⟨y, hy_ne, hy_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hBroot
  have hy_eig : (B.map Complex.ofReal).mulVec y = (lam1 : ℂ) • y := by
    have h1 : (Matrix.scalar (Fin D1) (lam1 : ℂ)).mulVec y - (B.map Complex.ofReal).mulVec y = 0 := by
      simpa [Matrix.sub_mulVec] using hy_ker
    have h2 := (sub_eq_zero.mp h1).symm
    simpa [Matrix.scalar_apply, Matrix.mulVec_diagonal] using h2
  let w : Fin D → ℂ := fun i =>
    match e.symm i with
    | Sum.inl _ => 0
    | Sum.inr r => y r
  have hw_i0 : w i0 = 0 := by
    have h1 : e.symm i0 = Sum.inl 0 := by rw [← he_inl, Equiv.symm_apply_apply]
    simp [w, h1]
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hy_ne
    ext r
    have := congr_fun hw0 (e (Sum.inr r))
    simpa [w, Equiv.symm_apply_apply] using this
  have hw_eig : (M.map Complex.ofReal).mulVec w = (lam1 : ℂ) • w := by
    ext i
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rcases h : e.symm i with x0 | x1
    · have hi : i = i0 := by
        fin_cases x0
        rw [← Equiv.apply_symm_apply e i, h]
        exact he_inl
      subst hi
      rw [hw_i0, mul_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [Matrix.map_apply, hM_row0 j]
      by_cases hj : j = i0
      · subst hj; simp [hw_i0]
      · simp [hj]
    · have hi : i = e (Sum.inr x1) := by rw [← Equiv.apply_symm_apply e i, h]
      rw [show w i = y x1 by simp [w, h]]
      simp_rw [Matrix.map_apply]
      have hsum : ∑ j : Fin D, (M i j : ℂ) * w j =
          ∑ r : Fin D1, (B x1 r : ℂ) * y r := by
        rw [← Equiv.sum_comp e]
        rw [Fintype.sum_sum_type, Fin.sum_univ_one]
        have h0 : (M i (e (Sum.inl 0)) : ℂ) * w (e (Sum.inl 0)) = 0 := by
          rw [he_inl, hw_i0, mul_zero]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp [B, hi, w, Equiv.symm_apply_apply]
      rw [hsum]
      have hx := congr_fun hy_eig x1
      simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using hx
  let z : Fin D → ℂ := (P.map Complex.ofReal).mulVec w
  have hQP_C : Q.map Complex.ofReal * P.map Complex.ofReal = 1 := by
    change Complex.ofRealHom.mapMatrix Q * Complex.ofRealHom.mapMatrix P = 1
    rw [← map_mul, hQP, map_one]
  have hPQ_C : P.map Complex.ofReal * Q.map Complex.ofReal = 1 :=
    mul_eq_one_comm.mp hQP_C
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hw_ne
    calc w = (1 : Matrix (Fin D) (Fin D) ℂ).mulVec w := (Matrix.one_mulVec w).symm
      _ = (Q.map Complex.ofReal).mulVec z := by rw [← hQP_C, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hz0, Matrix.mulVec_zero]
  have hz_eig : (A.map Complex.ofReal).mulVec z = (lam1 : ℂ) • z := by
    have hM_C : M.map Complex.ofReal =
        Q.map Complex.ofReal * A.map Complex.ofReal * P.map Complex.ofReal := by
      change Complex.ofRealHom.mapMatrix (Q * A * P) =
        Complex.ofRealHom.mapMatrix Q * Complex.ofRealHom.mapMatrix A * Complex.ofRealHom.mapMatrix P
      simp only [map_mul]
    have hPA : P.map Complex.ofReal * M.map Complex.ofReal =
        A.map Complex.ofReal * P.map Complex.ofReal := by
      rw [hM_C, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ_C, Matrix.one_mul]
    calc (A.map Complex.ofReal).mulVec z
        = (A.map Complex.ofReal * P.map Complex.ofReal).mulVec w := by
          rw [Matrix.mulVec_mulVec]
      _ = (P.map Complex.ofReal * M.map Complex.ofReal).mulVec w := by rw [hPA]
      _ = (P.map Complex.ofReal).mulVec ((M.map Complex.ofReal).mulVec w) := by
          rw [Matrix.mulVec_mulVec]
      _ = (lam1 : ℂ) • z := by rw [hw_eig, Matrix.mulVec_smul]
  obtain ⟨c, hc⟩ := hgeom z hz_eig
  have hc_ne : c ≠ 0 := by
    intro hc0; rw [hc0, zero_smul] at hc; exact hz_ne hc
  have hQz : ((Q.map Complex.ofReal).mulVec z) i0 = 0 := by
    have h1 : (Q.map Complex.ofReal).mulVec z = w := by
      rw [Matrix.mulVec_mulVec, hQP_C, Matrix.one_mulVec]
    rw [h1, hw_i0]
  have hQcv : ((Q.map Complex.ofReal).mulVec z) i0 = c := by
    rw [hc, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hsum : ((Q.map Complex.ofReal).mulVec (fun i => (v i : ℂ))) i0 = 1 := by
      simp only [Matrix.mulVec, dotProduct]
      simp_rw [Matrix.map_apply]
      have h1 : ∑ x : Fin D, (Q i0 x : ℂ) * (v x : ℂ) =
          (((∑ x : Fin D, u x * v x) / s : ℝ) : ℂ) := by
        simp only [Q, ↓reduceIte, div_eq_mul_inv, Finset.sum_mul, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => by
          rw [← Complex.ofReal_mul]; congr 1; ring
      rw [h1, div_self hs_ne, Complex.ofReal_one]
    rw [hsum, mul_one]
  exact hc_ne (hQcv.symm.trans hQz)

/-- If `A` is primitive and has nonzero spectrum `Λ`, then `Λ` satisfies the Perron condition. -/
theorem satisfiesPerron_of_isPrimitive {D k : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (Λ : Fin k → ℂ) (hprim : IsPrimitive A) (hspec : HasNonzeroSpectrum A Λ) :
    SatisfiesPerron Λ := by
  rcases hspec with ⟨h_nz, hk, hcp⟩
  obtain ⟨lam1, hlam1_pos, hroot, hnot_sq, hstrict⟩ := perron_frobenius_simple A hprim
  have hlam1_ne : (lam1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hlam1_pos)
  have hroot_p : (pPoly Λ).IsRoot (lam1 : ℂ) := by
    rw [Polynomial.IsRoot.def, hcp, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hroot
    rcases mul_eq_zero.mp hroot with h0 | hp
    · exact absurd (eq_zero_of_pow_eq_zero h0) hlam1_ne
    · exact hp
  simp only [Polynomial.IsRoot.def, pPoly, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ,
    true_and] at hroot_p
  obtain ⟨i₀, hi₀⟩ := hroot_p
  have hΛi0 : Λ i₀ = (lam1 : ℂ) := (sub_eq_zero.mp hi₀).symm
  refine ⟨i₀, lam1, hlam1_pos, hΛi0, fun j hj => ?_⟩
  have hj_root : (A.map Complex.ofReal).charpoly.IsRoot (Λ j) := by
    rw [Polynomial.IsRoot.def, hcp, Polynomial.eval_mul, pPoly, Polynomial.eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp))
  have hj_ne : Λ j ≠ (lam1 : ℂ) := by
    intro heq
    apply hnot_sq
    rw [hcp]
    refine dvd_mul_of_dvd_right ?_ _
    unfold pPoly
    have hsub : ({i₀, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
    have hdvd_pair : (∏ l ∈ ({i₀, j} : Finset (Fin k)), (Polynomial.X - Polynomial.C (Λ l))) ∣
        ∏ l : Fin k, (Polynomial.X - Polynomial.C (Λ l)) :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    rw [Finset.prod_pair (Ne.symm hj), hΛi0, heq, ← sq] at hdvd_pair
    exact hdvd_pair
  exact hstrict (Λ j) hj_root hj_ne

/-! ### Part 4: Theorem 1 Necessity & Sufficiency (and spectral-gap positivity helpers) -/

/-- Necessity of the Coefficients condition for any matrix over `R`. -/
theorem satisfiesCoeffs_of_matrixOverR (R : Subring ℝ) {D k : ℕ}
    (A : Matrix (Fin D) (Fin D) ℝ) (Λ : Fin k → ℂ)
    (hA_R : MatrixOverRNonneg R A) (hspec : HasNonzeroSpectrum A Λ) :
    SatisfiesCoeffs R Λ := by
  rcases hspec with ⟨_, hk, hcp⟩
  let A_R : Matrix (Fin D) (Fin D) R := fun i j => ⟨A i j, (hA_R i j).1⟩
  have hmap : A_R.map (Complex.ofRealHom.comp R.subtype) = A.map Complex.ofReal := by
    ext i j; rfl
  have hcp_R : (A_R.charpoly).map (Complex.ofRealHom.comp R.subtype) =
      Polynomial.X ^ (D - k) * pPoly Λ := by
    rw [← Matrix.charpoly_map A_R (Complex.ofRealHom.comp R.subtype), hmap, hcp]
  intro n
  refine ⟨((A_R.charpoly).coeff (n + (D - k)) : ℝ), ((A_R.charpoly).coeff (n + (D - k))).2, ?_⟩
  have hc := congr_arg (fun p => p.coeff (n + (D - k))) hcp_R
  rw [Polynomial.coeff_X_pow_mul] at hc
  simp only [Polynomial.coeff_map, RingHom.comp_apply, Subring.coe_subtype,
    Complex.ofRealHom_eq_coe] at hc
  exact hc.symm

/-- Necessity of the Trace condition for any entrywise nonnegative real matrix. -/
theorem satisfiesTrace_of_nonneg {D k : ℕ}
    (A : Matrix (Fin D) (Fin D) ℝ) (Λ : Fin k → ℂ)
    (hA_nn : ∀ i j : Fin D, 0 ≤ A i j) (hspec : HasNonzeroSpectrum A Λ) :
    SatisfiesTrace Λ := by
  constructor
  · intro n hn
    refine ⟨Matrix.trace (A ^ n), ?_, (pf_trace_pow_eq_powerTrace A Λ hspec n hn).symm⟩
    exact Finset.sum_nonneg fun i _ => subdiv_matrix_pow_nonneg A hA_nn n i i
  · intro n m hn hm ⟨s, hs_pos, hs_eq⟩
    have htr_n : Matrix.trace (A ^ n) = s := by
      have h1 := pf_trace_pow_eq_powerTrace A Λ hspec n hn
      rw [hs_eq] at h1
      exact Complex.ofReal_injective h1
    have hex : ∃ i₀ : Fin D, 0 < (A ^ n) i₀ i₀ := by
      by_contra h
      push Not at h
      have h0 : Matrix.trace (A ^ n) = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (h i) (subdiv_matrix_pow_nonneg A hA_nn n i i)
      linarith
    rcases hex with ⟨i₀, hi₀⟩
    have hdiag_pos : ∀ r : ℕ, 1 ≤ r → 0 < ((A ^ n) ^ r) i₀ i₀ := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ih =>
        by_cases hr0 : r = 0
        · subst hr0; simpa using hi₀
        · have hprev := ih (by omega)
          rw [pow_succ, Matrix.mul_apply]
          exact Finset.sum_pos'
            (fun l _ => mul_nonneg (subdiv_matrix_pow_nonneg (A ^ n) (subdiv_matrix_pow_nonneg A hA_nn n) r i₀ l)
              (subdiv_matrix_pow_nonneg A hA_nn n l i₀))
            ⟨i₀, Finset.mem_univ i₀, mul_pos hprev hi₀⟩
    have hnm_pos : 0 < Matrix.trace (A ^ (n * m)) := by
      rw [pow_mul]
      exact Finset.sum_pos'
        (fun i _ => subdiv_matrix_pow_nonneg (A ^ n) (subdiv_matrix_pow_nonneg A hA_nn n) m i i)
        ⟨i₀, Finset.mem_univ i₀, hdiag_pos m hm⟩
    exact ⟨Matrix.trace (A ^ (n * m)), hnm_pos,
      (pf_trace_pow_eq_powerTrace A Λ hspec (n * m) (Nat.mul_pos hn hm)).symm⟩

/-- Necessity direction of Theorem 1. -/
theorem theorem_1_necessity (R : Subring ℝ) {D k : ℕ}
    (A : Matrix (Fin D) (Fin D) ℝ) (Λ : Fin k → ℂ)
    (hA_R : MatrixOverRNonneg R A) (hprim : IsPrimitive A) (hspec : HasNonzeroSpectrum A Λ) :
    SatisfiesPerron Λ ∧ SatisfiesCoeffs R Λ ∧ SatisfiesTrace Λ :=
  ⟨satisfiesPerron_of_isPrimitive A Λ hprim hspec,
   satisfiesCoeffs_of_matrixOverR R A Λ hA_R hspec,
   satisfiesTrace_of_nonneg A Λ (fun i j => (hA_R i j).2) hspec⟩

/-- For `k ≥ 2` and `Λ` satisfying `SatisfiesBH R Λ`, `0 < secondaryRadius Λ < perronRoot Λ`. -/
lemma secondaryRadius_pos_and_lt_perronRoot (R : Subring ℝ) {k : ℕ} (Λ : Fin k → ℂ)
    (hk : 2 ≤ k) (hBH : SatisfiesBH R Λ) :
    0 < secondaryRadius Λ ∧ secondaryRadius Λ < perronRoot Λ := by
  rcases hBH with ⟨h_nz, ⟨i₀, r, hr_pos, hΛi0, hdom⟩, _, _⟩
  have hpr : perronRoot Λ = r := dense_perronRoot_eq_of_perron hr_pos hΛi0 hdom
  rw [hpr]
  let S : Set ℝ := { x : ℝ | ∃ j : Fin k, ‖Λ j‖ < r ∧ x = ‖Λ j‖ }
  have hS_eq : secondaryRadius Λ = sSup S := by
    unfold secondaryRadius; rw [hpr]
  rw [hS_eq]
  have hex_j1 : ∃ j₁ : Fin k, j₁ ≠ i₀ := by
    by_cases h0 : (⟨0, by omega⟩ : Fin k) = i₀
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have := congr_arg Fin.val (h.trans h0.symm)
      simp at this
    · exact ⟨⟨0, by omega⟩, h0⟩
  rcases hex_j1 with ⟨j₁, hj₁⟩
  have hS_ne : S.Nonempty := ⟨‖Λ j₁‖, j₁, hdom j₁ hj₁, rfl⟩
  have hS_fin : S.Finite := by
    refine (Set.finite_range (fun j : Fin k => ‖Λ j‖)).subset ?_
    rintro x ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩
  have hmem_max : sSup S ∈ S := hS_fin.isClosed.csSup_mem hS_ne hS_fin.bddAbove
  rcases hmem_max with ⟨j_max, hj_lt, hj_eq⟩
  constructor
  · calc (0 : ℝ) < ‖Λ j₁‖ := norm_pos_iff.mpr (h_nz j₁)
      _ ≤ sSup S := le_csSup hS_fin.bddAbove ⟨j₁, hdom j₁ hj₁, rfl⟩
  · rw [hj_eq]; exact hj_lt

/-- Existence of a threshold `N ≥ 10` satisfying the three conditions of Proposition 2.4
for any `k ≥ 2` and `Λ` satisfying `SatisfiesBH R Λ`. -/
lemma exists_N_for_prop24 (R : Subring ℝ) {k : ℕ} (Λ : Fin k → ℂ)
    (hk : 2 ≤ k) (hBH : SatisfiesBH R Λ) :
    ∃ N : ℕ, 10 ≤ N ∧
      Real.sqrt (secondaryRadius Λ / perronRoot Λ) < Real.exp (-(2 : ℝ) / (N : ℝ)) ∧
      (k : ℝ) * (Real.sqrt (secondaryRadius Λ / perronRoot Λ)) ^ (N + 1) /
          (((N + 1 : ℕ) : ℝ) * (1 - Real.sqrt (secondaryRadius Λ / perronRoot Λ))) ≤
          min (Real.log 2) (1 / (400 * (N : ℝ))) ∧
      2 * dickmanC1 *
          ((k : ℝ) * (Real.sqrt (secondaryRadius Λ / perronRoot Λ)) ^ (N + 1) /
            (((N + 1 : ℕ) : ℝ) * (1 - Real.sqrt (secondaryRadius Λ / perronRoot Λ)))) <
          1 / (24 * (N : ℝ)) := by
  have ⟨hρ_pos, hρ_lt⟩ := secondaryRadius_pos_and_lt_perronRoot R Λ hk hBH
  have hlam_pos : 0 < perronRoot Λ := hρ_pos.trans hρ_lt
  set σ : ℝ := Real.sqrt (secondaryRadius Λ / perronRoot Λ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (div_pos hρ_pos hlam_pos)
  have hσ_lt : σ < 1 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1), one_pow]
    exact (div_lt_one hlam_pos).mpr hρ_lt
  have hlog_neg : Real.log σ < 0 := Real.log_neg hσ_pos hσ_lt
  have hC1_pos : 0 < dickmanC1 := by unfold dickmanC1; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M_const : ℝ := (k : ℝ) / (1 - σ)
  have hM_pos : 0 < M_const := div_pos (by exact_mod_cast (by omega : 0 < k)) (sub_pos.mpr hσ_lt)
  set ε : ℝ := min (min (Real.log 2) (1 / 400)) (1 / (48 * dickmanC1)) / (2 * M_const)
  have hε_pos : 0 < ε := by
    refine div_pos (lt_min (lt_min hlog2_pos (by norm_num)) (by positivity)) (by linarith)
  obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one hε_pos hσ_lt
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / (-Real.log σ))
  set N : ℕ := max 10 (max N₁ (N₂ + 1))
  have hN10 : 10 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge_N1 : N₁ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN_gt_N2 : (N₂ : ℝ) < (N : ℝ) := by
    have : N₂ + 1 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
    exact_mod_cast (by omega : N₂ < N)
  have hσ_pow : σ ^ (N + 1) < ε := by
    calc σ ^ (N + 1) ≤ σ ^ N₁ :=
          pow_le_pow_of_le_one (le_of_lt hσ_pos) (le_of_lt hσ_lt) (Nat.le_succ_of_le hN_ge_N1)
      _ < ε := hN₁
  have hδ_le : (k : ℝ) * σ ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - σ)) ≤
      M_const * σ ^ (N + 1) / (N : ℝ) := by
    have hN1_ge : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
    have h1 : (k : ℝ) * σ ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - σ)) =
        M_const * σ ^ (N + 1) / ((N + 1 : ℕ) : ℝ) := by
      simp only [M_const]
      have h1σ : 1 - σ ≠ 0 := ne_of_gt (sub_pos.mpr hσ_lt)
      have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [h1σ, hN1_ne]
    rw [h1]
    exact div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hM_pos) (pow_nonneg (le_of_lt hσ_pos) _))
      hN_pos hN1_ge
  refine ⟨N, hN10, ?_, ?_, ?_⟩
  · rw [← Real.log_lt_iff_lt_exp hσ_pos]
    have h1 : 2 / (-Real.log σ) < (N : ℝ) := hN₂.trans hN_gt_N2
    have h2 : 2 / (N : ℝ) < -Real.log σ := by
      rw [div_lt_iff₀ hN_pos]
      have := (div_lt_iff₀ (neg_pos.mpr hlog_neg)).mp h1
      linarith
    rw [neg_div]
    linarith
  · have hMσ : M_const * σ ^ (N + 1) < min (min (Real.log 2) (1 / 400)) (1 / (48 * dickmanC1)) := by
      calc M_const * σ ^ (N + 1) < M_const * ε := mul_lt_mul_of_pos_left hσ_pow hM_pos
        _ = min (min (Real.log 2) (1 / 400)) (1 / (48 * dickmanC1)) / 2 := by
          simp only [ε]; field_simp [ne_of_gt hM_pos]
        _ < min (min (Real.log 2) (1 / 400)) (1 / (48 * dickmanC1)) :=
          half_lt_self (lt_min (lt_min hlog2_pos (by norm_num)) (by positivity))
    refine le_min ?_ ?_
    · calc (k : ℝ) * σ ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - σ))
          ≤ M_const * σ ^ (N + 1) / (N : ℝ) := hδ_le
        _ ≤ M_const * σ ^ (N + 1) := div_le_self (mul_nonneg (le_of_lt hM_pos)
            (pow_nonneg (le_of_lt hσ_pos) _)) (by exact_mod_cast (by omega : 1 ≤ N))
        _ ≤ Real.log 2 := (le_of_lt hMσ).trans ((min_le_left _ _).trans (min_le_left _ _))
    · calc (k : ℝ) * σ ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - σ))
          ≤ M_const * σ ^ (N + 1) / (N : ℝ) := hδ_le
        _ ≤ (1 / 400) / (N : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hN_pos)
          exact (le_of_lt hMσ).trans ((min_le_left _ _).trans (min_le_right _ _))
        _ = 1 / (400 * (N : ℝ)) := by ring
  · have hMσ : M_const * σ ^ (N + 1) < 1 / (48 * dickmanC1) := by
      calc M_const * σ ^ (N + 1) < M_const * ε := mul_lt_mul_of_pos_left hσ_pow hM_pos
        _ = min (min (Real.log 2) (1 / 400)) (1 / (48 * dickmanC1)) / 2 := by
          simp only [ε]; field_simp [ne_of_gt hM_pos]
        _ < min (min (Real.log 2) (1 / 400)) (1 / (48 * dickmanC1)) :=
          half_lt_self (lt_min (lt_min hlog2_pos (by norm_num)) (by positivity))
        _ ≤ 1 / (48 * dickmanC1) := min_le_right _ _
    calc 2 * dickmanC1 * ((k : ℝ) * σ ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - σ)))
        ≤ 2 * dickmanC1 * (M_const * σ ^ (N + 1) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hδ_le (by positivity)
      _ < 2 * dickmanC1 * ((1 / (48 * dickmanC1)) / (N : ℝ)) := by
          refine mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hMσ hN_pos) (by positivity)
      _ = 1 / (24 * (N : ℝ)) := by field_simp [ne_of_gt hC1_pos, ne_of_gt hN_pos]; ring

/-- Full sufficiency direction of Theorem 1, parametrized on Proposition 2.4 for modular
composition with `Positivity.lean`. -/
theorem theorem_1_sufficiency_of_prop24
    (hProp24 :
      ∀ (R : Subring ℝ) {k : ℕ} (Λ : Fin k → ℂ),
        2 ≤ k → SatisfiesBH R Λ →
        ∀ (qR : Polynomial ℝ), qR.map Complex.ofRealHom = qPoly Λ →
        ∀ (N : ℕ), 10 ≤ N →
        Real.sqrt (secondaryRadius Λ / perronRoot Λ) < Real.exp (-(2 : ℝ) / (N : ℝ)) →
        (k : ℝ) * (Real.sqrt (secondaryRadius Λ / perronRoot Λ)) ^ (N + 1) /
            (((N + 1 : ℕ) : ℝ) * (1 - Real.sqrt (secondaryRadius Λ / perronRoot Λ))) ≤
            min (Real.log 2) (1 / (400 * (N : ℝ))) →
        2 * dickmanC1 *
            ((k : ℝ) * (Real.sqrt (secondaryRadius Λ / perronRoot Λ)) ^ (N + 1) /
              (((N + 1 : ℕ) : ℝ) * (1 - Real.sqrt (secondaryRadius Λ / perronRoot Λ)))) <
            1 / (24 * (N : ℝ)) →
        ∀ (r : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ) (F₀ : PowerSeries ℝ),
        (∀ j : Fin r, 1 ≤ ks j ∧ ks j ≤ N ∧ 0 < (powerTrace Λ (ks j)).re) →
        (∀ j : Fin r, RPos R (ws j) ∧ ws j ≤ (secondaryRadius Λ / 2) ^ (ks j)) →
        F₀ * (cyclePoly ks ws : PowerSeries ℝ) = (qR : PowerSeries ℝ) →
        PowerSeries.coeff 0 F₀ = 1 →
        (∀ n : ℕ, 1 ≤ n → n ≤ N → PowerSeries.coeff n F₀ = 0) →
        (∀ n : ℕ, PowerSeries.coeff n F₀ ∈ R) →
        (∀ m : ℕ, N + 1 ≤ m →
          0 ≤ cyclePowerTrace ks ws m ∧
          cyclePowerTrace ks ws m ≤ (secondaryRadius Λ) ^ m / 4) →
        (∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N → RPos R (-PowerSeries.coeff m F₀)) ∧
        (∀ d0c : ℕ → ℝ,
          (∀ m : ℕ, m < N + 1 ∨ 2 * N < m → d0c m = 0) →
          (∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N →
            RPos R (d0c m) ∧
            (2 / 5 : ℝ) * (-PowerSeries.coeff m F₀) < d0c m ∧
            d0c m < (1 / 2 : ℝ) * (-PowerSeries.coeff m F₀)) →
          let d0 : Polynomial ℝ := ∑ m ∈ Finset.Icc (N + 1) (2 * N),
            Polynomial.C (d0c m) * Polynomial.X ^ m
          Nat.gcd (N + 1) (N + 2) = 1 ∧
          (∃ μ : ℝ,
            secondaryRadius Λ < Real.sqrt (secondaryRadius Λ / perronRoot Λ) * perronRoot Λ ∧
            Real.sqrt (secondaryRadius Λ / perronRoot Λ) * perronRoot Λ <
              Real.exp (-(2 : ℝ) / (N : ℝ)) * perronRoot Λ ∧
            Real.exp (-(2 : ℝ) / (N : ℝ)) * perronRoot Λ < μ ∧
            μ < perronRoot Λ ∧
            d0.eval μ⁻¹ = 1 ∧
            (Polynomial.derivative d0).eval μ⁻¹ ≠ 0 ∧
            (∀ z : ℂ, (1 - d0.map Complex.ofRealHom).eval z = 0 → z ≠ (μ⁻¹ : ℂ) → μ⁻¹ < ‖z‖) ∧
            qR.eval μ⁻¹ < 0 ∧
            (∀ j : Fin r, ws j < μ ^ (ks j))) ∧
          (∃ Gser : PowerSeries ℝ,
            Gser * (cyclePoly ks ws : PowerSeries ℝ) * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) =
              (qR : PowerSeries ℝ) ∧
            PowerSeries.coeff 0 Gser = 1 ∧
            (∀ n : ℕ, 1 ≤ n → n ≤ N → PowerSeries.coeff n Gser = 0) ∧
            (∀ n : ℕ, N + 1 ≤ n → RPos R (-PowerSeries.coeff n Gser)))))
    (R : Subring ℝ) (hR : R ≠ ⊥)
    {k : ℕ} (Λ : Fin k → ℂ) (hk : 1 ≤ k) (h_nz : ∀ j : Fin k, Λ j ≠ 0)
    (hPerron : SatisfiesPerron Λ) (hCoeffs : SatisfiesCoeffs R Λ) (hTrace : SatisfiesTrace Λ) :
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverRNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ := by
  have hBH : SatisfiesBH R Λ := ⟨h_nz, hPerron, hCoeffs, hTrace⟩
  by_cases hk1 : k = 1
  · subst hk1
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
    refine ⟨1, !![r], ?_, ?_, ?_⟩
    · intro i j; fin_cases i; fin_cases j; exact ⟨hrR, hr.le⟩
    · refine ⟨by omega, ?_, ⟨1, le_rfl, ?_⟩⟩
      · intro i j; fin_cases i; fin_cases j; exact hr.le
      · intro i j; fin_cases i; fin_cases j; simp [hr]
    · refine ⟨h_nz, le_rfl, ?_⟩
      have hmap : (!![r] : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofReal = !![(r : ℂ)] := by
        ext i j; fin_cases i; fin_cases j; simp
      rw [hmap, Matrix.charpoly, Matrix.charmatrix, hp]; simp
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨hq0_C, hqR_ex⟩ := (section_1_coeffs_equiv_qPoly_proved R Λ).mp hCoeffs
    choose qc hqc_R hqc_eq using hqR_ex
    let qR : Polynomial ℝ :=
      ∑ n ∈ Finset.range ((qPoly Λ).natDegree + 1), Polynomial.C (qc n) * Polynomial.X ^ n
    have hqR_coeff : ∀ n : ℕ, qR.coeff n = qc n := by
      intro n
      by_cases hn : n < (qPoly Λ).natDegree + 1
      · simp [qR, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hn]
      · have hzero : (qPoly Λ).coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hqc0 : qc n = 0 := by
          have := hqc_eq n
          rw [hzero] at this
          exact Complex.ofReal_injective this.symm
        simp [qR, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hn, hqc0]
    have hqR_map : qR.map Complex.ofRealHom = qPoly Λ := by
      ext n
      rw [Polynomial.coeff_map, hqR_coeff n, Complex.ofRealHom_eq_coe, ← hqc_eq n]
    have hqR_0 : qR.coeff 0 = 1 := by
      have h := congr_arg (fun p => p.coeff 0) hqR_map
      rw [Polynomial.coeff_map, Complex.ofRealHom_eq_coe, hq0_C] at h
      exact Complex.ofReal_injective h
    have hqR_R : ∀ n : ℕ, qR.coeff n ∈ R := fun n => by rw [hqR_coeff n]; exact hqc_R n
    obtain ⟨N, hN10, hc1, hc2, hc3⟩ := exists_N_for_prop24 R Λ hk2 hBH
    obtain ⟨r, ks, ws, F₀, hks, hws, hF₀_mul, hF₀_0, hF₀_van, hF₀_R, h_tr⟩ :=
      lemma_2_2_cycle_peeling_proved R hR Λ hk2 hBH qR hqR_map N (by omega)
    obtain ⟨hb_pos, hd0_prop⟩ :=
      hProp24 R Λ hk2 hBH qR hqR_map N hN10 hc1 hc2 hc3 r ks ws F₀ hks hws hF₀_mul
        hF₀_0 hF₀_van hF₀_R h_tr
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
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        exact hd0_deg_le
      · exact Polynomial.le_natDegree_of_ne_zero (ne_of_gt hd0_top)
    have hd0_R : ∀ m : ℕ, RNonneg R (d0.coeff m) := by
      intro m
      rw [hd0_coeff m]
      by_cases hm : N + 1 ≤ m ∧ m ≤ 2 * N
      · have h := (hd0c_in m hm.1 hm.2).1
        exact ⟨h.1, le_of_lt h.2⟩
      · rw [hd0c_out m (by omega)]
        exact ⟨R.zero_mem, le_refl 0⟩
    have hμ_pos : 0 < μ := by
      have ⟨hρ_pos, _⟩ := secondaryRadius_pos_and_lt_perronRoot R Λ hk2 hBH
      linarith
    have hG_nonneg : ∀ n : ℕ, 1 ≤ n → RNonneg R (-PowerSeries.coeff n Gser) := by
      intro n hn
      by_cases hnN : n ≤ N
      · rw [hG_van n hn hnN, neg_zero]
        exact ⟨R.zero_mem, le_refl 0⟩
      · have h := hG_pos n (by omega)
        exact ⟨h.1, le_of_lt h.2⟩
    obtain ⟨L₀, hL₀_ge, hbidiag⟩ :=
      lemma_2_5_bidiag_proved R qR hqR_0 hqR_R r ks ws
        (fun j => (hks j).1) (fun j => (hws j).1) (2 * N) (by omega) d0
        hd0_0 hd0_deg hd0_R hd0_top μ hμ_pos hd0_root hd0_simple hd0_uniq hq_neg hws_lt
        Gser hG_mul hG_0 hG_nonneg
    set L : ℕ := max L₀ (2 * N + 1)
    have hL_ge : L₀ ≤ L := le_max_left _ _
    obtain ⟨vs, v0, ha_top_pos, hvs_props, hv0_deg, hv0_pos, hv0_zero, _, hdet_IB⟩ :=
      hbidiag L hL_ge
    let a : Polynomial ℝ :=
      ∑ n ∈ Finset.Icc 1 (L - 1), Polynomial.C (-PowerSeries.coeff n Gser) * Polynomial.X ^ n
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
      rw [← hgcd]
      exact Nat.dvd_gcd h1 h2
    have h_max_edge : (max (L - 1) (2 * N) = L - 1 ∧ 0 < a.coeff (L - 1)) ∨
        (max (L - 1) (2 * N) = 2 * N ∧ 0 < v0.coeff (2 * N - 1)) := by
      left
      have hL_big : 2 * N ≤ L - 1 := by omega
      refine ⟨max_eq_left hL_big, ?_⟩
      rw [ha_coeff (L - 1)]
      have hcond : 1 ≤ L - 1 ∧ L - 1 ≤ L - 1 := ⟨by omega, le_rfl⟩
      simp only [hcond, and_self, ↓reduceIte]
      exact ha_top_pos
    obtain ⟨A, hA_R, hA_prim, hA_det, _, _⟩ :=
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
    refine ⟨_, A, hA_R, hA_prim, ?_⟩
    rw [hasNonzeroSpectrum_iff_det_charMatRecip A Λ h_nz, hA_det, hqR_map]

end BoyleHandelmanGSC.Companion
