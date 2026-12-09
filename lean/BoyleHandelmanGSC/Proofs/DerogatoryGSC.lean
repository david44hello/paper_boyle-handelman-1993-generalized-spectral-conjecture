/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
public import BoyleHandelmanGSC.Defs.Construction
public import BoyleHandelmanGSC.Companion.DenseRing
public import BoyleHandelmanGSC.Companion.CyclePeeling
public import BoyleHandelmanGSC.Companion.Dickman
public import BoyleHandelmanGSC.Companion.Positivity
public import BoyleHandelmanGSC.Companion.Subdivision
public import BoyleHandelmanGSC.Companion.PerronFrobenius
public import BoyleHandelmanGSC.Proofs.ShiftEquiv
public import BoyleHandelmanGSC.Proofs.CyclicGSC
public import BoyleHandelmanGSC.Proofs.PoincareMult
public import BoyleHandelmanGSC.Proofs.InductivePeeling
public import BoyleHandelmanGSC.Proofs.InductivePeelingMain
public import BoyleHandelmanGSC.Proofs.DerogatorySNF
public import BoyleHandelmanGSC.Proofs.PolySubdiv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace BoyleHandelmanGSC.Proofs

open BoyleHandelmanGSC

/-!
# Derogatory Generalized Spectral Theorem (`C05` Theorem 2 & `C06` Remark 3.3)

Assembles Steps 1–4 of Theorem 2 (`C05`) and Remark 3.3 (`C06`).
-/

/-! ### Part 1: Subfield, coprimality, and Laurent-cokernel helpers -/

private lemma subfield_toSubring_ne_bot (K : Subfield ℝ) : K.toSubring ≠ ⊥ := by
  intro hbot
  have h2 : (2 : ℝ) ∈ K.toSubring := by
    have : (2 : ℝ) = 1 + 1 := by norm_num
    rw [this]; exact K.toSubring.add_mem K.toSubring.one_mem K.toSubring.one_mem
  have hhalf : (1 / 2 : ℝ) ∈ K.toSubring := by
    change (1 / 2 : ℝ) ∈ K
    rw [one_div]; exact K.inv_mem h2
  rw [hbot] at hhalf
  rcases (Companion.mem_bot_iff_exists_int (1 / 2)).mp hhalf with ⟨n, hn⟩
  have h2nR : ((2 * n : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
  have h2n : (2 * n : ℤ) = 1 := by exact_mod_cast h2nR
  omega

private def subfieldToSubringEquiv (K : Subfield ℝ) : K ≃+* K.toSubring where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private noncomputable def laurentSubfieldToSubring (K : Subfield ℝ) :
    LaurentPolynomial K →+* LaurentPolynomial K.toSubring :=
  AddMonoidAlgebra.mapRingHom ℤ (subfieldToSubringEquiv K).toRingHom

private lemma laurentSubfieldToSubring_T (K : Subfield ℝ) (z : ℤ) :
    laurentSubfieldToSubring K (LaurentPolynomial.T z) = LaurentPolynomial.T z := by
  have h1 : (LaurentPolynomial.T z : LaurentPolynomial K) = AddMonoidAlgebra.single z 1 := by
    simp [LaurentPolynomial.single_eq_C_mul_T]
  have h2 : (LaurentPolynomial.T z : LaurentPolynomial K.toSubring) = AddMonoidAlgebra.single z 1 := by
    simp [LaurentPolynomial.single_eq_C_mul_T]
  rw [h1, laurentSubfieldToSubring, AddMonoidAlgebra.mapRingHom_single, map_one, ← h2]

private lemma laurentSubfieldToSubring_C (K : Subfield ℝ) (x : K) :
    laurentSubfieldToSubring K (LaurentPolynomial.C x) = LaurentPolynomial.C (subfieldToSubringEquiv K x) := by
  have h1 : (LaurentPolynomial.C x : LaurentPolynomial K) = AddMonoidAlgebra.single 0 x := by
    simp [LaurentPolynomial.single_eq_C_mul_T]
  have h2 : (LaurentPolynomial.C (subfieldToSubringEquiv K x) : LaurentPolynomial K.toSubring) =
      AddMonoidAlgebra.single 0 (subfieldToSubringEquiv K x) := by
    simp [LaurentPolynomial.single_eq_C_mul_T]
  rw [h1, laurentSubfieldToSubring, AddMonoidAlgebra.mapRingHom_single]
  exact h2.symm

private lemma isUnit_map_det {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) {M : Matrix (Fin n) (Fin n) R} (hM : IsUnit M.det) :
    IsUnit (M.map f).det := by
  have h : (M.map f).det = f M.det := by
    change (f.mapMatrix M).det = f M.det
    exact (RingHom.map_det f M).symm
  rw [h]; exact hM.map f

private lemma isNonsingularPart_of_isUnit_and_nsSimilar {K : Subfield ℝ} {k D : ℕ}
    {B : Matrix (Fin k) (Fin k) K} {A : Matrix (Fin D) (Fin D) K}
    (hB : IsUnit B.det) (hNS : NonsingularPartsSimilar B A) :
    IsNonsingularPart B A := by
  rcases hNS with ⟨k', B_ns, hB_part, hA_part⟩
  have hSSE : IsStrongShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (B_ns.map (algebraMap K ℝ)) :=
    isNonsingularPart_imp_strongShiftEquiv hB_part
  have hSE : IsShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (B_ns.map (algebraMap K ℝ)) :=
    isStrongShiftEquiv_imp_isShiftEquiv K.toSubring (fun i j => (B i j).2) hSSE
  obtain ⟨hk', hsim'⟩ := isShiftEquiv_nonsingular_imp_similar hB hB_part.1 hSE
  subst hk'
  have hsim : MatrixSimilar B B_ns := by
    simpa using hsim'
  exact isNonsingularPart_of_ns_similar hA_part hsim

private lemma isCoprime_of_no_common_complex_root {K : Subfield ℝ} {f g : Polynomial K}
    (hfg : f ≠ 0 ∨ g ≠ 0)
    (hno : ∀ ζ : ℂ, (f.map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval ζ = 0 →
      (g.map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval ζ ≠ 0) :
    IsCoprime f g := by
  set d : Polynomial K := EuclideanDomain.gcd f g
  have hd_ne : d ≠ 0 := by
    intro hd0
    have hf0 : f = 0 := by
      rcases EuclideanDomain.gcd_dvd_left f g with ⟨q, hq⟩
      rw [show EuclideanDomain.gcd f g = d from rfl, hd0, zero_mul] at hq; exact hq
    have hg0 : g = 0 := by
      rcases EuclideanDomain.gcd_dvd_right f g with ⟨q, hq⟩
      rw [show EuclideanDomain.gcd f g = d from rfl, hd0, zero_mul] at hq; exact hq
    rcases hfg with hf | hg
    · exact hf hf0
    · exact hg hg0
  have hd_deg0 : d.natDegree = 0 := by
    by_contra hne
    have hinj : Function.Injective (Complex.ofRealHom.comp (algebraMap K ℝ)) :=
      Complex.ofReal_injective.comp Subtype.val_injective
    have hpos : 0 < (d.map (Complex.ofRealHom.comp (algebraMap K ℝ))).degree := by
      rw [Polynomial.degree_eq_natDegree (by intro h0; exact hd_ne (Polynomial.map_injective _ hinj (by simpa using h0))),
        Polynomial.natDegree_map_eq_of_injective hinj]
      exact_mod_cast Nat.pos_of_ne_zero hne
    rcases IsAlgClosed.exists_root _ (ne_of_gt hpos) with ⟨ζ, hζ⟩
    have hf_ev : (f.map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval ζ = 0 := by
      rcases EuclideanDomain.gcd_dvd_left f g with ⟨q, hq⟩
      have hm := congrArg (Polynomial.map (Complex.ofRealHom.comp (algebraMap K ℝ))) hq
      rw [Polynomial.map_mul] at hm
      rw [hm, Polynomial.eval_mul, show Polynomial.eval ζ (Polynomial.map (Complex.ofRealHom.comp (algebraMap K ℝ)) d) = 0 from hζ, zero_mul]
    have hg_ev : (g.map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval ζ = 0 := by
      rcases EuclideanDomain.gcd_dvd_right f g with ⟨q, hq⟩
      have hm := congrArg (Polynomial.map (Complex.ofRealHom.comp (algebraMap K ℝ))) hq
      rw [Polynomial.map_mul] at hm
      rw [hm, Polynomial.eval_mul, show Polynomial.eval ζ (Polynomial.map (Complex.ofRealHom.comp (algebraMap K ℝ)) d) = 0 from hζ, zero_mul]
    exact hno ζ hf_ev hg_ev
  have hd_eq : d = Polynomial.C (d.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd_deg0
  have hd0_ne : d.coeff 0 ≠ 0 := fun h0 => hd_ne (by rw [hd_eq, h0, map_zero])
  have hbez := EuclideanDomain.gcd_eq_gcd_ab f g
  refine ⟨Polynomial.C (d.coeff 0)⁻¹ * EuclideanDomain.gcdA f g,
    Polynomial.C (d.coeff 0)⁻¹ * EuclideanDomain.gcdB f g, ?_⟩
  have hinv : Polynomial.C (d.coeff 0)⁻¹ * Polynomial.C (d.coeff 0) = (1 : Polynomial K) := by
    rw [← map_mul, inv_mul_cancel₀ hd0_ne, map_one]
  calc (Polynomial.C (d.coeff 0)⁻¹ * EuclideanDomain.gcdA f g) * f +
        (Polynomial.C (d.coeff 0)⁻¹ * EuclideanDomain.gcdB f g) * g
      = Polynomial.C (d.coeff 0)⁻¹ * (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) := by ring
    _ = Polynomial.C (d.coeff 0)⁻¹ * d := by rw [← hbez]
    _ = Polynomial.C (d.coeff 0)⁻¹ * Polynomial.C (d.coeff 0) := by rw [← hd_eq]
    _ = 1 := hinv

/-- Pick `n` pairwise distinct elements of `K ∩ (0, ρ)` avoiding a finite set `bad ⊂ ℝ`. -/
private lemma exists_distinct_avoiding_K (K : Subfield ℝ) (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (bad : Finset ℝ) :
    ∃ f : Fin n → K, Function.Injective f ∧
      ∀ i : Fin n, 0 < (f i : ℝ) ∧ (f i : ℝ) < ρ ∧ (f i : ℝ) ∉ bad := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / ρ)
  have hrat_mem : ∀ m : ℕ, ((1 : ℝ) / ((M₀ + m + 1 : ℕ) : ℝ)) ∈ K := fun m => by
    rw [one_div]; exact K.inv_mem (natCast_mem K _)
  have hrat_in : ∀ m : ℕ, 0 < (1 : ℝ) / ((M₀ + m + 1 : ℕ) : ℝ) ∧
      (1 : ℝ) / ((M₀ + m + 1 : ℕ) : ℝ) < ρ := fun m => by
    have hm_pos : (0 : ℝ) < ((M₀ + m + 1 : ℕ) : ℝ) := by positivity
    refine ⟨div_pos one_pos hm_pos, ?_⟩
    rw [div_lt_iff₀ hm_pos]
    have h1 : 1 / ρ < ((M₀ + m + 1 : ℕ) : ℝ) := lt_of_lt_of_le hM₀ (by exact_mod_cast (by omega : M₀ ≤ M₀ + m + 1))
    have h2 := (div_lt_iff₀ hρ).mp h1
    linarith
  have hrat_inj : Function.Injective (fun m : ℕ => (1 : ℝ) / ((M₀ + m + 1 : ℕ) : ℝ)) := by
    intro a b hab
    dsimp only at hab
    rw [one_div, one_div, inv_inj] at hab
    have hnat : M₀ + a + 1 = M₀ + b + 1 := by exact_mod_cast hab
    omega
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    rcases ih with ⟨f, hfinj, hfprop⟩
    let S_used : Finset ℝ := bad ∪ Finset.univ.image (fun i : Fin k => (f i : ℝ))
    have hex : ∃ m : ℕ, ((1 : ℝ) / ((M₀ + m + 1 : ℕ) : ℝ)) ∉ S_used := by
      by_contra hall; push Not at hall
      let img := (Finset.range (S_used.card + 1)).image (fun m => (1 : ℝ) / ((M₀ + m + 1 : ℕ) : ℝ))
      have hsub : img ⊆ S_used := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩; exact hall m
      have hcard_le := Finset.card_le_card hsub
      have hcard_eq : img.card = S_used.card + 1 := by
        rw [Finset.card_image_of_injective _ hrat_inj, Finset.card_range]
      omega
    rcases hex with ⟨m₀, hm₀⟩
    let x₀ : K := ⟨(1 : ℝ) / ((M₀ + m₀ + 1 : ℕ) : ℝ), hrat_mem m₀⟩
    refine ⟨Fin.snoc f x₀, ?_, ?_⟩
    · intro a b
      refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
      · intro _; rfl
      · intro hab; exfalso; apply hm₀
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨b', Finset.mem_univ _, ?_⟩
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact congrArg Subtype.val hab.symm
      · intro hab; exfalso; apply hm₀
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨a', Finset.mem_univ _, ?_⟩
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact congrArg Subtype.val hab
      · intro hab
        simp only [Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (hfinj hab)
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [Fin.snoc_last]
        exact ⟨(hrat_in m₀).1, (hrat_in m₀).2, fun hmem => hm₀ (Finset.mem_union_left _ hmem)⟩
      · simp only [Fin.snoc_castSucc]; exact hfprop i'

/-- `GL_n(S)`-equivalent matrices over any `CommRing S` have isomorphic cokernels! -/
private lemma glEquiv_coker_equiv {S : Type*} [CommRing S] {n : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) S) (h : IsMatGLEquiv M₁ M₂) :
    Nonempty (((Fin n → S) ⧸ LinearMap.range M₁.mulVecLin) ≃ₗ[S]
      ((Fin n → S) ⧸ LinearMap.range M₂.mulVecLin)) := by
  rcases h with ⟨U, V, hU, hV, hEq⟩
  have hU_mul : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU
  have hU_mul' : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  have hV_mul : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hV
  let eU : (Fin n → S) ≃ₗ[S] (Fin n → S) :=
    LinearEquiv.ofLinearMap U.mulVecLin U⁻¹.mulVecLin
      (LinearMap.ext fun v => funext fun i => by
        change (U.mulVec (U⁻¹.mulVec v)) i = v i; rw [Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec])
      (LinearMap.ext fun v => funext fun i => by
        change (U⁻¹.mulVec (U.mulVec v)) i = v i; rw [Matrix.mulVec_mulVec, hU_mul', Matrix.one_mulVec])
  have hmap_range : (LinearMap.range M₁.mulVecLin).map (eU : (Fin n → S) →ₗ[S] (Fin n → S)) =
      LinearMap.range M₂.mulVecLin := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨V⁻¹.mulVec x, ?_⟩
      change M₂.mulVec (V⁻¹.mulVec x) = U.mulVec (M₁.mulVec x)
      rw [← hEq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (U * M₁) V V⁻¹, hV_mul, Matrix.mul_one]
    · rintro ⟨z, rfl⟩
      refine ⟨M₁.mulVec (V.mulVec z), ⟨V.mulVec z, rfl⟩, ?_⟩
      change U.mulVec (M₁.mulVec (V.mulVec z)) = M₂.mulVec z
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hEq]
  exact ⟨Submodule.Quotient.equiv (LinearMap.range M₁.mulVecLin) (LinearMap.range M₂.mulVecLin) eU hmap_range⟩

/-- Padding a matrix `M` with an identity block `M ⊕ 1` preserves the cokernel up to isomorphism! -/
private lemma blockDiagMat_id_coker_equiv {S : Type*} [CommRing S] {a b n : ℕ} (h : a + b = n)
    (M : Matrix (Fin a) (Fin a) S) :
    Nonempty (((Fin n → S) ⧸ LinearMap.range (blockDiagMat h M 1).mulVecLin) ≃ₗ[S]
      ((Fin a → S) ⧸ LinearMap.range M.mulVecLin)) := by
  let proj : (Fin n → S) →ₗ[S] (Fin a → S) :=
    { toFun := fun v i => v ⟨i.val, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let incl : (Fin a → S) →ₗ[S] (Fin n → S) :=
    { toFun := fun w i => if hi : i.val < a then w ⟨i.val, hi⟩ else 0
      map_add' := fun x y => by funext i; dsimp; split_ifs <;> simp
      map_smul' := fun c x => by funext i; dsimp; split_ifs <;> simp }
  have hproj_ran : LinearMap.range (blockDiagMat h M 1).mulVecLin ≤
      (LinearMap.range M.mulVecLin).comap proj := by
    rintro _ ⟨x, rfl⟩
    refine ⟨proj x, ?_⟩
    funext i
    change (M.mulVec (proj x)) i = ((blockDiagMat h M 1).mulVec x) ⟨i.val, by omega⟩
    simp only [Matrix.mulVec, dotProduct, blockDiagMat, proj, LinearMap.coe_mk, AddHom.coe_mk]
    have hi : i.val < a := i.isLt
    simp only [hi, ↓reduceDIte]
    have hsplit : ∑ j : Fin n, (if hj : j.val < a then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0) * x j =
        ∑ j : Fin a, M i j * x ⟨j.val, by omega⟩ := by
      have heq : ∑ j : Fin n, (if hj : j.val < a then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0) * x j =
          ∑ j : Fin (a + b), (if hj : j.val < a then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0) * x ⟨j.val, by omega⟩ :=
        Fintype.sum_equiv (finCongr h.symm) _ _ fun j => by simp
      rw [heq, Fin.sum_univ_add]
      have htail : ∑ j : Fin b, (if hj : (Fin.natAdd a j).val < a then M ⟨i.val, hi⟩ ⟨(Fin.natAdd a j).val, hj⟩ else 0) *
          x ⟨(Fin.natAdd a j).val, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [show ¬ (a + j.val < a) by omega]
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
    exact hsplit.symm
  have hincl_ran : LinearMap.range M.mulVecLin ≤
      (LinearMap.range (blockDiagMat h M 1).mulVecLin).comap incl := by
    rintro _ ⟨y, rfl⟩
    refine ⟨incl y, ?_⟩
    funext i
    change ((blockDiagMat h M 1).mulVec (incl y)) i = incl (M.mulVec y) i
    simp only [Matrix.mulVec, dotProduct, blockDiagMat, incl, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum : ∀ f : Fin n → S, (∑ j : Fin n, f j) =
        (∑ j : Fin a, f ⟨j.val, by omega⟩) + (∑ j : Fin b, f ⟨a + j.val, by omega⟩) := fun f => by
      have heq : ∑ j : Fin n, f j = ∑ j : Fin (a + b), f ⟨j.val, by omega⟩ :=
        Fintype.sum_equiv (finCongr h.symm) _ _ fun j => by simp
      rw [heq, Fin.sum_univ_add]; rfl
    rw [hsum]
    by_cases hi : i.val < a
    · simp only [hi, ↓reduceDIte]
      have htail : ∑ j : Fin b, (if hj : a + j.val < a then M ⟨i.val, hi⟩ ⟨a + j.val, hj⟩ else 0) *
          (if hj : a + j.val < a then y ⟨a + j.val, hj⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [show ¬ (a + j.val < a) by omega]
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro j _; simp [show ¬ (a + j.val < a) by omega]
      · intro j _; simp [j.isLt]
  let f1 := Submodule.mapQ (LinearMap.range (blockDiagMat h M 1).mulVecLin) (LinearMap.range M.mulVecLin) proj hproj_ran
  let f2 := Submodule.mapQ (LinearMap.range M.mulVecLin) (LinearMap.range (blockDiagMat h M 1).mulVecLin) incl hincl_ran
  refine ⟨LinearEquiv.ofLinearMap f1 f2 ?_ ?_⟩
  · apply LinearMap.ext; intro q; refine Submodule.Quotient.induction_on _ q fun w => ?_
    simp [f1, f2, proj, incl]
  · apply LinearMap.ext; intro q; refine Submodule.Quotient.induction_on _ q fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, f1, f2, Submodule.mapQ_apply]
    rw [Submodule.Quotient.eq]
    refine ⟨fun j => if j.val < a then 0 else -v j, ?_⟩
    funext i
    change ((blockDiagMat h M 1).mulVec (fun j => if j.val < a then 0 else -v j)) i = incl (proj v) i - v i
    simp only [Matrix.mulVec, dotProduct, blockDiagMat, proj, incl, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum : ∀ f : Fin n → S, (∑ j : Fin n, f j) =
        (∑ j : Fin a, f ⟨j.val, by omega⟩) + (∑ j : Fin b, f ⟨a + j.val, by omega⟩) := fun f => by
      have heq : ∑ j : Fin n, f j = ∑ j : Fin (a + b), f ⟨j.val, by omega⟩ :=
        Fintype.sum_equiv (finCongr h.symm) _ _ fun j => by simp
      rw [heq, Fin.sum_univ_add]; rfl
    by_cases hi : i.val < a
    · simp only [hi, ↓reduceDIte, sub_self]
      rw [hsum, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro j _; simp [show ¬ (a + j.val < a) by omega]
      · intro j _; simp [j.isLt]
    · simp only [hi, ↓reduceDIte, zero_sub]
      have hi' : i.val - a < b := by omega
      rw [hsum]
      have hhead : (∑ j : Fin a,
          (if j.val < a then (0 : S) else if hi' : i.val - a < b then if hj' : j.val - a < b then (1 : Matrix (Fin b) (Fin b) S) ⟨i.val - a, hi'⟩ ⟨j.val - a, hj'⟩ else 0 else 0) *
          (if j.val < a then 0 else -v ⟨j.val, by omega⟩)) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [j.isLt]
      rw [hhead, zero_add]
      let i_b : Fin b := ⟨i.val - a, hi'⟩
      rw [Finset.sum_eq_single i_b]
      · have hnot : ¬ (a + i_b.val < a) := by omega
        have hsub : a + i_b.val - a = i_b.val := by omega
        have hfin : (⟨a + i_b.val, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [i_b]; omega)
        rw [ite_eq_right hnot, ite_eq_right hnot, dite_eq_left hi', dite_eq_left (by omega : a + i_b.val - a < b)]
        have hidx : (⟨i.val - a, hi'⟩ : Fin b) = ⟨a + i_b.val - a, by omega⟩ := Fin.ext (by dsimp [i_b]; omega)
        rw [hidx, Matrix.one_apply_eq, one_mul, hfin]
      · intro j _ hji
        have hnot : ¬ (a + j.val < a) := by omega
        rw [ite_eq_right hnot, ite_eq_right hnot, dite_eq_left hi', dite_eq_left (by omega : a + j.val - a < b)]
        have hne : (⟨i.val - a, hi'⟩ : Fin b) ≠ ⟨a + j.val - a, by omega⟩ := fun he =>
          hji (Fin.ext (by have := congrArg Fin.val he; dsimp [i_b] at this ⊢; omega))
        rw [Matrix.one_apply_ne hne, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ i_b) hnot

/-- Cokernel of `diagPolyMat qs` (`s ≤ k`) is isomorphic to `∀ i : Fin s, S ⧸ Ideal.span {qs i}`. -/
private lemma diagPolyMat_coker_equiv_pi {S : Type*} [CommRing S] {k s : ℕ} (hs : s ≤ k)
    (qs : Fin s → S) :
    Nonempty (((Fin k → S) ⧸ LinearMap.range (diagPolyMat (k := k) qs).mulVecLin) ≃ₗ[S]
      (∀ i : Fin s, S ⧸ Ideal.span ({qs i} : Set S))) := by
  let proj : (Fin k → S) →ₗ[S] (∀ i : Fin s, S ⧸ Ideal.span ({qs i} : Set S)) :=
    { toFun := fun v i => Ideal.Quotient.mk (Ideal.span {qs i}) (v ⟨k - s + i.val, by omega⟩)
      map_add' := fun _ _ => by funext i; simp
      map_smul' := fun c v => by funext i; simp [Algebra.smul_def] }
  have hker : LinearMap.ker proj = LinearMap.range (diagPolyMat (k := k) qs).mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.mem_range, proj, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro hv
      have hdvd : ∀ i : Fin s, ∃ c : S, v ⟨k - s + i.val, by omega⟩ = qs i * c := by
        intro i
        have hi0 := congrFun hv i
        rw [Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hi0
        exact hi0
      choose cs hcs using hdvd
      refine ⟨fun j => if hj : k - s ≤ j.val then cs ⟨j.val - (k - s), by omega⟩ else v j, ?_⟩
      funext i
      change ((diagPolyMat (k := k) qs).mulVec _) i = v i
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
      · simp only [diagPolyMat, ne_eq, not_true_eq_false, ↓reduceIte]
        by_cases hi : k - s ≤ i.val
        · have hi' : i.val - (k - s) < s := by omega
          simp only [hi, hi', ↓reduceIte, ↓reduceDIte]
          have hfin : (⟨k - s + (i.val - (k - s)), by omega⟩ : Fin k) = i := Fin.ext (by simp; omega)
          have := hcs ⟨i.val - (k - s), hi'⟩
          rw [hfin] at this; exact this.symm
        · simp [hi]
      · intro j _ hji; simp [diagPolyMat, Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rintro ⟨x, rfl⟩
      funext i
      change Ideal.Quotient.mk (Ideal.span {qs i}) (((diagPolyMat (k := k) qs).mulVec x) ⟨k - s + i.val, by omega⟩) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨x ⟨k - s + i.val, by omega⟩, ?_⟩
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨k - s + i.val, by omega⟩]
      · have hge : k - s ≤ k - s + i.val := by omega
        simp [diagPolyMat, hge]
      · intro j _ hji; simp [diagPolyMat, Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hsurj : Function.Surjective proj := by
    intro y
    have hlift : ∀ i : Fin s, ∃ r : S, Ideal.Quotient.mk (Ideal.span {qs i}) r = y i :=
      fun i => Ideal.Quotient.mk_surjective (y i)
    choose rs hrs using hlift
    refine ⟨fun j => if hj : k - s ≤ j.val then rs ⟨j.val - (k - s), by omega⟩ else 0, ?_⟩
    funext i
    change Ideal.Quotient.mk (Ideal.span {qs i}) _ = y i
    have hge : k - s ≤ k - s + i.val := by omega
    simp [hge, hrs i]
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (proj.quotKerEquivOfSurjective hsurj)⟩

/-- For `s = 1`, `HasReciprocalInvariantFactors B qs` implies `HasCyclicLaurentCoker` over `K.toSubring`. -/
private lemma hasCyclicLaurentCoker_of_diag_one {K : Subfield ℝ} {k : ℕ}
    (B : Matrix (Fin k) (Fin k) K) (qs : Fin 1 → Polynomial K)
    (hqs : HasReciprocalInvariantFactors B qs) :
    HasCyclicLaurentCoker (B.map (subfieldToSubringEquiv K)) := by
  rcases hqs with ⟨_, h1k, _, _, U, V, hU, hV, hUV⟩
  let e : K ≃+* K.toSubring := subfieldToSubringEquiv K
  let φ : Polynomial K →+* LaurentPolynomial K.toSubring :=
    (laurentSubfieldToSubring K).comp (Polynomial.toLaurentAlg (R := K)).toRingHom
  have hGL : IsMatGLEquiv (charMatLaurent (B.map e)) (diagPolyMat (k := k) (fun i : Fin 1 => φ (qs i))) := by
    refine ⟨U.map φ, V.map φ, isUnit_map_det φ hU, isUnit_map_det φ hV, ?_⟩
    have hm := congrArg (Matrix.map · φ) hUV
    rw [Matrix.map_mul, Matrix.map_mul] at hm
    have hchar : ((1 : Matrix (Fin k) (Fin k) (Polynomial K)) -
          (Polynomial.X : Polynomial K) • B.map Polynomial.C).map φ = charMatLaurent (B.map e) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        charMatLaurent, map_sub, map_mul, φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X, Polynomial.toLaurent_C,
        laurentSubfieldToSubring_T, laurentSubfieldToSubring_C]
      split_ifs <;> simp [e]
    have hdiag : (diagPolyMat (k := k) qs).map φ = diagPolyMat (k := k) (fun i : Fin 1 => φ (qs i)) := by
      ext i j; simp only [Matrix.map_apply, diagPolyMat]; split_ifs <;> simp
    rwa [hchar, hdiag] at hm
  rcases glEquiv_coker_equiv _ _ hGL with ⟨e1⟩
  rcases diagPolyMat_coker_equiv_pi h1k (fun i : Fin 1 => φ (qs i)) with ⟨e2⟩
  let eTot := e1.trans e2
  let g : laurentCoker (B.map e) := eTot.symm (fun _ => Ideal.Quotient.mk _ (1 : LaurentPolynomial K.toSubring))
  refine ⟨g, fun x => ?_⟩
  rcases Ideal.Quotient.mk_surjective (eTot x 0) with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  apply eTot.injective
  rw [map_smul]
  dsimp only [g]; rw [LinearEquiv.apply_symm_apply]
  funext i; rw [Fin.eq_zero i, Pi.smul_apply, ← hs]
  rw [← Ideal.Quotient.mk_eq_mk]
  change Ideal.Quotient.mk _ (s * 1) = Ideal.Quotient.mk _ s
  rw [mul_one]

/-- For nonsingular `B` with `HasNonzeroSpectrum (B.map K2R) Λ` and `HasReciprocalInvariantFactors B qs`,
the product `∏ i, qs i` equals `qPoly Λ` over `ℂ`. -/
private lemma prod_qs_eq_qPoly {K : Subfield ℝ} {k s : ℕ}
    (B : Matrix (Fin k) (Fin k) K) (Λ : Fin k → ℂ) (qs : Fin s → Polynomial K)
    (hspec : HasNonzeroSpectrum (B.map (algebraMap K ℝ)) Λ)
    (hqs : HasReciprocalInvariantFactors B qs) :
    (∏ i : Fin s, qs i).map (Complex.ofRealHom.comp (algebraMap K ℝ)) = qPoly Λ := by
  let K2C : K →+* ℂ := Complex.ofRealHom.comp (algebraMap K ℝ)
  rcases hqs with ⟨_, hsk, hqs0, _, U, V, hU, hV, hUV⟩
  have hdet_diag : (diagPolyMat (k := k) qs).det = ∏ i : Fin s, qs i := by
    let df : Fin k → Polynomial K := fun i =>
      if k - s ≤ i.val then
        if h' : i.val - (k - s) < s then qs ⟨i.val - (k - s), h'⟩ else 1
      else 1
    have hdiag_eq : diagPolyMat (k := k) qs = Matrix.diagonal df := by
      ext i j; simp only [diagPolyMat, Matrix.diagonal_apply, df]
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [hdiag_eq, Matrix.det_diagonal]
    have hsplit : (∏ i : Fin k, df i) = ∏ i : Fin ((k - s) + s), df (finCongr (by omega) i) :=
      Fintype.prod_equiv (finCongr (by omega : k = (k - s) + s)) _ _ fun i => by simp
    rw [hsplit, Fin.prod_univ_add]
    have hhead : (∏ i : Fin (k - s), df (finCongr (by omega) (Fin.castAdd s i))) = 1 :=
      Finset.prod_eq_one fun i _ => by
        dsimp only [df]
        have hnot : ¬ (k - s ≤ (finCongr (by omega : (k - s) + s = k) (Fin.castAdd s i)).val) := by
          have := i.isLt; simp; omega
        rw [ite_eq_right hnot]
    rw [hhead, one_mul]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : k - s ≤ (finCongr (by omega : (k - s) + s = k) (Fin.natAdd (k - s) i)).val := by simp
    have h2 : (finCongr (by omega : (k - s) + s = k) (Fin.natAdd (k - s) i)).val - (k - s) = i.val := by simp
    dsimp only [df]
    rw [ite_eq_left h1, dite_eq_left (by omega)]
    exact congrArg qs (Fin.ext h2)
  have hdet_eq : U.det * ((1 : Matrix (Fin k) (Fin k) (Polynomial K)) - (Polynomial.X : Polynomial K) • B.map Polynomial.C).det * V.det =
      ∏ i : Fin s, qs i := by
    have h := congrArg Matrix.det hUV
    rw [Matrix.det_mul, Matrix.det_mul, hdet_diag] at h
    exact h
  have hUV_det1 : U.det * V.det = 1 := by
    have hunit : IsUnit (U.det * V.det) := hU.mul hV
    rcases Polynomial.isUnit_iff.mp hunit with ⟨c, _, hc_eq⟩
    have h0 := congrArg (fun p : Polynomial K => p.eval 0) hdet_eq
    have hev_char : (((1 : Matrix (Fin k) (Fin k) (Polynomial K)) - (Polynomial.X : Polynomial K) • B.map Polynomial.C).det).eval 0 = 1 := by
      have hmap : (((1 : Matrix (Fin k) (Fin k) (Polynomial K)) - (Polynomial.X : Polynomial K) • B.map Polynomial.C).det).eval 0 =
          (((1 : Matrix (Fin k) (Fin k) (Polynomial K)) - (Polynomial.X : Polynomial K) • B.map Polynomial.C).map (Polynomial.evalRingHom (0 : K))).det := by
        change (Polynomial.evalRingHom (0 : K)) _ = ((Polynomial.evalRingHom (0 : K)).mapMatrix _).det
        exact RingHom.map_det (Polynomial.evalRingHom (0 : K)) _
      rw [hmap]
      have hmat : ((1 : Matrix (Fin k) (Fin k) (Polynomial K)) - (Polynomial.X : Polynomial K) • B.map Polynomial.C).map (Polynomial.evalRingHom (0 : K)) = 1 := by
        ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
      rw [hmat, Matrix.det_one]
    have hev_prod : (∏ i : Fin s, qs i).eval 0 = 1 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_one fun i _ => by rw [← Polynomial.coeff_zero_eq_eval_zero, (hqs0 i).1]
    rw [Polynomial.eval_mul, Polynomial.eval_mul, hev_char, mul_one, ← Polynomial.eval_mul, ← hc_eq,
      Polynomial.eval_C, hev_prod] at h0
    rw [← hc_eq, h0, map_one]
  have hprod_det : (∏ i : Fin s, qs i) =
      ((1 : Matrix (Fin k) (Fin k) (Polynomial K)) - (Polynomial.X : Polynomial K) • B.map Polynomial.C).det := by
    calc (∏ i : Fin s, qs i)
        = (U.det * V.det) * ((1 : Matrix (Fin k) (Fin k) (Polynomial K)) - (Polynomial.X : Polynomial K) • B.map Polynomial.C).det := by
            rw [← hdet_eq]; ring
      _ = ((1 : Matrix (Fin k) (Fin k) (Polynomial K)) - (Polynomial.X : Polynomial K) • B.map Polynomial.C).det := by
            rw [hUV_det1, one_mul]
  have heval_eq : ∀ t : ℂ, t ≠ 0 →
      ((∏ i : Fin s, qs i).map K2C).eval t = (qPoly Λ).eval t := by
    intro t ht
    rw [hprod_det]
    have hmap_det : (((1 : Matrix (Fin k) (Fin k) (Polynomial K)) - (Polynomial.X : Polynomial K) • B.map Polynomial.C).det.map K2C).eval t =
        (1 - t • B.map K2C).det := by
      let ev : Polynomial K →+* ℂ := Polynomial.eval₂RingHom K2C t
      have h1 : (((1 : Matrix (Fin k) (Fin k) (Polynomial K)) - (Polynomial.X : Polynomial K) • B.map Polynomial.C).det.map K2C).eval t =
          (ev.mapMatrix ((1 : Matrix (Fin k) (Fin k) (Polynomial K)) - (Polynomial.X : Polynomial K) • B.map Polynomial.C)).det := by
        rw [Polynomial.eval_map]; exact RingHom.map_det ev _
      rw [h1]
      congr 1; ext i j
      change ev _ = _
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
        map_sub, map_mul, ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C]
      split_ifs <;> simp
    rw [hmap_det]
    have hsmul : (1 : Matrix (Fin k) (Fin k) ℂ) - t • B.map K2C = t • (t⁻¹ • (1 : Matrix (Fin k) (Fin k) ℂ) - B.map K2C) := by
      ext i j; simp [Matrix.one_apply, mul_sub, mul_inv_cancel₀ ht]
    rw [hsmul, Matrix.det_smul, Fintype.card_fin]
    have hchar_ev : (t⁻¹ • (1 : Matrix (Fin k) (Fin k) ℂ) - B.map K2C).det = (pPoly Λ).eval t⁻¹ := by
      have hcp := hspec.2.2
      have hBC : (B.map (algebraMap K ℝ)).map Complex.ofReal = B.map K2C := by ext i j; rfl
      rw [hBC, Nat.sub_self, pow_zero, one_mul] at hcp
      rw [← hcp, Matrix.charpoly]
      have h1 : (Matrix.charmatrix (B.map K2C)).det.eval t⁻¹ =
          ((Polynomial.evalRingHom t⁻¹).mapMatrix (Matrix.charmatrix (B.map K2C))).det :=
        RingHom.map_det (Polynomial.evalRingHom t⁻¹) _
      rw [h1]
      congr 1; ext i j
      symm
      change (Polynomial.evalRingHom t⁻¹) _ = _
      simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [hchar_ev]
    unfold pPoly qPoly
    rw [Polynomial.eval_prod, Polynomial.eval_prod]
    have htk : t ^ k = ∏ _j : Fin k, t := by simp
    rw [htk, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_mul]
    rw [mul_sub, mul_inv_cancel₀ ht]; ring
  by_contra hne
  let diff : Polynomial ℂ := (∏ i : Fin s, qs i).map K2C - qPoly Λ
  have hdiff_ne : diff ≠ 0 := sub_ne_zero.mpr hne
  have hroots : ∀ n : ℕ, ((n + 1 : ℕ) : ℂ) ∈ diff.roots := fun n => by
    rw [Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot]
    dsimp only [diff]
    rw [Polynomial.eval_sub, heval_eq ((n + 1 : ℕ) : ℂ) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), sub_self]
  let S_pts : Finset ℂ := (Finset.range (diff.natDegree + 1)).image (fun n : ℕ => ((n + 1 : ℕ) : ℂ))
  have hsub : S_pts ⊆ diff.roots.toFinset := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨n, _, rfl⟩
    exact Multiset.mem_toFinset.mpr (hroots n)
  have hcard1 : S_pts.card = diff.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b hab => by
      have : a + 1 = b + 1 := by exact_mod_cast hab
      omega), Finset.card_range]
  have hcard2 : diff.roots.toFinset.card ≤ diff.natDegree :=
    le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' diff)
  have hcard_le := Finset.card_le_card hsub
  omega

/-! ### Part 2: Weighted-`ℓ¹` inverse perturbation & `N`-threshold -/

private lemma weightedL1Norm_add_le {f g : PowerSeries ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hf : Summable (fun s : ℕ => |PowerSeries.coeff s f| * θ⁻¹ ^ s))
    (hg : Summable (fun s : ℕ => |PowerSeries.coeff s g| * θ⁻¹ ^ s)) :
    Summable (fun s : ℕ => |PowerSeries.coeff s (f + g)| * θ⁻¹ ^ s) ∧
    weightedL1Norm (f + g) θ ≤ weightedL1Norm f θ + weightedL1Norm g θ := by
  have hterm : ∀ s : ℕ, |PowerSeries.coeff s (f + g)| * θ⁻¹ ^ s ≤
      |PowerSeries.coeff s f| * θ⁻¹ ^ s + |PowerSeries.coeff s g| * θ⁻¹ ^ s := fun s => by
    rw [map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg (inv_nonneg.mpr hθ.le) s)
  have hsum : Summable (fun s : ℕ => |PowerSeries.coeff s (f + g)| * θ⁻¹ ^ s) :=
    Summable.of_nonneg_of_le (fun s => by positivity) hterm (hf.add hg)
  refine ⟨hsum, ?_⟩
  unfold weightedL1Norm
  rw [← (hf.tsum_add hg)]
  exact hsum.tsum_le_tsum hterm (hf.add hg)

private lemma weightedL1Norm_inv_one_sub_sub_one {D : PowerSeries ℝ} {N : ℕ} {θ M : ℝ}
    (hθ : 0 < θ) (hD_van : ∀ s : ℕ, s ≤ N → PowerSeries.coeff s D = 0)
    (hD_sum : Summable (fun s : ℕ => |PowerSeries.coeff s D| * θ⁻¹ ^ s))
    (hM_ge : weightedL1Norm D θ ≤ M) (hM_lt : M < 1) :
    let E : PowerSeries ℝ := (1 - D)⁻¹ - 1
    (∀ s : ℕ, s ≤ N → PowerSeries.coeff s E = 0) ∧
    Summable (fun s : ℕ => |PowerSeries.coeff s E| * θ⁻¹ ^ s) ∧
    weightedL1Norm E θ ≤ M / (1 - M) := by
  dsimp only
  have hM_nn : 0 ≤ M := le_trans (Companion.weightedL1Norm_nonneg D hθ) hM_ge
  have h1mM : 0 < 1 - M := sub_pos.mpr hM_lt
  have hD0 : PowerSeries.coeff 0 D = 0 := hD_van 0 (Nat.zero_le N)
  have hpow_van : ∀ (r s : ℕ), s < r * (N + 1) → PowerSeries.coeff s (D ^ r) = 0 := by
    intro r
    induction r with
    | zero => intro s hs; simp at hs
    | succ r ihr =>
      intro s hs
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx2 : x.2 ≤ N
      · rw [hD_van x.2 hx2, mul_zero]
      · rw [ihr x.1 (by nlinarith), zero_mul]
  let G : PowerSeries ℝ := PowerSeries.mk (fun s => ∑ r ∈ Finset.range (s + 1), PowerSeries.coeff s (D ^ r))
  have hG_inv : (1 - D) * G = 1 := by
    ext s
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk]
    have hDG : PowerSeries.coeff s (D * G) = ∑ r ∈ Finset.range s, PowerSeries.coeff s (D ^ (r + 1)) := by
      rw [PowerSeries.coeff_mul]
      have hre : ∀ x ∈ Finset.antidiagonal s,
          PowerSeries.coeff x.1 D * PowerSeries.coeff x.2 G =
          ∑ r ∈ Finset.range s, PowerSeries.coeff x.1 D *
            (if r < x.2 + 1 then PowerSeries.coeff x.2 (D ^ r) else 0) := by
        intro x hx
        rw [Finset.mem_antidiagonal] at hx
        rw [PowerSeries.coeff_mk, Finset.mul_sum]
        by_cases hx1 : x.1 = 0
        · rw [hx1, hD0]; simp
        · have hx2_lt : x.2 + 1 ≤ s := by omega
          rw [← Finset.sum_subset (Finset.range_mono hx2_lt)]
          · refine Finset.sum_congr rfl fun r hr => by rw [Finset.mem_range] at hr; simp [hr]
          · intro r _ hnot; rw [Finset.mem_range] at hnot; simp [hnot]
      rw [Finset.sum_congr rfl hre, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_succ', PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases hlt : r < x.2 + 1
      · simp [hlt]
      · simp only [hlt, ↓reduceIte, mul_zero]
        rw [hpow_van r x.2 (by nlinarith), mul_zero]
    rw [hDG, Finset.sum_range_succ']
    simp only [pow_zero, PowerSeries.coeff_one]
    cases s with
    | zero => simp
    | succ k => simp
  have h1mD_cc : PowerSeries.constantCoeff (1 - D) ≠ 0 := by
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff, hD0, sub_zero]; exact one_ne_zero
  have hG_eq : (1 - D)⁻¹ = G := by
    have h1 := congrArg ((1 - D)⁻¹ * ·) hG_inv
    rw [← mul_assoc, PowerSeries.inv_mul_cancel _ h1mD_cc, one_mul, mul_one] at h1
    exact h1.symm
  have hE_coeff : ∀ s : ℕ, PowerSeries.coeff s ((1 - D)⁻¹ - 1) =
      ∑ r ∈ Finset.Icc 1 s, PowerSeries.coeff s (D ^ r) := fun s => by
    rw [hG_eq, map_sub, PowerSeries.coeff_mk, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_range] at hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ h; omega
    · intro b hb; rw [Finset.mem_Icc] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hE_van : ∀ s : ℕ, s ≤ N → PowerSeries.coeff s ((1 - D)⁻¹ - 1) = 0 := fun s hs => by
    rw [hE_coeff s]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_Icc] at hr; exact hpow_van r s (by nlinarith)
  have hpartial : ∀ K_lim : ℕ,
      ∑ s ∈ Finset.range K_lim, |PowerSeries.coeff s ((1 - D)⁻¹ - 1)| * θ⁻¹ ^ s ≤ M / (1 - M) := by
    intro K_lim
    have hstep1 : ∑ s ∈ Finset.range K_lim, |PowerSeries.coeff s ((1 - D)⁻¹ - 1)| * θ⁻¹ ^ s ≤
        ∑ s ∈ Finset.range K_lim, ∑ r ∈ Finset.Icc 1 K_lim, |PowerSeries.coeff s (D ^ r)| * θ⁻¹ ^ s := by
      refine Finset.sum_le_sum fun s hs => ?_
      rw [Finset.mem_range] at hs
      rw [hE_coeff s]
      calc |∑ r ∈ Finset.Icc 1 s, PowerSeries.coeff s (D ^ r)| * θ⁻¹ ^ s
          ≤ (∑ r ∈ Finset.Icc 1 s, |PowerSeries.coeff s (D ^ r)|) * θ⁻¹ ^ s :=
            mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg (inv_nonneg.mpr hθ.le) s)
        _ = ∑ r ∈ Finset.Icc 1 s, |PowerSeries.coeff s (D ^ r)| * θ⁻¹ ^ s := Finset.sum_mul _ _ _
        _ ≤ ∑ r ∈ Finset.Icc 1 K_lim, |PowerSeries.coeff s (D ^ r)| * θ⁻¹ ^ s :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega)) fun _ _ _ => by positivity
    rw [Finset.sum_comm] at hstep1
    have hstep2 : ∑ r ∈ Finset.Icc 1 K_lim, ∑ s ∈ Finset.range K_lim, |PowerSeries.coeff s (D ^ r)| * θ⁻¹ ^ s ≤
        ∑ r ∈ Finset.Icc 1 K_lim, M ^ r := by
      refine Finset.sum_le_sum fun r _ => ?_
      obtain ⟨hDr_sum, hDr_le⟩ := Companion.weightedL1Norm_pow_le hθ hD_sum r
      calc ∑ s ∈ Finset.range K_lim, |PowerSeries.coeff s (D ^ r)| * θ⁻¹ ^ s
          ≤ weightedL1Norm (D ^ r) θ := hDr_sum.sum_le_tsum (Finset.range K_lim) (fun _ _ => by positivity)
        _ ≤ (weightedL1Norm D θ) ^ r := hDr_le
        _ ≤ M ^ r := pow_le_pow_left₀ (Companion.weightedL1Norm_nonneg D hθ) hM_ge r
    have hgeom : ∑ r ∈ Finset.Icc 1 K_lim, M ^ r ≤ M / (1 - M) := by
      have hre : ∑ r ∈ Finset.Icc 1 K_lim, M ^ r = M * ∑ j ∈ Finset.range K_lim, M ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_Icc] at hr; exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
        · intro j hj; rw [Finset.mem_range] at hj; exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro r hr; rw [Finset.mem_Icc] at hr; rw [← pow_succ', show r - 1 + 1 = r by omega]
      rw [hre]
      have h1 := geom_sum_mul_neg M K_lim
      have h2 : ∑ j ∈ Finset.range K_lim, M ^ j ≤ (1 - M)⁻¹ := by
        rw [← one_div, le_div_iff₀ h1mM]; linarith [pow_nonneg hM_nn K_lim]
      calc M * ∑ j ∈ Finset.range K_lim, M ^ j ≤ M * (1 - M)⁻¹ := mul_le_mul_of_nonneg_left h2 hM_nn
        _ = M / (1 - M) := (div_eq_mul_inv M (1 - M)).symm
    exact le_trans (le_trans hstep1 hstep2) hgeom
  have hsum : Summable (fun s : ℕ => |PowerSeries.coeff s ((1 - D)⁻¹ - 1)| * θ⁻¹ ^ s) :=
    summable_of_sum_range_le (fun _ => by positivity) hpartial
  exact ⟨hE_van, hsum, hsum.tsum_le_of_sum_range_le hpartial⟩

private lemma exists_N_for_derog (R : Subring ℝ) {k : ℕ} (Λ : Fin k → ℂ)
    (hk : 2 ≤ k) (hBH : SatisfiesBH R Λ) :
    ∃ N : ℕ, 10 ≤ N ∧
      Real.sqrt (secondaryRadius Λ / perronRoot Λ) < Real.exp (-(2 : ℝ) / (N : ℝ)) ∧
      (k : ℝ) * (Real.sqrt (secondaryRadius Λ / perronRoot Λ)) ^ (N + 1) /
          (((N + 1 : ℕ) : ℝ) * (1 - Real.sqrt (secondaryRadius Λ / perronRoot Λ))) ≤
          min (Real.log 2) (1 / (1600 * (N : ℝ))) ∧
      2 * dickmanC1 *
          ((k : ℝ) * (Real.sqrt (secondaryRadius Λ / perronRoot Λ)) ^ (N + 1) /
            (((N + 1 : ℕ) : ℝ) * (1 - Real.sqrt (secondaryRadius Λ / perronRoot Λ)))) <
          1 / (96 * (N : ℝ)) := by
  have ⟨hρ_pos, hρ_lt⟩ := Companion.secondaryRadius_pos_and_lt_perronRoot R Λ hk hBH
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
  set ε : ℝ := min (min (Real.log 2) (1 / 1600)) (1 / (192 * dickmanC1)) / (2 * M_const)
  have hε_pos : 0 < ε :=
    div_pos (lt_min (lt_min hlog2_pos (by norm_num)) (by positivity)) (by linarith)
  obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one hε_pos hσ_lt
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / (-Real.log σ))
  set N : ℕ := max 10 (max N₁ (N₂ + 1))
  have hN10 : 10 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge_N1 : N₁ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN_gt_N2 : (N₂ : ℝ) < (N : ℝ) := by
    have : N₂ + 1 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
    exact_mod_cast (by omega : N₂ < N)
  have hσ_pow : σ ^ (N + 1) < ε :=
    lt_of_le_of_lt (pow_le_pow_of_le_one hσ_pos.le hσ_lt.le (Nat.le_succ_of_le hN_ge_N1)) hN₁
  have hδ_le : (k : ℝ) * σ ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - σ)) ≤
      M_const * σ ^ (N + 1) / (N : ℝ) := by
    have hN1_ge : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
    have h1 : (k : ℝ) * σ ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - σ)) =
        M_const * σ ^ (N + 1) / ((N + 1 : ℕ) : ℝ) := by
      simp only [M_const]; field_simp [(sub_pos.mpr hσ_lt).ne', (by positivity : ((N + 1 : ℕ) : ℝ) ≠ 0)]
    rw [h1]
    exact div_le_div_of_nonneg_left (mul_nonneg hM_pos.le (pow_nonneg hσ_pos.le _)) hN_pos hN1_ge
  have hMσ : M_const * σ ^ (N + 1) < min (min (Real.log 2) (1 / 1600)) (1 / (192 * dickmanC1)) := by
    calc M_const * σ ^ (N + 1) < M_const * ε := mul_lt_mul_of_pos_left hσ_pow hM_pos
      _ = min (min (Real.log 2) (1 / 1600)) (1 / (192 * dickmanC1)) / 2 := by
        simp only [ε]; field_simp [hM_pos.ne']
      _ < min (min (Real.log 2) (1 / 1600)) (1 / (192 * dickmanC1)) := by
        have hp : 0 < min (min (Real.log 2) (1 / 1600)) (1 / (192 * dickmanC1)) :=
          lt_min (lt_min hlog2_pos (by norm_num)) (by positivity)
        linarith
  refine ⟨N, hN10, ?_, ?_, ?_⟩
  · rw [← Real.log_lt_iff_lt_exp hσ_pos]
    have h1 : 2 / (-Real.log σ) < (N : ℝ) := hN₂.trans hN_gt_N2
    have h2 : 2 / (N : ℝ) < -Real.log σ := by
      rw [div_lt_iff₀ hN_pos]
      have := (div_lt_iff₀ (neg_pos.mpr hlog_neg)).mp h1
      linarith
    rw [neg_div]; linarith
  · refine le_trans hδ_le (le_min ?_ ?_)
    · have h1 : M_const * σ ^ (N + 1) ≤ Real.log 2 :=
        (le_of_lt hMσ).trans ((min_le_left _ _).trans (min_le_left _ _))
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      exact (div_le_iff₀ hN_pos).mpr (by nlinarith)
    · have h1 : M_const * σ ^ (N + 1) ≤ 1 / 1600 :=
        (le_of_lt hMσ).trans ((min_le_left _ _).trans (min_le_right _ _))
      have h2 : (1 / 1600 : ℝ) / (N : ℝ) = 1 / (1600 * (N : ℝ)) := by ring
      rw [← h2]; exact div_le_div_of_nonneg_right h1 hN_pos.le
  · have h1 : M_const * σ ^ (N + 1) < 1 / (192 * dickmanC1) :=
      lt_of_lt_of_le hMσ (min_le_right _ _)
    calc 2 * dickmanC1 * ((k : ℝ) * σ ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - σ)))
        ≤ 2 * dickmanC1 * (M_const * σ ^ (N + 1) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hδ_le (by positivity)
      _ < 2 * dickmanC1 * ((1 / (192 * dickmanC1)) / (N : ℝ)) :=
          mul_lt_mul_of_pos_left (div_lt_div_of_pos_right h1 hN_pos) (by positivity)
      _ = 1 / (96 * (N : ℝ)) := by field_simp [hC1_pos.ne', hN_pos.ne']; norm_num

/-! ### Part 3: Modular Step 1, Step 2, and Step 4 lemmas for `s ≥ 2` -/

/-- Step 1: Constructs Poincaré multipliers `hU, hD, Vbar` and primitive positive multiples
`D_polys, Dhat_polys, ρD` with prescribed small weighted-`ℓ¹` norm `≤ δ_D` at radius `σ`
and vanishing on `[0, N]`. -/
private lemma derog_step1_build (K : Subfield ℝ)
    {r_derog : ℕ} (hr : 1 ≤ r_derog)
    (qs' : Fin (r_derog + 1) → Polynomial K)
    (hqs'_0 : ∀ i : Fin (r_derog + 1), (qs' i).coeff 0 = 1 ∧ 1 ≤ (qs' i).natDegree)
    (hqs'_div : ∀ i : Fin r_derog, qs' i.castSucc ∣ qs' i.succ)
    (hno_pos' : ∀ i : Fin r_derog, ∀ r : ℝ, 0 < r → ((qs' i.castSucc).map (algebraMap K ℝ)).eval r ≠ 0)
    (lam₁ ρ σ δ_D : ℝ) (hρ_pos : 0 < ρ) (hlam₁_pos : 0 < lam₁)
    (hσ_pos : 0 < σ) (hρ_lt_σlam : ρ < σ * lam₁) (hσlam_lt_lam : σ * lam₁ < lam₁)
    (hδ_D_pos : 0 < δ_D) (N : ℕ)
    (hqs'_roots : ∀ i : Fin r_derog, ∀ ζ : ℂ,
      ((qs' i.castSucc).map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval ζ = 0 → 1 / ρ ≤ ‖ζ‖) :
    let q : Polynomial K := ∏ i : Fin (r_derog + 1), qs' i
    ∃ (hU hD Vbar D_polys Dhat_polys : Fin r_derog → Polynomial K) (ρD : Fin r_derog → ℝ),
      (∀ i : Fin r_derog, ρ < ρD i ∧ ρD i < σ * lam₁ ∧ ρD i < lam₁) ∧
      (∀ i : Fin r_derog, ∀ h : i.val + 1 < r_derog, ρD ⟨i.val + 1, h⟩ < ρD i) ∧
      (∀ i : Fin r_derog, 1 - D_polys i = qs' i.castSucc * hD i * Dhat_polys i) ∧
      q.natDegree < (D_polys ⟨0, hr⟩).natDegree ∧
      (∀ i : Fin r_derog, (∀ s : ℕ, s ≤ N → (D_polys i).coeff s = 0)) ∧
      (∀ i : Fin r_derog,
        (D_polys i).coeff 0 = 0 ∧ (∀ j, 0 ≤ (((D_polys i).coeff j : K) : ℝ)) ∧
        0 < (((D_polys i).coeff (D_polys i).natDegree : K) : ℝ)) ∧
      (∀ i : Fin r_derog,
        1 ≤ (Vbar i).natDegree ∧
        (∀ j : ℕ, j ≤ (Vbar i).natDegree → 0 < (((Vbar i).coeff j : K) : ℝ))) ∧
      (∀ i : Fin r_derog,
        (if hi : i.val = 0 then (1 : Polynomial K)
         else qs' ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.zero_lt_one)
           (Nat.lt_succ_of_lt i.isLt)⟩) * Vbar i = qs' i.castSucc * hU i) ∧
      (∀ i : Fin r_derog, ∀ j : ℕ, j ≤ (qs' i.castSucc * hU i).natDegree →
        0 < (((qs' i.castSucc * hU i).coeff j : K) : ℝ)) ∧
      (∀ i : Fin r_derog, ∀ j : ℕ, j ≤ (qs' i.castSucc * hD i).natDegree →
        0 < (((qs' i.castSucc * hD i).coeff j : K) : ℝ)) ∧
      (∀ i : Fin r_derog, ∀ j : ℕ, j ≤ (hD i).natDegree →
        0 < (((hD i).coeff j : K) : ℝ)) ∧
      (∀ i : Fin r_derog, ∀ ζ : ℂ,
        ((hD i).map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval ζ = 0 → 1 / ρ < ‖ζ‖) ∧
      (∀ i : Fin r_derog,
        ((D_polys i).map (algebraMap K ℝ)).eval (1 / ρD i) = 1 ∧
        ((D_polys i).map (algebraMap K ℝ)).derivative.eval (1 / ρD i) ≠ 0 ∧
        ∀ z : ℂ, ((D_polys i).map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval z = 1 →
          z ≠ ((1 / ρD i : ℝ) : ℂ) → 1 / ρD i < ‖z‖) ∧
      (∀ i : Fin r_derog,
        IsCoprime (Vbar i)
          ((if hi : i.val = 0 then (1 : Polynomial K)
            else hD ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.zero_lt_one) i.isLt⟩) *
           ∏ j ∈ Finset.univ.filter (fun j : Fin r_derog => i.val ≤ j.val), hD j * Dhat_polys j)) ∧
      (∀ i j : Fin r_derog, i ≠ j → IsCoprime (hD i) (hD j)) ∧
      (∀ i j : Fin r_derog, IsCoprime (hD i) (Dhat_polys j)) ∧
      (∀ i j : Fin r_derog, i ≠ j → IsCoprime (Dhat_polys i) (Dhat_polys j)) ∧
      (∀ i : Fin r_derog, IsCoprime q (Dhat_polys i)) ∧
      (∀ i : Fin r_derog, IsCoprime q (hD i)) ∧
      (∀ i j : Fin r_derog, IsCoprime (hU i) (Dhat_polys j)) ∧
      (∀ i j : Fin r_derog, IsCoprime (hU i) (hD j)) ∧
      (∀ i : Fin r_derog,
        Summable (fun s : ℕ => |PowerSeries.coeff s (scaleSeries lam₁⁻¹ (((D_polys i).map (algebraMap K ℝ) : Polynomial ℝ) : PowerSeries ℝ))| * σ⁻¹ ^ s) ∧
        weightedL1Norm (scaleSeries lam₁⁻¹ (((D_polys i).map (algebraMap K ℝ) : Polynomial ℝ) : PowerSeries ℝ)) σ ≤ δ_D) := by
  dsimp only
  let q : Polynomial K := ∏ i : Fin (r_derog + 1), qs' i
  let K2R : K →+* ℝ := algebraMap K ℝ
  let K2C : K →+* ℂ := Complex.ofRealHom.comp (algebraMap K ℝ)
  have hK2R_inj : Function.Injective K2R := Subtype.val_injective
  have hK2C_inj : Function.Injective K2C := Complex.ofReal_injective.comp Subtype.val_injective
  have hq_c0 : q.coeff 0 = 1 := by
    dsimp only [q]; rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    exact Finset.prod_eq_one fun i _ => by rw [← Polynomial.coeff_zero_eq_eval_zero, (hqs'_0 i).1]
  -- Pick 2 * r_derog distinct elements of K ∩ (0, ρ) avoiding negative reciprocals of roots of q
  let bad_q : Finset ℝ := (q.map K2R).roots.toFinset.image (fun x => -x⁻¹)
  obtain ⟨a_all, ha_inj, ha_prop⟩ := exists_distinct_avoiding_K K (2 * r_derog) ρ hρ_pos bad_q
  let aU : Fin r_derog → K := fun i => a_all ⟨i.val, by omega⟩
  let aD : Fin r_derog → K := fun i => a_all ⟨r_derog + i.val, by omega⟩
  have haU_pos : ∀ i : Fin r_derog, 0 < (aU i : ℝ) := fun i => (ha_prop ⟨i.val, by omega⟩).1
  have haD_pos : ∀ i : Fin r_derog, 0 < (aD i : ℝ) := fun i => (ha_prop ⟨r_derog + i.val, by omega⟩).1
  have haD_lt : ∀ i : Fin r_derog, (aD i : ℝ) < ρ := fun i => (ha_prop ⟨r_derog + i.val, by omega⟩).2.1
  have ha_no_qroot : ∀ j : Fin (2 * r_derog), ((q.map K2C).eval ((-((a_all j : ℝ)⁻¹) : ℝ) : ℂ)) ≠ 0 := by
    intro j h0
    have hreal : (q.map K2R).eval (-((a_all j : ℝ)⁻¹)) = 0 := by
      apply Complex.ofReal_injective
      rw [← Complex.ofRealHom_eq_coe, ← Polynomial.eval_map_apply, Polynomial.map_map]; exact h0
    have hq_ne : q.map K2R ≠ 0 := fun hq0 => by
      have := congrArg (fun p : Polynomial ℝ => p.coeff 0) hq0
      rw [Polynomial.coeff_map, hq_c0, map_one, Polynomial.coeff_zero] at this; exact one_ne_zero this
    have hmem : -((a_all j : ℝ)⁻¹) ∈ (q.map K2R).roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr hreal)
    have hbad : (a_all j : ℝ) ∈ bad_q := Finset.mem_image.mpr ⟨-((a_all j : ℝ)⁻¹), hmem, by
      rw [inv_neg, neg_neg, inv_inv]⟩
    exact (ha_prop j).2.2 hbad
  -- Build hD, r_quot, hU, Vbar via Lemma 3.1 (C02)
  have hex_hD : ∀ i : Fin r_derog, ∃ M_D : ℕ,
      (∀ j : ℕ, j ≤ (qs' i.castSucc * (1 + Polynomial.C (aD i) * Polynomial.X) ^ M_D).natDegree →
        0 < (((qs' i.castSucc * (1 + Polynomial.C (aD i) * Polynomial.X) ^ M_D).coeff j : K) : ℝ)) := by
    intro i
    rcases lemma_3_1_poincare_proved K (qs' i.castSucc) (aD i) (hqs'_0 i.castSucc).1
        (hno_pos' i) (haD_pos i) with ⟨M₀, hM₀⟩
    refine ⟨M₀, fun j hj => ?_⟩
    rw [mul_comm] at hj ⊢
    have hdeg_le : ((1 + Polynomial.C (aD i) * Polynomial.X) ^ M₀ * qs' i.castSucc).natDegree ≤
        M₀ + (qs' i.castSucc).natDegree := by
      refine le_trans Polynomial.natDegree_mul_le (Nat.add_le_add_right ?_ _)
      refine le_trans Polynomial.natDegree_pow_le ?_
      have h1 : (1 + Polynomial.C (aD i) * Polynomial.X : Polynomial K).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by simp)))
      nlinarith
    exact hM₀ M₀ le_rfl j (le_trans hj hdeg_le)
  choose MD hMD using hex_hD
  let hD : Fin r_derog → Polynomial K := fun i => (1 + Polynomial.C (aD i) * Polynomial.X) ^ (MD i)
  have hex_r_quot : ∀ i : Fin r_derog, ∃ r_i : Polynomial K,
      (if hi : i.val = 0 then (1 : Polynomial K)
       else qs' ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.zero_lt_one)
         (Nat.lt_succ_of_lt i.isLt)⟩) * r_i = qs' i.castSucc ∧
      r_i.coeff 0 = 1 ∧ (∀ t : ℝ, 0 < t → (r_i.map K2R).eval t ≠ 0) := by
    intro i
    by_cases hi0 : i.val = 0
    · refine ⟨qs' i.castSucc, by simp [hi0], (hqs'_0 i.castSucc).1, hno_pos' i⟩
    · have hprev_dvd : qs' ⟨i.val - 1, by omega⟩ ∣ qs' i.castSucc := by
        have h1 := hqs'_div ⟨i.val - 1, by omega⟩
        have hf1 : (⟨i.val - 1, by omega⟩ : Fin r_derog).castSucc = ⟨i.val - 1, by omega⟩ := Fin.ext rfl
        have hf2 : (⟨i.val - 1, by omega⟩ : Fin r_derog).succ = i.castSucc := Fin.ext (by simp; omega)
        rwa [hf1, hf2] at h1
      rcases hprev_dvd with ⟨r_i, hr_i⟩
      have hmul : (if hi : i.val = 0 then (1 : Polynomial K)
          else qs' ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.zero_lt_one)
            (Nat.lt_succ_of_lt i.isLt)⟩) * r_i = qs' i.castSucc := by
        simp only [hi0, ↓reduceDIte]; exact hr_i.symm
      have hr0 : r_i.coeff 0 = 1 := by
        have h0 := congrArg (fun p : Polynomial K => p.coeff 0) hr_i
        rw [Polynomial.mul_coeff_zero, (hqs'_0 i.castSucc).1, (hqs'_0 ⟨i.val - 1, by omega⟩).1, one_mul] at h0
        exact h0.symm
      have hr_nopos : ∀ t : ℝ, 0 < t → (r_i.map K2R).eval t ≠ 0 := fun t ht hr_ev => by
        have h1 := congrArg (fun p : Polynomial K => (p.map K2R).eval t) hr_i
        rw [Polynomial.map_mul, Polynomial.eval_mul, hr_ev, mul_zero] at h1
        exact hno_pos' i t ht h1
      exact ⟨r_i, hmul, hr0, hr_nopos⟩
  choose r_quot hr_mul hr_0 hr_nopos using hex_r_quot
  have hex_MU : ∀ i : Fin r_derog, ∃ M_U : ℕ, 1 ≤ M_U ∧
      (∀ j : ℕ, j ≤ (qs' i.castSucc * (1 + Polynomial.C (aU i) * Polynomial.X) ^ M_U).natDegree →
        0 < (((qs' i.castSucc * (1 + Polynomial.C (aU i) * Polynomial.X) ^ M_U).coeff j : K) : ℝ)) ∧
      (∀ j : ℕ, j ≤ (r_quot i * (1 + Polynomial.C (aU i) * Polynomial.X) ^ M_U).natDegree →
        0 < (((r_quot i * (1 + Polynomial.C (aU i) * Polynomial.X) ^ M_U).coeff j : K) : ℝ)) := by
    intro i
    rcases lemma_3_1_poincare_proved K (qs' i.castSucc) (aU i) (hqs'_0 i.castSucc).1 (hno_pos' i) (haU_pos i) with ⟨M₁, hM₁⟩
    rcases lemma_3_1_poincare_proved K (r_quot i) (aU i) (hr_0 i) (hr_nopos i) (haU_pos i) with ⟨M₂, hM₂⟩
    let M_U : ℕ := max 1 (max M₁ M₂)
    have hdeg_pow : ((1 + Polynomial.C (aU i) * Polynomial.X) ^ M_U : Polynomial K).natDegree ≤ M_U := by
      refine le_trans Polynomial.natDegree_pow_le ?_
      have h1 : (1 + Polynomial.C (aU i) * Polynomial.X : Polynomial K).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by simp)))
      nlinarith
    refine ⟨M_U, le_max_left _ _, fun j hj => ?_, fun j hj => ?_⟩
    · rw [mul_comm] at hj ⊢
      exact hM₁ M_U (le_trans (le_max_left _ _) (le_max_right _ _)) j
        (le_trans hj (le_trans Polynomial.natDegree_mul_le (Nat.add_le_add_right hdeg_pow _)))
    · rw [mul_comm] at hj ⊢
      exact hM₂ M_U (le_trans (le_max_right _ _) (le_max_right _ _)) j
        (le_trans hj (le_trans Polynomial.natDegree_mul_le (Nat.add_le_add_right hdeg_pow _)))
  choose MU hMU1 hMU_q hMU_r using hex_MU
  let hU : Fin r_derog → Polynomial K := fun i => (1 + Polynomial.C (aU i) * Polynomial.X) ^ (MU i)
  let Vbar : Fin r_derog → Polynomial K := fun i => r_quot i * hU i
  have hlin_root_eq : ∀ (a : K) (ha : 0 < (a : ℝ)) (M : ℕ) (ζ : ℂ),
      (((1 + Polynomial.C a * Polynomial.X) ^ M : Polynomial K).map K2C).eval ζ = 0 →
      ζ = ((-((a : ℝ)⁻¹) : ℝ) : ℂ) := by
    intro a ha M ζ hζ
    rw [Polynomial.map_pow, Polynomial.eval_pow, pow_eq_zero_iff'] at hζ
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hζ
    have haC : (K2C a : ℂ) ≠ 0 := by
      change ((a : ℝ) : ℂ) ≠ 0; exact Complex.ofReal_ne_zero.mpr ha.ne'
    apply mul_left_cancel₀ haC
    have h1 : (K2C a : ℂ) * ζ = -1 := by linear_combination hζ.1
    rw [h1]
    change (-1 : ℂ) = ((a : ℝ) : ℂ) * ((-((a : ℝ)⁻¹) : ℝ) : ℂ)
    push_cast; field_simp [ha.ne']
  have hhD_pos : ∀ i : Fin r_derog, ∀ j : ℕ, j ≤ (hD i).natDegree → 0 < (((hD i).coeff j : K) : ℝ) := by
    intro i j hj
    have hm := one_add_mul_X_pow_pos_coeffs (haD_pos i) (MD i)
    have hmap : (hD i).map K2R = (1 + Polynomial.C (aD i : ℝ) * Polynomial.X) ^ (MD i) := by
      dsimp only [hD]; simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]; rfl
    have hdeg : (hD i).natDegree = MD i := by
      rw [← Polynomial.natDegree_map_eq_of_injective hK2R_inj (hD i), hmap, hm.1]
    have hc : (((hD i).coeff j : K) : ℝ) = ((hD i).map K2R).coeff j := by
      rw [Polynomial.coeff_map]; rfl
    rw [hc, hmap]; exact hm.2 j (by omega)
  have hhD_roots : ∀ i : Fin r_derog, ∀ ζ : ℂ, ((hD i).map K2C).eval ζ = 0 → 1 / ρ < ‖ζ‖ := by
    intro i ζ hζ
    rw [hlin_root_eq (aD i) (haD_pos i) (MD i) ζ hζ, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.mpr (haD_pos i)), one_div]
    exact inv_strictAnti₀ (haD_pos i) (haD_lt i)
  have hVbar_deg : ∀ i : Fin r_derog, 1 ≤ (Vbar i).natDegree := fun i => by
    dsimp only [Vbar, hU]
    have hrne : r_quot i ≠ 0 := fun h => by have := hr_0 i; rw [h] at this; simp at this
    have hune : (1 + Polynomial.C (aU i) * Polynomial.X) ^ (MU i) ≠ 0 := fun h => by
      have h0 := congrArg (fun p : Polynomial K => p.eval 0) h; simp at h0
    rw [Polynomial.natDegree_mul hrne hune]
    have hdeg_u : ((1 + Polynomial.C (aU i) * Polynomial.X) ^ (MU i)).natDegree = MU i := by
      rw [← Polynomial.natDegree_map_eq_of_injective hK2R_inj]
      have hm := one_add_mul_X_pow_pos_coeffs (haU_pos i) (MU i)
      have hmap : (((1 + Polynomial.C (aU i) * Polynomial.X) ^ (MU i)).map K2R) =
          (1 + Polynomial.C (aU i : ℝ) * Polynomial.X) ^ (MU i) := by
        simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]; rfl
      rw [hmap, hm.1]
    have := hMU1 i; omega
  -- Sequential Lemma 3.2 (C03) construction of D_polys, Dhat_polys, ρD
  let gap : ℝ := (σ * lam₁ - ρ) / ((r_derog + 1 : ℕ) : ℝ)
  have hgap_pos : 0 < gap := div_pos (sub_pos.mpr hρ_lt_σlam) (by positivity)
  let ϱ_tgt : Fin r_derog → ℝ := fun i => ρ + ((r_derog - i.val : ℕ) : ℝ) * gap
  let η_tgt : ℝ := gap / 3
  have hη_pos : 0 < η_tgt := by dsimp [η_tgt]; linarith
  let polyRootsFinset : Polynomial K → Finset ℂ := fun P => (P.map K2C).roots.toFinset
  let F_base : Finset ℂ :=
    polyRootsFinset q ∪
    Finset.univ.biUnion (fun j : Fin r_derog => polyRootsFinset (hU j)) ∪
    Finset.univ.biUnion (fun j : Fin r_derog => polyRootsFinset (hD j))
  have h0_not_mem_roots : ∀ P : Polynomial K, P.coeff 0 ≠ 0 → (0 : ℂ) ∉ polyRootsFinset P := by
    intro P hP0 hmem
    have hP_ne : P.map K2C ≠ 0 := fun h => hP0 (by
      have h0 := congrArg (fun p : Polynomial ℂ => p.coeff 0) h
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at h0
      exact hK2C_inj (by simpa using h0))
    have hev : (P.map K2C).eval 0 = 0 := (Polynomial.mem_roots hP_ne).mp (Multiset.mem_toFinset.mp hmem)
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hev
    exact hP0 (hK2C_inj (by simpa using hev))
  have hF_base_0 : (0 : ℂ) ∉ F_base := by
    simp only [F_base, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨⟨h0_not_mem_roots q (by rw [hq_c0]; exact one_ne_zero),
      fun j => h0_not_mem_roots (hU j) (by dsimp only [hU]; rw [Polynomial.coeff_zero_eq_eval_zero]; simp)⟩,
      fun j => h0_not_mem_roots (hD j) (by dsimp only [hD]; rw [Polynomial.coeff_zero_eq_eval_zero]; simp)⟩
  have hϱ_bounds : ∀ i : Fin r_derog,
      ρ < ϱ_tgt i ∧ η_tgt < ϱ_tgt i - ρ ∧ ϱ_tgt i + η_tgt < σ * lam₁ := fun i => by
    dsimp only [ϱ_tgt, η_tgt]
    have hge1 : (1 : ℝ) ≤ ((r_derog - i.val : ℕ) : ℝ) := by exact_mod_cast (by have := i.isLt; omega : 1 ≤ r_derog - i.val)
    have hle : ((r_derog - i.val : ℕ) : ℝ) ≤ (r_derog : ℝ) := by exact_mod_cast (Nat.sub_le r_derog i.val)
    have hsum : ρ + ((r_derog + 1 : ℕ) : ℝ) * gap = σ * lam₁ := by
      dsimp only [gap]; field_simp [(by positivity : ((r_derog + 1 : ℕ) : ℝ) ≠ 0)]; ring
    push_cast at hsum
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hex_Ds : ∀ k_step : ℕ, ∀ hk_step : k_step ≤ r_derog,
      ∃ (Ds_k Dhats_k : Fin k_step → Polynomial K) (ρDs_k : Fin k_step → ℝ),
        ∀ i : Fin k_step,
          let i_full : Fin r_derog := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk_step⟩
          (∀ s : ℕ, s ≤ N → (Ds_k i).coeff s = 0) ∧
          q.natDegree < (Ds_k i).natDegree ∧
          ((Ds_k i).coeff 0 = 0 ∧ (∀ j, 0 ≤ (((Ds_k i).coeff j : K) : ℝ)) ∧
            0 < (((Ds_k i).coeff (Ds_k i).natDegree : K) : ℝ)) ∧
          1 - Ds_k i = qs' i_full.castSucc * hD i_full * Dhats_k i ∧
          (Dhats_k i).coeff 0 = 1 ∧
          (∀ ζ ∈ F_base, ((Dhats_k i).map K2C).eval ζ ≠ 0) ∧
          (∀ j : Fin k_step, j.val < i.val →
            ∀ ζ : ℂ, ((Dhats_k j).map K2C).eval ζ = 0 → ((Dhats_k i).map K2C).eval ζ ≠ 0) ∧
          ϱ_tgt i_full - η_tgt < ρDs_k i ∧ ρDs_k i < ϱ_tgt i_full + η_tgt ∧
          (((Ds_k i).map K2R).eval (1 / ρDs_k i) = 1 ∧
           ((Ds_k i).map K2R).derivative.eval (1 / ρDs_k i) ≠ 0 ∧
           ∀ z : ℂ, ((Ds_k i).map K2C).eval z = 1 → z ≠ ((1 / ρDs_k i : ℝ) : ℂ) → 1 / ρDs_k i < ‖z‖) ∧
          (Summable (fun s : ℕ => |PowerSeries.coeff s (scaleSeries lam₁⁻¹ (((Ds_k i).map K2R : Polynomial ℝ) : PowerSeries ℝ))| * σ⁻¹ ^ s) ∧
           weightedL1Norm (scaleSeries lam₁⁻¹ (((Ds_k i).map K2R : Polynomial ℝ) : PowerSeries ℝ)) σ ≤ δ_D) := by
    intro k_step
    induction k_step with
    | zero => intro _; exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0⟩
    | succ k_prev ih =>
      intro hk_le
      rcases ih (by omega) with ⟨Ds_p, Dhats_p, ρDs_p, hp⟩
      let i_cur : Fin r_derog := ⟨k_prev, by omega⟩
      let qStar : Polynomial K := qs' i_cur.castSucc * hD i_cur
      have hqStar_0 : qStar.coeff 0 = 1 := by
        dsimp only [qStar, hD]; rw [Polynomial.mul_coeff_zero, (hqs'_0 i_cur.castSucc).1, one_mul,
          Polynomial.coeff_zero_eq_eval_zero]; simp
      have hqStar_deg : 1 ≤ qStar.natDegree := by
        have hqne : qs' i_cur.castSucc ≠ 0 := fun h => by have := (hqs'_0 i_cur.castSucc).1; rw [h] at this; simp at this
        have hhne : hD i_cur ≠ 0 := fun h => by
          have := hhD_pos i_cur 0 (Nat.zero_le _); rw [h] at this; simp at this
        rw [Polynomial.natDegree_mul hqne hhne]
        have := (hqs'_0 i_cur.castSucc).2; omega
      have hqStar_roots : ∀ ζ : ℂ, (qStar.map K2C).eval ζ = 0 → 1 / ρ ≤ ‖ζ‖ := by
        intro ζ hζ
        dsimp only [qStar] at hζ; rw [Polynomial.map_mul, Polynomial.eval_mul] at hζ
        rcases mul_eq_zero.mp hζ with h1 | h2
        · exact hqs'_roots i_cur ζ h1
        · exact (hhD_roots i_cur ζ h2).le
      let F_cur : Finset ℂ := F_base ∪ Finset.univ.biUnion (fun j : Fin k_prev => polyRootsFinset (Dhats_p j))
      have hF_cur_0 : (0 : ℂ) ∉ F_cur := by
        simp only [F_cur, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or, not_exists]
        refine ⟨hF_base_0, fun j => h0_not_mem_roots (Dhats_p j) ?_⟩
        have hc0 : (Dhats_p j).coeff 0 = 1 := (hp j).2.2.2.2.1
        rw [hc0]; exact one_ne_zero
      rcases hϱ_bounds i_cur with ⟨hϱ_gt, hη_lt, hϱη_lt⟩
      rcases lemma_3_2_prim_mult_proved K qStar hqStar_deg hqStar_0 (hMD i_cur)
          ρ (ϱ_tgt i_cur) η_tgt hρ_pos hϱ_gt hη_pos hη_lt hqStar_roots F_cur hF_cur_0 with
        ⟨m₀, D_fam, Dhat_fam, hfam, htail⟩
      rcases htail (σ * lam₁) hϱη_lt with ⟨C_tail, hC_tail_pos, htail_bd⟩
      have hratio_nn : 0 ≤ ϱ_tgt i_cur / (σ * lam₁) := div_nonneg (lt_trans hρ_pos hϱ_gt).le (mul_pos hσ_pos hlam₁_pos).le
      have hratio_lt : ϱ_tgt i_cur / (σ * lam₁) < 1 := (div_lt_one (mul_pos hσ_pos hlam₁_pos)).mpr (by linarith)
      obtain ⟨m₁, hm₁⟩ := exists_pow_lt_of_lt_one (div_pos hδ_D_pos hC_tail_pos) hratio_lt
      let m_pick : ℕ := max (max m₀ m₁) (max N q.natDegree)
      have hm_ge0 : m₀ ≤ m_pick := le_trans (le_max_left _ _) (le_max_left _ _)
      have hm_ge1 : m₁ ≤ m_pick := le_trans (le_max_right _ _) (le_max_left _ _)
      have hm_geN : N ≤ m_pick := le_trans (le_max_left _ _) (le_max_right _ _)
      have hm_geq : q.natDegree ≤ m_pick := le_trans (le_max_right _ _) (le_max_right _ _)
      rcases hfam m_pick hm_ge0 with ⟨hD_pos_rng, hD_zero_out, hD_fac_m, hDhat0, hDhat_F, ⟨ρD_m, hρD_lo, hρD_hi, hD_ev1, hD_der, hD_dom⟩⟩
      let D_m : Polynomial K := D_fam m_pick
      let Dhat_m : Polynomial K := Dhat_fam m_pick
      have hDm_deg : D_m.natDegree = m_pick + 1 + 2 * qStar.natDegree := by
        apply le_antisymm
        · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
          intro j hj; exact hD_zero_out j (by omega)
        · apply Polynomial.le_natDegree_of_ne_zero
          intro h0; have := hD_pos_rng (m_pick + 1 + 2 * qStar.natDegree) ⟨by omega, le_rfl⟩
          rw [h0] at this; simp at this
      have hDm_l1 : Summable (fun s : ℕ => |PowerSeries.coeff s (scaleSeries lam₁⁻¹ ((D_m.map K2R : Polynomial ℝ) : PowerSeries ℝ))| * σ⁻¹ ^ s) ∧
          weightedL1Norm (scaleSeries lam₁⁻¹ ((D_m.map K2R : Polynomial ℝ) : PowerSeries ℝ)) σ ≤ δ_D := by
        have hsupp : ∀ s : ℕ, s ∉ Finset.Icc (m_pick + 1) (m_pick + 1 + 2 * qStar.natDegree) →
            |PowerSeries.coeff s (scaleSeries lam₁⁻¹ ((D_m.map K2R : Polynomial ℝ) : PowerSeries ℝ))| * σ⁻¹ ^ s = 0 := by
          intro s hs
          rw [Finset.mem_Icc] at hs
          have h0 : D_m.coeff s = 0 := hD_zero_out s hs
          simp [scaleSeries, Polynomial.coeff_coe, h0]
        have hsum : Summable (fun s : ℕ => |PowerSeries.coeff s (scaleSeries lam₁⁻¹ ((D_m.map K2R : Polynomial ℝ) : PowerSeries ℝ))| * σ⁻¹ ^ s) :=
          summable_of_ne_finset_zero hsupp
        refine ⟨hsum, ?_⟩
        unfold weightedL1Norm
        rw [tsum_eq_sum hsupp]
        have hre : ∑ s ∈ Finset.Icc (m_pick + 1) (m_pick + 1 + 2 * qStar.natDegree),
              |PowerSeries.coeff s (scaleSeries lam₁⁻¹ ((D_m.map K2R : Polynomial ℝ) : PowerSeries ℝ))| * σ⁻¹ ^ s =
            ∑ j ∈ Finset.Icc (m_pick + 1) (m_pick + 1 + 2 * qStar.natDegree),
              ((D_m.coeff j : K) : ℝ) * (σ * lam₁)⁻¹ ^ j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          simp only [scaleSeries, PowerSeries.coeff_mk, Polynomial.coeff_coe, Polynomial.coeff_map]
          have hpos_c : 0 < ((D_m.coeff j : K) : ℝ) := hD_pos_rng j hj
          change |((D_m.coeff j : K) : ℝ) * lam₁⁻¹ ^ j| * σ⁻¹ ^ j = _
          rw [abs_of_nonneg (mul_nonneg hpos_c.le (pow_nonneg (inv_nonneg.mpr hlam₁_pos.le) j)),
            mul_assoc, ← mul_pow, mul_comm lam₁⁻¹, ← mul_inv]
        rw [hre]
        calc ∑ j ∈ Finset.Icc (m_pick + 1) (m_pick + 1 + 2 * qStar.natDegree),
                ((D_m.coeff j : K) : ℝ) * (σ * lam₁)⁻¹ ^ j
            ≤ C_tail * (ϱ_tgt i_cur / (σ * lam₁)) ^ m_pick := htail_bd m_pick hm_ge0
          _ ≤ C_tail * (ϱ_tgt i_cur / (σ * lam₁)) ^ m₁ :=
              mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hratio_nn hratio_lt.le hm_ge1) hC_tail_pos.le
          _ ≤ C_tail * (δ_D / C_tail) := mul_le_mul_of_nonneg_left hm₁.le hC_tail_pos.le
          _ = δ_D := by field_simp [hC_tail_pos.ne']
      refine ⟨Fin.snoc Ds_p D_m, Fin.snoc Dhats_p Dhat_m, Fin.snoc ρDs_p ρD_m, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [Fin.snoc_last]
        refine ⟨fun s hs => hD_zero_out s (by omega), by omega,
          ⟨hD_zero_out 0 (by omega), fun j => by
            by_cases hj : m_pick + 1 ≤ j ∧ j ≤ m_pick + 1 + 2 * qStar.natDegree
            · exact (hD_pos_rng j hj).le
            · rw [hD_zero_out j hj]; simp,
           by rw [hDm_deg]; exact hD_pos_rng _ ⟨by omega, le_rfl⟩⟩,
          hD_fac_m, hDhat0, fun ζ hζ => hDhat_F ζ (Finset.mem_union_left _ hζ),
          fun j hj ζ hζ => by
            have hjlt : j.val < k_prev := by simpa using hj
            let j' : Fin k_prev := ⟨j.val, hjlt⟩
            have hj_eq : j = j'.castSucc := Fin.ext rfl
            rw [hj_eq, Fin.snoc_castSucc] at hζ
            have hne_Dj : (Dhats_p j').map K2C ≠ 0 := fun h => by
              have h0 := congrArg (fun p : Polynomial ℂ => p.coeff 0) h
              have hc0 : (Dhats_p j').coeff 0 = 1 := (hp j').2.2.2.2.1
              rw [Polynomial.coeff_map, hc0, map_one, Polynomial.coeff_zero] at h0
              exact one_ne_zero h0
            have hmem : ζ ∈ F_cur := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _,
              Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne_Dj).mpr hζ)⟩)
            exact hDhat_F ζ hmem,
          hρD_lo, hρD_hi, ⟨hD_ev1, hD_der, hD_dom⟩, hDm_l1⟩
      · simp only [Fin.snoc_castSucc]
        have hpi := hp i'
        refine ⟨hpi.1, hpi.2.1, hpi.2.2.1, hpi.2.2.2.1, hpi.2.2.2.2.1, hpi.2.2.2.2.2.1,
          fun j hj => ?_, hpi.2.2.2.2.2.2.2.1, hpi.2.2.2.2.2.2.2.2.1,
          hpi.2.2.2.2.2.2.2.2.2.1, hpi.2.2.2.2.2.2.2.2.2.2⟩
        have hjlt : j.val < k_prev := by have := i'.isLt; simp at hj; omega
        let j' : Fin k_prev := ⟨j.val, hjlt⟩
        have hj_eq : j = j'.castSucc := Fin.ext rfl
        rw [hj_eq, Fin.snoc_castSucc]
        exact hpi.2.2.2.2.2.2.1 j' (by simpa [j'] using hj)
  rcases hex_Ds r_derog le_rfl with ⟨D_polys, Dhat_polys, ρD, hDs⟩
  -- Coprimality proofs
  have hcop_hD_hD : ∀ i j : Fin r_derog, i ≠ j → IsCoprime (hD i) (hD j) := fun i j hij => by
    apply isCoprime_of_no_common_complex_root (Or.inl fun h => by have := hhD_pos i 0 (Nat.zero_le _); rw [h] at this; simp at this)
    intro ζ hζi hζj
    have h1 := hlin_root_eq (aD i) (haD_pos i) (MD i) ζ hζi
    have h2 := hlin_root_eq (aD j) (haD_pos j) (MD j) ζ hζj
    have heq_a : aD i = aD j := Subtype.val_injective (inv_inj.mp (neg_inj.mp (Complex.ofReal_injective (h1.symm.trans h2))))
    exact hij (Fin.ext (by have := congrArg Fin.val (ha_inj heq_a); dsimp at this; omega))
  have hcop_hU_hD : ∀ i j : Fin r_derog, IsCoprime (hU i) (hD j) := fun i j => by
    apply isCoprime_of_no_common_complex_root (Or.inr fun h => by have := hhD_pos j 0 (Nat.zero_le _); rw [h] at this; simp at this)
    intro ζ hζi hζj
    have h1 := hlin_root_eq (aU i) (haU_pos i) (MU i) ζ hζi
    have h2 := hlin_root_eq (aD j) (haD_pos j) (MD j) ζ hζj
    have heq_a : aU i = aD j := Subtype.val_injective (inv_inj.mp (neg_inj.mp (Complex.ofReal_injective (h1.symm.trans h2))))
    have hval := congrArg Fin.val (ha_inj heq_a); dsimp at hval; have := i.isLt; omega
  have hcop_q_hD : ∀ i : Fin r_derog, IsCoprime q (hD i) := fun i => by
    apply isCoprime_of_no_common_complex_root (Or.inr fun h => by have := hhD_pos i 0 (Nat.zero_le _); rw [h] at this; simp at this)
    intro ζ hζq hζhD
    rw [hlin_root_eq (aD i) (haD_pos i) (MD i) ζ hζhD] at hζq
    exact ha_no_qroot ⟨r_derog + i.val, by omega⟩ hζq
  have hcop_q_Dhat : ∀ i : Fin r_derog, IsCoprime q (Dhat_polys i) := fun i => by
    apply isCoprime_of_no_common_complex_root (Or.inr fun h => by have := (hDs i).2.2.2.2.1; rw [h] at this; simp at this)
    intro ζ hζq
    have hq_ne : q.map K2C ≠ 0 := fun h => by
      have h0 := congrArg (fun p : Polynomial ℂ => p.coeff 0) h
      rw [Polynomial.coeff_map, hq_c0, map_one, Polynomial.coeff_zero] at h0; exact one_ne_zero h0
    have hmem : ζ ∈ F_base := Finset.mem_union_left _ (Finset.mem_union_left _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr hζq)))
    exact (hDs i).2.2.2.2.2.1 ζ hmem
  have hcop_hD_Dhat : ∀ i j : Fin r_derog, IsCoprime (hD i) (Dhat_polys j) := fun i j => by
    apply isCoprime_of_no_common_complex_root (Or.inr fun h => by have := (hDs j).2.2.2.2.1; rw [h] at this; simp at this)
    intro ζ hζhD
    have hne : (hD i).map K2C ≠ 0 := fun h => by
      have h0 := congrArg (fun p : Polynomial ℂ => p.coeff 0) h
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at h0
      have hc0 : (hD i).coeff 0 = 1 := by dsimp only [hD]; rw [Polynomial.coeff_zero_eq_eval_zero]; simp
      rw [hc0, map_one] at h0; exact one_ne_zero h0
    have hmem : ζ ∈ F_base := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hζhD)⟩)
    exact (hDs j).2.2.2.2.2.1 ζ hmem
  have hcop_hU_Dhat : ∀ i j : Fin r_derog, IsCoprime (hU i) (Dhat_polys j) := fun i j => by
    apply isCoprime_of_no_common_complex_root (Or.inr fun h => by have := (hDs j).2.2.2.2.1; rw [h] at this; simp at this)
    intro ζ hζhU
    have hne : (hU i).map K2C ≠ 0 := fun h => by
      have h0 := congrArg (fun p : Polynomial ℂ => p.coeff 0) h
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at h0
      have hc0 : (hU i).coeff 0 = 1 := by dsimp only [hU]; rw [Polynomial.coeff_zero_eq_eval_zero]; simp
      rw [hc0, map_one] at h0; exact one_ne_zero h0
    have hmem : ζ ∈ F_base := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hζhU)⟩))
    exact (hDs j).2.2.2.2.2.1 ζ hmem
  have hcop_Dhat_Dhat : ∀ i j : Fin r_derog, i ≠ j → IsCoprime (Dhat_polys i) (Dhat_polys j) := fun i j hij => by
    rcases lt_or_gt_of_ne (fun he => hij (Fin.ext he)) with hlt | hgt
    · apply isCoprime_of_no_common_complex_root (Or.inl fun h => by have := (hDs i).2.2.2.2.1; rw [h] at this; simp at this)
      exact (hDs j).2.2.2.2.2.2.1 i hlt
    · exact (isCoprime_of_no_common_complex_root (Or.inl fun h => by have := (hDs j).2.2.2.2.1; rw [h] at this; simp at this)
        ((hDs i).2.2.2.2.2.2.1 j hgt)).symm
  have hcop_V : ∀ i : Fin r_derog,
      IsCoprime (Vbar i)
        ((if hi : i.val = 0 then (1 : Polynomial K)
          else hD ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.zero_lt_one) i.isLt⟩) *
         ∏ j ∈ Finset.univ.filter (fun j : Fin r_derog => i.val ≤ j.val), hD j * Dhat_polys j) := fun i => by
    have hr_dvd_q : r_quot i ∣ q :=
      dvd_trans ⟨_, by rw [mul_comm]; exact (hr_mul i).symm⟩ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i.castSucc))
    have hcop_r_hD : ∀ j : Fin r_derog, IsCoprime (r_quot i) (hD j) := fun j =>
      (hcop_q_hD j).of_isCoprime_of_dvd_left hr_dvd_q
    have hcop_r_Dhat : ∀ j : Fin r_derog, IsCoprime (r_quot i) (Dhat_polys j) := fun j =>
      (hcop_q_Dhat j).of_isCoprime_of_dvd_left hr_dvd_q
    dsimp only [Vbar]
    apply IsCoprime.mul_right
    · split_ifs
      · exact isCoprime_one_right
      · exact (hcop_r_hD _).mul_left (hcop_hU_hD i _)
    · apply IsCoprime.prod_right; intro j _
      exact ((hcop_r_hD j).mul_left (hcop_hU_hD i j)).mul_right ((hcop_r_Dhat j).mul_left (hcop_hU_Dhat i j))
  refine ⟨hU, hD, Vbar, D_polys, Dhat_polys, ρD, ?_, ?_,
    fun i => (hDs i).2.2.2.1, (hDs ⟨0, hr⟩).2.1, fun i => (hDs i).1,
    fun i => (hDs i).2.2.1, fun i => ⟨hVbar_deg i, hMU_r i⟩,
    fun i => by dsimp only [Vbar]; rw [← mul_assoc, hr_mul i], hMU_q, hMD, hhD_pos, hhD_roots,
    fun i => (hDs i).2.2.2.2.2.2.2.2.2.1, hcop_V, hcop_hD_hD, hcop_hD_Dhat, hcop_Dhat_Dhat,
    hcop_q_Dhat, hcop_q_hD, hcop_hU_Dhat, hcop_hU_hD,
    fun i => (hDs i).2.2.2.2.2.2.2.2.2.2⟩
  · intro i
    rcases hϱ_bounds i with ⟨_, hη_lt, hϱη_lt⟩
    have hlo := (hDs i).2.2.2.2.2.2.2.1
    have hhi := (hDs i).2.2.2.2.2.2.2.2.1
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro i h
    have hhi := (hDs ⟨i.val + 1, h⟩).2.2.2.2.2.2.2.2.1
    have hlo := (hDs i).2.2.2.2.2.2.2.1
    have hgap_eq : ϱ_tgt i - ϱ_tgt ⟨i.val + 1, h⟩ = gap := by
      dsimp only [ϱ_tgt]
      have hnat : r_derog - i.val = (r_derog - (i.val + 1)) + 1 := by omega
      rw [hnat]; push_cast; ring
    dsimp only [η_tgt] at hhi hlo; linarith

/-- Step 2a: Cycle peeling + Dickman + `(∏ (1 - D_i))⁻¹` perturbation, producing `F₀, F₁, H_tot`
and all `weightedL1Norm` bounds for `H_tot`. -/
private lemma derog_step2a_Htot (K : Subfield ℝ)
    {k r_derog : ℕ} (hk2 : 2 ≤ k) (hr : 1 ≤ r_derog)
    (Λ : Fin k → ℂ) (hBH : SatisfiesBH K.toSubring Λ)
    (q : Polynomial K) (hqR_qPoly : (q.map (algebraMap K ℝ)).map Complex.ofRealHom = qPoly Λ)
    (N : ℕ) (hN10 : 10 ≤ N)
    (h_cond2 : (k : ℝ) * (Real.sqrt (secondaryRadius Λ / perronRoot Λ)) ^ (N + 1) /
        (((N + 1 : ℕ) : ℝ) * (1 - Real.sqrt (secondaryRadius Λ / perronRoot Λ))) ≤
        min (Real.log 2) (1 / (1600 * (N : ℝ))))
    (h_cond3 : 2 * dickmanC1 *
        ((k : ℝ) * (Real.sqrt (secondaryRadius Λ / perronRoot Λ)) ^ (N + 1) /
          (((N + 1 : ℕ) : ℝ) * (1 - Real.sqrt (secondaryRadius Λ / perronRoot Λ)))) <
        1 / (96 * (N : ℝ)))
    (D_polys : Fin r_derog → Polynomial K)
    (hD_van : ∀ i : Fin r_derog, ∀ s : ℕ, s ≤ N → (D_polys i).coeff s = 0)
    (hD_l1 : ∀ i : Fin r_derog,
      let σ := Real.sqrt (secondaryRadius Λ / perronRoot Λ)
      let ε_tot := min (1 / (800 * (N : ℝ))) (1 / (96 * (N : ℝ) * dickmanC1))
      let δ_D := min (1 / 4) (min (Real.log 2 / (4 * (r_derog : ℝ))) (ε_tot / (8 * (r_derog : ℝ))))
      Summable (fun s : ℕ => |PowerSeries.coeff s (scaleSeries (perronRoot Λ)⁻¹ (((D_polys i).map (algebraMap K ℝ) : Polynomial ℝ) : PowerSeries ℝ))| * σ⁻¹ ^ s) ∧
      weightedL1Norm (scaleSeries (perronRoot Λ)⁻¹ (((D_polys i).map (algebraMap K ℝ) : Polynomial ℝ) : PowerSeries ℝ)) σ ≤ δ_D) :
    ∃ (R : ℕ) (ks : Fin R → ℕ) (ws_real : Fin R → ℝ) (F₀ F₁ H_tot : PowerSeries ℝ),
      (∀ j : Fin R, 1 ≤ ks j ∧ ks j ≤ N) ∧
      (∀ j : Fin R, RPos K.toSubring (ws_real j) ∧ ws_real j ≤ (secondaryRadius Λ / 2) ^ (ks j)) ∧
      F₀ * (cyclePoly ks ws_real : PowerSeries ℝ) = ((q.map (algebraMap K ℝ) : Polynomial ℝ) : PowerSeries ℝ) ∧
      F₁ * (((∏ i : Fin r_derog, (1 - D_polys i)).map (algebraMap K ℝ) : Polynomial ℝ) : PowerSeries ℝ) = F₀ ∧
      (∀ n : ℕ, PowerSeries.coeff n F₁ ∈ K.toSubring) ∧
      scaleSeries (perronRoot Λ)⁻¹ F₁ = dickmanPhi N * (1 + H_tot) ∧
      (∀ s : ℕ, s ≤ N → PowerSeries.coeff s H_tot = 0) ∧
      Summable (fun s : ℕ => |PowerSeries.coeff s H_tot| * (Real.sqrt (secondaryRadius Λ / perronRoot Λ))⁻¹ ^ s) ∧
      weightedL1Norm H_tot (Real.sqrt (secondaryRadius Λ / perronRoot Λ)) ≤ 1 / (200 * (N : ℝ)) ∧
      dickmanC1 * weightedL1Norm H_tot (Real.sqrt (secondaryRadius Λ / perronRoot Λ)) < 1 / (24 * (N : ℝ)) := by
  let K2R : K →+* ℝ := algebraMap K ℝ
  have hBH_orig := hBH
  obtain ⟨h_nz, ⟨i₀, lam₁, hlam₁_pos, hΛi₀, hdom⟩, _, _⟩ := hBH
  have hpr : perronRoot Λ = lam₁ := Companion.perronRoot_eq_of_perron hlam₁_pos hΛi₀ hdom
  obtain ⟨hρ_pos, hρ_lt, _, _⟩ := Companion.secondaryRadius_spec hk2 h_nz hlam₁_pos hΛi₀ hdom
  rw [hpr] at hρ_lt h_cond2 h_cond3
  set ρ : ℝ := secondaryRadius Λ
  set σ : ℝ := Real.sqrt (ρ / lam₁)
  have hτ_pos : 0 < ρ / lam₁ := div_pos hρ_pos hlam₁_pos
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hτ_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN10_R : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
  have hC1_pos : 0 < dickmanC1 := by unfold dickmanC1; positivity
  let ε_tot : ℝ := min (1 / (800 * (N : ℝ))) (1 / (96 * (N : ℝ) * dickmanC1))
  let δ_D : ℝ := min (1 / 4) (min (Real.log 2 / (4 * (r_derog : ℝ))) (ε_tot / (8 * (r_derog : ℝ))))
  have hδ_D_nn : 0 ≤ δ_D := by
    have hrpos : (0 : ℝ) < (r_derog : ℝ) := by exact_mod_cast (by omega : 0 < r_derog)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hε : 0 < ε_tot := lt_min (by positivity) (by positivity)
    exact le_min (by norm_num) (le_min (by positivity) (by positivity))
  obtain ⟨R, ks, ws_real, F₀, hks, hws_real, hF₀_mul, hF₀_0, hF₀_van, hF₀_K, h_tr⟩ :=
    Companion.lemma_2_2_cycle_peeling_proved K.toSubring (subfield_toSubring_ne_bot K)
      Λ hk2 hBH_orig (q.map K2R) hqR_qPoly N (by omega)
  have h23 := Companion.lemma_2_3_dickman_proved N (by omega)
  obtain ⟨H₀, hH₀_van, hF0_eq, hH₀_bound⟩ :=
    h23.2.1 K.toSubring Λ hk2 hBH_orig (q.map K2R) hqR_qPoly R ks ws_real F₀ hks hws_real hF₀_mul hF₀_0 hF₀_van h_tr
  rw [hpr] at hF0_eq hH₀_bound
  obtain ⟨hH₀_sum, hH₀_norm_le⟩ := hH₀_bound (le_trans h_cond2 (min_le_left _ _))
  let Dtilde : Fin r_derog → PowerSeries ℝ := fun i =>
    scaleSeries lam₁⁻¹ (((D_polys i).map K2R : Polynomial ℝ) : PowerSeries ℝ)
  let E_each : Fin r_derog → PowerSeries ℝ := fun i => (1 - Dtilde i)⁻¹ - 1
  have hE_each : ∀ i : Fin r_derog,
      (∀ s : ℕ, s ≤ N → PowerSeries.coeff s (E_each i) = 0) ∧
      Summable (fun s : ℕ => |PowerSeries.coeff s (E_each i)| * σ⁻¹ ^ s) ∧
      weightedL1Norm (E_each i) σ ≤ 2 * δ_D := by
    intro i
    have hD_van_s : ∀ s : ℕ, s ≤ N → PowerSeries.coeff s (Dtilde i) = 0 := fun s hs => by
      simp [Dtilde, scaleSeries, Polynomial.coeff_coe, hD_van i s hs]
    have hδ_le : δ_D ≤ 1 / 4 := min_le_left _ _
    have hl1 := hD_l1 i
    rw [hpr] at hl1
    rcases weightedL1Norm_inv_one_sub_sub_one hσ_pos hD_van_s hl1.1 hl1.2 (by linarith) with ⟨hvan, hsum, hle⟩
    refine ⟨hvan, hsum, le_trans hle ?_⟩
    rw [div_le_iff₀ (by linarith : 0 < 1 - δ_D)]; nlinarith
  have hE_prod_ind : ∀ m : ℕ, m ≤ r_derog →
      let P_m : PowerSeries ℝ := ∏ i : Fin r_derog, if i.val < m then (1 - Dtilde i)⁻¹ else 1
      (∀ s : ℕ, s ≤ N → PowerSeries.coeff s (P_m - 1) = 0) ∧
      Summable (fun s : ℕ => |PowerSeries.coeff s (P_m - 1)| * σ⁻¹ ^ s) ∧
      weightedL1Norm (P_m - 1) σ ≤ (1 + 2 * δ_D) ^ m - 1 := by
    intro m
    induction m with
    | zero =>
      intro _; dsimp only
      have h1 : (∏ i : Fin r_derog, if i.val < 0 then (1 - Dtilde i)⁻¹ else 1) = 1 := by simp
      rw [h1, sub_self]
      exact ⟨fun _ _ => by simp, by simp [summable_zero], by unfold weightedL1Norm; simp⟩
    | succ m ih =>
      intro hm_le
      rcases ih (by omega) with ⟨hvan_m, hsum_m, hle_m⟩
      dsimp only at hvan_m hsum_m hle_m ⊢
      let im : Fin r_derog := ⟨m, by omega⟩
      let P_m : PowerSeries ℝ := ∏ i : Fin r_derog, if i.val < m then (1 - Dtilde i)⁻¹ else 1
      have hstep : (∏ i : Fin r_derog, if i.val < m + 1 then (1 - Dtilde i)⁻¹ else 1) = P_m * (1 - Dtilde im)⁻¹ := by
        have hsp : ∀ i : Fin r_derog,
            (if i.val < m + 1 then (1 - Dtilde i)⁻¹ else 1) =
            (if i.val < m then (1 - Dtilde i)⁻¹ else 1) * (if i = im then (1 - Dtilde i)⁻¹ else 1) := fun i => by
          by_cases hi : i = im
          · subst hi; simp [im]
          · have hne : i.val ≠ m := fun he => hi (Fin.ext he)
            by_cases hlt : i.val < m
            · simp [hi, hlt, show i.val < m + 1 by omega]
            · simp [hi, hlt, show ¬ (i.val < m + 1) by omega]
        simp only [hsp, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, P_m]
      rw [hstep]
      have hdecomp : P_m * (1 - Dtilde im)⁻¹ - 1 = (P_m - 1) + E_each im + (P_m - 1) * E_each im := by
        dsimp only [E_each]; ring
      rw [hdecomp]
      rcases hE_each im with ⟨hvan_e, hsum_e, hle_e⟩
      obtain ⟨hsum_mul, hle_mul⟩ := Companion.weightedL1Norm_mul_le hσ_pos hsum_m hsum_e
      obtain ⟨hsum_12, hle_12⟩ := weightedL1Norm_add_le hσ_pos hsum_m hsum_e
      obtain ⟨hsum_all, hle_all⟩ := weightedL1Norm_add_le hσ_pos hsum_12 hsum_mul
      refine ⟨fun s hs => ?_, hsum_all, ?_⟩
      · rw [map_add, map_add, hvan_m s hs, hvan_e s hs, zero_add, zero_add, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.mem_antidiagonal] at hx; rw [hvan_m x.1 (by omega), zero_mul]
      · have h1 : weightedL1Norm (P_m - 1) σ * weightedL1Norm (E_each im) σ ≤
            ((1 + 2 * δ_D) ^ m - 1) * (2 * δ_D) :=
          mul_le_mul hle_m hle_e (Companion.weightedL1Norm_nonneg _ hσ_pos)
            (by linarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + 2 * δ_D) (n := m)])
        calc weightedL1Norm ((P_m - 1) + E_each im + (P_m - 1) * E_each im) σ
            ≤ weightedL1Norm (P_m - 1) σ + weightedL1Norm (E_each im) σ +
              weightedL1Norm (P_m - 1) σ * weightedL1Norm (E_each im) σ := by linarith
          _ ≤ ((1 + 2 * δ_D) ^ m - 1) + 2 * δ_D + ((1 + 2 * δ_D) ^ m - 1) * (2 * δ_D) := by linarith
          _ = (1 + 2 * δ_D) ^ (m + 1) - 1 := by rw [pow_succ]; ring
  rcases hE_prod_ind r_derog le_rfl with ⟨hEall_van, hEall_sum, hEall_le0⟩
  let P_inv : PowerSeries ℝ := ∏ i : Fin r_derog, (1 - Dtilde i)⁻¹
  have hPinv_eq : (∏ i : Fin r_derog, if i.val < r_derog then (1 - Dtilde i)⁻¹ else 1) = P_inv :=
    Finset.prod_congr rfl fun i _ => by simp [i.isLt]
  rw [hPinv_eq] at hEall_van hEall_sum hEall_le0
  have hEall_le : weightedL1Norm (P_inv - 1) σ ≤ ε_tot / 2 := by
    have h1 : (1 + 2 * δ_D) ^ r_derog ≤ Real.exp ((r_derog : ℝ) * (2 * δ_D)) := by
      have hstep : 1 + 2 * δ_D ≤ Real.exp (2 * δ_D) := by linarith [Real.add_one_le_exp (2 * δ_D)]
      calc (1 + 2 * δ_D) ^ r_derog ≤ (Real.exp (2 * δ_D)) ^ r_derog := pow_le_pow_left₀ (by linarith) hstep _
        _ = Real.exp ((r_derog : ℝ) * (2 * δ_D)) := by rw [← Real.exp_nat_mul]
    have hrpos : (0 : ℝ) < (r_derog : ℝ) := by exact_mod_cast (by omega : 0 < r_derog)
    have h2_le_log2 : (r_derog : ℝ) * (2 * δ_D) ≤ Real.log 2 := by
      have hδ1 : δ_D ≤ Real.log 2 / (4 * (r_derog : ℝ)) := le_trans (min_le_right _ _) (min_le_left _ _)
      have hmul := mul_le_mul_of_nonneg_left hδ1 (by positivity : (0 : ℝ) ≤ 2 * (r_derog : ℝ))
      have hsimp : 2 * (r_derog : ℝ) * (Real.log 2 / (4 * (r_derog : ℝ))) = Real.log 2 / 2 := by
        field_simp [hrpos.ne']; ring
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith
    have h2 := Companion.exp_sub_one_le_two_mul (by positivity : (0 : ℝ) ≤ (r_derog : ℝ) * (2 * δ_D)) h2_le_log2
    have h3 : 2 * ((r_derog : ℝ) * (2 * δ_D)) ≤ ε_tot / 2 := by
      have hδ2 : δ_D ≤ ε_tot / (8 * (r_derog : ℝ)) := le_trans (min_le_right _ _) (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_left hδ2 (by positivity : (0 : ℝ) ≤ 4 * (r_derog : ℝ))
      have hsimp : 4 * (r_derog : ℝ) * (ε_tot / (8 * (r_derog : ℝ))) = ε_tot / 2 := by
        field_simp [hrpos.ne']; ring
      linarith
    linarith
  let H_tot : PowerSeries ℝ := (1 + H₀) * P_inv - 1
  have hHtot_eq : H_tot = H₀ + (P_inv - 1) + H₀ * (P_inv - 1) := by dsimp only [H_tot]; ring
  obtain ⟨hHtot_mul_sum, hHtot_mul_le⟩ := Companion.weightedL1Norm_mul_le hσ_pos hH₀_sum hEall_sum
  obtain ⟨hHtot_12_sum, hHtot_12_le⟩ := weightedL1Norm_add_le hσ_pos hH₀_sum hEall_sum
  obtain ⟨hHtot_sum0, hHtot_le0⟩ := weightedL1Norm_add_le hσ_pos hHtot_12_sum hHtot_mul_sum
  have hHtot_sum : Summable (fun s : ℕ => |PowerSeries.coeff s H_tot| * σ⁻¹ ^ s) := by rwa [hHtot_eq]
  have hHtot_van : ∀ s : ℕ, s ≤ N → PowerSeries.coeff s H_tot = 0 := fun s hs => by
    rw [hHtot_eq, map_add, map_add, hH₀_van s hs, hEall_van s hs, zero_add, zero_add, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx; rw [hH₀_van x.1 (by omega), zero_mul]
  have hH₀_le_1 : weightedL1Norm H₀ σ ≤ 1 / (800 * (N : ℝ)) := by
    have h := le_trans h_cond2 (min_le_right _ _)
    linarith [show 2 * (1 / (1600 * (N : ℝ))) = 1 / (800 * (N : ℝ)) by ring]
  have hH₀_le_one : weightedL1Norm H₀ σ ≤ 1 :=
    le_trans hH₀_le_1 ((div_le_one (by positivity)).mpr (by linarith))
  have hHtot_norm : weightedL1Norm H_tot σ ≤ weightedL1Norm H₀ σ + ε_tot := by
    rw [hHtot_eq]
    have hmul : weightedL1Norm H₀ σ * weightedL1Norm (P_inv - 1) σ ≤ ε_tot / 2 := by
      calc weightedL1Norm H₀ σ * weightedL1Norm (P_inv - 1) σ
          ≤ 1 * (ε_tot / 2) := mul_le_mul hH₀_le_one hEall_le (Companion.weightedL1Norm_nonneg _ hσ_pos) zero_le_one
        _ = ε_tot / 2 := one_mul _
    linarith
  have hHtot_small1 : weightedL1Norm H_tot σ ≤ 1 / (200 * (N : ℝ)) := by
    have hε1 : ε_tot ≤ 1 / (800 * (N : ℝ)) := min_le_left _ _
    have h1 : 1 / (800 * (N : ℝ)) + 1 / (800 * (N : ℝ)) ≤ 1 / (200 * (N : ℝ)) := by
      have : 1 / (800 * (N : ℝ)) + 1 / (800 * (N : ℝ)) = 1 / (400 * (N : ℝ)) := by field_simp [hNpos.ne']; ring
      rw [this, one_div_le_one_div (by positivity) (by positivity)]; linarith
    linarith [hHtot_norm, hH₀_le_1, hε1, h1]
  have hHtot_small2 : dickmanC1 * weightedL1Norm H_tot σ < 1 / (24 * (N : ℝ)) := by
    have hC1_H0 : dickmanC1 * weightedL1Norm H₀ σ < 1 / (96 * (N : ℝ)) := by
      calc dickmanC1 * weightedL1Norm H₀ σ
          ≤ dickmanC1 * (2 * ((k : ℝ) * σ ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - σ)))) :=
            mul_le_mul_of_nonneg_left hH₀_norm_le hC1_pos.le
        _ = 2 * dickmanC1 * ((k : ℝ) * σ ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - σ))) := by ring
        _ < 1 / (96 * (N : ℝ)) := h_cond3
    have hC1_ε : dickmanC1 * ε_tot ≤ 1 / (96 * (N : ℝ)) := by
      have hε2 : ε_tot ≤ 1 / (96 * (N : ℝ) * dickmanC1) := min_le_right _ _
      calc dickmanC1 * ε_tot ≤ dickmanC1 * (1 / (96 * (N : ℝ) * dickmanC1)) := mul_le_mul_of_nonneg_left hε2 hC1_pos.le
        _ = 1 / (96 * (N : ℝ)) := by field_simp [hC1_pos.ne', hNpos.ne']
    have h1 := mul_le_mul_of_nonneg_left hHtot_norm hC1_pos.le
    have h2 : 1 / (96 * (N : ℝ)) + 1 / (96 * (N : ℝ)) < 1 / (24 * (N : ℝ)) := by
      have : 1 / (96 * (N : ℝ)) + 1 / (96 * (N : ℝ)) = 1 / (48 * (N : ℝ)) := by field_simp [hNpos.ne']; ring
      rw [this, one_div_lt_one_div (by positivity) (by positivity)]; linarith
    linarith
  let prod1mD_K : Polynomial K := ∏ i : Fin r_derog, (1 - D_polys i)
  let prod1mD_R : Polynomial ℝ := prod1mD_K.map K2R
  have hprod1mD_0 : prod1mD_R.coeff 0 = 1 := by
    dsimp only [prod1mD_R, prod1mD_K]
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.map_prod, Polynomial.eval_prod]
    exact Finset.prod_eq_one fun i _ => by
      rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.eval_sub, Polynomial.eval_one,
        ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hD_van i 0 (Nat.zero_le N), map_zero, sub_zero]
  have hprod1mD_cc : PowerSeries.constantCoeff (prod1mD_R : PowerSeries ℝ) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, hprod1mD_0]; exact one_ne_zero
  let F₁ : PowerSeries ℝ := F₀ * (prod1mD_R : PowerSeries ℝ)⁻¹
  have hF₁_mul : F₁ * (prod1mD_R : PowerSeries ℝ) = F₀ := by
    dsimp only [F₁]; rw [mul_assoc, PowerSeries.inv_mul_cancel _ hprod1mD_cc, mul_one]
  have hF₁_in_K : ∀ n : ℕ, PowerSeries.coeff n F₁ ∈ K.toSubring := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hcn := congrArg (PowerSeries.coeff n) hF₁_mul
      rw [PowerSeries.coeff_mul] at hcn
      have hmem : (n, 0) ∈ Finset.antidiagonal n := by simp
      rw [← Finset.add_sum_erase _ _ hmem, Polynomial.coeff_coe, hprod1mD_0, mul_one] at hcn
      have heq : PowerSeries.coeff n F₁ = PowerSeries.coeff n F₀ -
          ∑ p ∈ (Finset.antidiagonal n).erase (n, 0), PowerSeries.coeff p.1 F₁ * prod1mD_R.coeff p.2 := by
        have : ∀ p ∈ (Finset.antidiagonal n).erase (n, 0),
            PowerSeries.coeff p.1 F₁ * PowerSeries.coeff p.2 (prod1mD_R : PowerSeries ℝ) =
            PowerSeries.coeff p.1 F₁ * prod1mD_R.coeff p.2 := fun _ _ => by rw [Polynomial.coeff_coe]
        rw [Finset.sum_congr rfl this] at hcn; linarith
      rw [heq]
      apply K.toSubring.sub_mem (hF₀_K n)
      apply K.toSubring.sum_mem
      intro p hp
      rw [Finset.mem_erase, Finset.mem_antidiagonal] at hp
      have hp1_lt : p.1 < n := by by_contra hge; exact hp.1 (Prod.ext (by omega) (by omega))
      apply K.toSubring.mul_mem (ih p.1 hp1_lt)
      dsimp only [prod1mD_R]; rw [Polynomial.coeff_map]; exact (prod1mD_K.coeff p.2).2
  have hF1_scale : scaleSeries lam₁⁻¹ F₁ = dickmanPhi N * (1 + H_tot) := by
    have hscale_prod : scaleSeries lam₁⁻¹ (prod1mD_R : PowerSeries ℝ) = ∏ i : Fin r_derog, (1 - Dtilde i) := by
      dsimp only [prod1mD_R, prod1mD_K]
      rw [Polynomial.map_prod]
      have hcoe_prod : ∀ (s : Finset (Fin r_derog)) (f : Fin r_derog → Polynomial ℝ),
          ((∏ i ∈ s, f i : Polynomial ℝ) : PowerSeries ℝ) = ∏ i ∈ s, (f i : PowerSeries ℝ) := by
        intro s f; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs => rw [Finset.prod_insert ha, Polynomial.coe_mul, ihs, Finset.prod_insert ha]
      rw [hcoe_prod]
      have hsc_prod : ∀ (s : Finset (Fin r_derog)) (f : Fin r_derog → PowerSeries ℝ),
          scaleSeries lam₁⁻¹ (∏ i ∈ s, f i) = ∏ i ∈ s, scaleSeries lam₁⁻¹ (f i) := by
        intro s f; classical
        induction s using Finset.induction_on with
        | empty => simp [Companion.scaleSeries_one]
        | insert a s ha ihs => rw [Finset.prod_insert ha, Companion.scaleSeries_mul, ihs, Finset.prod_insert ha]
      rw [hsc_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.coe_sub, Polynomial.coe_one,
        Companion.scaleSeries_sub, Companion.scaleSeries_one]
    have hPinv_mul : P_inv * (∏ i : Fin r_derog, (1 - Dtilde i)) = 1 := by
      dsimp only [P_inv]; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      have hcc : PowerSeries.constantCoeff (1 - Dtilde i) ≠ 0 := by
        rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff]
        simp [Dtilde, scaleSeries, Polynomial.coeff_coe, hD_van i 0 (Nat.zero_le N)]
      exact PowerSeries.inv_mul_cancel _ hcc
    have h1 : scaleSeries lam₁⁻¹ F₁ * (∏ i : Fin r_derog, (1 - Dtilde i)) = dickmanPhi N * (1 + H₀) := by
      rw [← hscale_prod, ← Companion.scaleSeries_mul, hF₁_mul, hF0_eq]
    have h2 := congrArg (· * P_inv) h1
    rw [mul_assoc, mul_comm (∏ i : Fin r_derog, (1 - Dtilde i)), hPinv_mul, mul_one] at h2
    rw [h2]; dsimp only [H_tot]; ring
  rw [hpr]
  exact ⟨R, ks, ws_real, F₀, F₁, H_tot, fun j => ⟨(hks j).1, (hks j).2.1⟩, hws_real, hF₀_mul, hF₁_mul, hF₁_in_K,
    hF1_scale, hHtot_van, hHtot_sum, hHtot_small1, hHtot_small2⟩

/-- Step 2: Perturbed Dickman–de Bruijn positivity for `F₁ = F₀ * (∏ (1 - D_i))⁻¹`,
producing `d0_K, μ, α` satisfying all positivity and `hF_eq` requirements of Lemma A.1 (`C04`). -/
private lemma derog_step2_positivity (K : Subfield ℝ)
    {k r_derog : ℕ} (hk2 : 2 ≤ k) (hr : 1 ≤ r_derog)
    (Λ : Fin k → ℂ) (hBH : SatisfiesBH K.toSubring Λ)
    (q : Polynomial K) (hqR_qPoly : (q.map (algebraMap K ℝ)).map Complex.ofRealHom = qPoly Λ)
    (N : ℕ) (hN10 : 10 ≤ N)
    (h_cond1 : Real.sqrt (secondaryRadius Λ / perronRoot Λ) < Real.exp (-(2 : ℝ) / (N : ℝ)))
    (h_cond2 : (k : ℝ) * (Real.sqrt (secondaryRadius Λ / perronRoot Λ)) ^ (N + 1) /
        (((N + 1 : ℕ) : ℝ) * (1 - Real.sqrt (secondaryRadius Λ / perronRoot Λ))) ≤
        min (Real.log 2) (1 / (1600 * (N : ℝ))))
    (h_cond3 : 2 * dickmanC1 *
        ((k : ℝ) * (Real.sqrt (secondaryRadius Λ / perronRoot Λ)) ^ (N + 1) /
          (((N + 1 : ℕ) : ℝ) * (1 - Real.sqrt (secondaryRadius Λ / perronRoot Λ)))) <
        1 / (96 * (N : ℝ)))
    (D_polys : Fin r_derog → Polynomial K)
    (hD_van : ∀ i : Fin r_derog, ∀ s : ℕ, s ≤ N → (D_polys i).coeff s = 0)
    (hD_l1 : ∀ i : Fin r_derog,
      let σ := Real.sqrt (secondaryRadius Λ / perronRoot Λ)
      let ε_tot := min (1 / (800 * (N : ℝ))) (1 / (96 * (N : ℝ) * dickmanC1))
      let δ_D := min (1 / 4) (min (Real.log 2 / (4 * (r_derog : ℝ))) (ε_tot / (8 * (r_derog : ℝ))))
      Summable (fun s : ℕ => |PowerSeries.coeff s (scaleSeries (perronRoot Λ)⁻¹ (((D_polys i).map (algebraMap K ℝ) : Polynomial ℝ) : PowerSeries ℝ))| * σ⁻¹ ^ s) ∧
      weightedL1Norm (scaleSeries (perronRoot Λ)⁻¹ (((D_polys i).map (algebraMap K ℝ) : Polynomial ℝ) : PowerSeries ℝ)) σ ≤ δ_D) :
    ∃ (R : ℕ) (ks : Fin R → ℕ) (ws : Fin R → K) (d0_K : Polynomial K) (μ : ℝ) (α : ℕ → K),
      (∀ j : Fin R, 1 ≤ ks j) ∧
      (∀ j : Fin R, 0 < ((ws j : K) : ℝ) ∧ ((ws j : K) : ℝ) ≤ (secondaryRadius Λ / 2) ^ (ks j)) ∧
      1 ≤ d0_K.natDegree ∧ d0_K.coeff 0 = 0 ∧
      (∀ j : ℕ, 0 ≤ ((d0_K.coeff j : K) : ℝ)) ∧
      0 < ((d0_K.coeff d0_K.natDegree : K) : ℝ) ∧
      0 < ((d0_K.coeff (N + 1) : K) : ℝ) ∧
      0 < ((d0_K.coeff (N + 2) : K) : ℝ) ∧
      Real.sqrt (secondaryRadius Λ / perronRoot Λ) * perronRoot Λ < μ ∧
      μ < perronRoot Λ ∧
      ((d0_K.map (algebraMap K ℝ)).eval (1 / μ) = 1 ∧
       (d0_K.map (algebraMap K ℝ)).derivative.eval (1 / μ) ≠ 0 ∧
       ∀ z : ℂ, (d0_K.map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval z = 1 →
         z ≠ ((1 / μ : ℝ) : ℂ) → 1 / μ < ‖z‖) ∧
      (q.map (algebraMap K ℝ)).eval (1 / μ) < 0 ∧
      α 0 = 0 ∧ (∀ n : ℕ, 1 ≤ n → n ≤ N → α n = 0) ∧
      (∀ n : ℕ, N + 1 ≤ n → 0 < ((α n : K) : ℝ)) ∧
      (((∏ j : Fin R, (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) : Polynomial K) : PowerSeries K) *
       ((1 - d0_K : Polynomial K) : PowerSeries K) *
       ((∏ i : Fin r_derog, (1 - D_polys i) : Polynomial K) : PowerSeries K) *
       (1 - PowerSeries.mk α) = (q : PowerSeries K)) := by
  let K2R : K →+* ℝ := algebraMap K ℝ
  let K2C : K →+* ℂ := Complex.ofRealHom.comp (algebraMap K ℝ)
  have hBH_orig := hBH
  obtain ⟨h_nz, ⟨i₀, lam₁, hlam₁_pos, hΛi₀, hdom⟩, _, _⟩ := hBH
  have hpr : perronRoot Λ = lam₁ := Companion.perronRoot_eq_of_perron hlam₁_pos hΛi₀ hdom
  obtain ⟨hρ_pos, hρ_lt, hρ_le, _⟩ := Companion.secondaryRadius_spec hk2 h_nz hlam₁_pos hΛi₀ hdom
  obtain ⟨R, ks, ws_real, F₀, F₁, H_tot, hks, hws_real, hF₀_mul, hF₁_mul, hF₁_in_K,
    hF1_scale, hHtot_van, hHtot_sum, hHtot_small1, hHtot_small2⟩ :=
    derog_step2a_Htot K hk2 hr Λ hBH_orig q hqR_qPoly N hN10 h_cond2 h_cond3 D_polys hD_van hD_l1
  rw [hpr] at hρ_lt h_cond1 hF1_scale hHtot_sum hHtot_small1 hHtot_small2
  set ρ : ℝ := secondaryRadius Λ
  set σ : ℝ := Real.sqrt (ρ / lam₁)
  have hτ_pos : 0 < ρ / lam₁ := div_pos hρ_pos hlam₁_pos
  have hτ_lt1 : ρ / lam₁ < 1 := (div_lt_one hlam₁_pos).mpr hρ_lt
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hτ_pos
  have hσ_lt1 : σ < 1 := by
    have : σ ^ 2 < 1 ^ 2 := by rw [Real.sq_sqrt hτ_pos.le, one_pow]; exact hτ_lt1
    nlinarith
  have hρ_lt_σlam : ρ < σ * lam₁ := by
    have : ρ / lam₁ < σ := by
      have : (ρ / lam₁) ^ 2 < σ ^ 2 := by rw [Real.sq_sqrt hτ_pos.le]; nlinarith
      nlinarith
    exact (div_lt_iff₀ hlam₁_pos).mp this
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hC1_pos : 0 < dickmanC1 := by unfold dickmanC1; positivity
  let ws : Fin R → K := fun j => ⟨ws_real j, (hws_real j).1.1⟩
  let prod1mD_R : Polynomial ℝ := (∏ i : Fin r_derog, (1 - D_polys i)).map K2R
  have h23 := Companion.lemma_2_3_dickman_proved N (by omega)
  -- Pick d0c m ∈ K_+ in ((2/5)*(-coeff m F₁), (1/2)*(-coeff m F₁)) and run convex_positivity_core!
  have hb_tilde_mid : ∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N →
      (0.99 : ℝ) / (m : ℝ) ≤ (-PowerSeries.coeff m F₁) * lam₁⁻¹ ^ m ∧
      (-PowerSeries.coeff m F₁) * lam₁⁻¹ ^ m ≤ (1.01 : ℝ) / (m : ℝ) := by
    intro m hm1 hm2
    have hcoeff := congrArg (PowerSeries.coeff m) hF1_scale
    simp only [scaleSeries, PowerSeries.coeff_mk] at hcoeff
    have hconv0 : ∑ p ∈ Finset.antidiagonal m,
        PowerSeries.coeff p.1 (dickmanPhi N) * PowerSeries.coeff p.2 H_tot = PowerSeries.coeff m H_tot := by
      have h0mem : (0, m) ∈ Finset.antidiagonal m := by simp
      rw [← Finset.add_sum_erase _ _ h0mem, Companion.dickmanPhi_coeff_zero, one_mul]
      have hrest : ∑ p ∈ (Finset.antidiagonal m).erase (0, m),
          PowerSeries.coeff p.1 (dickmanPhi N) * PowerSeries.coeff p.2 H_tot = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.mem_erase, Finset.mem_antidiagonal] at hp
        by_cases hp2 : p.2 ≤ N
        · rw [hHtot_van p.2 hp2, mul_zero]
        · have hp1_pos : 1 ≤ p.1 := by by_contra hc; exact hp.1 (Prod.ext (by omega) (by omega))
          rw [h23.1.2.2.2.1 p.1 hp1_pos (by omega), zero_mul]
      rw [hrest, add_zero]
    rw [mul_add, mul_one, map_add, PowerSeries.coeff_mul m (dickmanPhi N) H_tot, hconv0] at hcoeff
    have hPhi_m : PowerSeries.coeff m (dickmanPhi N) = -(1 / (m : ℝ)) := by
      have hB := h23.1.2.2.2.2.2.1 m hm1 (by omega)
      unfold dickmanB at hB; simp only [hm1, ↓reduceIte] at hB; linarith
    have hneg_eq : (-PowerSeries.coeff m F₁) * lam₁⁻¹ ^ m = 1 / (m : ℝ) - PowerSeries.coeff m H_tot := by
      rw [hPhi_m] at hcoeff; linarith
    rw [hneg_eq]
    have hm_le : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hH_m : |PowerSeries.coeff m H_tot| ≤ 1 / (100 * (m : ℝ)) := by
      calc |PowerSeries.coeff m H_tot| ≤ weightedL1Norm H_tot σ :=
            Companion.abs_coeff_le_weightedL1Norm hσ_pos hσ_lt1.le hHtot_sum m
        _ ≤ 1 / (200 * (N : ℝ)) := hHtot_small1
        _ ≤ 1 / (100 * (m : ℝ)) := by rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
    have habs := abs_le.mp hH_m
    have hlo : (0.99 : ℝ) / (m : ℝ) = 1 / (m : ℝ) - 1 / (100 * (m : ℝ)) := by field_simp; norm_num
    have hhi : (1.01 : ℝ) / (m : ℝ) = 1 / (m : ℝ) + 1 / (100 * (m : ℝ)) := by field_simp; norm_num
    constructor <;> linarith
  have hex_d0c : ∀ m : ℕ, ∃ c : ℝ,
      (m < N + 1 ∨ 2 * N < m → c = 0) ∧
      (N + 1 ≤ m → m ≤ 2 * N → RPos K.toSubring c ∧
        (2 / 5 : ℝ) * (-PowerSeries.coeff m F₁) < c ∧ c < (1 / 2 : ℝ) * (-PowerSeries.coeff m F₁)) := by
    intro m
    by_cases hm : N + 1 ≤ m ∧ m ≤ 2 * N
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hpos : 0 < -PowerSeries.coeff m F₁ :=
        pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) (hb_tilde_mid m hm.1 hm.2).1)
          (pow_nonneg (inv_nonneg.mpr hlam₁_pos.le) m)
      obtain ⟨c, hcRPos, hc_lo, hc_hi⟩ := Companion.lemma_2_1_dense_proved K.toSubring (subfield_toSubring_ne_bot K)
        ((2 / 5 : ℝ) * (-PowerSeries.coeff m F₁)) ((1 / 2 : ℝ) * (-PowerSeries.coeff m F₁)) (by linarith) (by linarith)
      exact ⟨c, fun h => by omega, fun _ _ => ⟨hcRPos, hc_lo, hc_hi⟩⟩
    · exact ⟨0, fun _ => rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hm⟩
  choose d0c hd0c_supp hd0c_in using hex_d0c
  let d0_K : Polynomial K := ∑ m ∈ Finset.Icc (N + 1) (2 * N),
    Polynomial.C (⟨d0c m, if hm : N + 1 ≤ m ∧ m ≤ 2 * N then (hd0c_in m hm.1 hm.2).1.1
      else by rw [hd0c_supp m (by omega)]; exact K.zero_mem⟩ : K) * Polynomial.X ^ m
  let d0_R : Polynomial ℝ := ∑ m ∈ Finset.Icc (N + 1) (2 * N), Polynomial.C (d0c m) * Polynomial.X ^ m
  have hd0_map : d0_K.map K2R = d0_R := by
    dsimp only [d0_K, d0_R]; rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    rfl
  let dTilde : ℕ → ℝ := fun m => d0c m * lam₁⁻¹ ^ m
  have hdTilde_bounds : ∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N →
      (0.39 : ℝ) / (m : ℝ) < dTilde m ∧ dTilde m < (0.51 : ℝ) / (m : ℝ) := by
    intro m hm1 hm2
    obtain ⟨_, hgt, hlt⟩ := hd0c_in m hm1 hm2
    obtain ⟨hlo, hhi⟩ := hb_tilde_mid m hm1 hm2
    have hpow_pos : 0 < lam₁⁻¹ ^ m := pow_pos (inv_pos.mpr hlam₁_pos) m
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    dsimp only [dTilde]
    have h1 := mul_lt_mul_of_pos_right hgt hpow_pos
    have h2 := mul_lt_mul_of_pos_right hlt hpow_pos
    have h3 : (0.39 : ℝ) / (m : ℝ) < (2 / 5 : ℝ) * ((0.99 : ℝ) / (m : ℝ)) := by
      rw [div_lt_iff₀ hm_pos]; have : (2 / 5 : ℝ) * (0.99 / (m : ℝ)) * (m : ℝ) = 0.396 := by field_simp; norm_num
      linarith
    have h4 : (1 / 2 : ℝ) * ((1.01 : ℝ) / (m : ℝ)) < (0.51 : ℝ) / (m : ℝ) := by
      rw [lt_div_iff₀ hm_pos]; have : (1 / 2 : ℝ) * (1.01 / (m : ℝ)) * (m : ℝ) = 0.505 := by field_simp; norm_num
      linarith
    constructor <;> linarith
  obtain ⟨ω, hω_gt1, hω_ltE, hfω⟩ := Companion.pin_omega_prop24 N hN10 dTilde hdTilde_bounds
  have hω_pos : 0 < ω := by linarith
  let μ : ℝ := lam₁ / ω
  have hμ_pos : 0 < μ := div_pos hlam₁_pos hω_pos
  have hμ_inv : μ⁻¹ = ω / lam₁ := by simp [μ, inv_div]
  have hσlam_lt_exp : σ * lam₁ < Real.exp (-(2 : ℝ) / (N : ℝ)) * lam₁ :=
    mul_lt_mul_of_pos_right h_cond1 hlam₁_pos
  have hexp_lt_μ : Real.exp (-(2 : ℝ) / (N : ℝ)) * lam₁ < μ := by
    have hinv : Real.exp (-(2 : ℝ) / (N : ℝ)) < ω⁻¹ := by
      rw [neg_div, Real.exp_neg]; exact inv_strictAnti₀ hω_pos hω_ltE
    calc Real.exp (-(2 : ℝ) / (N : ℝ)) * lam₁ < ω⁻¹ * lam₁ := mul_lt_mul_of_pos_right hinv hlam₁_pos
      _ = μ := by simp [μ, div_eq_inv_mul]
  have hμ_lt_lam : μ < lam₁ := (div_lt_iff₀ hω_pos).mpr (by nlinarith)
  have hd0_eval1 : d0_R.eval μ⁻¹ = 1 := by
    rw [hμ_inv]
    have hEq : d0_R.eval (ω / lam₁) = ∑ m ∈ Finset.Icc (N + 1) (2 * N), dTilde m * ω ^ m := by
      simp only [d0_R, dTilde, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun m _ => by rw [div_pow, div_eq_mul_inv]; ring
    rw [hEq, hfω]
  obtain ⟨hd0_deriv_ne, hd0_uniq⟩ :=
    Companion.d0_unique_min_root N (by omega) d0c (fun m h1 h2 => (hd0c_in m h1 h2).1.2) hμ_pos hd0_eval1
  have hq_neg_μ : (q.map K2R).eval (1 / μ) < 0 := by
    rw [one_div]
    exact Companion.qR_eval_neg_of_between hlam₁_pos hΛi₀ hρ_pos hρ_le
      (lt_trans hρ_lt_σlam (lt_trans hσlam_lt_exp hexp_lt_μ)) hμ_lt_lam (q.map K2R) hqR_qPoly
  have hω_lt_invσ : ω < σ⁻¹ := by
    have hneg := h_cond1; rw [neg_div, Real.exp_neg] at hneg
    have h1 := inv_strictAnti₀ hσ_pos hneg; rw [inv_inv] at h1
    exact lt_trans hω_ltE h1
  have h23_3 := h23.2.2 ω hω_gt1 hω_ltE
  have hdTilde_half : ∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N →
      dTilde m < (1 / 2 : ℝ) * (-PowerSeries.coeff m (dickmanPhi N * (1 + H_tot))) := by
    intro m hm1 hm2
    have hcoeff := congrArg (PowerSeries.coeff m) hF1_scale
    simp only [scaleSeries, PowerSeries.coeff_mk] at hcoeff
    rw [← hcoeff]
    have := mul_lt_mul_of_pos_right (hd0c_in m hm1 hm2).2.2 (pow_pos (inv_pos.mpr hlam₁_pos) m)
    dsimp only [dTilde]; linarith
  obtain ⟨Gtilde, hGt_mul, hGt_0, hGt_van, hGt_pos⟩ :=
    Companion.convex_positivity_core N hN10 σ ω dickmanC1 hσ_pos hσ_lt1 hω_gt1 hω_lt_invσ hC1_pos
      h23_3.1 (h23_3.2.1.trans_le h23_3.2.2) H_tot hHtot_van hHtot_sum hHtot_small1 hHtot_small2
      dTilde (fun m hm => by simp [dTilde, hd0c_supp m hm])
      (fun m h1 h2 => mul_pos (hd0c_in m h1 h2).1.2 (pow_pos (inv_pos.mpr hlam₁_pos) m))
      hdTilde_half hfω
  let Gser : PowerSeries ℝ := scaleSeries lam₁ Gtilde
  have hGser_F1 : Gser * ((1 - d0_R : Polynomial ℝ) : PowerSeries ℝ) = F₁ := by
    have hscale := congrArg (scaleSeries lam₁) hGt_mul
    rw [Companion.scaleSeries_mul, ← hF1_scale, Companion.scaleSeries_inv_cancel hlam₁_pos.ne'] at hscale
    have hd_scale : scaleSeries lam₁ (((1 - ∑ m ∈ Finset.Icc (N + 1) (2 * N),
          Polynomial.C (dTilde m) * Polynomial.X ^ m : Polynomial ℝ) : PowerSeries ℝ)) =
        ((1 - d0_R : Polynomial ℝ) : PowerSeries ℝ) := by
      rw [Polynomial.coe_sub, Polynomial.coe_one, Companion.scaleSeries_sub, Companion.scaleSeries_one,
        Companion.scaleSeries_poly_Icc, Polynomial.coe_sub, Polynomial.coe_one]
      congr 2
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [dTilde]
      have hc : lam₁⁻¹ ^ m * lam₁ ^ m = 1 := by rw [← mul_pow, inv_mul_cancel₀ hlam₁_pos.ne', one_pow]
      rw [mul_assoc, hc, mul_one]
    rwa [hd_scale] at hscale
  have hGser_in_K : ∀ n : ℕ, PowerSeries.coeff n Gser ∈ K.toSubring :=
    Companion.Gser_coeff_mem_subring K.toSubring N d0c (fun m h1 h2 => (hd0c_in m h1 h2).1.1) F₁ Gser hF₁_in_K hGser_F1
  let α : ℕ → K := fun n =>
    if n = 0 then 0 else ⟨-PowerSeries.coeff n Gser, K.toSubring.neg_mem (hGser_in_K n)⟩
  have hd0K_coeff : ∀ m : ℕ, ((d0_K.coeff m : K) : ℝ) = d0c m := fun m => by
    have h1 := congrArg (fun p : Polynomial ℝ => p.coeff m) hd0_map
    rw [Polynomial.coeff_map] at h1
    change K2R (d0_K.coeff m) = d0c m
    rw [h1]; dsimp only [d0_R]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hm : m ∈ Finset.Icc (N + 1) (2 * N)
    · rw [Finset.sum_eq_single m]; · simp
      · intro b _ hbm; simp [Ne.symm hbm]
      · intro h; exact absurd hm h
    · rw [Finset.mem_Icc] at hm
      rw [hd0c_supp m (by omega)]
      exact Finset.sum_eq_zero fun b hb => by rw [Finset.mem_Icc] at hb; simp [show m ≠ b by omega]
  have hd0K_deg : d0_K.natDegree = 2 * N := by
    apply le_antisymm
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro m hm; apply Subtype.val_injective
      change ((d0_K.coeff m : K) : ℝ) = 0; rw [hd0K_coeff m, hd0c_supp m (by omega)]
    · apply Polynomial.le_natDegree_of_ne_zero
      intro h0; have := (hd0c_in (2 * N) (by omega) le_rfl).1.2
      rw [← hd0K_coeff (2 * N), h0] at this; simp at this
  have hF_eq : ((∏ j : Fin R, (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) : Polynomial K) : PowerSeries K) *
      ((1 - d0_K : Polynomial K) : PowerSeries K) *
      ((∏ i : Fin r_derog, (1 - D_polys i) : Polynomial K) : PowerSeries K) *
      (1 - PowerSeries.mk α) = (q : PowerSeries K) := by
    have hinj : Function.Injective (PowerSeries.map K2R) := fun f g hfg => by
      ext n
      have h1 := congrArg (PowerSeries.coeff n) hfg
      simpa [K2R, PowerSeries.coeff_map] using h1
    apply hinj
    have hmap_poly : ∀ P : Polynomial K,
        PowerSeries.map K2R (P : PowerSeries K) = ((P.map K2R : Polynomial ℝ) : PowerSeries ℝ) := fun P => by
      ext n; simp [PowerSeries.coeff_map, Polynomial.coeff_coe]
    have h1mα : PowerSeries.map K2R (1 - PowerSeries.mk α) = Gser := by
      ext n
      rw [PowerSeries.coeff_map, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk]
      cases n with
      | zero => simp [α, Gser, scaleSeries, hGt_0]
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub, map_neg]
        change -(-PowerSeries.coeff (m + 1) Gser) = PowerSeries.coeff (m + 1) Gser
        ring
    have hcyc_eq : (∏ j : Fin R, (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j))).map K2R = cyclePoly ks ws_real := by
      unfold cyclePoly; rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun j _ => by
        simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X]; rfl
    rw [map_mul, map_mul, map_mul, hmap_poly, hmap_poly, hmap_poly, hmap_poly, h1mα,
      hcyc_eq, Polynomial.map_sub, Polynomial.map_one, hd0_map]
    change (cyclePoly ks ws_real : PowerSeries ℝ) * ((1 - d0_R : Polynomial ℝ) : PowerSeries ℝ) *
        (prod1mD_R : PowerSeries ℝ) * Gser = ((q.map K2R : Polynomial ℝ) : PowerSeries ℝ)
    have hre1 : (cyclePoly ks ws_real : PowerSeries ℝ) * ((1 - d0_R : Polynomial ℝ) : PowerSeries ℝ) * (prod1mD_R : PowerSeries ℝ) * Gser =
        (Gser * ((1 - d0_R : Polynomial ℝ) : PowerSeries ℝ)) * (prod1mD_R : PowerSeries ℝ) * (cyclePoly ks ws_real : PowerSeries ℝ) := by
      ring
    rw [hre1, hGser_F1, hF₁_mul, hF₀_mul]
  refine ⟨R, ks, ws, d0_K, μ, α,
    fun j => (hks j).1, fun j => ⟨(hws_real j).1.2, (hws_real j).2⟩,
    by rw [hd0K_deg]; omega,
    by apply Subtype.val_injective; change ((d0_K.coeff 0 : K) : ℝ) = 0; rw [hd0K_coeff 0, hd0c_supp 0 (by omega)],
    fun j => by
      rw [hd0K_coeff j]
      by_cases hj : N + 1 ≤ j ∧ j ≤ 2 * N
      · exact (hd0c_in j hj.1 hj.2).1.2.le
      · rw [hd0c_supp j (by omega)],
    by rw [hd0K_deg, hd0K_coeff (2 * N)]; exact (hd0c_in (2 * N) (by omega) le_rfl).1.2,
    by rw [hd0K_coeff (N + 1)]; exact (hd0c_in (N + 1) le_rfl (by omega)).1.2,
    by rw [hd0K_coeff (N + 2)]; exact (hd0c_in (N + 2) (by omega) (by omega)).1.2,
    by rw [hpr]; exact lt_trans hσlam_lt_exp hexp_lt_μ,
    by rw [hpr]; exact hμ_lt_lam,
    ⟨by rw [hd0_map, one_div]; exact hd0_eval1,
     by rw [hd0_map, one_div]; exact hd0_deriv_ne,
     fun z hz1 hzne => by
       rw [one_div] at hzne ⊢
       have hz0 : (1 - d0_R.map Complex.ofRealHom).eval z = 0 := by
         rw [Polynomial.eval_sub, Polynomial.eval_one]
         have hmapC : d0_K.map K2C = d0_R.map Complex.ofRealHom := by rw [← hd0_map, Polynomial.map_map]
         rw [← hmapC, hz1, sub_self]
       exact hd0_uniq z hz0 (by simpa using hzne)⟩,
    hq_neg_μ,
    by simp [α],
    fun n hn1 hnN => by
      apply Subtype.val_injective
      simp [α, show n ≠ 0 by omega, Gser, scaleSeries, hGt_van n hn1 hnN],
    fun n hn => by
      simp only [α, show n ≠ 0 by omega, ↓reduceIte]
      have hGt_pos_n : 0 < -PowerSeries.coeff n Gtilde :=
        pos_of_mul_pos_left (lt_trans (by positivity) (hGt_pos n hn)) (pow_nonneg hω_pos.le n)
      have heq : -PowerSeries.coeff n Gser = (-PowerSeries.coeff n Gtilde) * lam₁ ^ n := by
        simp only [Gser, scaleSeries, PowerSeries.coeff_mk]; ring
      change 0 < -PowerSeries.coeff n Gser
      rw [heq]; exact mul_pos hGt_pos_n (pow_pos hlam₁_pos n),
    hF_eq⟩

private lemma derog_Bpoly_coeff_zero {K : Subfield ℝ} {r_derog R : ℕ}
    (L : ℕ) (hL2 : 2 ≤ L)
    (ks : Fin R → ℕ) (ws : Fin R → K) (hks_pos : ∀ j : Fin R, 1 ≤ ks j)
    (a : Polynomial K) (ha0 : a.coeff 0 = 0)
    (vs : Fin R → Polynomial K)
    (d0_K : Polynomial K) (hd0_0 : d0_K.coeff 0 = 0)
    (vstar : Fin (r_derog + 1) → Polynomial K)
    (Us D_polys : Fin r_derog → Polynomial K)
    (hUs_0 : ∀ i : Fin r_derog, (Us i).coeff 0 = 0)
    (hDs_0 : ∀ i : Fin r_derog, (D_polys i).coeff 0 = 0) :
    ∀ x y : Fin (R + r_derog + 2),
      (((1 : Matrix (Fin (R + r_derog + 2)) (Fin (R + r_derog + 2)) (Polynomial K)) -
        derogIB L ks ws a vs d0_K vstar Us D_polys) x y).coeff 0 = 0 := by
  intro x y
  rw [Matrix.sub_apply, Matrix.one_apply, Polynomial.coeff_sub]
  unfold derogIB
  by_cases hx0 : x.val = 0
  · simp only [hx0, ↓reduceDIte]
    by_cases hy0 : y.val = 0
    · have hxy : x = y := Fin.ext (by omega)
      simp [hy0, hxy, ha0]
    · have hxy : x ≠ y := fun h => hy0 (by rw [← h]; exact hx0)
      simp only [hy0, hxy, ↓reduceIte]
      split_ifs
      · simp [Polynomial.coeff_X_pow, show 0 ≠ L - 1 by omega]
      · simp
  · simp only [hx0, ↓reduceDIte]
    by_cases hxR : x.val ≤ R
    · simp only [hxR, ↓reduceDIte]
      by_cases hy0 : y.val = 0
      · have hxy : x ≠ y := fun h => hx0 (by rw [h]; exact hy0)
        simp [hy0, hxy]
      · by_cases hyx : y.val = x.val
        · have hxy : x = y := Fin.ext hyx.symm
          have hkj := hks_pos ⟨x.val - 1, by omega⟩
          simp [hyx, hx0, hxy, Polynomial.coeff_X_pow, show 0 ≠ ks ⟨x.val - 1, by omega⟩ by omega]
        · have hxy : x ≠ y := fun h => hyx (by rw [h])
          simp only [hy0, hyx, hxy, ↓reduceIte]
          split_ifs
          · have hkj := hks_pos ⟨x.val - 1, by omega⟩
            simp [Polynomial.coeff_X_pow, show 0 ≠ ks ⟨x.val - 1, by omega⟩ by omega]
          · simp
    · simp only [hxR, ↓reduceDIte]
      by_cases hxR1 : x.val = R + 1
      · simp only [hxR1, ↓reduceIte]
        by_cases hy0 : y.val = 0
        · have hxy : x ≠ y := fun h => hx0 (by rw [h]; exact hy0)
          simp [hy0, hxy]
        · by_cases hyR1 : y.val = R + 1
          · have hxy : x = y := Fin.ext (by omega)
            simp [hyR1, hxy, hd0_0]
          · have hxy : x ≠ y := fun h => hyR1 (by rw [← h]; exact hxR1)
            simp only [hy0, hyR1, hxy, ↓reduceIte]
            split_ifs
            · simp [hUs_0]
            · simp
            · simp
      · have hx_lt : x.val - (R + 2) < r_derog := by omega
        simp only [hxR1, ↓reduceIte, hx_lt, ↓reduceDIte]
        by_cases hy0 : y.val = 0
        · have hxy : x ≠ y := fun h => hx0 (by rw [h]; exact hy0)
          simp [hy0, hxy]
        · by_cases hyx : y.val = x.val
          · have hxy : x = y := Fin.ext hyx.symm
            simp [hyx, hx0, hxy, hDs_0 ⟨x.val - (R + 2), hx_lt⟩]
          · have hxy : x ≠ y := fun h => hyx (by rw [h])
            simp only [hy0, hyx, hxy, ↓reduceIte]
            split_ifs
            · simp [hUs_0]
            · simp
            · simp

private lemma derog_Bpoly_coeff_nonneg {K : Subfield ℝ} {r_derog R : ℕ}
    (L : ℕ) (ks : Fin R → ℕ) (ws : Fin R → K)
    (hws_nn : ∀ j : Fin R, 0 ≤ ((ws j : K) : ℝ))
    (a : Polynomial K) (ha_nn : ∀ m : ℕ, 0 ≤ ((a.coeff m : K) : ℝ))
    (vs : Fin R → Polynomial K) (hvs_nn : ∀ r : Fin R, ∀ m : ℕ, 0 ≤ (((vs r).coeff m : K) : ℝ))
    (d0_K : Polynomial K) (hd0_nn : ∀ j : ℕ, 0 ≤ ((d0_K.coeff j : K) : ℝ))
    (vstar : Fin (r_derog + 1) → Polynomial K)
    (hvstar_nn : ∀ i : Fin (r_derog + 1), ∀ m : ℕ, 0 ≤ (((vstar i).coeff m : K) : ℝ))
    (Us D_polys : Fin r_derog → Polynomial K)
    (hUs_nn : ∀ i : Fin r_derog, ∀ n : ℕ, 0 ≤ (((Us i).coeff n : K) : ℝ))
    (hDs_nn : ∀ i : Fin r_derog, ∀ n : ℕ, 0 ≤ (((D_polys i).coeff n : K) : ℝ)) :
    ∀ (x y : Fin (R + r_derog + 2)) (n : ℕ),
      0 ≤ ((((1 : Matrix (Fin (R + r_derog + 2)) (Fin (R + r_derog + 2)) (Polynomial K)) -
        derogIB L ks ws a vs d0_K vstar Us D_polys) x y).coeff n : ℝ) := by
  intro x y n
  rw [Matrix.sub_apply, Matrix.one_apply]
  unfold derogIB
  by_cases hx0 : x.val = 0
  · simp only [hx0, ↓reduceDIte]
    by_cases hy0 : y.val = 0
    · have hxy : x = y := Fin.ext (by omega)
      simp only [hy0, hxy, ↓reduceIte, sub_sub_cancel]; exact ha_nn n
    · have hxy : x ≠ y := fun h => hy0 (by rw [← h]; exact hx0)
      simp only [hy0, hxy, ↓reduceIte, zero_sub]
      split_ifs
      · rw [neg_neg, Polynomial.coeff_X_pow]; split_ifs <;> simp
      · simp
  · simp only [hx0, ↓reduceDIte]
    by_cases hxR : x.val ≤ R
    · simp only [hxR, ↓reduceDIte]
      by_cases hy0 : y.val = 0
      · have hxy : x ≠ y := fun h => hx0 (by rw [h]; exact hy0)
        simp only [hy0, hxy, ↓reduceIte, zero_sub, neg_neg]
        cases n with
        | zero => simp
        | succ m => rw [Polynomial.coeff_X_mul]; exact hvs_nn ⟨x.val - 1, by omega⟩ m
      · by_cases hyx : y.val = x.val
        · have hxy : x = y := Fin.ext hyx.symm
          simp only [hyx, hx0, hxy, ↓reduceIte, sub_sub_cancel, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          split_ifs
          · rw [mul_one]; exact hws_nn ⟨x.val - 1, by omega⟩
          · simp
        · have hxy : x ≠ y := fun h => hyx (by rw [h])
          simp only [hy0, hyx, hxy, ↓reduceIte, zero_sub]
          split_ifs
          · rw [neg_neg, Polynomial.coeff_X_pow]; split_ifs <;> simp
          · simp
    · simp only [hxR, ↓reduceDIte]
      by_cases hxR1 : x.val = R + 1
      · simp only [hxR1, ↓reduceIte]
        by_cases hy0 : y.val = 0
        · have hxy : x ≠ y := fun h => hx0 (by rw [h]; exact hy0)
          simp only [hy0, hxy, ↓reduceIte, zero_sub, neg_neg]
          cases n with
          | zero => simp
          | succ m => rw [Polynomial.coeff_X_mul]; exact hvstar_nn 0 m
        · by_cases hyR1 : y.val = R + 1
          · have hxy : x = y := Fin.ext (by omega)
            have hR10 : R + 1 ≠ 0 := by omega
            simp only [hyR1, hR10, hxy, ↓reduceIte, sub_sub_cancel]; exact hd0_nn n
          · have hxy : x ≠ y := fun h => hyR1 (by rw [← h]; exact hxR1)
            simp only [hy0, hyR1, hxy, ↓reduceIte, zero_sub]
            split_ifs
            · rw [neg_neg]; exact hUs_nn _ n
            · simp
            · simp
      · have hx_lt : x.val - (R + 2) < r_derog := by omega
        simp only [hxR1, ↓reduceIte, hx_lt, ↓reduceDIte]
        by_cases hy0 : y.val = 0
        · have hxy : x ≠ y := fun h => hx0 (by rw [h]; exact hy0)
          simp only [hy0, hxy, ↓reduceIte, zero_sub, neg_neg]
          cases n with
          | zero => simp
          | succ m => rw [Polynomial.coeff_X_mul]; exact hvstar_nn ⟨x.val - (R + 2) + 1, by omega⟩ m
        · by_cases hyx : y.val = x.val
          · have hxy : x = y := Fin.ext hyx.symm
            simp only [hyx, hx0, hxy, ↓reduceIte, sub_sub_cancel]
            exact hDs_nn ⟨x.val - (R + 2), hx_lt⟩ n
          · have hxy : x ≠ y := fun h => hyx (by rw [h])
            simp only [hy0, hyx, hxy, ↓reduceIte, zero_sub]
            split_ifs
            · rw [neg_neg]; exact hUs_nn _ n
            · simp
            · simp

private lemma derog_subdiv_isPrimitive {K : Subfield ℝ} {r_derog R aux : ℕ}
    (hr : 1 ≤ r_derog) (L N : ℕ) (hL2 : 2 ≤ L)
    (ks : Fin R → ℕ) (ws : Fin R → K) (hks_pos : ∀ j : Fin R, 1 ≤ ks j)
    (a : Polynomial K) (vs : Fin R → Polynomial K) (d0_K : Polynomial K)
    (hd0_N1 : 0 < ((d0_K.coeff (N + 1) : K) : ℝ))
    (hd0_N2 : 0 < ((d0_K.coeff (N + 2) : K) : ℝ))
    (vstar : Fin (r_derog + 1) → Polynomial K)
    (hvstar_nn : ∀ i : Fin (r_derog + 1), ∀ m : ℕ, 0 ≤ (((vstar i).coeff m : K) : ℝ))
    (hvstar_last_ne : vstar (Fin.last r_derog) ≠ 0)
    (Us D_polys : Fin r_derog → Polynomial K)
    (hUs_1pos : ∀ i : Fin r_derog, 0 < (((Us i).coeff 1 : K) : ℝ))
    (A : Matrix (Fin ((R + r_derog + 2) + aux)) (Fin ((R + r_derog + 2) + aux)) K)
    (hA_nn : ∀ i j, 0 ≤ ((A i j : K) : ℝ))
    (hA_walks : ∀ (x y : Fin (R + r_derog + 2)) (d : ℕ), 1 ≤ d →
      0 < (((((1 : Matrix (Fin (R + r_derog + 2)) (Fin (R + r_derog + 2)) (Polynomial K)) -
        derogIB L ks ws a vs d0_K vstar Us D_polys) x y).coeff d : K) : ℝ) →
      0 < ((A.map (algebraMap K ℝ) ^ d) (Fin.castAdd aux x) (Fin.castAdd aux y)))
    (hA_aux_conn : ∀ w : Fin ((R + r_derog + 2) + aux),
      (∃ (i : Fin (R + r_derog + 2)) (k : ℕ), 0 < ((A.map (algebraMap K ℝ) ^ k) (Fin.castAdd aux i) w)) ∧
      (∃ (j : Fin (R + r_derog + 2)) (k : ℕ), 0 < ((A.map (algebraMap K ℝ) ^ k) w (Fin.castAdd aux j)))) :
    IsPrimitive (A.map (algebraMap K ℝ)) := by
  let D : ℕ := (R + r_derog + 2) + aux
  let A_R : Matrix (Fin D) (Fin D) ℝ := A.map (algebraMap K ℝ)
  set B_poly : Matrix (Fin (R + r_derog + 2)) (Fin (R + r_derog + 2)) (Polynomial K) :=
    1 - derogIB L ks ws a vs d0_K vstar Us D_polys
  let b0 : Fin (R + r_derog + 2) := ⟨R + 1, by omega⟩
  let v₀ : Fin D := Fin.castAdd aux b0
  have hA_R_nn : ∀ x y : Fin D, 0 ≤ A_R x y := fun x y => hA_nn x y
  have hB_b0 : B_poly b0 b0 = d0_K := by
    dsimp only [B_poly, b0]
    rw [Matrix.sub_apply, Matrix.one_apply, ite_eq_left rfl]
    unfold derogIB
    have h2 : ¬ (R + 1 ≤ R) := by omega
    simp [h2]
  have hret1 : 0 < (A_R ^ (N + 1)) v₀ v₀ := by
    apply hA_walks b0 b0 (N + 1) (by omega); rw [hB_b0]; exact hd0_N1
  have hret2 : 0 < (A_R ^ (N + 2)) v₀ v₀ := by
    apply hA_walks b0 b0 (N + 2) (by omega); rw [hB_b0]; exact hd0_N2
  have hstep_base : ∀ idx : ℕ, ∀ hi : idx + 1 < R + r_derog + 2,
      ∃ d : ℕ, 1 ≤ d ∧ 0 < (A_R ^ d) (Fin.castAdd aux ⟨idx, by omega⟩) (Fin.castAdd aux ⟨idx + 1, hi⟩) := by
    intro idx hi
    by_cases h0 : idx = 0
    · refine ⟨L - 1, by omega, hA_walks ⟨idx, by omega⟩ ⟨idx + 1, hi⟩ (L - 1) (by omega) ?_⟩
      have hE : B_poly ⟨idx, by omega⟩ ⟨idx + 1, hi⟩ = Polynomial.X ^ (L - 1) := by
        dsimp only [B_poly]; rw [Matrix.sub_apply, Matrix.one_apply]; unfold derogIB
        simp [h0]
      rw [hE, Polynomial.coeff_X_pow]; simp
    · by_cases hR : idx ≤ R
      · let r : Fin R := ⟨idx - 1, by omega⟩
        refine ⟨ks r, hks_pos r, hA_walks ⟨idx, by omega⟩ ⟨idx + 1, hi⟩ (ks r) (hks_pos r) ?_⟩
        have hE : B_poly ⟨idx, by omega⟩ ⟨idx + 1, hi⟩ = Polynomial.X ^ (ks r) := by
          dsimp only [B_poly]; rw [Matrix.sub_apply, Matrix.one_apply]; unfold derogIB
          have hne : (⟨idx, by omega⟩ : Fin (R + r_derog + 2)) ≠ ⟨idx + 1, hi⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [h0, hR, hne, r]
        rw [hE, Polynomial.coeff_X_pow]; simp
      · by_cases hR1 : idx = R + 1
        · refine ⟨1, le_rfl, hA_walks ⟨idx, by omega⟩ ⟨idx + 1, hi⟩ 1 le_rfl ?_⟩
          have hE : B_poly ⟨idx, by omega⟩ ⟨idx + 1, hi⟩ = Us ⟨0, hr⟩ := by
            dsimp only [B_poly]; rw [Matrix.sub_apply, Matrix.one_apply]; unfold derogIB
            have h3 : 0 < r_derog := by omega
            simp [hR1, h3]
          rw [hE]; exact hUs_1pos ⟨0, hr⟩
        · let j_idx : Fin r_derog := ⟨idx - (R + 2) + 1, by omega⟩
          refine ⟨1, le_rfl, hA_walks ⟨idx, by omega⟩ ⟨idx + 1, hi⟩ 1 le_rfl ?_⟩
          have hE : B_poly ⟨idx, by omega⟩ ⟨idx + 1, hi⟩ = Us j_idx := by
            dsimp only [B_poly]; rw [Matrix.sub_apply, Matrix.one_apply]; unfold derogIB
            have hne : (⟨idx, by omega⟩ : Fin (R + r_derog + 2)) ≠ ⟨idx + 1, hi⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hlt0 : idx - (R + 2) < r_derog := by omega
            have hlt : idx - (R + 2) + 1 < r_derog := j_idx.isLt
            simp [h0, hR, hR1, hne, hlt0, hlt, j_idx]
          rw [hE]; exact hUs_1pos j_idx
  have hback_base : ∃ d : ℕ, 1 ≤ d ∧
      0 < (A_R ^ d) (Fin.castAdd aux ⟨R + r_derog + 1, by omega⟩) (Fin.castAdd aux ⟨0, by omega⟩) := by
    have hex_m : ∃ m : ℕ, (vstar (Fin.last r_derog)).coeff m ≠ 0 := by
      by_contra hall; push Not at hall
      exact hvstar_last_ne (Polynomial.ext fun m => by simp [hall m])
    rcases hex_m with ⟨m, hm_ne⟩
    have hm_pos : 0 < (((vstar (Fin.last r_derog)).coeff m : K) : ℝ) :=
      lt_of_le_of_ne (hvstar_nn (Fin.last r_derog) m) (fun h0 => hm_ne (Subtype.val_injective h0.symm))
    refine ⟨m + 1, by omega, hA_walks ⟨R + r_derog + 1, by omega⟩ ⟨0, by omega⟩ (m + 1) (by omega) ?_⟩
    have hE : B_poly ⟨R + r_derog + 1, by omega⟩ ⟨0, by omega⟩ =
        Polynomial.X * vstar (Fin.last r_derog) := by
      dsimp only [B_poly]; rw [Matrix.sub_apply, Matrix.one_apply]; unfold derogIB
      have hne : (⟨R + r_derog + 1, by omega⟩ : Fin (R + r_derog + 2)) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have h1 : R + r_derog + 1 ≠ 0 := by omega
      have h2 : ¬ (R + r_derog + 1 ≤ R) := by omega
      have h3 : R + r_derog + 1 ≠ R + 1 := by omega
      have hlt0 : R + r_derog + 1 - (R + 2) < r_derog := by omega
      have hfin : (⟨R + r_derog + 1 - (R + 2), hlt0⟩ : Fin r_derog).succ = Fin.last r_derog :=
        Fin.ext (by simp [Fin.succ, Fin.last]; omega)
      simp only [hne, ↓reduceIte, h1, h2, ↓reduceDIte, h3, hlt0, zero_sub, neg_neg, hfin]
    rw [hE, Polynomial.coeff_X_mul]; exact hm_pos
  have hwalk_le : ∀ (a b : Fin (R + r_derog + 2)), a.val ≤ b.val →
      ∃ d : ℕ, 0 < (A_R ^ d) (Fin.castAdd aux a) (Fin.castAdd aux b) := by
    intro a b hab
    suffices h : ∀ s : ℕ, ∀ c : Fin (R + r_derog + 2), c.val = a.val + s →
        ∃ d : ℕ, 0 < (A_R ^ d) (Fin.castAdd aux a) (Fin.castAdd aux c) by
      exact h (b.val - a.val) b (by omega)
    intro s
    induction s with
    | zero =>
      intro c hc; have : c = a := Fin.ext (by omega); subst this
      exact ⟨0, by simp⟩
    | succ s ihs =>
      intro c hc
      let cprev : Fin (R + r_derog + 2) := ⟨a.val + s, by have := c.isLt; omega⟩
      rcases ihs cprev rfl with ⟨d1, hd1⟩
      rcases hstep_base cprev.val (by dsimp [cprev]; have := c.isLt; omega) with ⟨d2, _, hd2⟩
      have hfin : (⟨cprev.val + 1, by dsimp [cprev]; have := c.isLt; omega⟩ : Fin (R + r_derog + 2)) = c :=
        Fin.ext (by dsimp [cprev]; omega)
      rw [hfin] at hd2
      exact ⟨d1 + d2, Companion.matrix_pow_pos_mul A_R hA_R_nn hd1 hd2⟩
  have hbase_conn : ∀ (a b : Fin (R + r_derog + 2)), ∃ d : ℕ, 0 < (A_R ^ d) (Fin.castAdd aux a) (Fin.castAdd aux b) := by
    intro a b
    by_cases hab : a.val ≤ b.val
    · exact hwalk_le a b hab
    · rcases hwalk_le a ⟨R + r_derog + 1, by omega⟩ (by have : a.val < R + r_derog + 2 := a.isLt; simp; omega) with ⟨d1, hd1⟩
      rcases hback_base with ⟨d2, _, hd2⟩
      rcases hwalk_le ⟨0, by omega⟩ b (Nat.zero_le _) with ⟨d3, hd3⟩
      exact ⟨d1 + d2 + d3, Companion.matrix_pow_pos_mul A_R hA_R_nn
        (Companion.matrix_pow_pos_mul A_R hA_R_nn hd1 hd2) hd3⟩
  apply Companion.isPrimitive_of_hub (by dsimp [D]; omega) A_R hA_R_nn v₀
  · intro w
    rcases (hA_aux_conn w).2 with ⟨j, k1, hk1⟩
    rcases hbase_conn j b0 with ⟨k2, hk2⟩
    exact ⟨k1 + k2 + (N + 1), by omega, Companion.matrix_pow_pos_mul A_R hA_R_nn
      (Companion.matrix_pow_pos_mul A_R hA_R_nn hk1 hk2) hret1⟩
  · intro w
    rcases (hA_aux_conn w).1 with ⟨i, k1, hk1⟩
    rcases hbase_conn b0 i with ⟨k2, hk2⟩
    exact ⟨(N + 1) + (k2 + k1), by omega, Companion.matrix_pow_pos_mul A_R hA_R_nn
      hret1 (Companion.matrix_pow_pos_mul A_R hA_R_nn hk2 hk1)⟩
  · exact ⟨N + 1, by omega, hret1⟩
  · intro g hg
    have hd1 : g ∣ (N + 1) := hg (N + 1) (by omega) hret1
    have hd2 : g ∣ (N + 2) := hg (N + 2) (by omega) hret2
    have hsub : g ∣ ((N + 2) - (N + 1)) := Nat.dvd_sub hd2 hd1
    simpa using hsub

/-- Step 4: Takes the output `(a, vs, vstar)` of Lemma A.1 (`C04`), subdivides `1 - derogIB`
via `PolySubdiv.subdiv_poly_matrix`, proves primitivity via `derog_subdiv_isPrimitive`,
and proves `IsNonsingularPart`, `IsShiftEquiv`, and `IsStrongShiftEquiv` via `DerogatorySNF`. -/
private lemma derog_step4_assembly (K : Subfield ℝ)
    {k s r_derog R : ℕ} (hr : 1 ≤ r_derog) (hs_eq : r_derog + 1 = s)
    (B : Matrix (Fin k) (Fin k) K) (hB_ns : IsUnit B.det)
    (qs : Fin s → Polynomial K) (hqs : HasReciprocalInvariantFactors B qs)
    (qs' : Fin (r_derog + 1) → Polynomial K) (hqs'_eq : ∀ i, qs' i = qs (finCongr hs_eq i))
    (hqs'_0 : ∀ i : Fin (r_derog + 1), (qs' i).coeff 0 = 1 ∧ 1 ≤ (qs' i).natDegree)
    (hqs'_div : ∀ i : Fin r_derog, qs' i.castSucc ∣ qs' i.succ)
    (hU hD D_polys Dhat_polys : Fin r_derog → Polynomial K)
    (hD_fac : ∀ i : Fin r_derog, 1 - D_polys i = qs' i.castSucc * hD i * Dhat_polys i)
    (hD_pos_coeffs : ∀ i : Fin r_derog,
      (D_polys i).coeff 0 = 0 ∧ (∀ j, 0 ≤ (((D_polys i).coeff j : K) : ℝ)) ∧
      0 < (((D_polys i).coeff (D_polys i).natDegree : K) : ℝ))
    (hU_pos : ∀ i : Fin r_derog, ∀ j : ℕ, j ≤ (qs' i.castSucc * hU i).natDegree →
      0 < (((qs' i.castSucc * hU i).coeff j : K) : ℝ))
    (hcop_hU_hD : ∀ i j : Fin r_derog, IsCoprime (hU i) (hD j))
    (hcop_hU_Dhat : ∀ i j : Fin r_derog, IsCoprime (hU i) (Dhat_polys j))
    (hcop_q_hD : ∀ i j : Fin r_derog, IsCoprime (qs' i.castSucc) (hD j))
    (hcop_q_Dhat : ∀ i j : Fin r_derog, IsCoprime (qs' i.castSucc) (Dhat_polys j))
    (L N : ℕ) (hL2 : 2 ≤ L)
    (ks : Fin R → ℕ) (ws : Fin R → K)
    (hks_pos : ∀ j : Fin R, 1 ≤ ks j)
    (hws_nn : ∀ j : Fin R, 0 ≤ ((ws j : K) : ℝ))
    (d0_K : Polynomial K) (hd0_0 : d0_K.coeff 0 = 0)
    (hd0_nn : ∀ j : ℕ, 0 ≤ ((d0_K.coeff j : K) : ℝ))
    (hd0_N1 : 0 < ((d0_K.coeff (N + 1) : K) : ℝ))
    (hd0_N2 : 0 < ((d0_K.coeff (N + 2) : K) : ℝ))
    (a : Polynomial K) (vs : Fin R → Polynomial K) (vstar : Fin (r_derog + 1) → Polynomial K)
    (ha0 : a.coeff 0 = 0)
    (ha_nn : ∀ m : ℕ, 0 ≤ ((a.coeff m : K) : ℝ))
    (hvs_nn : ∀ r : Fin R, ∀ m : ℕ, 0 ≤ (((vs r).coeff m : K) : ℝ))
    (hvstar_nn : ∀ i : Fin (r_derog + 1), ∀ m : ℕ, 0 ≤ (((vstar i).coeff m : K) : ℝ))
    (hvstar_dvd : ∀ i : Fin r_derog, qs' i.castSucc ∣ vstar i.succ)
    (hvstar_last_ne : vstar (Fin.last r_derog) ≠ 0)
    (hdet_q : (derogIB L ks ws a vs d0_K vstar
      (fun i => Polynomial.X * qs' i.castSucc * hU i) D_polys).det = ∏ i : Fin (r_derog + 1), qs' i) :
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) K),
      MatrixOverRNonneg K.toSubring (A.map (algebraMap K ℝ)) ∧
      IsPrimitive (A.map (algebraMap K ℝ)) ∧
      IsNonsingularPart B A ∧
      IsShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) ∧
      IsStrongShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) := by
  subst hs_eq
  have hqs'_eq' : qs' = qs := funext fun i => by rw [hqs'_eq]; simp
  let Us : Fin r_derog → Polynomial K := fun i => Polynomial.X * qs' i.castSucc * hU i
  let IB : Matrix (Fin (R + r_derog + 2)) (Fin (R + r_derog + 2)) (Polynomial K) :=
    derogIB L ks ws a vs d0_K vstar Us D_polys
  let B_poly : Matrix (Fin (R + r_derog + 2)) (Fin (R + r_derog + 2)) (Polynomial K) := 1 - IB
  have hUs_0 : ∀ i : Fin r_derog, (Us i).coeff 0 = 0 := fun i => by
    dsimp only [Us]; rw [mul_assoc, Polynomial.coeff_X_mul_zero]
  have hUs_nn : ∀ (i : Fin r_derog) (n : ℕ), 0 ≤ (((Us i).coeff n : K) : ℝ) := fun i n => by
    dsimp only [Us]
    have hre : Polynomial.X * qs' i.castSucc * hU i = Polynomial.X * (qs' i.castSucc * hU i) := by ring
    rw [hre]
    cases n with
    | zero => simp
    | succ m =>
      rw [Polynomial.coeff_X_mul]
      by_cases hm : m ≤ (qs' i.castSucc * hU i).natDegree
      · exact (hU_pos i m hm).le
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have hUs_1pos : ∀ i : Fin r_derog, 0 < (((Us i).coeff 1 : K) : ℝ) := fun i => by
    dsimp only [Us]
    have hre : Polynomial.X * qs' i.castSucc * hU i = Polynomial.X * (qs' i.castSucc * hU i) := by ring
    rw [hre, Polynomial.coeff_X_mul]; exact hU_pos i 0 (Nat.zero_le _)
  have hBpoly_0 : ∀ x y : Fin (R + r_derog + 2), (B_poly x y).coeff 0 = 0 :=
    derog_Bpoly_coeff_zero L hL2 ks ws hks_pos a ha0 vs d0_K hd0_0 vstar Us D_polys hUs_0
      (fun i => (hD_pos_coeffs i).1)
  have hBpoly_nn : ∀ (x y : Fin (R + r_derog + 2)) (n : ℕ), 0 ≤ (((B_poly x y).coeff n : K) : ℝ) :=
    derog_Bpoly_coeff_nonneg L ks ws hws_nn a ha_nn vs hvs_nn d0_K hd0_nn vstar hvstar_nn Us D_polys hUs_nn
      (fun i => (hD_pos_coeffs i).2.1)
  obtain ⟨aux, A, hA_nn, hA_GL_poly, hA_walks, hA_aux_conn⟩ :=
    subdiv_poly_matrix B_poly hBpoly_0 hBpoly_nn
  let D : ℕ := (R + r_derog + 2) + aux
  have hA_prim : IsPrimitive (A.map (algebraMap K ℝ)) :=
    derog_subdiv_isPrimitive hr L N hL2 ks ws hks_pos a vs d0_K hd0_N1 hd0_N2 vstar hvstar_nn
      hvstar_last_ne Us D_polys hUs_1pos A hA_nn hA_walks hA_aux_conn
  -- Laurent cokernel equivalence A ↔ B via PolySubdiv + DerogatorySNF!
  let eK : K ≃+* K.toSubring := subfieldToSubringEquiv K
  let A_sub : Matrix (Fin D) (Fin D) K.toSubring := A.map eK
  let B_sub : Matrix (Fin k) (Fin k) K.toSubring := B.map eK
  let ψ : LaurentPolynomial K →+* LaurentPolynomial K.toSubring := laurentSubfieldToSubring K
  let φ : Polynomial K →+* LaurentPolynomial K.toSubring :=
    ψ.comp (Polynomial.toLaurentAlg (R := K)).toRingHom
  have hGL_map : ∀ {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) (Polynomial K)},
      IsMatGLEquiv M₁ M₂ → IsMatGLEquiv (M₁.map φ) (M₂.map φ) := by
    rintro n M₁ M₂ ⟨U, V, hU, hV, hEq⟩
    refine ⟨U.map φ, V.map φ, isUnit_map_det φ hU, isUnit_map_det φ hV, ?_⟩
    rw [← Matrix.map_mul, ← Matrix.map_mul, hEq]
  have hGL_A_blk : IsMatGLEquiv (charMatLaurent A_sub)
      (blockDiagMat (rfl : (R + r_derog + 2) + aux = D) (IB.map φ) 1) := by
    have h1 := hGL_map hA_GL_poly
    have hLHS : ((1 : Matrix (Fin D) (Fin D) (Polynomial K)) - (Polynomial.X : Polynomial K) • A.map Polynomial.C).map φ =
        charMatLaurent A_sub := by
      ext i j
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        charMatLaurent, A_sub, map_sub, map_mul, φ, ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X, Polynomial.toLaurent_C,
        laurentSubfieldToSubring_T, laurentSubfieldToSubring_C]
      split_ifs <;> simp [eK]
    have hRHS : (blockDiagMat (rfl : (R + r_derog + 2) + aux = D) ((1 : Matrix (Fin (R + r_derog + 2)) (Fin (R + r_derog + 2)) (Polynomial K)) - B_poly) 1).map φ =
        blockDiagMat (rfl : (R + r_derog + 2) + aux = D) (IB.map φ) 1 := by
      have h1mB : (1 : Matrix (Fin (R + r_derog + 2)) (Fin (R + r_derog + 2)) (Polynomial K)) - B_poly = IB := by
        dsimp only [B_poly]; abel
      rw [h1mB]
      ext i j; simp only [Matrix.map_apply, blockDiagMat, Matrix.one_apply]
      split_ifs <;> simp
    rwa [hLHS, hRHS] at h1
  have hSNF_K := derogIB_laurent_glEquiv_diagPolyMat L ks ws a vs d0_K vstar qs' hU hD Dhat_polys D_polys
    (fun i h0 => by have := (hqs'_0 i).1; rw [h0] at this; simp at this)
    hqs'_div hD_fac hvstar_dvd hcop_hU_hD hcop_hU_Dhat hcop_q_hD hcop_q_Dhat hdet_q
  have hSNF_sub : IsMatGLEquiv (IB.map φ) (diagPolyMat (k := R + r_derog + 2) (fun i : Fin (r_derog + 1) => φ (qs' i))) := by
    rcases hSNF_K with ⟨U, V, hU, hV, hEq⟩
    refine ⟨U.map ψ, V.map ψ, isUnit_map_det ψ hU, isUnit_map_det ψ hV, ?_⟩
    have hm := congrArg (Matrix.map · ψ) hEq
    rw [Matrix.map_mul, Matrix.map_mul] at hm
    have hL : (IB.map (Polynomial.toLaurentAlg (R := K)).toRingHom).map ψ = IB.map φ := by ext i j; rfl
    have hR : (diagPolyMat (k := R + r_derog + 2) (fun i : Fin (r_derog + 1) =>
        (Polynomial.toLaurentAlg (R := K)).toRingHom (qs' i))).map ψ =
        diagPolyMat (k := R + r_derog + 2) (fun i : Fin (r_derog + 1) => φ (qs' i)) := by
      ext i j; simp only [Matrix.map_apply, diagPolyMat]; split_ifs <;> simp [φ, ψ]
    rwa [hL, hR] at hm
  have hGL_B : IsMatGLEquiv (charMatLaurent B_sub) (diagPolyMat (k := k) (fun i : Fin (r_derog + 1) => φ (qs' i))) := by
    rcases hqs.2.2.2.2 with ⟨U, V, hU, hV, hUV⟩
    refine ⟨U.map φ, V.map φ, isUnit_map_det φ hU, isUnit_map_det φ hV, ?_⟩
    have hm := congrArg (Matrix.map · φ) hUV
    rw [Matrix.map_mul, Matrix.map_mul] at hm
    have hL : ((1 : Matrix (Fin k) (Fin k) (Polynomial K)) - (Polynomial.X : Polynomial K) • B.map Polynomial.C).map φ =
        charMatLaurent B_sub := by
      ext i j
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        charMatLaurent, B_sub, map_sub, map_mul, φ, ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X, Polynomial.toLaurent_C,
        laurentSubfieldToSubring_T, laurentSubfieldToSubring_C]
      split_ifs <;> simp [eK]
    have hR : (diagPolyMat (k := k) qs).map φ = diagPolyMat (k := k) (fun i : Fin (r_derog + 1) => φ (qs' i)) := by
      rw [hqs'_eq']; ext i j; simp only [Matrix.map_apply, diagPolyMat]; split_ifs <;> simp
    rwa [hL, hR] at hm
  rcases glEquiv_coker_equiv _ _ hGL_A_blk with ⟨e1⟩
  rcases blockDiagMat_id_coker_equiv (rfl : (R + r_derog + 2) + aux = D) (IB.map φ) with ⟨e2⟩
  rcases glEquiv_coker_equiv _ _ hSNF_sub with ⟨e3⟩
  rcases diagPolyMat_coker_equiv_pi (by omega : r_derog + 1 ≤ R + r_derog + 2)
    (fun i : Fin (r_derog + 1) => φ (qs' i)) with ⟨e4⟩
  rcases glEquiv_coker_equiv _ _ hGL_B with ⟨e5⟩
  rcases diagPolyMat_coker_equiv_pi hqs.2.1 (fun i : Fin (r_derog + 1) => φ (qs' i)) with ⟨e6⟩
  let e_coker : laurentCoker A_sub ≃ₗ[LaurentPolynomial K.toSubring] laurentCoker B_sub :=
    (((e1.trans e2).trans e3).trans e4).trans (e5.trans e6).symm
  have hSE_AB : IsShiftEquiv K.toSubring (A_sub.map K.toSubring.subtype) (B_sub.map K.toSubring.subtype) :=
    laurentCoker_equiv_imp_isShiftEquiv A_sub B_sub e_coker
  have hA_sub_map : A_sub.map K.toSubring.subtype = A.map (algebraMap K ℝ) := by ext i j; rfl
  have hB_sub_map : B_sub.map K.toSubring.subtype = B.map (algebraMap K ℝ) := by ext i j; rfl
  have hSE_BA : IsShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) := by
    rw [hA_sub_map, hB_sub_map] at hSE_AB
    exact isShiftEquiv_symm K.toSubring hSE_AB
  rcases isShiftEquiv_imp_nonsingularPartsSimilar_and_sse hSE_BA with ⟨hNS_sim, hSSE_BA⟩
  exact ⟨D, A, fun i j => ⟨(A i j).2, hA_nn i j⟩, hA_prim,
    isNonsingularPart_of_isUnit_and_nsSimilar hB_ns hNS_sim, hSE_BA, hSSE_BA⟩

/-! ### Part 4: Main Theorem 2 (`C05`) and Remark 3.3 (`C06`) -/

/-- **C05 — Theorem 2 (Section 3) PROVED:**
Derogatory Generalized Spectral Theorem over every subfield `K \subseteq \mathbb{R}`. -/
theorem theorem_2_derogatory_subfield_gsc_proved (K : Subfield ℝ)
    {k s : ℕ} (B : Matrix (Fin k) (Fin k) K) (Λ : Fin k → ℂ) (qs : Fin s → Polynomial K)
    (hk : 1 ≤ k) (hB_ns : IsUnit B.det)
    (hspec : HasNonzeroSpectrum (B.map (algebraMap K ℝ)) Λ)
    (hBH : SatisfiesBH K.toSubring Λ)
    (hqs : HasReciprocalInvariantFactors B qs)
    (hno_pos : ∀ i : Fin s, i.val + 1 < s → ∀ r : ℝ, 0 < r →
      ((qs i).map (algebraMap K ℝ)).eval r ≠ 0) :
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) K),
      MatrixOverRNonneg K.toSubring (A.map (algebraMap K ℝ)) ∧
      IsPrimitive (A.map (algebraMap K ℝ)) ∧
      IsNonsingularPart B A ∧
      IsShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) ∧
      IsStrongShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) := by
  by_cases hs1 : s = 1
  · subst hs1
    let e : K ≃+* K.toSubring := subfieldToSubringEquiv K
    let B_R : Matrix (Fin k) (Fin k) K.toSubring := B.map e
    have hB_map : B_R.map K.toSubring.subtype = B.map (algebraMap K ℝ) := by ext i j; rfl
    have hcyc : HasCyclicLaurentCoker B_R := hasCyclicLaurentCoker_of_diag_one B qs hqs
    rcases theorem_1_cyclic_cokernel_gsc_proved K.toSubring (subfield_toSubring_ne_bot K)
        B_R Λ hk (by rwa [hB_map]) hBH hcyc with
      ⟨D, A_real, hA_nn, hA_prim, _, hSE, _, hK_part⟩
    rcases hK_part K rfl with ⟨hSSE, hNS_sim⟩
    let A : Matrix (Fin D) (Fin D) K := fun i j => ⟨A_real i j, (hA_nn i j).1⟩
    have hA_map : A.map (algebraMap K ℝ) = A_real := by ext i j; rfl
    have hNS : NonsingularPartsSimilar B A := hNS_sim B A (fun _ _ => rfl) (fun _ _ => rfl)
    refine ⟨D, A, by rwa [hA_map], by rwa [hA_map],
      isNonsingularPart_of_isUnit_and_nsSimilar hB_ns hNS, ?_, ?_⟩
    · rw [hA_map]; rwa [hB_map] at hSE
    · rw [hA_map]; rwa [hB_map] at hSSE
  · have hs2 : 2 ≤ s := by have := hqs.1; omega
    have hk2 : 2 ≤ k := by have := hqs.2.1; omega
    let r_derog : ℕ := s - 1
    have hr : 1 ≤ r_derog := by dsimp [r_derog]; omega
    have hs_eq : r_derog + 1 = s := by dsimp [r_derog]; omega
    let qs' : Fin (r_derog + 1) → Polynomial K := fun i => qs (finCongr hs_eq i)
    let q : Polynomial K := ∏ i : Fin (r_derog + 1), qs' i
    let K2R : K →+* ℝ := algebraMap K ℝ
    let K2C : K →+* ℂ := Complex.ofRealHom.comp (algebraMap K ℝ)
    have hqs'_0 : ∀ i : Fin (r_derog + 1), (qs' i).coeff 0 = 1 ∧ 1 ≤ (qs' i).natDegree :=
      fun i => hqs.2.2.1 (finCongr hs_eq i)
    have hqs'_div : ∀ i : Fin r_derog, qs' i.castSucc ∣ qs' i.succ := fun i => by
      have hi_lt : (finCongr hs_eq i.castSucc).val + 1 < s := by have := i.isLt; simp; omega
      have h1 := hqs.2.2.2.1 (finCongr hs_eq i.castSucc) hi_lt
      have hfin : (⟨(finCongr hs_eq i.castSucc).val + 1, hi_lt⟩ : Fin s) = finCongr hs_eq i.succ :=
        Fin.ext (by simp)
      rwa [hfin] at h1
    have hno_pos' : ∀ i : Fin r_derog, ∀ r : ℝ, 0 < r → ((qs' i.castSucc).map K2R).eval r ≠ 0 := fun i r hr0 =>
      hno_pos (finCongr hs_eq i.castSucc) (by have := i.isLt; simp; omega) r hr0
    have hq_qPoly : q.map K2C = qPoly Λ := by
      have hprod_eq : q = ∏ i : Fin s, qs i := Fintype.prod_equiv (finCongr hs_eq) _ _ fun _ => rfl
      rw [hprod_eq]; exact prod_qs_eq_qPoly B Λ qs hspec hqs
    have hqR_qPoly : (q.map K2R).map Complex.ofRealHom = qPoly Λ := by
      rw [Polynomial.map_map]; exact hq_qPoly
    have hBH_orig := hBH
    obtain ⟨h_nz, ⟨i₀, lam₁, hlam₁_pos, hΛi₀, hdom⟩, _, _⟩ := hBH
    have hpr : perronRoot Λ = lam₁ := Companion.perronRoot_eq_of_perron hlam₁_pos hΛi₀ hdom
    obtain ⟨hρ_pos, hρ_lt, hρ_le, _⟩ := Companion.secondaryRadius_spec hk2 h_nz hlam₁_pos hΛi₀ hdom
    rw [hpr] at hρ_lt
    set ρ : ℝ := secondaryRadius Λ
    have hqs'_roots : ∀ i : Fin r_derog, ∀ ζ : ℂ, ((qs' i.castSucc).map K2C).eval ζ = 0 → 1 / ρ ≤ ‖ζ‖ := by
      intro i ζ hζ
      have hq_ev : (qPoly Λ).eval ζ = 0 := by
        rw [← hq_qPoly]
        rcases Finset.dvd_prod_of_mem (fun j : Fin (r_derog + 1) => qs' j) (Finset.mem_univ i.castSucc) with ⟨c, hc⟩
        have hm := congrArg (Polynomial.map K2C) hc
        rw [Polynomial.map_mul] at hm; rw [hm, Polynomial.eval_mul, hζ, zero_mul]
      unfold qPoly at hq_ev
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hq_ev
      rcases hq_ev with ⟨j, _, hj0⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hj0
      have h1 : Λ j * ζ = 1 := (sub_eq_zero.mp hj0).symm
      have hj_ne_i0 : j ≠ i₀ := by
        intro heq; subst heq; rw [hΛi₀] at h1
        have hζ_eq : ζ = ((1 / lam₁ : ℝ) : ℂ) := by
          apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hlam₁_pos.ne')
          rw [h1]; push_cast; field_simp [hlam₁_pos.ne']
        rw [hζ_eq] at hζ
        have hreal : ((qs' i.castSucc).map K2R).eval (1 / lam₁) = 0 := by
          apply Complex.ofReal_injective
          rw [← Complex.ofRealHom_eq_coe, ← Polynomial.eval_map_apply, Polynomial.map_map]; exact hζ
        exact hno_pos' i (1 / lam₁) (one_div_pos.mpr hlam₁_pos) hreal
      have hnorm : ‖Λ j‖ * ‖ζ‖ = 1 := by rw [← norm_mul, h1, norm_one]
      rw [eq_inv_of_mul_eq_one_right hnorm, one_div]
      exact inv_anti₀ (norm_pos_iff.mpr (h_nz j)) (hρ_le j hj_ne_i0)
    obtain ⟨N, hN10, h_cond1, h_cond2, h_cond3⟩ := exists_N_for_derog K.toSubring Λ hk2 hBH_orig
    set σ : ℝ := Real.sqrt (ρ / lam₁)
    have hτ_pos : 0 < ρ / lam₁ := div_pos hρ_pos hlam₁_pos
    have hτ_lt1 : ρ / lam₁ < 1 := (div_lt_one hlam₁_pos).mpr hρ_lt
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hτ_pos
    have hσ_lt1 : σ < 1 := by
      have : σ ^ 2 < 1 ^ 2 := by rw [Real.sq_sqrt hτ_pos.le, one_pow]; exact hτ_lt1
      nlinarith
    have hρ_lt_σlam : ρ < σ * lam₁ := by
      have : ρ / lam₁ < σ := by
        have : (ρ / lam₁) ^ 2 < σ ^ 2 := by rw [Real.sq_sqrt hτ_pos.le]; nlinarith
        nlinarith
      exact (div_lt_iff₀ hlam₁_pos).mp this
    let ε_tot : ℝ := min (1 / (800 * (N : ℝ))) (1 / (96 * (N : ℝ) * dickmanC1))
    let δ_D : ℝ := min (1 / 4) (min (Real.log 2 / (4 * (r_derog : ℝ))) (ε_tot / (8 * (r_derog : ℝ))))
    have hδ_D_pos : 0 < δ_D := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hC1 : 0 < dickmanC1 := by unfold dickmanC1; positivity
      have hrpos : (0 : ℝ) < (r_derog : ℝ) := by exact_mod_cast (by omega : 0 < r_derog)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hε : 0 < ε_tot := lt_min (by positivity) (by positivity)
      exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    -- Step 1
    obtain ⟨hU, hD, Vbar, D_polys, Dhat_polys, ρD, hρD_ord, hρD_desc, hD_fac, hD_deg_gt, hD_van,
      hD_pos_coeffs, hVbar_pos, hVbar_mul, hU_pos, hD_qstar_pos, hhD_pos, hD_hD_roots, hD_roots,
      hcop_V, hcop_hD_hD, hcop_hD_Dhat, hcop_Dhat_Dhat, hcop_q_Dhat, hcop_q_hD,
      hcop_hU_Dhat, hcop_hU_hD, hD_l1⟩ :=
      derog_step1_build K hr qs' hqs'_0 hqs'_div hno_pos' lam₁ ρ σ δ_D
        hρ_pos hlam₁_pos hσ_pos hρ_lt_σlam (by nlinarith) hδ_D_pos N hqs'_roots
    -- Step 2
    obtain ⟨R, ks, ws, d0_K, μ, α, hks_pos, hws_le, hd0_deg, hd0_0, hd0_nn, hd0_top,
      hd0_N1, hd0_N2, hσlam_lt_μ, hμ_lt_lam, hd0_root, hq_neg_μ, hα0, hα_init, hα_pos, hF_eq⟩ :=
      derog_step2_positivity K hk2 hr Λ hBH_orig q hqR_qPoly N hN10 h_cond1 h_cond2 h_cond3
        D_polys hD_van (by rw [hpr]; exact hD_l1)
    rw [hpr] at hσlam_lt_μ hμ_lt_lam
    -- Step 3 (`C04` Lemma A.1)
    have hq_neg_D : ∀ i : Fin r_derog, (q.map K2R).eval (1 / ρD i) < 0 := fun i => by
      rw [one_div]
      exact Companion.qR_eval_neg_of_between hlam₁_pos hΛi₀ hρ_pos hρ_le
        (hρD_ord i).1 (hρD_ord i).2.2 (q.map K2R) hqR_qPoly
    obtain ⟨L₀, hpeel⟩ := lemma_A_1_inductive_peeling_proved K hr qs' hqs'_0 hqs'_div q rfl
      lam₁ ρ hρ_pos hρ_lt hU hD Vbar D_polys Dhat_polys ρD
      (fun i => ⟨(hρD_ord i).1, (hρD_ord i).2.2⟩) hρD_desc
      hD_fac hD_deg_gt hD_pos_coeffs hVbar_pos hVbar_mul hU_pos hD_qstar_pos hhD_pos hD_hD_roots hD_roots
      ks ws hks_pos (fun j => ⟨(hws_le j).1, lt_of_le_of_lt (hws_le j).2
        (pow_lt_pow_left₀ (by linarith [(hρD_ord ⟨r_derog - 1, Nat.sub_lt hr Nat.zero_lt_one⟩).1])
          (by positivity) (by have := hks_pos j; omega : ks j ≠ 0))⟩)
      d0_K μ N hd0_deg hd0_0 hd0_nn hd0_top (fun i => lt_trans (hρD_ord i).2.1 hσlam_lt_μ) hμ_lt_lam
      hd0_root hq_neg_μ hq_neg_D hcop_V hcop_hD_hD hcop_hD_Dhat hcop_Dhat_Dhat hcop_q_Dhat hcop_q_hD
      hcop_hU_Dhat hcop_hU_hD α hα0 hα_init hα_pos hF_eq
    let L : ℕ := max L₀ 2
    obtain ⟨a, vs, vstar, ha0, _, _, ha_nn, hvs_nn, hvstar_nn, hvstar_dvd, hvstar_last_ne, hdet_q⟩ :=
      hpeel L (le_max_left _ _)
    -- Step 4
    exact derog_step4_assembly K hr hs_eq B hB_ns qs hqs qs' (fun _ => rfl) hqs'_0 hqs'_div
      hU hD D_polys Dhat_polys hD_fac hD_pos_coeffs hU_pos hcop_hU_hD hcop_hU_Dhat
      (fun i j => (hcop_q_hD j).of_isCoprime_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i.castSucc)))
      (fun i j => (hcop_q_Dhat j).of_isCoprime_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i.castSucc)))
      L N (le_max_right _ _) ks ws hks_pos (fun j => (hws_le j).1.le)
      d0_K hd0_0 hd0_nn hd0_N1 hd0_N2 a vs vstar ha0 ha_nn hvs_nn hvstar_nn hvstar_dvd hvstar_last_ne hdet_q

/-- **C06 — Remark 3.3 (Section 3) PROVED:**
Singular matrices in Theorem 2: if `B \in M_n(K)` has nonsingular part `B_{\mathrm{ns}}`
satisfying Theorem 2's hypotheses, then `B` is `SE-K` and `SSE-K` to the same primitive `A`. -/
theorem remark_3_3_singular_derog_proved (K : Subfield ℝ)
    {n k s : ℕ} (B : Matrix (Fin n) (Fin n) K) (B_ns : Matrix (Fin k) (Fin k) K)
    (Λ : Fin k → ℂ) (qs : Fin s → Polynomial K)
    (hk : 1 ≤ k) (hns : IsNonsingularPart B_ns B)
    (hspec : HasNonzeroSpectrum (B_ns.map (algebraMap K ℝ)) Λ)
    (hBH : SatisfiesBH K.toSubring Λ)
    (hqs : HasReciprocalInvariantFactors B_ns qs)
    (hno_pos : ∀ i : Fin s, i.val + 1 < s → ∀ r : ℝ, 0 < r →
      ((qs i).map (algebraMap K ℝ)).eval r ≠ 0) :
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) K),
      MatrixOverRNonneg K.toSubring (A.map (algebraMap K ℝ)) ∧
      IsPrimitive (A.map (algebraMap K ℝ)) ∧
      IsNonsingularPart B_ns A ∧
      IsShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) ∧
      IsStrongShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) := by
  obtain ⟨D, A, hA_nn, hA_prim, hns_A, _, _⟩ :=
    theorem_2_derogatory_subfield_gsc_proved K B_ns Λ qs hk hns.1 hspec hBH hqs hno_pos
  have hsim : NonsingularPartsSimilar B A := ⟨k, B_ns, hns, hns_A⟩
  obtain ⟨hSSE, hSE⟩ := nonsingularPartsSimilar_imp_sse_and_se hsim
  exact ⟨D, A, hA_nn, hA_prim, hns_A, hSE, hSSE⟩

end BoyleHandelmanGSC.Proofs
