/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
public import BoyleHandelmanGSC.Defs.Construction
public import BoyleHandelmanGSC.Companion.DenseRing
public import BoyleHandelmanGSC.Companion.PerronFrobenius
public import BoyleHandelmanGSC.Proofs.VertexReplace
public import BoyleHandelmanGSC.Proofs.PrePeelCore
public import BoyleHandelmanGSC.Proofs.PrePeelAlg
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

namespace BoyleHandelmanGSC.PrePeel

open BoyleHandelmanGSC
open BoyleHandelmanGSC.Companion

/-! ### Part 1: Direct-sum & subfield utility lemmas -/

private lemma coe_2_K {K : Subfield ℝ} : ((2 : K) : ℝ) = 2 := map_ofNat K.subtype 2
private lemma coe_3_K {K : Subfield ℝ} : ((3 : K) : ℝ) = 3 := map_ofNat K.subtype 3
private lemma coe_5_K {K : Subfield ℝ} : ((5 : K) : ℝ) = 5 := map_ofNat K.subtype 5
private lemma coe_6_K {K : Subfield ℝ} : ((6 : K) : ℝ) = 6 := map_ofNat K.subtype 6
private lemma coe_8_K {K : Subfield ℝ} : ((8 : K) : ℝ) = 8 := map_ofNat K.subtype 8

lemma subfield_toSubring_ne_bot (K : Subfield ℝ) : K.toSubring ≠ ⊥ := by
  intro hbot
  have hhalf : ((2 : K)⁻¹ : ℝ) ∈ K.toSubring := ((2 : K)⁻¹).2
  rw [hbot, mem_bot_iff_exists_int] at hhalf
  rcases hhalf with ⟨n, hn⟩
  have h2 : ((2 : K)⁻¹ : ℝ) = (1 / 2 : ℝ) := by
    rw [coe_2_K]; norm_num
  rw [h2] at hn
  have h2n : (2 * n : ℤ) = 1 := by
    have : ((2 * n : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

lemma zHalfGamma_ne_bot (γ : ℝ) : zHalfGamma γ ≠ ⊥ := by
  intro hbot
  have hhalf : (1 / 2 : ℝ) ∈ zHalfGamma γ := Subring.subset_closure (Set.mem_insert _ _)
  rw [hbot, mem_bot_iff_exists_int] at hhalf
  rcases hhalf with ⟨n, hn⟩
  have h2n : (2 * n : ℤ) = 1 := by
    have : ((2 * n : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

lemma subfield_closure_zHalfGamma (γ : ℝ) :
    Subfield.closure (zHalfGamma γ : Set ℝ) = ratAdjoin γ := by
  apply le_antisymm
  · rw [Subfield.closure_le]
    have hsub : zHalfGamma γ ≤ (ratAdjoin γ).toSubring := by
      unfold zHalfGamma
      rw [Subring.closure_le]
      intro x hx
      rcases hx with hx | hx
      · rw [hx]
        change (1 / 2 : ℝ) ∈ ratAdjoin γ
        have h2 : (2 : ℝ) ∈ ratAdjoin γ := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num]
          exact (ratAdjoin γ).add_mem (ratAdjoin γ).one_mem (ratAdjoin γ).one_mem
        exact (ratAdjoin γ).div_mem (ratAdjoin γ).one_mem h2
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact Subfield.subset_closure (Set.mem_singleton γ)
    exact hsub
  · unfold ratAdjoin
    rw [Subfield.closure_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact Subfield.subset_closure (Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton γ)))

/-- Split the head block `Bs 0` from a `(r + 1)`-block direct sum. -/
lemma directSum_split_head {K : Subfield ℝ} {k r : ℕ} {dims : Fin (r + 1) → ℕ}
    {B_ns : Matrix (Fin k) (Fin k) K}
    {Bs : (i : Fin (r + 1)) → Matrix (Fin (dims i)) (Fin (dims i)) K}
    (hdecomp : SimilarToDirectSum B_ns Bs) :
    ∃ (k_tail : ℕ) (hk : dims 0 + k_tail = k)
      (B_tail : Matrix (Fin k_tail) (Fin k_tail) K),
      SimilarToDirectSum B_tail (fun i : Fin r => Bs i.succ) ∧
      MatrixSimilar B_ns (blockDiagMat hk (Bs 0) B_tail) := by
  rcases hdecomp with ⟨e, hsim⟩
  let IdxTail := Σ i : Fin r, Fin (dims i.succ)
  let k_tail := Fintype.card IdxTail
  let eTail : IdxTail ≃ Fin k_tail := Fintype.equivFin IdxTail
  let eSplit : (Fin (dims 0) ⊕ IdxTail) ≃ (Σ i : Fin (r + 1), Fin (dims i)) :=
    { toFun := fun x => match x with
        | Sum.inl a => ⟨0, a⟩
        | Sum.inr ⟨i, a⟩ => ⟨i.succ, a⟩
      invFun := fun ⟨i, a⟩ =>
        Fin.cases (motive := fun i => Fin (dims i) → Fin (dims 0) ⊕ IdxTail)
          (fun a => Sum.inl a) (fun j a => Sum.inr ⟨j, a⟩) i a
      left_inv := fun x => by rcases x with a | ⟨i, a⟩ <;> simp
      right_inv := fun ⟨i, a⟩ => by revert a; refine Fin.cases (fun _ => rfl) (fun _ _ => rfl) i }
  have hk : dims 0 + k_tail = k := by
    have h1 := Fintype.card_congr (eSplit.trans e)
    simpa [Fintype.card_sum, k_tail] using h1
  let B_tail : Matrix (Fin k_tail) (Fin k_tail) K :=
    (directSumMat (fun i : Fin r => Bs i.succ)).reindex eTail eTail
  refine ⟨k_tail, hk, B_tail, ⟨eTail, sim_refl _⟩, ?_⟩
  let eAll : (Fin (dims 0) ⊕ Fin k_tail) ≃ Fin k :=
    (Equiv.sumCongr (Equiv.refl _) eTail.symm).trans (eSplit.trans e)
  let eBD : (Fin (dims 0) ⊕ Fin k_tail) ≃ Fin k := finSumFinEquiv.trans (finCongr hk)
  let σ : Equiv.Perm (Fin k) := eBD.symm.trans eAll
  have hre : (directSumMat Bs).reindex e e = (blockDiagMat hk (Bs 0) B_tail).reindex σ σ := by
    rw [blockDiagMat_eq_reindex_fromBlocks hk]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hsym : ∀ x : Fin k, eBD.symm (σ.symm x) = eAll.symm x := fun x => by
      simp [σ]
    change directSumMat Bs (e.symm i) (e.symm j) =
      Matrix.fromBlocks (Bs 0) 0 0 B_tail (eBD.symm (σ.symm i)) (eBD.symm (σ.symm j))
    rw [hsym i, hsym j]
    have he_symm : ∀ x : Fin k, e.symm x = eSplit ((Equiv.sumCongr (Equiv.refl _) eTail.symm) (eAll.symm x)) := by
      intro x; apply e.injective
      rw [Equiv.apply_symm_apply]
      exact (eAll.apply_symm_apply x).symm
    cases hi : eAll.symm i with
    | inl a =>
      have hei : e.symm i = ⟨0, a⟩ := by rw [he_symm i, hi]; rfl
      cases hj : eAll.symm j with
      | inl b =>
        have hej : e.symm j = ⟨0, b⟩ := by rw [he_symm j, hj]; rfl
        rw [hei, hej]; simp [directSumMat]
      | inr b =>
        have hej : e.symm j = ⟨(eTail.symm b).1.succ, (eTail.symm b).2⟩ := by rw [he_symm j, hj]; rfl
        rw [hei, hej]
        simp only [directSumMat, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        exact dite_eq_right_iff.mpr fun h => absurd h (Fin.succ_ne_zero _).symm
    | inr a =>
      have hei : e.symm i = ⟨(eTail.symm a).1.succ, (eTail.symm a).2⟩ := by rw [he_symm i, hi]; rfl
      cases hj : eAll.symm j with
      | inl b =>
        have hej : e.symm j = ⟨0, b⟩ := by rw [he_symm j, hj]; rfl
        rw [hei, hej]; simp [directSumMat]
      | inr b =>
        have hej : e.symm j = ⟨(eTail.symm b).1.succ, (eTail.symm b).2⟩ := by rw [he_symm j, hj]; rfl
        rw [hei, hej]
        simp only [directSumMat, B_tail, Matrix.fromBlocks_apply₂₂, Matrix.reindex_apply,
          Matrix.submatrix_apply, Fin.succ_inj]
        rcases eTail.symm a with ⟨ia, xa⟩
        rcases eTail.symm b with ⟨ib, xb⟩
        dsimp only
        split_ifs with h1
        · subst h1; rfl
        · rfl
  exact sim_trans hsim (by rw [hre]; exact sim_reindex_perm σ _)

/-- Blockwise `IsNonsingularPart` lifts to finite direct sums (induction on `r`). -/
lemma directSum_isNonsingularPart_of_blocks {K : Subfield ℝ} :
    ∀ (r : ℕ) {k_all d_all : ℕ} {b_dims c_dims : Fin r → ℕ}
      {Bs : (i : Fin r) → Matrix (Fin (b_dims i)) (Fin (b_dims i)) K}
      {Cs : (i : Fin r) → Matrix (Fin (c_dims i)) (Fin (c_dims i)) K}
      {B_all : Matrix (Fin k_all) (Fin k_all) K}
      {C_all : Matrix (Fin d_all) (Fin d_all) K},
      SimilarToDirectSum B_all Bs →
      SimilarToDirectSum C_all Cs →
      (∀ i : Fin r, IsNonsingularPart (Bs i) (Cs i)) →
      IsNonsingularPart B_all C_all := by
  intro r
  induction r with
  | zero =>
    intro k_all d_all b_dims c_dims Bs Cs B_all C_all hB hC _
    rcases hB with ⟨eB, _⟩
    rcases hC with ⟨eC, _⟩
    have hk0 : k_all = 0 := by simpa using (Fintype.card_congr eB).symm
    have hd0 : d_all = 0 := by simpa using (Fintype.card_congr eC).symm
    subst hk0; subst hd0
    refine ⟨by simp, 0, rfl, 0, by ext a; exact Fin.elim0 a, ?_⟩
    have heq : C_all = blockDiagMat rfl B_all (0 : Matrix (Fin 0) (Fin 0) K) := by ext i; exact Fin.elim0 i
    rw [heq]; exact sim_refl _
  | succ r ih =>
    intro k_all d_all b_dims c_dims Bs Cs B_all C_all hB hC hns
    obtain ⟨k_tail, hk, B_tail, hB_tail, hB_sim⟩ := directSum_split_head hB
    obtain ⟨d_tail, hd, C_tail, hC_tail, hC_sim⟩ := directSum_split_head hC
    have htail_ns : IsNonsingularPart B_tail C_tail :=
      ih hB_tail hC_tail (fun i => hns i.succ)
    have hbd_ns : IsNonsingularPart (blockDiagMat hk (Bs 0) B_tail) (blockDiagMat hd (Cs 0) C_tail) :=
      isNonsingularPart_blockDiag_of_both hk hd (hns 0) htail_ns
    exact isNonsingularPart_of_sim_left (isNonsingularPart_of_sim_right hbd_ns hC_sim) (sim_symm hB_sim)

/-- Dependent `Fin.cons` for families of square matrices. -/
def matCons {K : Type*} {a s : ℕ} {dims : Fin s → ℕ}
    (A : Matrix (Fin a) (Fin a) K)
    (Bs : (i : Fin s) → Matrix (Fin (dims i)) (Fin (dims i)) K) :
    (i : Fin (s + 1)) → Matrix (Fin (Fin.cons (α := fun _ => ℕ) a dims i)) (Fin (Fin.cons (α := fun _ => ℕ) a dims i)) K :=
  Fin.cases (motive := fun i => Matrix (Fin (Fin.cons (α := fun _ => ℕ) a dims i)) (Fin (Fin.cons (α := fun _ => ℕ) a dims i)) K) A Bs

/-- Characteristic polynomial of a `1×1` matrix `(c)` over a field. -/
private lemma charpoly_fin_one {F : Type*} [Field F] (c : F) :
    (Matrix.of (fun _ _ : Fin 1 => c)).charpoly = Polynomial.X - Polynomial.C c := by
  simp [Matrix.charpoly, Matrix.charmatrix]

/-- Build `SimilarToDirectSum` for a block-diagonal `A ⊕ C` where `SimilarToDirectSum C Bs`. -/
lemma similarToDirectSum_cons {K : Subfield ℝ} {a m k s : ℕ} (hm : a + m = k)
    {A : Matrix (Fin a) (Fin a) K} {C : Matrix (Fin m) (Fin m) K}
    {dims : Fin s → ℕ} {Bs : (i : Fin s) → Matrix (Fin (dims i)) (Fin (dims i)) K}
    (hC : SimilarToDirectSum C Bs) :
    SimilarToDirectSum (blockDiagMat hm A C) (matCons A Bs) := by
  rcases hC with ⟨eC, hCsim⟩
  let dims' : Fin (s + 1) → ℕ := Fin.cons a dims
  let Bs' : (i : Fin (s + 1)) → Matrix (Fin (dims' i)) (Fin (dims' i)) K := matCons A Bs
  let eSplit : (Fin a ⊕ Σ i : Fin s, Fin (dims i)) ≃ (Σ i : Fin (s + 1), Fin (dims' i)) :=
    { toFun := fun x => match x with
        | Sum.inl t => ⟨0, t⟩
        | Sum.inr ⟨i, t⟩ => ⟨i.succ, t⟩
      invFun := fun ⟨i, t⟩ =>
        Fin.cases (motive := fun i => Fin (dims' i) → Fin a ⊕ Σ j : Fin s, Fin (dims j))
          (fun t => Sum.inl t) (fun j t => Sum.inr ⟨j, t⟩) i t
      left_inv := fun x => by rcases x with t | ⟨i, t⟩ <;> simp
      right_inv := fun ⟨i, t⟩ => by revert t; refine Fin.cases (fun _ => rfl) (fun _ _ => rfl) i }
  let eBD : (Fin a ⊕ Fin m) ≃ Fin k := finSumFinEquiv.trans (finCongr hm)
  let e : (Σ i : Fin (s + 1), Fin (dims' i)) ≃ Fin k :=
    (eSplit.symm.trans (Equiv.sumCongr (Equiv.refl _) eC)).trans eBD
  refine ⟨e, ?_⟩
  have hre : (directSumMat Bs').reindex e e = blockDiagMat hm A ((directSumMat Bs).reindex eC eC) := by
    rw [blockDiagMat_eq_reindex_fromBlocks hm]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    change directSumMat Bs' (e.symm i) (e.symm j) =
      Matrix.fromBlocks A 0 0 ((directSumMat Bs).reindex eC eC) (eBD.symm i) (eBD.symm j)
    cases hi : eBD.symm i with
    | inl x =>
      have hei : e.symm i = ⟨0, x⟩ := by simp [e, hi, eSplit]
      cases hj : eBD.symm j with
      | inl y =>
        have hej : e.symm j = ⟨0, y⟩ := by simp [e, hj, eSplit]
        rw [hei, hej]; simp [directSumMat, Bs', matCons]; rfl
      | inr y =>
        have hej : e.symm j = ⟨(eC.symm y).1.succ, (eC.symm y).2⟩ := by simp [e, hj, eSplit]
        rw [hei, hej]
        simp only [directSumMat, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        exact dite_eq_right_iff.mpr fun h => absurd h (Fin.succ_ne_zero _).symm
    | inr x =>
      have hei : e.symm i = ⟨(eC.symm x).1.succ, (eC.symm x).2⟩ := by simp [e, hi, eSplit]
      cases hj : eBD.symm j with
      | inl y =>
        have hej : e.symm j = ⟨0, y⟩ := by simp [e, hj, eSplit]
        rw [hei, hej]; simp [directSumMat]
      | inr y =>
        have hej : e.symm j = ⟨(eC.symm y).1.succ, (eC.symm y).2⟩ := by simp [e, hj, eSplit]
        rw [hei, hej]
        simp only [directSumMat, Bs', matCons, Matrix.fromBlocks_apply₂₂, Matrix.reindex_apply,
          Matrix.submatrix_apply, Fin.succ_inj]
        rcases eC.symm x with ⟨ix, tx⟩
        rcases eC.symm y with ⟨iy, ty⟩
        dsimp only
        split_ifs with h1
        · subst h1; rfl
        · rfl
  rw [hre]
  exact blockDiagMat_sim hm (sim_refl A) hCsim

/-- Nonzero spectrum of a nonsingular matrix `B ∈ M_d(K)` has full length `d`. -/
lemma exists_full_nonzeroSpectrum {K : Subfield ℝ} {d : ℕ} (B : Matrix (Fin d) (Fin d) K)
    (hdet : IsUnit B.det) :
    ∃ Λ : Fin d → ℂ, HasNonzeroSpectrum (B.map (algebraMap K ℝ)) Λ := by
  obtain ⟨k, Λ', hspec⟩ := exists_nonzeroSpectrum_of_matrix (B.map (algebraMap K ℝ))
  have hkd : k = d := by
    have h0 : (Matrix.charpoly ((B.map (algebraMap K ℝ)).map Complex.ofReal)).eval 0 ≠ 0 := by
      have hmap : (B.map (algebraMap K ℝ)).map Complex.ofReal = B.map (algebraMap K ℂ) := by ext i j; rfl
      have hdet0 : B.charpoly.eval 0 = (-1 : K) ^ d * B.det := by
        change (Polynomial.evalRingHom (0 : K)) (Matrix.charmatrix B).det = (-1 : K) ^ d * B.det
        rw [RingHom.map_det]
        have hcm : (Matrix.charmatrix B).map (Polynomial.evalRingHom 0) = -B := by
          refine Matrix.ext fun i j => ?_
          by_cases hij : i = j <;> simp [Matrix.charmatrix, Matrix.diagonal, hij]
        rw [show (RingHom.mapMatrix (Polynomial.evalRingHom 0)) (Matrix.charmatrix B) =
            (Matrix.charmatrix B).map (Polynomial.evalRingHom 0) from rfl, hcm, Matrix.det_neg, Fintype.card_fin]
      rw [hmap, Matrix.charpoly_map, ← map_zero (algebraMap K ℂ), Polynomial.eval_map_apply,
        hdet0, map_mul, map_pow]
      exact mul_ne_zero (pow_ne_zero _ (by simp))
        ((map_ne_zero_iff (algebraMap K ℂ) (algebraMap K ℂ).injective).mpr hdet.ne_zero)
    rw [hspec.2.2, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h0
    by_contra hne
    have hpos : 0 < d - k := by have := hspec.2.1; omega
    rw [zero_pow (Nat.ne_of_gt hpos), zero_mul] at h0
    exact h0 rfl
  subst hkd
  exact ⟨Λ', hspec⟩

/-- `HasNonzeroSpectrum` of a primitive matrix `A ∈ M_D(K)` with cyclic Laurent cokernel
yields `IsLeftPerronKernelNonsing A β v B` when `B ∈ M_d(K)` is cyclic with spectrum `Λ_B`. -/
lemma build_leftPerronKernelNonsing {K : Subfield ℝ} {d : ℕ}
    (B : Matrix (Fin d) (Fin d) K) (hB_cyc : IsCyclicOverK B)
    (Λ_B : Fin d → ℂ) (hB_spec : HasNonzeroSpectrum (B.map (algebraMap K ℝ)) Λ_B)
    (β : K) (hβ_pos : 0 < (β : ℝ)) (hβ_dom : ∀ j : Fin d, ‖Λ_B j‖ < (β : ℝ))
    (htr : SatisfiesTrace (Fin.cons ((β : ℝ) : ℂ) Λ_B)) :
    ∃ (ni : ℕ) (Ai : Matrix (Fin ni) (Fin ni) K) (vi : Fin ni → K),
      IsLeftPerronKernelNonsing Ai β vi B := by
  let Λ : Fin (d + 1) → ℂ := Fin.cons ((β : ℝ) : ℂ) Λ_B
  have hΛ_nz : ∀ j : Fin (d + 1), Λ j ≠ 0 :=
    Fin.cases (Complex.ofReal_ne_zero.mpr hβ_pos.ne') hB_spec.1
  have hdom : ∀ j : Fin (d + 1), j ≠ 0 → ‖Λ j‖ < (β : ℝ) := by
    intro j hj
    refine Fin.cases (fun h => absurd rfl h) (fun i _ => hβ_dom i) j hj
  have hcoeffs : SatisfiesCoeffs K.toSubring Λ := by
    -- pPoly Λ = (X - β) * pPoly Λ_B = (X - β) * B.charpoly over ℂ, all coeffs in K!
    have hpB : pPoly Λ_B = B.charpoly.map (algebraMap K ℂ) := by
      have h1 := hB_spec.2.2
      simp only [Nat.sub_self, pow_zero, one_mul] at h1
      have hmap : (B.map (algebraMap K ℝ)).map Complex.ofReal = B.map (algebraMap K ℂ) := by ext i j; rfl
      rw [← h1, hmap, Matrix.charpoly_map]
    have hpΛ : pPoly Λ = ((Polynomial.X - Polynomial.C β) * B.charpoly).map (algebraMap K ℂ) := by
      unfold pPoly
      rw [Fin.prod_univ_succ]
      simp only [Λ, Fin.cons_zero, Fin.cons_succ]
      change (Polynomial.X - Polynomial.C ((β : ℝ) : ℂ)) * pPoly Λ_B = _
      rw [hpB, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
    intro n
    rw [hpΛ, Polynomial.coeff_map]
    exact ⟨(((Polynomial.X - Polynomial.C β) * B.charpoly).coeff n : K),
      (((Polynomial.X - Polynomial.C β) * B.charpoly).coeff n).2, rfl⟩
  obtain ⟨ni, hni_ge, A_R, hA_R_mem, hA_prim, hA_spec, _, hA_cyc_R⟩ :=
    prepeel_realize_core K.toSubring (subfield_toSubring_ne_bot K) (Nat.succ_pos d)
      Λ hΛ_nz (β : ℝ) 0 hβ_pos rfl hdom hcoeffs Fin.elim0
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun n hn => by simpa using htr.1 n hn)
      (fun n m hn hm h => by simpa using htr.2 n m hn hm (by simpa using h))
  let Ai : Matrix (Fin ni) (Fin ni) K := fun a b => ⟨A_R a b, (hA_R_mem a b).1⟩
  have hAi_map : Ai.map (algebraMap K ℝ) = A_R := by ext a b; rfl
  have hAi_prim : IsPrimitive (Ai.map (algebraMap K ℝ)) := by rwa [hAi_map]
  have hAi_spec : HasNonzeroSpectrum (Ai.map (algebraMap K ℝ)) Λ := by rwa [hAi_map]
  have hAi_cyc : HasCyclicLaurentCoker (R := K.toSubring) (Ai.map (subfieldEquivSubring K)) :=
    hA_cyc_R (Ai.map (subfieldEquivSubring K)) (fun a b => by rw [Matrix.map_apply, subfieldEquivSubring_coe])
  obtain ⟨vi, ui, hvi_pos, _, hvi_left, hui_right, hdot⟩ :=
    left_right_perron_of_primitive_K Ai Λ 0 β hAi_prim hAi_spec hβ_pos rfl hdom
  obtain ⟨m, hm, C, P, hP_unit, hP_ker, hAP⟩ :=
    ker_block_of_left_right_eig_K (by omega : 1 ≤ ni) Ai β vi ui hvi_left hui_right hdot
  -- Show IsNonsingularPart B C using isNonsingularPart_of_cyclic_same_charpoly!
  have hC_cyc : HasCyclicLaurentCoker (R := K.toSubring) (C.map (subfieldEquivSubring K)) := by
    have hsim_bd : MatrixSimilar Ai (blockDiagMat hm C (fun _ _ => β)) := ⟨P, hP_unit, hAP⟩
    have hcyc_bd := hasCyclicLaurentCoker_of_similar hsim_bd hAi_cyc
    have hmap_bd : (blockDiagMat hm C (fun _ _ => β)).map (subfieldEquivSubring K) =
        blockDiagMat hm (C.map (subfieldEquivSubring K)) ((Matrix.of fun _ _ : Fin 1 => β).map (subfieldEquivSubring K)) := by
      refine Matrix.ext fun a b => ?_; simp only [Matrix.map_apply, blockDiagMat]; split_ifs <;> simp
    rw [hmap_bd] at hcyc_bd
    exact hasCyclicLaurentCoker_of_blockDiag_left hm _ _ hcyc_bd
  have hC_cp : C.charpoly = Polynomial.X ^ (m - d) * B.charpoly := by
    apply Polynomial.map_injective (algebraMap K ℂ) (algebraMap K ℂ).injective
    have hA_cp_1 : Ai.charpoly = C.charpoly * (Polynomial.X - Polynomial.C β) := by
      have h1 : (blockDiagMat hm C (Matrix.of fun _ _ : Fin 1 => β)).charpoly =
          C.charpoly * (Matrix.of fun _ _ : Fin 1 => β).charpoly := blockDiagMat_charpoly hm _ _
      rw [sim_charpoly ⟨P, hP_unit, hAP⟩]; change (blockDiagMat hm C (Matrix.of fun _ _ : Fin 1 => β)).charpoly = _
      rw [h1, charpoly_fin_one]
    have hA_cp_2 : Ai.charpoly.map (algebraMap K ℂ) =
        Polynomial.X ^ (ni - (d + 1)) * ((Polynomial.X - Polynomial.C ((β : ℝ) : ℂ)) * B.charpoly.map (algebraMap K ℂ)) := by
      have hmapA : (Ai.map (algebraMap K ℝ)).map Complex.ofReal = Ai.map (algebraMap K ℂ) := by ext a b; rfl
      have hmapB : (B.map (algebraMap K ℝ)).map Complex.ofReal = B.map (algebraMap K ℂ) := by ext a b; rfl
      rw [← Matrix.charpoly_map, ← hmapA, hAi_spec.2.2]
      have hpB : pPoly Λ_B = B.charpoly.map (algebraMap K ℂ) := by
        have h1 := hB_spec.2.2; simp only [Nat.sub_self, pow_zero, one_mul] at h1
        rw [← h1, hmapB, Matrix.charpoly_map]
      unfold pPoly; rw [Fin.prod_univ_succ]; simp only [Λ, Fin.cons_zero, Fin.cons_succ]
      change Polynomial.X ^ (ni - (d + 1)) * ((Polynomial.X - Polynomial.C ((β : ℝ) : ℂ)) * pPoly Λ_B) = _
      rw [hpB]
    have hsub_eq : ni - (d + 1) = m - d := by omega
    have h1 := congrArg (Polynomial.map (algebraMap K ℂ)) hA_cp_1
    rw [hA_cp_2, hsub_eq, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at h1
    have hlin_ne : (Polynomial.X - Polynomial.C (algebraMap K ℂ β) : Polynomial ℂ) ≠ 0 :=
      (Polynomial.monic_X_sub_C _).ne_zero
    have hcast : (algebraMap K ℂ β) = ((β : ℝ) : ℂ) := rfl
    rw [hcast] at h1 hlin_ne
    have h2 : C.charpoly.map (algebraMap K ℂ) * (Polynomial.X - Polynomial.C ((β : ℝ) : ℂ)) =
        (Polynomial.X ^ (m - d) * B.charpoly.map (algebraMap K ℂ)) * (Polynomial.X - Polynomial.C ((β : ℝ) : ℂ)) := by
      linear_combination -h1
    have h3 := mul_right_cancel₀ hlin_ne h2
    simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] using h3
  have hB_ns_C : IsNonsingularPart B C :=
    isNonsingularPart_of_cyclic_same_charpoly C B hC_cyc hB_cyc.1
      (hasCyclicLaurentCoker_of_isCyclicOverK B hB_cyc) (m - d) hC_cp
  have hAi_irr : IsIrreducible (Ai.map (algebraMap K ℝ)) := by
    rcases hAi_prim with ⟨hpos, hnn, p, hp1, hAp⟩
    exact ⟨hpos, hnn, fun a b => ⟨p, hp1, hAp a b⟩⟩
  exact ⟨ni, Ai, vi, hAi_irr, hβ_pos, hvi_pos, hvi_left, m, hm, C, P, hP_unit, hP_ker, hAP, hB_ns_C⟩

/-! ### Part 2: `C10` — Theorem 3 (Pre-peeled Derogatory GSC over every subfield `K ⊆ ℝ`) -/

theorem theorem_3_prepeeled_derogatory_gsc_core (K : Subfield ℝ)
    {n k r : ℕ} (B : Matrix (Fin n) (Fin n) K) (B_ns : Matrix (Fin k) (Fin k) K)
    (hns : IsNonsingularPart B_ns B)
    (Λ : Fin k → ℂ) (lam₁ : ℝ) (i₀ : Fin k)
    (hspec : HasNonzeroSpectrum (B_ns.map (algebraMap K ℝ)) Λ)
    (hlam₁ : 0 < lam₁) (hi₀ : Λ i₀ = (lam₁ : ℂ)) (hdom : ∀ j : Fin k, j ≠ i₀ → ‖Λ j‖ < lam₁)
    (dims : Fin (r + 1) → ℕ)
    (Bs : (i : Fin (r + 1)) → Matrix (Fin (dims i)) (Fin (dims i)) K)
    (hdecomp : SimilarToDirectSum B_ns Bs)
    (hBstar_cyc : IsCyclicOverK (Bs 0))
    (hBstar_lam₁ : (Matrix.charpoly ((Bs 0).map (algebraMap K ℝ))).eval lam₁ = 0)
    (β : Fin r → K) (hβ : ∀ i : Fin r, 0 < (β i : ℝ) ∧ (β i : ℝ) < lam₁)
    (hblocks : ∀ i : Fin r, ∃ (ni : ℕ) (Ai : Matrix (Fin ni) (Fin ni) K) (vi : Fin ni → K),
      IsLeftPerronKernelNonsing Ai (β i) vi (Bs i.succ))
    (hpre_nonneg : ∀ m : ℕ, 1 ≤ m →
      0 ≤ ((Matrix.trace ((Bs 0) ^ m) : K) : ℝ) - ∑ i : Fin r, ((β i : ℝ) ^ m))
    (hpre_mult : ∀ m p : ℕ, 1 ≤ m → 1 ≤ p →
      0 < ((Matrix.trace ((Bs 0) ^ m) : K) : ℝ) - ∑ i : Fin r, ((β i : ℝ) ^ m) →
      0 < ((Matrix.trace ((Bs 0) ^ (m * p)) : K) : ℝ) - ∑ i : Fin r, ((β i : ℝ) ^ (m * p))) :
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) K),
      MatrixOverRNonneg K.toSubring (A.map (algebraMap K ℝ)) ∧
      IsPrimitive (A.map (algebraMap K ℝ)) ∧
      IsNonsingularPart B_ns A ∧
      IsShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) ∧
      IsStrongShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) := by
  -- Step 1: Split B_ns ~_K Bs 0 ⊕ B_tail
  obtain ⟨k_tail, hk_split, B_tail, hBtail_ds, hBns_sim⟩ := directSum_split_head hdecomp
  -- Step 2: Nonzero spectrum Λ₀ of Bs 0 with Perron root lam₁
  obtain ⟨Λ₀, hΛ₀_spec⟩ := exists_full_nonzeroSpectrum (Bs 0) hBstar_cyc.1
  have hpΛ₀ : pPoly Λ₀ = ((Bs 0).map (algebraMap K ℝ)).charpoly.map Complex.ofRealHom := by
    have h1 := hΛ₀_spec.2.2; simp only [Nat.sub_self, pow_zero, one_mul] at h1
    have hmap : ((Bs 0).map (algebraMap K ℝ)).map Complex.ofReal =
        ((Bs 0).map (algebraMap K ℝ)).map Complex.ofRealHom := rfl
    rw [← h1, hmap, Matrix.charpoly_map]
  have hpΛ : pPoly Λ = (B_ns.map (algebraMap K ℝ)).charpoly.map Complex.ofRealHom := by
    have h1 := hspec.2.2; simp only [Nat.sub_self, pow_zero, one_mul] at h1
    have hmap : (B_ns.map (algebraMap K ℝ)).map Complex.ofReal =
        (B_ns.map (algebraMap K ℝ)).map Complex.ofRealHom := rfl
    rw [← h1, hmap, Matrix.charpoly_map]
  have hΛ₀_root : (pPoly Λ₀).eval (lam₁ : ℂ) = 0 := by
    change (pPoly Λ₀).eval (Complex.ofRealHom lam₁) = 0
    rw [hpΛ₀, Polynomial.eval_map_apply, hBstar_lam₁, map_zero]
  have hex_j₀ : ∃ j₀ : Fin (dims 0), Λ₀ j₀ = (lam₁ : ℂ) := by
    unfold pPoly at hΛ₀_root
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hΛ₀_root
    rcases hΛ₀_root with ⟨j₀, _, hj₀⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj₀
    exact ⟨j₀, hj₀.symm⟩
  rcases hex_j₀ with ⟨j₀, hj₀⟩
  have hdims0_pos : 1 ≤ dims 0 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h => by
    have := j₀.isLt; omega)
  have hdom₀ : ∀ j : Fin (dims 0), j ≠ j₀ → ‖Λ₀ j‖ < lam₁ := by
    have hdvd : pPoly Λ₀ ∣ pPoly Λ := by
      have hcp_eq : B_ns.charpoly = (Bs 0).charpoly * B_tail.charpoly := by
        rw [sim_charpoly hBns_sim, blockDiagMat_charpoly hk_split]
      have hcpC : pPoly Λ = pPoly Λ₀ * B_tail.charpoly.map (algebraMap K ℂ) := by
        have hmap1 : ((Bs 0).map (algebraMap K ℝ)).charpoly.map Complex.ofRealHom =
            (Bs 0).charpoly.map (algebraMap K ℂ) := by
          rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]; congr 1
        have hmap2 : (B_ns.map (algebraMap K ℝ)).charpoly.map Complex.ofRealHom =
            B_ns.charpoly.map (algebraMap K ℂ) := by
          rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]; congr 1
        rw [hpΛ, hpΛ₀, hmap1, hmap2, hcp_eq, Polynomial.map_mul]
      exact ⟨B_tail.charpoly.map (algebraMap K ℂ), hcpC⟩
    rcases hdvd with ⟨q, hq⟩
    have hsplit_Λ : pPoly Λ = (Polynomial.X - Polynomial.C (lam₁ : ℂ)) *
        ∏ t ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (Λ t)) := by
      unfold pPoly; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hi₀]
    have hsplit_Λ₀ : pPoly Λ₀ = (Polynomial.X - Polynomial.C (lam₁ : ℂ)) *
        ∏ t ∈ Finset.univ.erase j₀, (Polynomial.X - Polynomial.C (Λ₀ t)) := by
      unfold pPoly; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀), hj₀]
    rw [hsplit_Λ, hsplit_Λ₀, mul_assoc] at hq
    have hrest := mul_left_cancel₀ (Polynomial.monic_X_sub_C (lam₁ : ℂ)).ne_zero hq
    intro j hj
    have hev := congrArg (Polynomial.eval (Λ₀ j)) hrest
    have h0 : (∏ t ∈ Finset.univ.erase j₀, (Polynomial.X - Polynomial.C (Λ₀ t))).eval (Λ₀ j) = 0 := by
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
      exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, by simp⟩
    rw [Polynomial.eval_mul, h0, zero_mul, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hev
    rcases hev with ⟨t, ht, hteq⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hteq
    rw [hteq]; exact hdom t (Finset.ne_of_mem_erase ht)
  have hcoeffs₀ : SatisfiesCoeffs K.toSubring Λ₀ := by
    have hmap1 : pPoly Λ₀ = (Bs 0).charpoly.map (algebraMap K ℂ) := by
      rw [hpΛ₀, ← Matrix.charpoly_map, ← Matrix.charpoly_map]; congr 1
    intro d; rw [hmap1, Polynomial.coeff_map]
    exact ⟨((Bs 0).charpoly.coeff d : K), ((Bs 0).charpoly.coeff d).2, rfl⟩
  have htr₀ : ∀ m : ℕ, 1 ≤ m → powerTrace Λ₀ m = (((Matrix.trace ((Bs 0) ^ m) : K) : ℝ) : ℂ) := by
    intro m hm
    have hpf := pf_trace_pow_eq_powerTrace ((Bs 0).map (algebraMap K ℝ)) Λ₀ hΛ₀_spec m hm
    have hpow : ((Bs 0).map (algebraMap K ℝ)) ^ m = ((Bs 0) ^ m).map (algebraMap K ℝ) := by
      simpa [RingHom.mapMatrix_apply] using (RingHom.map_pow (RingHom.mapMatrix (algebraMap K ℝ)) (Bs 0) m).symm
    rw [hpow] at hpf
    have htr_map : Matrix.trace (((Bs 0) ^ m).map (algebraMap K ℝ)) = ((Matrix.trace ((Bs 0) ^ m) : K) : ℝ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, AddSubmonoidClass.coe_finsetSum]; rfl
    rw [htr_map] at hpf
    exact hpf.symm
  -- Step 3: Pre-peeled host realization A₀ via prepeel_realize_core!
  obtain ⟨m, hm_ge, A₀_R, hA₀_R_mem, hA₀_prim, hA₀_spec, hA₀_diag, hA₀_cyc_R⟩ :=
    prepeel_realize_core K.toSubring (subfield_toSubring_ne_bot K) hdims0_pos Λ₀ hΛ₀_spec.1
      lam₁ j₀ hlam₁ hj₀ hdom₀ hcoeffs₀ (fun i => (β i : ℝ))
      (fun i => ⟨(β i).2, (hβ i).1⟩) (fun i => (hβ i).2)
      (fun d hd => ⟨((Matrix.trace ((Bs 0) ^ d) : K) : ℝ) - ∑ i : Fin r, (β i : ℝ) ^ d,
        hpre_nonneg d hd, by rw [htr₀ d hd]; push_cast; rfl⟩)
      (fun d p hd hp h => by
        rcases h with ⟨s, hs, hseq⟩
        have hre : s = ((Matrix.trace ((Bs 0) ^ d) : K) : ℝ) - ∑ i : Fin r, (β i : ℝ) ^ d := by
          rw [htr₀ d hd] at hseq
          have h1 : ((((Matrix.trace ((Bs 0) ^ d) : K) : ℝ) - ∑ i : Fin r, (β i : ℝ) ^ d : ℝ) : ℂ) = (s : ℂ) := by
            push_cast; exact hseq
          exact (Complex.ofReal_injective h1).symm
        exact ⟨((Matrix.trace ((Bs 0) ^ (d * p)) : K) : ℝ) - ∑ i : Fin r, (β i : ℝ) ^ (d * p),
          hpre_mult d p hd hp (hre ▸ hs), by rw [htr₀ (d * p) (Nat.mul_pos hd hp)]; push_cast; rfl⟩)
  let A₀ : Matrix (Fin m) (Fin m) K := fun a b => ⟨A₀_R a b, (hA₀_R_mem a b).1⟩
  have hA₀_map : A₀.map (algebraMap K ℝ) = A₀_R := by ext a b; rfl
  have hA₀_cyc : HasCyclicLaurentCoker (R := K.toSubring) (A₀.map (subfieldEquivSubring K)) :=
    hA₀_cyc_R (A₀.map (subfieldEquivSubring K)) (fun a b => by rw [Matrix.map_apply, subfieldEquivSubring_coe])
  have hA₀_cp : A₀.charpoly = Polynomial.X ^ (m - dims 0) * (Bs 0).charpoly := by
    apply Polynomial.map_injective (algebraMap K ℂ) (algebraMap K ℂ).injective
    have hmapA : (A₀.map (algebraMap K ℝ)).map Complex.ofReal = A₀.map (algebraMap K ℂ) := by ext a b; rfl
    have hmapB : ((Bs 0).map (algebraMap K ℝ)).map Complex.ofReal = (Bs 0).map (algebraMap K ℂ) := by ext a b; rfl
    rw [← Matrix.charpoly_map, ← hmapA, hA₀_map, hA₀_spec.2.2, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, ← Matrix.charpoly_map, ← hmapB]
    have h1 := hΛ₀_spec.2.2; simp only [Nat.sub_self, pow_zero, one_mul] at h1
    rw [h1]
  have hBs0_ns_A₀ : IsNonsingularPart (Bs 0) A₀ :=
    isNonsingularPart_of_cyclic_same_charpoly A₀ (Bs 0) hA₀_cyc hBstar_cyc.1
      (hasCyclicLaurentCoker_of_isCyclicOverK (Bs 0) hBstar_cyc) (m - dims 0) hA₀_cp
  -- Step 4: Handle r = 0 vs r ≥ 1
  by_cases hr0 : r = 0
  · subst hr0
    have hkt0 : k_tail = 0 := by
      rcases hBtail_ds with ⟨eT, _⟩; simpa using (Fintype.card_congr eT).symm
    have hdim_eq : dims 0 = k := by omega
    have hsim_Bns : MatrixSimilar (Bs 0) (B_ns.reindex (finCongr hdim_eq.symm) (finCongr hdim_eq.symm)) := by
      -- Since k_tail = 0, blockDiagMat hk_split (Bs 0) B_tail = (Bs 0).reindex (finCongr hdim_eq) ...
      have heq : (blockDiagMat hk_split (Bs 0) B_tail).reindex (finCongr hdim_eq.symm) (finCongr hdim_eq.symm) = Bs 0 := by
        ext a b; simp [blockDiagMat, a.isLt, b.isLt]
      have h1 : MatrixSimilar (B_ns.reindex (finCongr hdim_eq.symm) (finCongr hdim_eq.symm))
          ((blockDiagMat hk_split (Bs 0) B_tail).reindex (finCongr hdim_eq.symm) (finCongr hdim_eq.symm)) := by
        rcases hBns_sim with ⟨P, hP, hAP⟩
        refine ⟨P.reindex (finCongr hdim_eq.symm) (finCongr hdim_eq.symm),
          by rw [Matrix.det_reindex_self]; exact hP, ?_⟩
        refine Matrix.ext fun a b => ?_
        have h := congrFun (congrFun hAP ((finCongr hdim_eq.symm).symm a)) ((finCongr hdim_eq.symm).symm b)
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply] at h ⊢
        let gL : Fin k → K := fun t => B_ns ((finCongr hdim_eq.symm).symm a) t * P t ((finCongr hdim_eq.symm).symm b)
        let gR : Fin k → K := fun t => P ((finCongr hdim_eq.symm).symm a) t *
          blockDiagMat hk_split (Bs 0) B_tail t ((finCongr hdim_eq.symm).symm b)
        change ∑ t, gL ((finCongr hdim_eq.symm).symm t) = ∑ t, gR ((finCongr hdim_eq.symm).symm t)
        rw [Equiv.sum_comp (finCongr hdim_eq.symm).symm gL, Equiv.sum_comp (finCongr hdim_eq.symm).symm gR]
        exact h
      rw [heq] at h1; exact sim_symm h1
    have hBns_ns_A₀ : IsNonsingularPart B_ns A₀ := by
      rcases hBs0_ns_A₀ with ⟨hdet0, rA, hrA, N, hN, hsimA⟩
      -- Cast Bs 0 along hdim_eq
      subst hdim_eq
      have hsim0 : MatrixSimilar (Bs 0) B_ns := by
        simpa using hsim_Bns
      exact isNonsingularPart_of_sim_left ⟨hdet0, rA, hrA, N, hN, hsimA⟩ hsim0
    obtain ⟨hSE, hSSE⟩ := se_and_sse_of_common_nonsing hns hBns_ns_A₀
    exact ⟨m, A₀, by rwa [hA₀_map], by rwa [hA₀_map], hBns_ns_A₀, hSE, hSSE⟩
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    -- Unpack each replacement block i : Fin r and extract right eigenvector ui > 0!
    have hblk_full : ∀ i : Fin r, ∃ (ni : ℕ) (Ai : Matrix (Fin ni) (Fin ni) K)
        (ui vi : Fin ni → K) (Ci : Matrix (Fin (ni - 1)) (Fin (ni - 1)) K)
        (hm' : (ni - 1) + 1 = ni) (Pi : Matrix (Fin ni) (Fin ni) K),
        IsIrreducible (Ai.map (algebraMap K ℝ)) ∧
        (∀ j, 0 < (ui j : ℝ)) ∧ (∀ j, 0 < (vi j : ℝ)) ∧
        (∀ j, ∑ t, Ai j t * ui t = β i * ui j) ∧
        (∀ j, ∑ t, vi t * Ai t j = β i * vi j) ∧
        (∑ t, vi t * ui t = 1) ∧
        IsUnit Pi.det ∧
        (∀ j : Fin (ni - 1), ∑ t, vi t * Pi t (Fin.cast hm' j.castSucc) = 0) ∧
        Ai * Pi = Pi * blockDiagMat hm' Ci (fun _ _ => β i) ∧
        IsNonsingularPart (Bs i.succ) Ci := by
      intro i
      obtain ⟨ni, Ai, vi, hLP⟩ := hblocks i
      obtain ⟨ui, hui_pos, hui_r, hdot⟩ := right_perron_of_isLeftPerronKernelNonsing hLP
      rcases hLP with ⟨hAirr, _, hvi_pos, hvi_l, mi, hmi, Ci_raw, Pi, hPi_unit, hPi_ker, hAPi, hB_ns_Ci⟩
      have hmi_eq : mi = ni - 1 := by omega
      subst hmi_eq
      exact ⟨ni, Ai, ui, vi, Ci_raw, hmi, Pi, hAirr, hui_pos, hvi_pos, hui_r, hvi_l, hdot,
        hPi_unit, hPi_ker, hAPi, hB_ns_Ci⟩
    choose ns As us vs Cs hms Ps hAs_irr hus_pos hvs_pos hright hleft hnorm hP_unit hP_ker hAP hCs_ns using hblk_full
    obtain ⟨D, A, hA_nn, hA_prim, d_rem, hd_rem, C_all, hCall_ds, hA_sim⟩ :=
      lemma_4_1_vertex_replacement_proved K (by omega : 2 ≤ m) hr1 (by omega : r ≤ m)
        A₀ (by rwa [hA₀_map]) β (fun i => (hβ i).1)
        (fun i => Subtype.ext (hA₀_diag i)) ns As us vs hAs_irr hus_pos hvs_pos hright hleft hnorm Cs
        (fun i => ⟨hms i, Ps i, hP_unit i, hP_ker i, hAP i⟩)
    have hBtail_ns : IsNonsingularPart B_tail C_all :=
      directSum_isNonsingularPart_of_blocks r hBtail_ds hCall_ds hCs_ns
    have hbd_ns : IsNonsingularPart (blockDiagMat hk_split (Bs 0) B_tail) (blockDiagMat hd_rem A₀ C_all) :=
      isNonsingularPart_blockDiag_of_both hk_split hd_rem hBs0_ns_A₀ hBtail_ns
    have hBns_ns_A : IsNonsingularPart B_ns A :=
      isNonsingularPart_of_sim_left (isNonsingularPart_of_sim_right hbd_ns hA_sim) (sim_symm hBns_sim)
    obtain ⟨hSE, hSSE⟩ := se_and_sse_of_common_nonsing hns hBns_ns_A
    exact ⟨D, A, hA_nn, hA_prim, hBns_ns_A, hSE, hSSE⟩

/-! ### Part 3: `C11` — Corollary 4.4 (Sharp-Boundary Complex Derogatory Closure) -/

private lemma rotPiHalf_hasNonzeroSpectrum (K : Subfield ℝ) :
    HasNonzeroSpectrum ((rotPiHalf (α := K)).map (algebraMap K ℝ)) ![Complex.I, -Complex.I] := by
  refine ⟨fun j => by fin_cases j <;> simp, by omega, ?_⟩
  simp only [Nat.sub_self, pow_zero, one_mul, pPoly, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hcp : ((rotPiHalf (α := K)).map (algebraMap K ℝ)).map Complex.ofReal = rotPiHalf (α := ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotPiHalf]
  rw [hcp, Matrix.charpoly_fin_two]
  simp [rotPiHalf, Matrix.trace_fin_two, Matrix.det_fin_two]
  have hI2 : (Polynomial.C Complex.I : Polynomial ℂ) * Polynomial.C Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  linear_combination hI2

private lemma rotPiHalf_trace_pow_bound (K : Subfield ℝ) (m : ℕ) :
    -2 ≤ ((Matrix.trace ((rotPiHalf (α := K)) ^ m) : K) : ℝ) ∧
    ((Matrix.trace ((rotPiHalf (α := K)) ^ m) : K) : ℝ) ≤ 2 := by
  -- Compute rotPiHalf ^ (m % 4) directly since rotPiHalf ^ 4 = 1!
  have h4 : (rotPiHalf (α := K)) ^ 4 = 1 := by
    have h2 : (rotPiHalf (α := K)) ^ 2 = -1 := by
      rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [rotPiHalf, Matrix.mul_apply, Fin.sum_univ_two]
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]; simp
  have hmod : (rotPiHalf (α := K)) ^ m = (rotPiHalf (α := K)) ^ (m % 4) := by
    conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, h4, one_pow, one_mul]
  rw [hmod]
  have hlt : m % 4 < 4 := Nat.mod_lt m (by norm_num)
  interval_cases (m % 4)
  · simp [coe_2_K]
  · simp [rotPiHalf, Matrix.trace_fin_two]
  · have h2 : (rotPiHalf (α := K)) ^ 2 = -1 := by
      rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [rotPiHalf, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h2]; simp [coe_2_K]
  · have h3 : (rotPiHalf (α := K)) ^ 3 = -(rotPiHalf (α := K)) := by
      have h2 : (rotPiHalf (α := K)) ^ 2 = -1 := by
        rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [rotPiHalf, Matrix.mul_apply, Fin.sum_univ_two]
      rw [pow_succ, h2]; simp
    rw [h3]; simp [rotPiHalf, Matrix.trace_fin_two]

private lemma rotPiHalf_trace_one (K : Subfield ℝ) :
    Matrix.trace (rotPiHalf (α := K)) = 0 := by
  simp [rotPiHalf, Matrix.trace_fin_two]

private lemma powerTrace_I_negI_eq (m : ℕ) :
    (Complex.I ^ m + (-Complex.I) ^ m : ℂ) =
      (((Matrix.trace ((rotPiHalf (α := (⊥ : Subfield ℝ))) ^ m) : (⊥ : Subfield ℝ)) : ℝ) : ℂ) := by
  by_cases hm : m = 0
  · subst hm; simp [coe_2_K]; norm_num
  · have hpf := pf_trace_pow_eq_powerTrace ((rotPiHalf (α := (⊥ : Subfield ℝ))).map (algebraMap _ ℝ))
      ![Complex.I, -Complex.I] (rotPiHalf_hasNonzeroSpectrum (⊥ : Subfield ℝ)) m (Nat.pos_of_ne_zero hm)
    have hpow : ((rotPiHalf (α := (⊥ : Subfield ℝ))).map (algebraMap _ ℝ)) ^ m =
        ((rotPiHalf (α := (⊥ : Subfield ℝ))) ^ m).map (algebraMap _ ℝ) := by
      simpa [RingHom.mapMatrix_apply] using
        (RingHom.map_pow (RingHom.mapMatrix (algebraMap (⊥ : Subfield ℝ) ℝ)) (rotPiHalf (α := (⊥ : Subfield ℝ))) m).symm
    rw [hpow] at hpf
    have htr_map : Matrix.trace (((rotPiHalf (α := (⊥ : Subfield ℝ))) ^ m).map (algebraMap _ ℝ)) =
        ((Matrix.trace ((rotPiHalf (α := (⊥ : Subfield ℝ))) ^ m) : (⊥ : Subfield ℝ)) : ℝ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, AddSubmonoidClass.coe_finsetSum]; rfl
    rw [htr_map] at hpf
    simpa [powerTrace, Fin.sum_univ_two] using hpf.symm

theorem corollary_4_4_sharp_complex_core (lam₁ : ℝ) (hlam₁ : 2 < lam₁) :
    let K : Subfield ℝ := ratAdjoin lam₁
    let lam₁_K : K := ⟨lam₁, Subfield.subset_closure (Set.mem_singleton lam₁)⟩
    let B : Matrix (Fin 5) (Fin 5) K := sharpComplexMat lam₁_K
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) K),
      MatrixOverRNonneg K.toSubring (A.map (algebraMap K ℝ)) ∧
      IsPrimitive (A.map (algebraMap K ℝ)) ∧
      IsNonsingularPart B A := by
  intro K lam₁_K B
  -- Pick rational β₁ ∈ (√2, √(lam₁² - 2))
  have hsqrt_lt : Real.sqrt 2 < Real.sqrt (lam₁ ^ 2 - 2) :=
    Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hsqrt_lt
  have hq_pos : 0 < (q : ℝ) := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hq_gt
  have hq_gt1 : 1 < (q : ℝ) := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hq_sq_gt2 : 2 < (q : ℝ) ^ 2 := by
    have h1 : Real.sqrt 2 ^ 2 < (q : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
    rwa [Real.sq_sqrt (by norm_num)] at h1
  have hq_sq_lt : (q : ℝ) ^ 2 < lam₁ ^ 2 - 2 := by
    have h1 : (q : ℝ) ^ 2 < Real.sqrt (lam₁ ^ 2 - 2) ^ 2 := by nlinarith [Real.sqrt_nonneg (lam₁ ^ 2 - 2)]
    rwa [Real.sq_sqrt (by nlinarith)] at h1
  have hq_lt_lam : (q : ℝ) < lam₁ := by nlinarith
  let β₁ : K := (q : K)
  have hβ₁_val : (β₁ : ℝ) = (q : ℝ) := by simp [β₁]
  -- Build replacement block for Bs 1 = rotPiHalf with Perron root β₁!
  have htr_blk : SatisfiesTrace (Fin.cons ((β₁ : ℝ) : ℂ) ![Complex.I, -Complex.I]) := by
    have hpos_all : ∀ m : ℕ, 1 ≤ m →
        ∃ s : ℝ, 0 < s ∧ powerTrace (Fin.cons ((β₁ : ℝ) : ℂ) ![Complex.I, -Complex.I]) m = (s : ℂ) := by
      intro m hm
      have htr_rot := powerTrace_I_negI_eq m
      have hbd := rotPiHalf_trace_pow_bound (⊥ : Subfield ℝ) m
      refine ⟨(β₁ : ℝ) ^ m + ((Matrix.trace ((rotPiHalf (α := (⊥ : Subfield ℝ))) ^ m) : (⊥ : Subfield ℝ)) : ℝ), ?_, ?_⟩
      · rcases eq_or_lt_of_le hm with rfl | hm2
        · rw [pow_one, pow_one, rotPiHalf_trace_one]; simp [hβ₁_val, hq_pos]
        · have hpow_ge : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ m := by
            have := pow_le_pow_right₀ hq_gt1.le (by omega : 2 ≤ m); exact this
          rw [hβ₁_val]; linarith
      · unfold powerTrace
        rw [Fin.sum_univ_succ, Fin.sum_univ_two]
        simp only [Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [htr_rot]; push_cast; rfl
    exact ⟨fun n hn => let ⟨s, hs, heq⟩ := hpos_all n hn; ⟨s, hs.le, heq⟩,
      fun n m hn hm _ => hpos_all (n * m) (Nat.mul_pos hn hm)⟩
  have hblk1 := build_leftPerronKernelNonsing (rotPiHalf (α := K)) (isCyclicOverK_rotPiHalf K)
    ![Complex.I, -Complex.I] (rotPiHalf_hasNonzeroSpectrum K) β₁ (by rw [hβ₁_val]; exact hq_pos)
    (fun j => by fin_cases j <;> simp [hβ₁_val, hq_gt1]) htr_blk
  -- Apply C10 with r = 1, B_ns = B = sharpComplexMat lam₁_K, Bs 0 = diag(lam₁_K, R_{π/2}), Bs 1 = R_{π/2}
  let M1_K : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ => lam₁_K
  let B0 : Matrix (Fin 3) (Fin 3) K := blockDiagMat (rfl : 1 + 2 = 3) M1_K (rotPiHalf (α := K))
  let B1 : Matrix (Fin 2) (Fin 2) K := rotPiHalf (α := K)
  let dims1 : Fin 1 → ℕ := Fin.cons 2 Fin.elim0
  let Bs1 : (i : Fin 1) → Matrix (Fin (dims1 i)) (Fin (dims1 i)) K :=
    matCons (dims := Fin.elim0) B1 (fun i => Fin.elim0 i)
  let dims : Fin 2 → ℕ := Fin.cons 3 dims1
  let Bs : (i : Fin 2) → Matrix (Fin (dims i)) (Fin (dims i)) K := matCons B0 Bs1
  have hB_det : IsUnit B.det := by
    have hB_eq : B = blockDiagMat (rfl : 1 + 4 = 5) M1_K
        (blockDiagMat (rfl : 2 + 2 = 4) (rotPiHalf (α := K)) (rotPiHalf (α := K))) := rfl
    rw [hB_eq, blockDiagMat_det, blockDiagMat_det]
    have hrot : (rotPiHalf (α := K)).det = 1 := by simp [rotPiHalf, Matrix.det_fin_two]
    have h1 : M1_K.det = lam₁_K := by simp [M1_K]
    rw [hrot, h1, mul_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (fun h => by
      have : (lam₁_K : ℝ) = 0 := congrArg Subtype.val h
      change lam₁ = 0 at this; linarith)
  have hB_sim_bd : MatrixSimilar B (blockDiagMat (rfl : 3 + 2 = 5) B0 B1) :=
    sim_symm (blockDiagMat_assoc (rfl : 1 + 2 = 3) (rfl : 3 + 2 = 5) (rfl : 2 + 2 = 4) (rfl : 1 + 4 = 5)
      M1_K (rotPiHalf (α := K)) (rotPiHalf (α := K)))
  have hdecomp : SimilarToDirectSum B Bs := by
    have h1 : SimilarToDirectSum B1 Bs1 := by
      let e1 : (Σ i : Fin 1, Fin (dims1 i)) ≃ Fin 2 :=
        { toFun := fun ⟨i, t⟩ => Fin.cases (motive := fun i => Fin (dims1 i) → Fin 2)
            (fun x => x) (fun j => Fin.elim0 j) i t
          invFun := fun t => ⟨0, t⟩
          left_inv := fun ⟨i, t⟩ => by revert t; refine Fin.cases (fun _ => rfl) (fun j => Fin.elim0 j) i
          right_inv := fun _ => rfl }
      refine ⟨e1, ?_⟩
      have heq : (directSumMat Bs1).reindex e1 e1 = B1 := by refine Matrix.ext fun a b => rfl
      rw [heq]; exact sim_refl _
    rcases similarToDirectSum_cons (rfl : 3 + 2 = 5) h1 with ⟨e, hsim⟩
    exact ⟨e, sim_trans hB_sim_bd hsim⟩
  let Λ : Fin 5 → ℂ := ![(lam₁ : ℂ), Complex.I, -Complex.I, Complex.I, -Complex.I]
  have hspec_B : HasNonzeroSpectrum (B.map (algebraMap K ℝ)) Λ := by
    refine ⟨fun j => by
      fin_cases j
      · exact Complex.ofReal_ne_zero.mpr (by linarith)
      · simp [Λ]
      · simp [Λ]
      · simp [Λ]
      · simp [Λ], le_rfl, ?_⟩
    have hmapB : (B.map (algebraMap K ℝ)).map Complex.ofReal =
        blockDiagMat (rfl : 1 + 4 = 5) (Matrix.of fun _ _ : Fin 1 => (lam₁ : ℂ))
          (blockDiagMat (rfl : 2 + 2 = 4) (rotPiHalf (α := ℂ)) (rotPiHalf (α := ℂ))) := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [B, sharpComplexMat, rotBlock4, blockDiagMat, rotPiHalf, lam₁_K]; rfl
    rw [hmapB, blockDiagMat_charpoly (rfl : 1 + 4 = 5), blockDiagMat_charpoly (rfl : 2 + 2 = 4)]
    have hcp1 : (Matrix.of fun _ _ : Fin 1 => (lam₁ : ℂ)).charpoly = Polynomial.X - Polynomial.C (lam₁ : ℂ) :=
      charpoly_fin_one (lam₁ : ℂ)
    have hcp_rot : (rotPiHalf (α := ℂ)).charpoly = (Polynomial.X - Polynomial.C Complex.I) * (Polynomial.X - Polynomial.C (-Complex.I)) := by
      have h := (rotPiHalf_hasNonzeroSpectrum K).2.2
      simp only [Nat.sub_self, pow_zero, one_mul, pPoly, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h
      have hmapR : ((rotPiHalf (α := K)).map (algebraMap K ℝ)).map Complex.ofReal = rotPiHalf (α := ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [rotPiHalf]
      rwa [hmapR] at h
    rw [hcp1, hcp_rot]
    simp only [Nat.sub_self, pow_zero, one_mul, pPoly, Fin.prod_univ_five, Λ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hB0_lam₁ : (Matrix.charpoly ((Bs 0).map (algebraMap K ℝ))).eval lam₁ = 0 := by
    have hmap : B0.map (algebraMap K ℝ) =
        blockDiagMat (rfl : 1 + 2 = 3) (Matrix.of fun _ _ : Fin 1 => lam₁) (rotPiHalf (α := ℝ)) := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [B0, M1_K, blockDiagMat, rotPiHalf, lam₁_K]; rfl
    change (Matrix.charpoly (B0.map (algebraMap K ℝ))).eval lam₁ = 0
    rw [hmap, blockDiagMat_charpoly (rfl : 1 + 2 = 3), charpoly_fin_one, Polynomial.eval_mul]
    simp
  have hpre_pos : ∀ m : ℕ, 1 ≤ m →
      0 < ((Matrix.trace ((Bs 0) ^ m) : K) : ℝ) - ∑ i : Fin 1, ((![β₁] i : ℝ) ^ m) := by
    intro m hm
    have hpow : B0 ^ m = blockDiagMat (rfl : 1 + 2 = 3) (Matrix.of fun _ _ : Fin 1 => lam₁_K ^ m) ((rotPiHalf (α := K)) ^ m) := by
      dsimp only [B0]; rw [blockDiagMat_pow]
      congr 1
      clear hm; induction m with
      | zero => refine Matrix.ext fun a b => by fin_cases a; fin_cases b; simp [M1_K]
      | succ m ih =>
        refine Matrix.ext fun a b => by
          fin_cases a; fin_cases b
          rw [pow_succ, pow_succ, ih, Matrix.mul_apply, Fin.sum_univ_one]; simp [M1_K]
    have htr_eq : ((Matrix.trace ((Bs 0) ^ m) : K) : ℝ) =
        lam₁ ^ m + ((Matrix.trace ((rotPiHalf (α := K)) ^ m) : K) : ℝ) := by
      change ((Matrix.trace (B0 ^ m) : K) : ℝ) = _
      rw [hpow]
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Fin.sum_univ_two,
        blockDiagMat, Matrix.of_apply, Subfield.coe_add]
      change lam₁ ^ m + (((rotPiHalf (α := K)) ^ m) 0 0 : ℝ) + (((rotPiHalf (α := K)) ^ m) 1 1 : ℝ) =
        lam₁ ^ m + ((((rotPiHalf (α := K)) ^ m) 0 0 : ℝ) + (((rotPiHalf (α := K)) ^ m) 1 1 : ℝ))
      ring
    rw [htr_eq, Fin.sum_univ_one, Matrix.cons_val_zero, hβ₁_val]
    have hbd := rotPiHalf_trace_pow_bound K m
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [pow_one, pow_one, rotPiHalf_trace_one]; simp; linarith
    · have hpow_ge : lam₁ ^ (m - 2) * (q : ℝ) ^ 2 ≤ lam₁ ^ (m - 2) * (lam₁ ^ 2 - 2) :=
        mul_le_mul_of_nonneg_left hq_sq_lt.le (pow_nonneg (by linarith) _)
      have hpow_strict : (q : ℝ) ^ m < lam₁ ^ (m - 2) * (lam₁ ^ 2 - 2) := by
        have h1 : (q : ℝ) ^ m = (q : ℝ) ^ (m - 2) * (q : ℝ) ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel hm2]
        have h2 : (q : ℝ) ^ (m - 2) ≤ lam₁ ^ (m - 2) := pow_le_pow_left₀ hq_pos.le hq_lt_lam.le _
        have h3 : (q : ℝ) ^ (m - 2) * (q : ℝ) ^ 2 < lam₁ ^ (m - 2) * (lam₁ ^ 2 - 2) := by
          calc (q : ℝ) ^ (m - 2) * (q : ℝ) ^ 2
              ≤ lam₁ ^ (m - 2) * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
            _ < lam₁ ^ (m - 2) * (lam₁ ^ 2 - 2) := mul_lt_mul_of_pos_left hq_sq_lt (pow_pos (by linarith) _)
        linarith
      have hlam_pow : lam₁ ^ (m - 2) * lam₁ ^ 2 = lam₁ ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hm2]
      have hlam_ge1 : 1 ≤ lam₁ ^ (m - 2) := one_le_pow₀ (by linarith)
      nlinarith
  obtain ⟨D, A, hA_nn, hA_prim, hA_ns, _, _⟩ :=
    theorem_3_prepeeled_derogatory_gsc_core K B B (isNonsingularPart_self B hB_det)
      Λ lam₁ 0 hspec_B (by linarith) rfl
      (fun j hj => by fin_cases j <;> simp [Λ] at hj ⊢ <;> linarith)
      dims Bs hdecomp
      (isCyclicOverK_one_block_rotPiHalf lam₁_K (fun h => by
        have : (lam₁_K : ℝ) = 0 := congrArg Subtype.val h; change lam₁ = 0 at this; linarith))
      hB0_lam₁ ![β₁] (fun i => by fin_cases i; simp [hβ₁_val, hq_pos, hq_lt_lam])
      (fun i => by fin_cases i; exact hblk1)
      (fun m hm => (hpre_pos m hm).le)
      (fun m p hm hp _ => hpre_pos (m * p) (Nat.mul_pos hm hp))
  exact ⟨D, A, hA_nn, hA_prim, hA_ns⟩

/-! ### Part 4: `C12` — Corollary 4.5 (Laffey–Meehan Realizations over `ℤ[1/2, γ]_{≥ 0}`) -/

private lemma lm_block_2x2_props (R : Subring ℝ) (h2 : (2 : ℝ) ∈ R) :
    let A2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 2, 0]
    MatrixOverRNonneg R A2 ∧ IsIrreducible A2 ∧
    (∀ j : Fin 2, ∑ t : Fin 2, A2 j t * (![1, 1] : Fin 2 → ℝ) t = 2 * (![1, 1] : Fin 2 → ℝ) j) ∧
    (∀ j : Fin 2, ∑ t : Fin 2, (![1, 1] : Fin 2 → ℝ) t * A2 t j = 2 * (![1, 1] : Fin 2 → ℝ) j) := by
  intro A2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j
    · exact ⟨R.zero_mem, le_rfl⟩
    · exact ⟨h2, by simp [A2]⟩
    · exact ⟨h2, by simp [A2]⟩
    · exact ⟨R.zero_mem, le_rfl⟩
  · refine ⟨by norm_num, fun i j => by fin_cases i <;> fin_cases j <;> simp [A2], fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    · refine ⟨2, by norm_num, ?_⟩; rw [sq]; simp [A2, Matrix.mul_apply, Fin.sum_univ_two]
    · exact ⟨1, le_rfl, by simp [A2]⟩
    · exact ⟨1, le_rfl, by simp [A2]⟩
    · refine ⟨2, by norm_num, ?_⟩; rw [sq]; simp [A2, Matrix.mul_apply, Fin.sum_univ_two]
  · intro j; fin_cases j <;> simp [A2, Fin.sum_univ_two]
  · intro j; fin_cases j <;> simp [A2, Fin.sum_univ_two]

/-- Polymorphic 2×2 block similarity `!![0, 2; 2, 0] ~_K diag(-2, 2)` over any subfield `K ⊆ ℝ`. -/
private lemma lm_block_2x2_sim (K : Subfield ℝ) (h2K : (2 : ℝ) ∈ K) :
    ∃ (hm' : (2 - 1) + 1 = 2) (As_K Pi : Matrix (Fin 2) (Fin 2) K),
      (∀ a b : Fin 2, (As_K a b : ℝ) = (!![0, 2; 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) a b) ∧
      IsUnit Pi.det ∧
      (∀ j : Fin (2 - 1), ∑ t : Fin 2, (![1, 1] : Fin 2 → ℝ) t * (Pi t (Fin.cast hm' j.castSucc) : ℝ) = 0) ∧
      As_K * Pi = Pi * blockDiagMat hm' (fun _ _ : Fin (2 - 1) => (-2 : K)) (fun _ _ : Fin 1 => ⟨2, h2K⟩) := by
  refine ⟨rfl, !![0, 2; 2, 0], !![1, 1; -1, 1], ?_, ?_, ?_, ?_⟩
  · intro a b; fin_cases a <;> fin_cases b <;> simp [coe_2_K]
  · have hdet : (!![1, 1; -1, 1] : Matrix (Fin 2) (Fin 2) K).det = 2 := by
      apply Subtype.ext; simp [Matrix.det_fin_two, coe_2_K]; norm_num
    rw [hdet]; exact isUnit_iff_ne_zero.mpr (fun h => by
      have := congrArg Subtype.val h; rw [coe_2_K] at this; norm_num at this)
  · intro j; fin_cases j; simp [Fin.sum_univ_two]
  · refine Matrix.ext fun a b => Subtype.ext ?_
    fin_cases a <;> fin_cases b <;>
      simp [blockDiagMat, Matrix.mul_apply, Fin.sum_univ_two, coe_2_K]

/-- Polymorphic Laffey–Meehan realization over any `R : Subring ℝ` with `Subfield.closure R = K`. -/
private lemma lm_realize_from_host_gen (R : Subring ℝ) (K : Subfield ℝ)
    (hR_ne_bot : R ≠ ⊥) (hhalf_R : (1 / 2 : ℝ) ∈ R) (hK_eq : Subfield.closure (R : Set ℝ) = K)
    {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (dHost : Fin k → K)
    (hd_nz : ∀ j : Fin k, dHost j ≠ 0)
    (hd_inj : Function.Injective dHost)
    (hd_R : ∀ j : Fin k, (dHost j : ℝ) ∈ R)
    (i₀ : Fin k) (hlam₁ : 0 < (dHost i₀ : ℝ))
    (hdom : ∀ j : Fin k, j ≠ i₀ → |(dHost j : ℝ)| < (dHost i₀ : ℝ))
    (h2_lt : (2 : ℝ) < (dHost i₀ : ℝ))
    (hpre_nn : ∀ m : ℕ, 1 ≤ m → 0 ≤ (∑ j : Fin k, (dHost j : ℝ) ^ m) - (r : ℝ) * 2 ^ m)
    (hpre_pos2 : ∀ m : ℕ, 2 ≤ m → 0 < (∑ j : Fin k, (dHost j : ℝ) ^ m) - (r : ℝ) * 2 ^ m) :
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) K),
      MatrixOverRNonneg R (A.map (algebraMap K ℝ)) ∧
      IsPrimitive (A.map (algebraMap K ℝ)) ∧
      IsNonsingularPart
        (blockDiagMat (rfl : k + r = k + r) (Matrix.diagonal dHost)
          (Matrix.diagonal (fun _ : Fin r => (-2 : K)))) A := by
  subst hK_eq
  have h2_R : (2 : ℝ) ∈ R := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num]; exact R.add_mem R.one_mem R.one_mem
  have hR_le_K : R ≤ (Subfield.closure (R : Set ℝ)).toSubring := fun x hx => Subfield.subset_closure hx
  let Λ : Fin k → ℂ := fun j => ((dHost j : ℝ) : ℂ)
  have hΛ_nz : ∀ j : Fin k, Λ j ≠ 0 := fun j =>
    Complex.ofReal_ne_zero.mpr (fun h => hd_nz j (Subtype.ext h))
  have hcoeffs : SatisfiesCoeffs R Λ := by
    let pR : Polynomial ℝ := ∏ j : Fin k, (Polynomial.X - Polynomial.C (dHost j : ℝ))
    have hpR_mem : ∀ n : ℕ, pR.coeff n ∈ R := by
      have hgen : ∀ S : Finset (Fin k), ∀ n : ℕ,
          (∏ j ∈ S, (Polynomial.X - Polynomial.C (dHost j : ℝ))).coeff n ∈ R := by
        intro S; induction S using Finset.induction_on with
        | empty => intro n; simp [Polynomial.coeff_one]; split_ifs; exact R.one_mem; exact R.zero_mem
        | insert a S ha ih =>
          intro n; rw [Finset.prod_insert ha, Polynomial.coeff_mul]
          refine R.sum_mem fun p _ => R.mul_mem ?_ (ih p.2)
          rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
          refine R.sub_mem (by split_ifs; exact R.one_mem; exact R.zero_mem)
            (by split_ifs; exact hd_R a; exact R.zero_mem)
      exact hgen Finset.univ
    have hpR_map : pR.map Complex.ofRealHom = pPoly Λ := by
      simp [pR, pPoly, Λ, Polynomial.map_prod]
    intro n; refine ⟨pR.coeff n, hpR_mem n, ?_⟩
    rw [← hpR_map, Polynomial.coeff_map]; rfl
  have htr_eq : ∀ m : ℕ, powerTrace Λ m - ∑ _i : Fin r, (((2 : ℝ) : ℂ) ^ m) =
      (((∑ j : Fin k, (dHost j : ℝ) ^ m) - (r : ℝ) * 2 ^ m : ℝ) : ℂ) := fun m => by
    unfold powerTrace; simp [Λ]
  obtain ⟨m, hm_ge, A₀_R, hA₀_R, hA₀_prim, hA₀_spec, hA₀_diag, hA₀_cyc_R⟩ :=
    prepeel_realize_core R hR_ne_bot hk Λ hΛ_nz (dHost i₀ : ℝ) i₀ hlam₁ rfl
      (fun j hj => by simpa [Λ, Complex.norm_real] using hdom j hj) hcoeffs (fun _ => 2)
      (fun _ => ⟨h2_R, by norm_num⟩) (fun _ => h2_lt)
      (fun n hn => ⟨_, hpre_nn n hn, htr_eq n⟩)
      (fun n p hn hp h => by
        rcases h with ⟨s, hs, hseq⟩
        rw [htr_eq n] at hseq
        have hs_eq : s = (∑ j : Fin k, (dHost j : ℝ) ^ n) - (r : ℝ) * 2 ^ n :=
          (Complex.ofReal_injective hseq).symm
        by_cases hnp : 2 ≤ n * p
        · exact ⟨_, hpre_pos2 (n * p) hnp, htr_eq (n * p)⟩
        · have h1 : n * p = 1 := by nlinarith
          have hn1 : n = 1 := by nlinarith
          rw [h1]; rw [hn1] at hs_eq; exact ⟨s, hs, by rw [hs_eq]; exact htr_eq 1⟩)
  have h2props := lm_block_2x2_props R h2_R
  obtain ⟨D, A, hA_R, hA_prim, hA_sim_fn⟩ :=
    remark_4_2_subring_vertex_proved R (by omega : 2 ≤ m) hr (by omega : r ≤ m)
      A₀_R hA₀_R hA₀_prim (fun _ => 2) (fun _ => ⟨h2_R, by norm_num⟩)
      (fun i => hA₀_diag i) (fun _ => 2) (fun _ => !![0, 2; 2, 0])
      (fun _ => ![1, 1]) (fun _ => ![1, 1])
      (fun _ => h2props.1) (fun _ => h2props.2.1)
      (fun _ j => by fin_cases j <;> exact ⟨R.one_mem, by norm_num⟩)
      (fun _ j => by fin_cases j <;> exact ⟨R.one_mem, by norm_num⟩)
      (fun _ => h2props.2.2.1) (fun _ => h2props.2.2.2)
      (fun _ => ⟨1 / 2, hhalf_R, by simp [Fin.sum_univ_two]; norm_num⟩)
  let K_cl := Subfield.closure (R : Set ℝ)
  let A₀_K : Matrix (Fin m) (Fin m) K_cl := fun a b => ⟨A₀_R a b, hR_le_K (hA₀_R a b).1⟩
  let Cs : (i : Fin r) → Matrix (Fin (2 - 1)) (Fin (2 - 1)) K_cl := fun _ _ _ => -2
  obtain ⟨d_rem, hd_rem, C_all, hCall_ds, hA_sim⟩ :=
    hA_sim_fn A₀_K Cs (fun _ _ => rfl) (fun _ => lm_block_2x2_sim K_cl (Subfield.subset_closure h2_R))
  have hA₀_cyc_K : HasCyclicLaurentCoker (R := K_cl.toSubring) (A₀_K.map (subfieldEquivSubring K_cl)) :=
    hasCyclicLaurentCoker_of_subring_le hR_le_K
      (fun a b => ⟨A₀_R a b, (hA₀_R a b).1⟩) (A₀_K.map (subfieldEquivSubring K_cl))
      (fun _ _ => by rw [Matrix.map_apply, subfieldEquivSubring_coe])
      (hA₀_cyc_R (fun a b => ⟨A₀_R a b, (hA₀_R a b).1⟩) (fun _ _ => rfl))
  have hdiag_det : IsUnit (Matrix.diagonal dHost).det := by
    rw [Matrix.det_diagonal]; exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => hd_nz j)
  have hA₀_cp : A₀_K.charpoly = Polynomial.X ^ (m - k) * (Matrix.diagonal dHost).charpoly := by
    apply Polynomial.map_injective (algebraMap K_cl ℂ) (algebraMap K_cl ℂ).injective
    have hmapA : (A₀_R.map Complex.ofReal) = A₀_K.map (algebraMap K_cl ℂ) := by refine Matrix.ext fun a b => rfl
    rw [← Matrix.charpoly_map, ← hmapA, hA₀_spec.2.2, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, ← Matrix.charpoly_map]
    have hdiagC : ((Matrix.diagonal dHost).map (algebraMap K_cl ℂ)).charpoly = pPoly Λ := by
      have h1 : (Matrix.diagonal dHost).map (algebraMap K_cl ℂ) = Matrix.diagonal Λ := by
        refine Matrix.ext fun a b => ?_
        by_cases h : a = b
        · subst h; simp [Matrix.diagonal, Λ]; rfl
        · simp [Matrix.diagonal, h]
      rw [h1, Matrix.charpoly_diagonal]; rfl
    rw [hdiagC]
  have hHost_ns : IsNonsingularPart (Matrix.diagonal dHost) A₀_K :=
    isNonsingularPart_of_cyclic_same_charpoly A₀_K (Matrix.diagonal dHost) hA₀_cyc_K hdiag_det
      (hasCyclicLaurentCoker_diagonal_distinct dHost hd_nz hd_inj) (m - k) hA₀_cp
  have hC_ns : IsNonsingularPart (Matrix.diagonal (fun _ : Fin r => (-2 : K_cl))) C_all := by
    have hD2_ds : SimilarToDirectSum (Matrix.diagonal (fun _ : Fin r => (-2 : K_cl))) Cs := by
      let eD : (Σ _i : Fin r, Fin (2 - 1)) ≃ Fin r :=
        { toFun := fun ⟨i, _⟩ => i
          invFun := fun i => ⟨i, 0⟩
          left_inv := fun ⟨i, t⟩ => by fin_cases t; rfl
          right_inv := fun _ => rfl }
      refine ⟨eD, ?_⟩
      have heq : (directSumMat Cs).reindex eD eD = Matrix.diagonal (fun _ : Fin r => (-2 : K_cl)) := by
        refine Matrix.ext fun a b => ?_
        by_cases h : a = b <;> simp [directSumMat, Cs, eD, Matrix.diagonal, h]
      rw [heq]; exact sim_refl _
    exact directSum_isNonsingularPart_of_blocks r hD2_ds hCall_ds
      (fun i => isNonsingularPart_self (Cs i) (by
        have hdet : (Cs i).det = -2 := Matrix.det_fin_one _
        rw [hdet]; exact isUnit_iff_ne_zero.mpr (fun h => by
          have := congrArg Subtype.val h; rw [Subfield.coe_neg, coe_2_K] at this; norm_num at this)))
  have hbd_ns := isNonsingularPart_blockDiag_of_both (rfl : k + r = k + r) hd_rem hHost_ns hC_ns
  exact ⟨D, A, hA_R, hA_prim, isNonsingularPart_of_sim_right hbd_ns hA_sim⟩

/-- Generic Laffey–Meehan realization helper from a distinct-eigenvalue host over `R = zHalfGamma γ`. -/
private lemma lm_realize_from_host (γ : ℝ) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (dHost : Fin k → ratAdjoin γ)
    (hd_nz : ∀ j : Fin k, dHost j ≠ 0)
    (hd_inj : Function.Injective dHost)
    (hd_R : ∀ j : Fin k, (dHost j : ℝ) ∈ zHalfGamma γ)
    (i₀ : Fin k) (hlam₁ : 0 < (dHost i₀ : ℝ))
    (hdom : ∀ j : Fin k, j ≠ i₀ → |(dHost j : ℝ)| < (dHost i₀ : ℝ))
    (h2_lt : (2 : ℝ) < (dHost i₀ : ℝ))
    (hpre_nn : ∀ m : ℕ, 1 ≤ m → 0 ≤ (∑ j : Fin k, (dHost j : ℝ) ^ m) - (r : ℝ) * 2 ^ m)
    (hpre_pos2 : ∀ m : ℕ, 2 ≤ m → 0 < (∑ j : Fin k, (dHost j : ℝ) ^ m) - (r : ℝ) * 2 ^ m) :
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) (ratAdjoin γ)),
      MatrixOverRNonneg (zHalfGamma γ) (A.map (algebraMap (ratAdjoin γ) ℝ)) ∧
      IsPrimitive (A.map (algebraMap (ratAdjoin γ) ℝ)) ∧
      IsNonsingularPart
        (blockDiagMat (rfl : k + r = k + r) (Matrix.diagonal dHost)
          (Matrix.diagonal (fun _ : Fin r => (-2 : ratAdjoin γ)))) A :=
  lm_realize_from_host_gen (zHalfGamma γ) (ratAdjoin γ) (zHalfGamma_ne_bot γ)
    (Subring.subset_closure (Set.mem_insert _ _)) (subfield_closure_zHalfGamma γ)
    hk hr dHost hd_nz hd_inj hd_R i₀ hlam₁ hdom h2_lt hpre_nn hpre_pos2

private lemma binomial_sum_ge_two_mul_pow (γ : ℝ) (hγ : 0 < γ) (m : ℕ) :
    2 * (3 : ℝ) ^ m ≤ (3 + γ) ^ m + (3 - γ) ^ m := by
  calc 2 * (3 : ℝ) ^ m
      = (γ ^ 0 * 3 ^ (m - 0) * (m.choose 0 : ℝ) + (-γ) ^ 0 * 3 ^ (m - 0) * (m.choose 0 : ℝ)) := by simp; ring
    _ ≤ ∑ i ∈ Finset.range (m + 1),
          (γ ^ i * 3 ^ (m - i) * (m.choose i : ℝ) + (-γ) ^ i * 3 ^ (m - i) * (m.choose i : ℝ)) := by
        refine Finset.single_le_sum (f := fun i =>
          γ ^ i * 3 ^ (m - i) * (m.choose i : ℝ) + (-γ) ^ i * 3 ^ (m - i) * (m.choose i : ℝ)) ?_
          (Finset.mem_range.mpr (Nat.succ_pos m))
        intro i _
        rcases Nat.even_or_odd i with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · have hev : (-γ) ^ (t + t) = γ ^ (t + t) := by
            rw [← two_mul, pow_mul, neg_sq, ← pow_mul]
          rw [hev]; positivity
        · have hodd : (-γ) ^ (2 * t + 1) = -(γ ^ (2 * t + 1)) := by
            rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
          rw [hodd]; linarith
    _ = (γ + 3) ^ m + ((-γ) + 3) ^ m := by rw [Finset.sum_add_distrib, ← add_pow, ← add_pow]
    _ = (3 + γ) ^ m + (3 - γ) ^ m := by ring

theorem corollary_4_5_laffey_meehan_core (γ : ℝ) (hγ : 0 < γ) :
    let R : Subring ℝ := zHalfGamma γ
    let K : Subfield ℝ := ratAdjoin γ
    let γ_K : K := ⟨γ, Subfield.subset_closure (Set.mem_singleton γ)⟩
    let B : Matrix (Fin 5) (Fin 5) K := laffeyMeehanMat γ_K
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) K),
      MatrixOverRNonneg R (A.map (algebraMap K ℝ)) ∧
      IsPrimitive (A.map (algebraMap K ℝ)) ∧
      NonsingularPartsSimilar B A := by
  intro R K γ_K B
  have hγ_R : γ ∈ R := Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton γ))
  have h1_R : (1 : ℝ) ∈ R := R.one_mem
  have h2_R : (2 : ℝ) ∈ R := by rw [show (2 : ℝ) = 1 + 1 by norm_num]; exact R.add_mem h1_R h1_R
  have h3_R : (3 : ℝ) ∈ R := by rw [show (3 : ℝ) = 2 + 1 by norm_num]; exact R.add_mem h2_R h1_R
  by_cases hγ5 : γ = 5
  · -- Case 1: γ = 5, B = diag(8, -2, -2, -2, -2), pre-peel 3 copies of 2 from ![8, -2]
    let dHost : Fin 2 → K := ![8, -2]
    obtain ⟨D, A, hA_R, hA_prim, hA_ns⟩ := lm_realize_from_host γ (k := 2) (r := 3)
      (by omega) (by omega) dHost
      (fun j => by fin_cases j <;> norm_num [dHost])
      (fun a b h => by
        fin_cases a <;> fin_cases b <;> try rfl
        all_goals (exfalso; have hR := congrArg Subtype.val h; simp [dHost, coe_2_K, coe_8_K] at hR; norm_num at hR))
      (fun j => by
        fin_cases j
        · exact show (8 : ℝ) ∈ R by
            have h4 : (4 : ℝ) ∈ R := by rw [show (4 : ℝ) = 2 + 2 by norm_num]; exact R.add_mem h2_R h2_R
            simpa [show (8 : ℝ) = 4 + 4 by norm_num] using R.add_mem h4 h4
        · exact R.neg_mem h2_R)
      0 (by simp [dHost, coe_8_K])
      (fun j hj => by fin_cases j; exact absurd rfl hj; simp [dHost, coe_2_K, coe_8_K]; norm_num)
      (by simp [dHost, coe_8_K]; norm_num)
      (fun m hm => by
        simp only [Fin.sum_univ_two, dHost, Matrix.cons_val_zero, Matrix.cons_val_one]
        change 0 ≤ (8 : ℝ) ^ m + (-2 : ℝ) ^ m - 3 * 2 ^ m
        have hneg : -(2 : ℝ) ^ m ≤ (-2 : ℝ) ^ m := by
          have := neg_abs_le ((-2 : ℝ) ^ m); rwa [abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        have hpow : 4 * (2 : ℝ) ^ m ≤ (8 : ℝ) ^ m := by
          have : (8 : ℝ) ^ m = 4 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
          rw [this]; exact mul_le_mul_of_nonneg_right (by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hm; simpa using this) (by positivity)
        rcases eq_or_lt_of_le hm with rfl | hm2
        · norm_num
        · linarith)
      (fun m hm2 => by
        simp only [Fin.sum_univ_two, dHost, Matrix.cons_val_zero, Matrix.cons_val_one]
        change 0 < (8 : ℝ) ^ m + (-2 : ℝ) ^ m - 3 * 2 ^ m
        have hneg : -(2 : ℝ) ^ m ≤ (-2 : ℝ) ^ m := by
          have := neg_abs_le ((-2 : ℝ) ^ m); rwa [abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        have hpow : 4 * (2 : ℝ) ^ m < (8 : ℝ) ^ m := by
          have : (8 : ℝ) ^ m = 4 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
          rw [this]; exact mul_lt_mul_of_pos_right (by
            calc (4 : ℝ) < 4 ^ 2 := by norm_num
              _ ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hm2) (by positivity)
        linarith)
    have hB_eq : B = blockDiagMat (rfl : 2 + 3 = 5) (Matrix.diagonal dHost)
        (Matrix.diagonal (fun _ : Fin 3 => (-2 : K))) := by
      have hγK : γ_K = 5 := Subtype.ext (by rw [coe_5_K]; exact hγ5)
      refine Matrix.ext fun i j => Subtype.ext ?_
      fin_cases i <;> fin_cases j <;>
        simp [B, laffeyMeehanMat, hγK, blockDiagMat, dHost, Matrix.diagonal, coe_2_K, coe_3_K, coe_5_K, coe_8_K] <;> norm_num
    refine ⟨D, A, hA_R, hA_prim, 5, B, isNonsingularPart_self B ?_, by rwa [hB_eq]⟩
    rw [hB_eq]; exact hA_ns.1
  · by_cases hγ3 : γ = 3
    · -- Case 2: γ = 3, B = diag(6, 0, -2, -2, -2), nonsing part B_ns = diag(6, -2, -2, -2) (4×4)!
      let dHost : Fin 2 → K := ![6, -2]
      obtain ⟨D, A, hA_R, hA_prim, hA_ns⟩ := lm_realize_from_host γ (k := 2) (r := 2)
        (by omega) (by omega) dHost
        (fun j => by fin_cases j <;> norm_num [dHost])
        (fun a b h => by
          fin_cases a <;> fin_cases b <;> try rfl
          all_goals (exfalso; have hR := congrArg Subtype.val h; simp [dHost, coe_2_K, coe_6_K] at hR; norm_num at hR))
        (fun j => by
          fin_cases j
          · exact show (6 : ℝ) ∈ R by simpa [show (6 : ℝ) = 3 + 3 by norm_num] using R.add_mem h3_R h3_R
          · exact R.neg_mem h2_R)
        0 (by simp [dHost, coe_6_K])
        (fun j hj => by fin_cases j; exact absurd rfl hj; simp [dHost, coe_2_K, coe_6_K]; norm_num)
        (by simp [dHost, coe_6_K]; norm_num)
        (fun m hm => by
          simp only [Fin.sum_univ_two, dHost, Matrix.cons_val_zero, Matrix.cons_val_one]
          change 0 ≤ (6 : ℝ) ^ m + (-2 : ℝ) ^ m - 2 * 2 ^ m
          have hneg : -(2 : ℝ) ^ m ≤ (-2 : ℝ) ^ m := by
            have := neg_abs_le ((-2 : ℝ) ^ m); rwa [abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
          have hpow : 3 * (2 : ℝ) ^ m ≤ (6 : ℝ) ^ m := by
            have : (6 : ℝ) ^ m = 3 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
            rw [this]; exact mul_le_mul_of_nonneg_right (by
              have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hm; simpa using this) (by positivity)
          rcases eq_or_lt_of_le hm with rfl | hm2
          · norm_num
          · linarith)
        (fun m hm2 => by
          simp only [Fin.sum_univ_two, dHost, Matrix.cons_val_zero, Matrix.cons_val_one]
          change 0 < (6 : ℝ) ^ m + (-2 : ℝ) ^ m - 2 * 2 ^ m
          have hneg : -(2 : ℝ) ^ m ≤ (-2 : ℝ) ^ m := by
            have := neg_abs_le ((-2 : ℝ) ^ m); rwa [abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
          have hpow : 3 * (2 : ℝ) ^ m < (6 : ℝ) ^ m := by
            have : (6 : ℝ) ^ m = 3 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
            rw [this]; exact mul_lt_mul_of_pos_right (by
              calc (3 : ℝ) < 3 ^ 2 := by norm_num
                _ ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hm2) (by positivity)
          linarith)
      let B_ns := blockDiagMat (rfl : 2 + 2 = 4) (Matrix.diagonal dHost)
        (Matrix.diagonal (fun _ : Fin 2 => (-2 : K)))
      -- Show IsNonsingularPart B_ns B by permuting coordinate 1 (which is 0) to coordinate 4!
      have hB_ns_B : IsNonsingularPart B_ns B := by
        refine ⟨hA_ns.1, 1, rfl, 0, by simp, ?_⟩
        let σ : Equiv.Perm (Fin 5) := Equiv.swap ⟨1, by omega⟩ ⟨4, by omega⟩
        have heq : B = (blockDiagMat (rfl : 4 + 1 = 5) B_ns (0 : Matrix (Fin 1) (Fin 1) K)).reindex σ σ := by
          have hγK : γ_K = 3 := Subtype.ext (by rw [coe_3_K]; exact hγ3)
          refine Matrix.ext fun i j => Subtype.ext ?_
          fin_cases i <;> fin_cases j <;>
            simp [B, laffeyMeehanMat, hγK, B_ns, blockDiagMat, dHost, Matrix.diagonal, σ,
              Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.swap_apply_def, coe_2_K, coe_3_K, coe_6_K]; norm_num
        rw [heq]; exact sim_reindex_perm σ _
      exact ⟨D, A, hA_R, hA_prim, 4, B_ns, hB_ns_B, hA_ns⟩
    · -- Case 3: γ ≠ 3 ∧ γ ≠ 5, B = diag(3+γ, 3-γ, -2, -2, -2), pre-peel 2 copies of 2 from ![3+γ, 3-γ, -2]
      let dHost : Fin 3 → K := ![3 + γ_K, 3 - γ_K, -2]
      obtain ⟨D, A, hA_R, hA_prim, hA_ns⟩ := lm_realize_from_host γ (k := 3) (r := 2)
        (by omega) (by omega) dHost
        (fun j => by
          fin_cases j
          · intro h; have : (3 : ℝ) + γ = 0 := congrArg Subtype.val h; linarith
          · intro h; have : (3 : ℝ) - γ = 0 := congrArg Subtype.val h; apply hγ3; linarith
          · norm_num [dHost])
        (fun a b h => by
          fin_cases a <;> fin_cases b <;> try rfl
          all_goals exfalso
          all_goals (
            have hR := congrArg Subtype.val h
            simp [dHost, γ_K, coe_2_K, coe_3_K] at hR
            first | linarith | (apply hγ5; linarith)))
        (fun j => by
          fin_cases j
          · exact R.add_mem h3_R hγ_R
          · exact R.sub_mem h3_R hγ_R
          · exact R.neg_mem h2_R)
        0 (by change 0 < 3 + γ; linarith)
        (fun j hj => by
          fin_cases j
          · exact absurd rfl hj
          · change |3 - γ| < 3 + γ; rw [abs_lt]; constructor <;> linarith
          · change |(-2 : ℝ)| < 3 + γ; norm_num; linarith)
        (by change (2 : ℝ) < 3 + γ; linarith)
        (fun m hm => by
          simp only [Fin.sum_univ_three, dHost, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          change 0 ≤ (3 + γ) ^ m + (3 - γ) ^ m + (-2 : ℝ) ^ m - 2 * 2 ^ m
          rcases eq_or_lt_of_le hm with rfl | hm2
          · ring_nf; norm_num
          · have hbin := binomial_sum_ge_two_mul_pow γ hγ m
            have hneg : -(2 : ℝ) ^ m ≤ (-2 : ℝ) ^ m := by
              have := neg_abs_le ((-2 : ℝ) ^ m); rwa [abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
            have h32 : 3 * (2 : ℝ) ^ m ≤ 2 * (3 : ℝ) ^ m := by
              have h1 : (3 : ℝ) / 2 ≤ ((3 : ℝ) / 2) ^ m := by
                have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by omega : 1 ≤ m); simpa using this
              rw [div_pow] at h1
              have h2 := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity : (0 : ℝ) < 2 ^ m)).mp h1
              linarith
            linarith)
        (fun m hm2 => by
          simp only [Fin.sum_univ_three, dHost, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          change 0 < (3 + γ) ^ m + (3 - γ) ^ m + (-2 : ℝ) ^ m - 2 * 2 ^ m
          have hbin := binomial_sum_ge_two_mul_pow γ hγ m
          have hneg : -(2 : ℝ) ^ m ≤ (-2 : ℝ) ^ m := by
            have := neg_abs_le ((-2 : ℝ) ^ m); rwa [abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
          have h32 : 3 * (2 : ℝ) ^ m < 2 * (3 : ℝ) ^ m := by
            have h1 : (3 : ℝ) / 2 < ((3 : ℝ) / 2) ^ m := by
              calc (3 : ℝ) / 2 < ((3 : ℝ) / 2) ^ 2 := by norm_num
                _ ≤ ((3 : ℝ) / 2) ^ m := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) hm2
            rw [div_pow] at h1
            have h2 := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity : (0 : ℝ) < 2 ^ m)).mp h1
            linarith
          linarith)
      have hB_eq : B = blockDiagMat (rfl : 3 + 2 = 5) (Matrix.diagonal dHost)
          (Matrix.diagonal (fun _ : Fin 2 => (-2 : K))) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [B, laffeyMeehanMat, blockDiagMat, dHost, Matrix.diagonal]
      refine ⟨D, A, hA_R, hA_prim, 5, B, isNonsingularPart_self B ?_, by rwa [hB_eq]⟩
      rw [hB_eq]; exact hA_ns.1

/-! ### Part 5: `C13` — Corollary 4.6 (Universal Large-Perron Derogatory Theorem) -/

private lemma sum_pow_le_pow_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ S, (f i) ^ m ≤ (∑ i ∈ S, f i) ^ m := by
  have htwo : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ m + b ^ m ≤ (a + b) ^ m := by
    intro a b ha hb
    rcases m with _ | m
    · omega
    · rw [add_pow]
      have h0 : 0 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
      have htop : m + 1 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
      have hne : (0 : ℕ) ≠ m + 1 := by omega
      have hsub : ({0, m + 1} : Finset ℕ) ⊆ Finset.range (m + 1 + 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => a ^ i * b ^ (m + 1 - i) * ((m + 1).choose i : ℝ))
        hsub (fun i _ _ => by positivity)
      rw [Finset.sum_pair hne] at hle
      simpa [add_comm] using hle
  induction S using Finset.induction_on with
  | empty => simp [zero_pow (by omega : m ≠ 0)]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a S)
    have hS_nn : 0 ≤ ∑ i ∈ S, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact le_trans (add_le_add le_rfl hih) (htwo (f a) (∑ i ∈ S, f i) ha_nn hS_nn)

private lemma minPerronThreshold_nonempty_bddBelow {K : Subfield ℝ} {d : ℕ}
    (B : Matrix (Fin d) (Fin d) K) (hdet : IsUnit B.det) :
    let S : Set ℝ := { β : ℝ | 0 < β ∧
      ∃ Λ : Fin d → ℂ, HasNonzeroSpectrum (B.map (algebraMap K ℝ)) Λ ∧
        (∀ j : Fin d, ‖Λ j‖ < β) ∧ SatisfiesTrace (Fin.cons (β : ℂ) Λ) }
    S.Nonempty ∧ BddBelow S ∧
    ∀ β β' : ℝ, β ∈ S → β < β' → β' ∈ S := by
  intro S
  obtain ⟨Λ, hspec⟩ := exists_full_nonzeroSpectrum B hdet
  -- Upper bound on norms of Λ
  let M : ℝ := ∑ j : Fin d, ‖Λ j‖
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun j _ => norm_nonneg _
  let β₀ : ℝ := (d : ℝ) * (M + 1) + 2
  have hβ₀_pos : 0 < β₀ := by positivity
  have hnorm_lt : ∀ j : Fin d, ‖Λ j‖ < M + 1 := fun j =>
    lt_of_le_of_lt (Finset.single_le_sum (fun t _ => norm_nonneg _) (Finset.mem_univ j)) (by linarith)
  have hM1_lt_β₀ : M + 1 < β₀ := by
    dsimp [β₀]
    rcases d with _ | d
    · simp [M]
    · have : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
      nlinarith
  have hβ₀_mem : β₀ ∈ S := by
    refine ⟨hβ₀_pos, Λ, hspec, fun j => lt_trans (hnorm_lt j) hM1_lt_β₀, ?_⟩
    have hpos_all : ∀ n : ℕ, 1 ≤ n →
        ∃ s : ℝ, 0 < s ∧ powerTrace (Fin.cons (β₀ : ℂ) Λ) n = (s : ℂ) := by
      intro n hn
      have htrB := pf_trace_pow_eq_powerTrace (B.map (algebraMap K ℝ)) Λ hspec n hn
      refine ⟨β₀ ^ n + Matrix.trace ((B.map (algebraMap K ℝ)) ^ n), ?_, ?_⟩
      · have habs : |Matrix.trace ((B.map (algebraMap K ℝ)) ^ n)| ≤ (d : ℝ) * (M + 1) ^ n := by
          have hC : ((Matrix.trace ((B.map (algebraMap K ℝ)) ^ n) : ℝ) : ℂ) = powerTrace Λ n := htrB
          have hnorm := congrArg norm hC
          rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
          rw [hnorm]
          calc ‖powerTrace Λ n‖ ≤ ∑ j : Fin d, ‖(Λ j) ^ n‖ := norm_sum_le _ _
            _ ≤ ∑ _j : Fin d, (M + 1) ^ n := Finset.sum_le_sum fun j _ => by
                rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_lt j).le n
            _ = (d : ℝ) * (M + 1) ^ n := by simp
        have hβn : (d : ℝ) * (M + 1) ^ n < β₀ ^ n := by
          calc (d : ℝ) * (M + 1) ^ n
              ≤ (d : ℝ) * (M + 1) * (M + 1) ^ (n - 1) := by
                have h1 : (M + 1) ^ n = (M + 1) * (M + 1) ^ (n - 1) := by
                  conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
                rw [h1]; linarith
            _ < β₀ * (M + 1) ^ (n - 1) := by
                have : (d : ℝ) * (M + 1) < β₀ := by dsimp [β₀]; linarith
                exact mul_lt_mul_of_pos_right this (pow_pos (by linarith) _)
            _ ≤ β₀ * β₀ ^ (n - 1) := mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by linarith) hM1_lt_β₀.le _) hβ₀_pos.le
            _ = β₀ ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
        linarith [neg_abs_le (Matrix.trace ((B.map (algebraMap K ℝ)) ^ n))]
      · unfold powerTrace; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
        have h1 : (∑ x : Fin d, Λ x ^ n) = powerTrace Λ n := rfl
        rw [h1, ← htrB]; push_cast; rfl
    exact ⟨fun n hn => let ⟨s, hs, heq⟩ := hpos_all n hn; ⟨s, hs.le, heq⟩,
      fun n m hn hm _ => hpos_all (n * m) (Nat.mul_pos hn hm)⟩
  refine ⟨⟨β₀, hβ₀_mem⟩, ⟨0, fun x hx => hx.1.le⟩, ?_⟩
  intro β β' hβ hlt
  rcases hβ with ⟨hβ_pos, Λ₁, hspec₁, hdom₁, htr₁⟩
  refine ⟨lt_trans hβ_pos hlt, Λ₁, hspec₁, fun j => lt_trans (hdom₁ j) hlt, ?_⟩
  have hpos_all : ∀ n : ℕ, 1 ≤ n →
      ∃ s : ℝ, 0 < s ∧ powerTrace (Fin.cons (β' : ℂ) Λ₁) n = (s : ℂ) := by
    intro n hn
    rcases htr₁.1 n hn with ⟨s₀, hs₀, hs₀_eq⟩
    refine ⟨(β' ^ n - β ^ n) + s₀, ?_, ?_⟩
    · have : β ^ n < β' ^ n := pow_lt_pow_left₀ hlt hβ_pos.le (by omega)
      linarith
    · have hdiff : powerTrace (Fin.cons (β' : ℂ) Λ₁) n =
          ((β' : ℂ) ^ n - (β : ℂ) ^ n) + powerTrace (Fin.cons (β : ℂ) Λ₁) n := by
        unfold powerTrace; rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp; ring
      rw [hdiff, hs₀_eq]; push_cast; ring
  exact ⟨fun n hn => let ⟨s, hs, heq⟩ := hpos_all n hn; ⟨s, hs.le, heq⟩,
    fun n m hn hm _ => hpos_all (n * m) (Nat.mul_pos hn hm)⟩

theorem corollary_4_6_large_perron_derogatory_core (K : Subfield ℝ)
    {n k m s : ℕ} (hm : 1 + m = k)
    (B : Matrix (Fin n) (Fin n) K) (B_ns : Matrix (Fin k) (Fin k) K)
    (C : Matrix (Fin m) (Fin m) K) (lam₁ : K)
    (hns : IsNonsingularPart B_ns B) (hlam₁ : 0 < (lam₁ : ℝ))
    (hsplit : MatrixSimilar B_ns (blockDiagMat hm (fun _ _ => lam₁) C))
    (dims : Fin s → ℕ) (Bs : (i : Fin s) → Matrix (Fin (dims i)) (Fin (dims i)) K)
    (hC : SimilarToDirectSum C Bs)
    (hcyc : ∀ i : Fin s, IsCyclicOverK (Bs i))
    (hsum : (∑ i : Fin s, minPerronThreshold (Bs i)) < (lam₁ : ℝ)) :
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) K),
      MatrixOverRNonneg K.toSubring (A.map (algebraMap K ℝ)) ∧
      IsPrimitive (A.map (algebraMap K ℝ)) ∧
      IsNonsingularPart B_ns A ∧
      IsShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) ∧
      IsStrongShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) := by
  -- For each i : Fin s, choose rational β i ∈ K with minPerronThreshold (Bs i) < β i
  -- and ∑ β i < lam₁!
  set ε : ℝ := ((lam₁ : ℝ) - ∑ i : Fin s, minPerronThreshold (Bs i)) / ((s : ℝ) + 1)
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  have hpick : ∀ i : Fin s, ∃ (βi : K) (Λi : Fin (dims i) → ℂ),
      0 < (βi : ℝ) ∧ (βi : ℝ) < minPerronThreshold (Bs i) + ε ∧
      HasNonzeroSpectrum ((Bs i).map (algebraMap K ℝ)) Λi ∧
      (∀ j : Fin (dims i), ‖Λi j‖ < (βi : ℝ)) ∧
      SatisfiesTrace (Fin.cons ((βi : ℝ) : ℂ) Λi) := by
    intro i
    obtain ⟨hne, hbdd, hup⟩ := minPerronThreshold_nonempty_bddBelow (Bs i) (hcyc i).1
    have hlt_inf : minPerronThreshold (Bs i) < minPerronThreshold (Bs i) + ε / 2 := by linarith
    obtain ⟨b, hb_mem, hb_lt⟩ := exists_lt_of_csInf_lt hne hlt_inf
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show b < minPerronThreshold (Bs i) + ε by linarith)
    have hq_mem := hup b (q : ℝ) hb_mem hq_gt
    rcases hq_mem with ⟨hq_pos, Λi, hspeci, hdomi, htri⟩
    refine ⟨(q : K), Λi, by simpa using hq_pos, by simpa using hq_lt, hspeci,
      fun j => by simpa using hdomi j, by simpa using htri⟩
  choose β Λs hβ_pos hβ_ub hΛs_spec hΛs_dom hΛs_tr using hpick
  have hsum_β_lt : ∑ i : Fin s, (β i : ℝ) < (lam₁ : ℝ) := by
    have hle : ∑ i : Fin s, (β i : ℝ) ≤ ∑ i : Fin s, (minPerronThreshold (Bs i) + ε) :=
      Finset.sum_le_sum fun i _ => (hβ_ub i).le
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    have hs_lt : (s : ℝ) * ε < (lam₁ : ℝ) - ∑ i : Fin s, minPerronThreshold (Bs i) := by
      dsimp [ε]
      have h1 : (s : ℝ) < (s : ℝ) + 1 := by linarith
      have h2 := mul_lt_mul_of_pos_right h1 (div_pos (sub_pos.mpr hsum) (by positivity : (0 : ℝ) < (s : ℝ) + 1))
      have h3 : ((s : ℝ) + 1) * (((lam₁ : ℝ) - ∑ i : Fin s, minPerronThreshold (Bs i)) / ((s : ℝ) + 1)) =
          (lam₁ : ℝ) - ∑ i : Fin s, minPerronThreshold (Bs i) := mul_div_cancel₀ _ (by positivity)
      linarith
    linarith
  have hβ_lt_lam : ∀ i : Fin s, (β i : ℝ) < (lam₁ : ℝ) := fun i =>
    lt_of_le_of_lt (Finset.single_le_sum (fun j _ => (hβ_pos j).le) (Finset.mem_univ i)) hsum_β_lt
  -- Build blocks for C10: Bs' 0 = !![lam₁], Bs' (i.succ) = Bs i!
  let M1 : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ => lam₁
  let dims' : Fin (s + 1) → ℕ := Fin.cons 1 dims
  let Bs' : (i : Fin (s + 1)) → Matrix (Fin (dims' i)) (Fin (dims' i)) K := matCons M1 Bs
  have hdecomp' : SimilarToDirectSum B_ns Bs' := by
    rcases similarToDirectSum_cons hm (A := M1) hC with ⟨e, hsim⟩
    exact ⟨e, sim_trans hsplit hsim⟩
  -- Build nonzero spectrum Λ of B_ns with Perron root lam₁ at index 0!
  rcases hC with ⟨eC, hCsim⟩
  let eAll : (Fin 1 ⊕ Σ i : Fin s, Fin (dims i)) ≃ Fin k :=
    (Equiv.sumCongr (Equiv.refl _) eC).trans (finSumFinEquiv.trans (finCongr hm))
  let Λ : Fin k → ℂ := fun t =>
    match eAll.symm t with
    | Sum.inl _ => ((lam₁ : ℝ) : ℂ)
    | Sum.inr ⟨i, j⟩ => Λs i j
  let i₀ : Fin k := eAll (Sum.inl 0)
  have hi₀ : Λ i₀ = ((lam₁ : ℝ) : ℂ) := by simp [Λ, i₀]
  have hdom : ∀ j : Fin k, j ≠ i₀ → ‖Λ j‖ < (lam₁ : ℝ) := by
    intro j hj
    dsimp [Λ]
    cases h : eAll.symm j with
    | inl a =>
      exfalso; apply hj
      have ha : a = 0 := Subsingleton.elim a 0
      subst ha; exact (eAll.symm.injective (by simp [h, i₀])).symm
    | inr p => exact lt_trans (hΛs_dom p.1 p.2) (hβ_lt_lam p.1)
  have hspec_Bns : HasNonzeroSpectrum (B_ns.map (algebraMap K ℝ)) Λ := by
    refine ⟨fun j => ?_, le_rfl, ?_⟩
    · dsimp [Λ]; cases eAll.symm j with
      | inl _ => exact Complex.ofReal_ne_zero.mpr hlam₁.ne'
      | inr p => exact (hΛs_spec p.1).1 p.2
    · simp only [Nat.sub_self, pow_zero, one_mul]
      have hmapB : (B_ns.map (algebraMap K ℝ)).map Complex.ofReal = B_ns.map (algebraMap K ℂ) := by ext a b; rfl
      rw [hmapB, Matrix.charpoly_map, sim_charpoly hsplit]
      change (blockDiagMat hm M1 C).charpoly.map (algebraMap K ℂ) = pPoly Λ
      rw [blockDiagMat_charpoly hm, sim_charpoly hCsim, Matrix.charpoly_reindex, Polynomial.map_mul]
      -- charpoly of directSumMat Bs is ∏ i, (Bs i).charpoly!
      have hds_cp : (directSumMat Bs).charpoly.map (algebraMap K ℂ) = ∏ i : Fin s, pPoly (Λs i) := by
        have hgen : ∀ (t : ℕ) (ds : Fin t → ℕ) (Ms : (i : Fin t) → Matrix (Fin (ds i)) (Fin (ds i)) K),
            (directSumMat Ms).charpoly = ∏ i : Fin t, (Ms i).charpoly := by
          intro t; induction t with
          | zero => intro ds Ms; simp [Matrix.charpoly, Matrix.det_isEmpty]
          | succ t iht =>
            intro ds Ms
            let eS : (Fin (ds 0) ⊕ Σ i : Fin t, Fin (ds i.succ)) ≃ (Σ i : Fin (t + 1), Fin (ds i)) :=
              { toFun := fun x => match x with | Sum.inl a => ⟨0, a⟩ | Sum.inr ⟨i, a⟩ => ⟨i.succ, a⟩
                invFun := fun ⟨i, a⟩ => Fin.cases (motive := fun i => Fin (ds i) → Fin (ds 0) ⊕ Σ j : Fin t, Fin (ds j.succ))
                  (fun a => Sum.inl a) (fun j a => Sum.inr ⟨j, a⟩) i a
                left_inv := fun x => by rcases x with a | ⟨i, a⟩ <;> simp
                right_inv := fun ⟨i, a⟩ => by revert a; refine Fin.cases (fun _ => rfl) (fun _ _ => rfl) i }
            have hre : directSumMat Ms = (Matrix.fromBlocks (Ms 0) 0 0 (directSumMat fun i : Fin t => Ms i.succ)).reindex eS eS := by
              refine Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => ?_
              revert a b
              refine Fin.cases (fun a => Fin.cases (fun b => ?_) (fun j b => ?_) j)
                (fun i a => Fin.cases (fun b => ?_) (fun j b => ?_) j) i
              · simp [directSumMat, eS, Matrix.reindex_apply, Matrix.submatrix_apply]
              · simp only [directSumMat, eS, Matrix.reindex_apply, Matrix.submatrix_apply,
                  Equiv.coe_fn_symm_mk, Fin.cases_zero, Fin.cases_succ, Matrix.fromBlocks_apply₁₂,
                  Matrix.zero_apply]
                exact dite_eq_right_iff.mpr fun h => absurd h (Fin.succ_ne_zero j).symm
              · simp only [directSumMat, eS, Matrix.reindex_apply, Matrix.submatrix_apply,
                  Equiv.coe_fn_symm_mk, Fin.cases_zero, Fin.cases_succ, Matrix.fromBlocks_apply₂₁,
                  Matrix.zero_apply]
                exact dite_eq_right_iff.mpr fun h => absurd h (Fin.succ_ne_zero i)
              · simp only [directSumMat, eS, Matrix.reindex_apply, Matrix.submatrix_apply,
                  Equiv.coe_fn_symm_mk, Fin.cases_succ, Matrix.fromBlocks_apply₂₂, Fin.succ_inj]
                split_ifs with h1
                · cases h1; rfl
                · rfl
            rw [hre, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂,
              Fin.prod_univ_succ, iht]
        rw [hgen s dims Bs, Polynomial.map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        have h1 := (hΛs_spec i).2.2; simp only [Nat.sub_self, pow_zero, one_mul] at h1
        have hmapI : ((Bs i).map (algebraMap K ℝ)).map Complex.ofReal = (Bs i).map (algebraMap K ℂ) := by ext a b; rfl
        rw [← h1, hmapI, Matrix.charpoly_map]
      rw [hds_cp]
      have hcp1 : M1.charpoly.map (algebraMap K ℂ) =
          Polynomial.X - Polynomial.C ((lam₁ : ℝ) : ℂ) := by
        rw [charpoly_fin_one]; simp; rfl
      rw [hcp1]
      unfold pPoly
      rw [← Equiv.prod_comp eAll, Fintype.prod_sum_type, Fin.prod_univ_one, Fintype.prod_sigma]
      simp only [Λ, Equiv.symm_apply_apply]
  have hpre_pos : ∀ p : ℕ, 1 ≤ p →
      0 < ((Matrix.trace ((Bs' 0) ^ p) : K) : ℝ) - ∑ i : Fin s, ((β i : ℝ) ^ p) := by
    intro p hp
    have htr : ((Matrix.trace ((Bs' 0) ^ p) : K) : ℝ) = (lam₁ : ℝ) ^ p := by
      have hpow : M1 ^ p = Matrix.of fun _ _ : Fin 1 => lam₁ ^ p := by
        clear hp; induction p with
        | zero => refine Matrix.ext fun a b => by fin_cases a; fin_cases b; simp [M1]
        | succ p ih =>
          refine Matrix.ext fun a b => by
            fin_cases a; fin_cases b
            rw [pow_succ, pow_succ, ih, Matrix.mul_apply, Fin.sum_univ_one]; simp [M1]
      change ((Matrix.trace (M1 ^ p) : K) : ℝ) = (lam₁ : ℝ) ^ p
      rw [hpow]; simp [Matrix.trace, Matrix.diag]
    rw [htr]
    have h1 := sum_pow_le_pow_sum Finset.univ (fun i => (β i : ℝ)) (fun i _ => (hβ_pos i).le) p hp
    have h2 : (∑ i : Fin s, (β i : ℝ)) ^ p < (lam₁ : ℝ) ^ p :=
      pow_lt_pow_left₀ hsum_β_lt (Finset.sum_nonneg fun i _ => (hβ_pos i).le) (by omega)
    linarith
  have hblks : ∀ i : Fin s, ∃ (ni : ℕ) (Ai : Matrix (Fin ni) (Fin ni) K) (vi : Fin ni → K),
      IsLeftPerronKernelNonsing Ai (β i) vi (Bs' i.succ) := fun i =>
    build_leftPerronKernelNonsing (Bs i) (hcyc i) (Λs i) (hΛs_spec i) (β i) (hβ_pos i) (hΛs_dom i) (hΛs_tr i)
  exact theorem_3_prepeeled_derogatory_gsc_core K B B_ns hns Λ (lam₁ : ℝ) i₀ hspec_Bns hlam₁ hi₀ hdom
    dims' Bs' hdecomp' (isCyclicOverK_one lam₁ (fun h => hlam₁.ne' (congrArg Subtype.val h)))
    (by
      have hmap : M1.map (algebraMap K ℝ) = Matrix.of fun _ _ : Fin 1 => (lam₁ : ℝ) := by ext a b; rfl
      change (Matrix.charpoly (M1.map (algebraMap K ℝ))).eval (lam₁ : ℝ) = 0
      rw [hmap, charpoly_fin_one]; simp)
    β (fun i => ⟨hβ_pos i, hβ_lt_lam i⟩) hblks
    (fun p hp => (hpre_pos p hp).le)
    (fun p q hp hq _ => hpre_pos (p * q) (Nat.mul_pos hp hq))

end BoyleHandelmanGSC.PrePeel

/-! ### Top-level Lane B Exports matching `Paper/Statements.lean` verbatim (`C10`–`C13`) -/

namespace BoyleHandelmanGSC

open BoyleHandelmanGSC.PrePeel

/-- **C10 — Theorem 3 (Section 4):**
Pre-peeled derogatory GSC over every subfield `K \subseteq \mathbb{R}`. -/
theorem theorem_3_prepeeled_derogatory_gsc_proved (K : Subfield ℝ)
    {n k r : ℕ} (B : Matrix (Fin n) (Fin n) K) (B_ns : Matrix (Fin k) (Fin k) K)
    (hns : IsNonsingularPart B_ns B)
    (Λ : Fin k → ℂ) (lam₁ : ℝ) (i₀ : Fin k)
    (hspec : HasNonzeroSpectrum (B_ns.map (algebraMap K ℝ)) Λ)
    (hlam₁ : 0 < lam₁) (hi₀ : Λ i₀ = (lam₁ : ℂ)) (hdom : ∀ j : Fin k, j ≠ i₀ → ‖Λ j‖ < lam₁)
    (dims : Fin (r + 1) → ℕ)
    (Bs : (i : Fin (r + 1)) → Matrix (Fin (dims i)) (Fin (dims i)) K)
    (hdecomp : SimilarToDirectSum B_ns Bs)
    (hBstar_cyc : IsCyclicOverK (Bs 0))
    (hBstar_lam₁ : (Matrix.charpoly ((Bs 0).map (algebraMap K ℝ))).eval lam₁ = 0)
    (β : Fin r → K) (hβ : ∀ i : Fin r, 0 < (β i : ℝ) ∧ (β i : ℝ) < lam₁)
    (hblocks : ∀ i : Fin r, ∃ (ni : ℕ) (Ai : Matrix (Fin ni) (Fin ni) K) (vi : Fin ni → K),
      IsLeftPerronKernelNonsing Ai (β i) vi (Bs i.succ))
    (hpre_nonneg : ∀ m : ℕ, 1 ≤ m →
      0 ≤ ((Matrix.trace ((Bs 0) ^ m) : K) : ℝ) - ∑ i : Fin r, ((β i : ℝ) ^ m))
    (hpre_mult : ∀ m p : ℕ, 1 ≤ m → 1 ≤ p →
      0 < ((Matrix.trace ((Bs 0) ^ m) : K) : ℝ) - ∑ i : Fin r, ((β i : ℝ) ^ m) →
      0 < ((Matrix.trace ((Bs 0) ^ (m * p)) : K) : ℝ) - ∑ i : Fin r, ((β i : ℝ) ^ (m * p))) :
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) K),
      MatrixOverRNonneg K.toSubring (A.map (algebraMap K ℝ)) ∧
      IsPrimitive (A.map (algebraMap K ℝ)) ∧
      IsNonsingularPart B_ns A ∧
      IsShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) ∧
      IsStrongShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) :=
  theorem_3_prepeeled_derogatory_gsc_core K B B_ns hns Λ lam₁ i₀ hspec hlam₁ hi₀ hdom
    dims Bs hdecomp hBstar_cyc hBstar_lam₁ β hβ hblocks hpre_nonneg hpre_mult

/-- **C11 — Corollary 4.4 (Section 4):**
Sharp-boundary complex derogatory closure: for every real `\lambda_1 > 2`, setting
`K = \mathbb{Q}(\lambda_1)`, `B = \operatorname{diag}(\lambda_1, R_{\pi/2}, R_{\pi/2})`
is realized by a primitive matrix over `K_{\ge 0}`. -/
theorem corollary_4_4_sharp_complex_proved (lam₁ : ℝ) (hlam₁ : 2 < lam₁) :
    let K : Subfield ℝ := ratAdjoin lam₁
    let lam₁_K : K := ⟨lam₁, Subfield.subset_closure (Set.mem_singleton lam₁)⟩
    let B : Matrix (Fin 5) (Fin 5) K := sharpComplexMat lam₁_K
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) K),
      MatrixOverRNonneg K.toSubring (A.map (algebraMap K ℝ)) ∧
      IsPrimitive (A.map (algebraMap K ℝ)) ∧
      IsNonsingularPart B A :=
  corollary_4_4_sharp_complex_core lam₁ hlam₁

/-- **C12 — Corollary 4.5 (Section 4):**
Constructive trace-zero Laffey--Meehan realizations over `\mathbb{Z}[1/2, \gamma]_{\ge 0}`
for every real `\gamma > 0` (including `\gamma = 3` and `\gamma = 5`). -/
theorem corollary_4_5_laffey_meehan_proved (γ : ℝ) (hγ : 0 < γ) :
    let R : Subring ℝ := zHalfGamma γ
    let K : Subfield ℝ := ratAdjoin γ
    let γ_K : K := ⟨γ, Subfield.subset_closure (Set.mem_singleton γ)⟩
    let B : Matrix (Fin 5) (Fin 5) K := laffeyMeehanMat γ_K
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) K),
      MatrixOverRNonneg R (A.map (algebraMap K ℝ)) ∧
      IsPrimitive (A.map (algebraMap K ℝ)) ∧
      NonsingularPartsSimilar B A :=
  corollary_4_5_laffey_meehan_core γ hγ

/-- **C13 — Corollary 4.6 (Section 4):**
Universal large-Perron derogatory theorem over every subfield `K \subseteq \mathbb{R}`,
including arbitrary repeated positive real eigenvalues and arbitrary Jordan block sizes. -/
theorem corollary_4_6_large_perron_derogatory_proved (K : Subfield ℝ)
    {n k m s : ℕ} (hm : 1 + m = k)
    (B : Matrix (Fin n) (Fin n) K) (B_ns : Matrix (Fin k) (Fin k) K)
    (C : Matrix (Fin m) (Fin m) K) (lam₁ : K)
    (hns : IsNonsingularPart B_ns B) (hlam₁ : 0 < (lam₁ : ℝ))
    (hsplit : MatrixSimilar B_ns (blockDiagMat hm (fun _ _ => lam₁) C))
    (dims : Fin s → ℕ) (Bs : (i : Fin s) → Matrix (Fin (dims i)) (Fin (dims i)) K)
    (hC : SimilarToDirectSum C Bs)
    (hcyc : ∀ i : Fin s, IsCyclicOverK (Bs i))
    (hsum : (∑ i : Fin s, minPerronThreshold (Bs i)) < (lam₁ : ℝ)) :
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) K),
      MatrixOverRNonneg K.toSubring (A.map (algebraMap K ℝ)) ∧
      IsPrimitive (A.map (algebraMap K ℝ)) ∧
      IsNonsingularPart B_ns A ∧
      IsShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) ∧
      IsStrongShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) :=
  corollary_4_6_large_perron_derogatory_core K hm B B_ns C lam₁ hns hlam₁ hsplit dims Bs hC hcyc hsum

end BoyleHandelmanGSC
