/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
public import BoyleHandelmanGSC.Defs.Construction
public import BoyleHandelmanGSC.Companion.PerronFrobenius
public import BoyleHandelmanGSC.Companion.Bidiag
public import BoyleHandelmanGSC.Companion.Subdivision
import all BoyleHandelmanGSC.Companion.Subdivision
public import BoyleHandelmanGSC.Proofs.VertexReplace
import all BoyleHandelmanGSC.Proofs.VertexReplace
public import BoyleHandelmanGSC.Proofs.ExamplesData
public import BoyleHandelmanGSC.Proofs.ExamplesSubdiv
import all BoyleHandelmanGSC.Proofs.ExamplesSubdiv
public import BoyleHandelmanGSC.Proofs.ExamplesRank
import all BoyleHandelmanGSC.Proofs.ExamplesRank
public import BoyleHandelmanGSC.Proofs.ExamplesSpec
import all BoyleHandelmanGSC.Proofs.ExamplesSpec
public import BoyleHandelmanGSC.Proofs.ExamplesDecide62
public import BoyleHandelmanGSC.Proofs.ExamplesDecide62Zero
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

namespace BoyleHandelmanGSC.Examples

open BoyleHandelmanGSC
open BoyleHandelmanGSC.Companion
open BoyleHandelmanGSC.ExamplesData

private lemma ex62_matrixSimilar_reindex_equiv {α : Type*} [CommRing α] {m n : ℕ} (e : Fin m ≃ Fin n)
    {A B : Matrix (Fin m) (Fin m) α} (h : MatrixSimilar A B) :
    MatrixSimilar (A.reindex e e) (B.reindex e e) := by
  rcases h with ⟨P, hP, hAP⟩
  refine ⟨P.reindex e e, by simpa using hP, ?_⟩
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp e.symm (fun t => A (e.symm a) t * P t (e.symm b)),
      Equiv.sum_comp e.symm (fun t => P (e.symm a) t * B t (e.symm b))]
  exact congrFun (congrFun hAP (e.symm a)) (e.symm b)

private lemma ex62_blockDiagMat_reindex_congr {α : Type*} [Zero α] {m k₁ k₂ N₁ N₂ : ℕ}
    (h1 : m + k₁ = N₁) (h2 : m + k₂ = N₂) (hk : k₁ = k₂) (hN : N₁ = N₂)
    (A : Matrix (Fin m) (Fin m) α) (B : Matrix (Fin k₁) (Fin k₁) α) :
    (blockDiagMat h1 A B).reindex (finCongr hN) (finCongr hN) =
      blockDiagMat h2 A (B.reindex (finCongr hk) (finCongr hk)) := by
  subst hk; subst hN
  refine Matrix.ext fun a b => by
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, blockDiagMat]

private lemma ex62_blockDiagMat_eq_fromBlocks_reindex {α : Type*} [Zero α] {m k N : ℕ} (h : m + k = N)
    (A : Matrix (Fin m) (Fin m) α) (B : Matrix (Fin k) (Fin k) α) :
    blockDiagMat h A B =
      (Matrix.fromBlocks A 0 0 B).reindex (finSumFinEquiv.trans (finCongr h))
        (finSumFinEquiv.trans (finCongr h)) := by
  let e : (Fin m ⊕ Fin k) ≃ Fin N := finSumFinEquiv.trans (finCongr h)
  refine Matrix.ext fun a b => ?_
  change blockDiagMat h A B a b = Matrix.fromBlocks A 0 0 B (e.symm a) (e.symm b)
  simp only [blockDiagMat]
  by_cases ha : a.val < m <;> by_cases hb : b.val < m
  · have hsa : e.symm a = Sum.inl ⟨a.val, ha⟩ := by
      apply e.injective; apply Fin.ext; simp [e, finSumFinEquiv_apply_left]
    have hsb : e.symm b = Sum.inl ⟨b.val, hb⟩ := by
      apply e.injective; apply Fin.ext; simp [e, finSumFinEquiv_apply_left]
    simp [ha, hb, hsa, hsb]
  · have hb' : b.val - m < k := by omega
    have hsa : e.symm a = Sum.inl ⟨a.val, ha⟩ := by
      apply e.injective; apply Fin.ext; simp [e, finSumFinEquiv_apply_left]
    have hsb : e.symm b = Sum.inr ⟨b.val - m, hb'⟩ := by
      apply e.injective; apply Fin.ext; simp [e, finSumFinEquiv_apply_right]; omega
    simp [ha, hb, hsa, hsb]
  · have ha' : a.val - m < k := by omega
    have hsa : e.symm a = Sum.inr ⟨a.val - m, ha'⟩ := by
      apply e.injective; apply Fin.ext; simp [e, finSumFinEquiv_apply_right]; omega
    have hsb : e.symm b = Sum.inl ⟨b.val, hb⟩ := by
      apply e.injective; apply Fin.ext; simp [e, finSumFinEquiv_apply_left]
    simp [ha, hb, hsa, hsb]
  · have ha' : a.val - m < k := by omega
    have hb' : b.val - m < k := by omega
    have hsa : e.symm a = Sum.inr ⟨a.val - m, ha'⟩ := by
      apply e.injective; apply Fin.ext; simp [e, finSumFinEquiv_apply_right]; omega
    have hsb : e.symm b = Sum.inr ⟨b.val - m, hb'⟩ := by
      apply e.injective; apply Fin.ext; simp [e, finSumFinEquiv_apply_right]; omega
    simp [ha, hb, ha', hb', hsa, hsb]

private lemma ex62_matrixSimilar_blockDiagMat {α : Type*} [CommRing α] {m k N : ℕ} (h : m + k = N)
    {A₁ A₂ : Matrix (Fin m) (Fin m) α} {B₁ B₂ : Matrix (Fin k) (Fin k) α}
    (hA : MatrixSimilar A₁ A₂) (hB : MatrixSimilar B₁ B₂) :
    MatrixSimilar (blockDiagMat h A₁ B₁) (blockDiagMat h A₂ B₂) := by
  rcases hA with ⟨P₁, hP₁, hAP₁⟩
  rcases hB with ⟨P₂, hP₂, hAP₂⟩
  let e : (Fin m ⊕ Fin k) ≃ Fin N := finSumFinEquiv.trans (finCongr h)
  refine ⟨blockDiagMat h P₁ P₂, ?_, ?_⟩
  · rw [ex62_blockDiagMat_eq_fromBlocks_reindex h P₁ P₂, Matrix.det_reindex_self,
      Matrix.det_fromBlocks_zero₁₂]
    exact hP₁.mul hP₂
  · rw [ex62_blockDiagMat_eq_fromBlocks_reindex h A₁ B₁, ex62_blockDiagMat_eq_fromBlocks_reindex h P₁ P₂,
      ex62_blockDiagMat_eq_fromBlocks_reindex h A₂ B₂]
    have hmul : ∀ (X Y : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) α),
        X.reindex e e * Y.reindex e e = (X * Y).reindex e e := fun X Y => by
      refine Matrix.ext fun a b => ?_
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [Equiv.sum_comp e.symm (fun t => X (e.symm a) t * Y t (e.symm b))]
    rw [hmul, hmul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hAP₁, hAP₂]

private lemma ex62_blockDiagMat_map {α β : Type*} [Zero α] [Zero β] (f : α → β) (hf : f 0 = 0)
    {m k N : ℕ} (h : m + k = N) (A : Matrix (Fin m) (Fin m) α) (B : Matrix (Fin k) (Fin k) α) :
    (blockDiagMat h A B).map f = blockDiagMat h (A.map f) (B.map f) := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.map_apply, blockDiagMat]
  split_ifs <;> simp [hf]

/-! ### C24 — Example 6.2 (`D = 204, nnz = 723, k₀ = 97, rank(A^2 + I) = 200`) -/

private noncomputable abbrev ex62K := (⊥ : Subfield ℝ)

private def ex62eHost : Fin ex62HostSpec.dim ≃ Fin 105 := finCongr ex62HostSpec_dim
private def ex62eBlk : Fin ex62BlockSpec.dim ≃ Fin 100 := finCongr ex62BlockSpec_dim

private noncomputable def ex62A0_bot : Matrix (Fin 105) (Fin 105) ex62K :=
  (ex62HostSpec.matBot ex62HostSpec_valid).reindex ex62eHost ex62eHost

private noncomputable def ex62A1_bot : Matrix (Fin 100) (Fin 100) ex62K :=
  (ex62BlockSpec.matBot ex62BlockSpec_valid).reindex ex62eBlk ex62eBlk

private noncomputable def ex62A0_Q : Matrix (Fin 105) (Fin 105) ℚ :=
  ex62A0_bot.map ratEquivBot.symm

private noncomputable def ex62A1_Q : Matrix (Fin 100) (Fin 100) ℚ :=
  ex62A1_bot.map ratEquivBot.symm

private def ex62σ : Equiv.Perm (Fin 105) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩

private noncomputable def ex62A0_perm : Matrix (Fin 105) (Fin 105) ex62K :=
  ex62A0_bot.reindex ex62σ ex62σ

private noncomputable def ex62betaK : ex62K := ratEquivBot (3 / 2)

private noncomputable def ex62u1K : Fin 100 → ex62K :=
  fun i => ratEquivBot ((ex62U1Num.toArray.getD i.val 0 : ℚ) / (ex62U1Den : ℚ))

private noncomputable def ex62v1K : Fin 100 → ex62K :=
  fun i => ratEquivBot ((ex62V1Num.toArray.getD i.val 0 : ℚ) / (ex62V1Den : ℚ))

private abbrev ex62ns : Fin 1 → ℕ := fun _ => 100
private noncomputable def ex62As : (i : Fin 1) → Matrix (Fin (ex62ns i)) (Fin (ex62ns i)) ex62K := fun _ => ex62A1_bot
private noncomputable def ex62us : (i : Fin 1) → Fin (ex62ns i) → ex62K := fun _ => ex62u1K
private noncomputable def ex62vs : (i : Fin 1) → Fin (ex62ns i) → ex62K := fun _ => ex62v1K

private abbrev ex62Idx := Σ i : Fin 105, Fin (vExtDim ex62ns i)

private def ex62idxToNat : ex62Idx → ℕ := fun x =>
  if x.1.val = 0 then 1 + x.2.val
  else if x.1.val = 1 then 0
  else x.1.val + 99

private lemma ex62_idx_lt : ∀ x : ex62Idx, ex62idxToNat x < 204 := by
  rintro ⟨i, a⟩; dsimp only [ex62idxToNat]
  by_cases h0 : i.val = 0
  · have ha : a.val < 100 := by simpa [vExtDim, ex62ns, h0] using a.isLt
    simp [h0]; omega
  · by_cases h1 : i.val = 1
    · simp [h1]
    · simp [h0, h1]; omega

private lemma ex62_idx_inj : Function.Injective ex62idxToNat := by
  rintro ⟨i, a⟩ ⟨j, b⟩ hab; dsimp only [ex62idxToNat] at hab
  have hlt : ∀ (k : Fin 105) (c : Fin (vExtDim ex62ns k)),
      (k.val = 0 → c.val < 100) ∧ (1 ≤ k.val → c.val = 0) := by
    intro k c
    refine ⟨fun h => by simpa [vExtDim, ex62ns, h] using c.isLt,
      fun h => by
        have hv1 : vExtDim ex62ns k = 1 := by simp [vExtDim, show ¬ k.val < 1 by omega]
        have := c.isLt; omega⟩
  have hai := hlt i a; have hbj := hlt j b
  split_ifs at hab with hi0 hj0 hj1 hi1 hj0' hj1'
  all_goals try omega
  · have hij : i = j := Fin.ext (by omega); subst hij; congr 1; exact Fin.ext (by omega)
  · have hij : i = j := Fin.ext (by omega); subst hij; congr 1; exact Fin.ext (by omega)
  · have hij : i = j := Fin.ext (by omega); subst hij; congr 1; exact Fin.ext (by omega)

private lemma ex62_card_Idx : Fintype.card ex62Idx = 204 := by
  simp only [ex62Idx, Fintype.card_sigma, Fintype.card_fin]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 105))]
  have hv0 : vExtDim ex62ns (0 : Fin 105) = 100 := by simp [vExtDim, ex62ns]
  have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin 105), vExtDim ex62ns i = 104 := by
    have h1 : ∀ i ∈ Finset.univ.erase (0 : Fin 105), vExtDim ex62ns i = 1 := by
      intro i hi; simp only [Finset.mem_erase] at hi
      have hnot : ¬ i.val < 1 := by have : i.val ≠ 0 := fun h => hi.1 (Fin.ext h); omega
      simp [vExtDim, hnot]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 105)), Finset.card_univ, Fintype.card_fin]
  rw [hv0, hrest]

private noncomputable def ex62eJson : ex62Idx ≃ Fin 204 :=
  Equiv.ofBijective (fun x => ⟨ex62idxToNat x, ex62_idx_lt x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x y h => ex62_idx_inj (congrArg Fin.val h), by rw [ex62_card_Idx, Fintype.card_fin]⟩)

private noncomputable def ex62A_bot : Matrix (Fin 204) (Fin 204) ex62K :=
  (vertexMatSigma ex62A0_perm ex62ns ex62As ex62us ex62vs).reindex ex62eJson ex62eJson

private noncomputable def ex62A : Matrix (Fin 204) (Fin 204) ℚ :=
  ex62A_bot.map ratEquivBot.symm

private lemma ex62_A_map :
    ex62A.map (algebraMap ℚ ℝ) = ex62A_bot.map (algebraMap ex62K ℝ) := by
  refine Matrix.ext fun i j => ?_
  simp only [ex62A, Matrix.map_apply]
  have h1 := ratEquivBot_coe (ratEquivBot.symm (ex62A_bot i j))
  rw [ratEquivBot.apply_symm_apply] at h1; exact h1.symm

private lemma ex62_u1_pos : ∀ i : Fin 100, 0 < ((ex62u1K i : ex62K) : ℝ) := by
  have hu1_unp := ex62U1_valid
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hu1_unp
  intro i
  simp only [ex62u1K, ratEquivBot_coe, Rat.cast_div, Rat.cast_intCast]
  have hget : ex62U1Num.toArray.getD i.val 0 = ex62U1Num[i.val]'(by omega) := by
    simp [Array.getD, hu1_unp.1.1, i.isLt]
  rw [hget]
  exact div_pos (by exact_mod_cast checkAllPos_spec ex62U1Num hu1_unp.2 i.val (by omega))
    (by exact_mod_cast hu1_unp.1.2)

private lemma ex62_v1_pos : ∀ i : Fin 100, 0 < ((ex62v1K i : ex62K) : ℝ) := by
  have hv1_unp := ex62V1_valid
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv1_unp
  intro i
  simp only [ex62v1K, ratEquivBot_coe, Rat.cast_div, Rat.cast_intCast]
  have hget : ex62V1Num.toArray.getD i.val 0 = ex62V1Num[i.val]'(by omega) := by
    simp [Array.getD, hv1_unp.1.1, i.isLt]
  rw [hget]
  exact div_pos (by exact_mod_cast checkAllPos_spec ex62V1Num hv1_unp.2 i.val (by omega))
    (by exact_mod_cast hv1_unp.1.2)

private lemma ex62_right1 : ∀ i : Fin 100, ∑ t : Fin 100, ex62A1_bot i t * ex62u1K t = ex62betaK * ex62u1K i := by
  have hu1_unp := ex62U1_valid
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hu1_unp
  intro i
  have h := subdivRightEig_of_check ex62BlockSpec ex62BlockSpec_valid 3 2 (by omega)
    ex62U1Num.toArray ex62U1Den hu1_unp.1.2 ex62Block_right_eig_chk (ex62eBlk.symm i)
  let g : Fin 100 → ex62K := fun t => ex62A1_bot i t * ex62u1K t
  change ∑ t, g t = ex62betaK * ex62u1K i
  rw [← Equiv.sum_comp ex62eBlk g]
  dsimp only [g, ex62A1_bot, Matrix.reindex_apply, Matrix.submatrix_apply]
  convert h using 1 <;> simp [ex62u1K, ex62betaK, ex62eBlk]

private lemma ex62_left1 : ∀ j : Fin 100, ∑ t : Fin 100, ex62v1K t * ex62A1_bot t j = ex62betaK * ex62v1K j := by
  have hv1_unp := ex62V1_valid
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv1_unp
  intro j
  have h := subdivLeftEig_of_check ex62BlockSpec ex62BlockSpec_valid
    (by simp [ex62BlockSpec, ex62BlockR]) 3 2 (by omega)
    ex62V1Num.toArray ex62V1Den hv1_unp.1.2 ex62Block_left_eig_chk (ex62eBlk.symm j)
  let g : Fin 100 → ex62K := fun t => ex62v1K t * ex62A1_bot t j
  change ∑ t, g t = ex62betaK * ex62v1K j
  rw [← Equiv.sum_comp ex62eBlk g]
  dsimp only [g, ex62A1_bot, Matrix.reindex_apply, Matrix.submatrix_apply]
  convert h using 1 <;> simp [ex62v1K, ex62betaK, ex62eBlk]

private lemma ex62_norm1 : ∑ t : Fin 100, ex62v1K t * ex62u1K t = 1 := by
  have hu1_unp := ex62U1_valid
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hu1_unp
  have hv1_unp := ex62V1_valid
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv1_unp
  exact dot_eq_one_of_check ex62U1Num.toArray ex62V1Num.toArray ex62U1Den ex62V1Den
    hu1_unp.1.2 hv1_unp.1.2 ex62Block_dot_chk

private lemma ex62_diag :
    ∀ i : Fin 1, ex62A0_perm ⟨i.val, by omega⟩ ⟨i.val, by omega⟩ = ex62betaK := by
  intro i; fin_cases i
  have h1 : ex62σ.symm ⟨0, by omega⟩ = ⟨1, by omega⟩ := by simp [ex62σ]
  have h2 := ex62HostSpec.diag_eq_ws ex62HostSpec_valid ⟨0, by simp [ex62HostSpec, ex62HostR]⟩
    (by simp [SubdivCertSpec.ksFn, ex62HostSpec, ex62HostKs]) (by rw [ex62HostSpec_dim]; dsimp; omega)
  simp only [ex62A0_perm, ex62A0_bot, Matrix.reindex_apply, Matrix.submatrix_apply, h1, ex62eHost]
  change ex62HostSpec.matBot ex62HostSpec_valid ⟨1, _⟩ ⟨1, _⟩ = ex62betaK
  rw [h2]; apply ratEquivBot.symm.injective
  simp [SubdivCertSpec.wsBot, ex62HostSpec, ex62HostWsNum, ex62HostWsDen, ex62betaK]

private lemma ex62_nn_R : ∀ i j : Fin 204, 0 ≤ (ex62A.map (algebraMap ℚ ℝ)) i j := by
  intro i j; rw [ex62_A_map, Matrix.map_apply]
  change 0 ≤ ((ex62A_bot i j : ex62K) : ℝ)
  dsimp only [ex62A_bot, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact vertexMatSigma_nonneg
    (fun a b => by
      have h := ex62HostSpec.nonneg_real ex62HostSpec_valid (ex62eHost.symm (ex62σ.symm a)) (ex62eHost.symm (ex62σ.symm b))
      have hm := congrFun (congrFun (ex62HostSpec.matQ_map_real ex62HostSpec_valid)
        (ex62eHost.symm (ex62σ.symm a))) (ex62eHost.symm (ex62σ.symm b))
      simp only [Matrix.map_apply] at hm
      change ((ex62HostSpec.matQ ex62HostSpec_valid) _ _ : ℝ) = ((ex62HostSpec.matBot ex62HostSpec_valid) _ _ : ℝ) at hm
      change 0 ≤ ((ex62HostSpec.matBot ex62HostSpec_valid (ex62eHost.symm (ex62σ.symm a))
        (ex62eHost.symm (ex62σ.symm b)) : ex62K) : ℝ)
      rw [← hm]; exact h)
    (fun idx a b => by
      fin_cases idx
      have h := ex62BlockSpec.nonneg_real ex62BlockSpec_valid (ex62eBlk.symm a) (ex62eBlk.symm b)
      have hm := congrFun (congrFun (ex62BlockSpec.matQ_map_real ex62BlockSpec_valid) (ex62eBlk.symm a)) (ex62eBlk.symm b)
      simp only [Matrix.map_apply] at hm
      change ((ex62BlockSpec.matQ ex62BlockSpec_valid) _ _ : ℝ) = ((ex62BlockSpec.matBot ex62BlockSpec_valid) _ _ : ℝ) at hm
      change 0 ≤ ((ex62BlockSpec.matBot ex62BlockSpec_valid (ex62eBlk.symm a) (ex62eBlk.symm b) : ex62K) : ℝ)
      rw [← hm]; exact h)
    (fun idx a => by fin_cases idx; exact ex62_u1_pos a)
    (fun idx a => by fin_cases idx; exact ex62_v1_pos a)
    (ex62eJson.symm i) (ex62eJson.symm j)

private lemma ex62_nn_Q : ∀ i j : Fin 204, 0 ≤ ex62A i j := fun i j => by
  have h := ex62_nn_R i j
  simp only [Matrix.map_apply] at h
  exact Rat.cast_nonneg.mp h

private lemma ex62_rep_iff : ∀ (x : ex62Idx) (u : ℕ), u < 105 →
    ((ex62eJson x).val ∈ ex62RepList u ↔ (ex62σ.symm x.1).val = u) := by
  rintro ⟨i, a⟩ u hu
  have hval : (ex62eJson ⟨i, a⟩).val = ex62idxToNat ⟨i, a⟩ := rfl
  rw [hval]
  have ha0 : i.val = 0 → a.val < 100 := fun h => by simpa [vExtDim, ex62ns, h] using a.isLt
  have hσ : (ex62σ.symm i).val = if i.val = 0 then 1 else if i.val = 1 then 0 else i.val := by
    by_cases h0 : i.val = 0
    · have hi0 : i = (0 : Fin 105) := Fin.ext h0; rw [hi0]; simp [ex62σ]
    · by_cases h1 : i.val = 1
      · have hi1 : i = (1 : Fin 105) := Fin.ext h1; rw [hi1]; simp [ex62σ]
      · have hn0 : i ≠ (0 : Fin 105) := fun h => h0 (congrArg Fin.val h)
        have hn1 : i ≠ (1 : Fin 105) := fun h => h1 (congrArg Fin.val h)
        have hsw : ex62σ.symm i = i := by simp only [ex62σ, Equiv.symm_swap]; exact Equiv.swap_apply_of_ne_of_ne hn0 hn1
        rw [hsw]; simp [h0, h1]
  rw [hσ]
  dsimp only [ex62idxToNat, ex62RepList]
  by_cases hi0 : i.val = 0
  · have hlt := ha0 hi0
    by_cases hu0 : u = 0 <;> by_cases hu1 : u = 1
    · omega
    · simp [hi0, hu0]
    · subst hu1
      simp [hi0, List.mem_map, List.mem_finRange]
      exact ⟨⟨a.val, hlt⟩, rfl⟩
    · simp [hi0, beq_false_of_ne hu0, beq_false_of_ne hu1]; omega
  · by_cases hi1 : i.val = 1
    · by_cases hu0 : u = 0 <;> by_cases hu1 : u = 1
      · omega
      · simp [hi1, hu0]
      · simp [hi1, hu1, List.mem_map, List.mem_finRange]
      · simp [hi1, hu0, hu1]; omega
    · by_cases hu0 : u = 0 <;> by_cases hu1 : u = 1
      · omega
      · simp [hi0, hi1, hu0]
      · simp [hi0, hi1, hu1, List.mem_map, List.mem_finRange]; omega
      · simp [hi0, hi1, hu0, hu1]

private lemma ex62_supp :
    (∀ i j : Fin 204, 0 < (ex62A.map (algebraMap ℚ ℝ)) i j ↔ (i.val, j.val) ∈ ex62Edges) ∧
    (∀ i j : Fin 204, (ex62A.map (algebraMap ℚ ℝ)) i j ≠ 0 ↔ (i.val, j.val) ∈ ex62Edges) := by
  have hhost := (ex62HostSpec.pos_iff_mem_edges ex62HostSpec_valid).1
  have hblk := (ex62BlockSpec.pos_iff_mem_edges ex62BlockSpec_valid).1
  have hhost_bounds : ∀ p ∈ subdivEdgeListThr ex62HostSpec.r ex62HostSpec.L ex62HostSpec.dStar
      ex62HostSpec.aMin ex62HostSpec.d0Min ex62HostSpec.ks, p.1 < 105 ∧ p.2 < 105 := by
    have hchk := ex62HostEdges_bounds
    rw [List.all_eq_true] at hchk
    intro p hp; simpa [Bool.and_eq_true, decide_eq_true_eq] using hchk p hp
  have hblk_bounds : ∀ p ∈ subdivEdgeListThr ex62BlockSpec.r ex62BlockSpec.L ex62BlockSpec.dStar
      ex62BlockSpec.aMin ex62BlockSpec.d0Min ex62BlockSpec.ks, p.1 < 100 ∧ p.2 < 100 := by
    have hchk := ex62BlockEdges_bounds
    rw [List.all_eq_true] at hchk
    intro p hp; simpa [Bool.and_eq_true, decide_eq_true_eq] using hchk p hp
  have hpos : ∀ i j : Fin 204, 0 < (ex62A.map (algebraMap ℚ ℝ)) i j ↔ (i.val, j.val) ∈ ex62Edges := by
    intro i j
    rw [ex62_A_map, Matrix.map_apply]
    change 0 < ((ex62A_bot i j : ex62K) : ℝ) ↔ _
    set x := ex62eJson.symm i; set y := ex62eJson.symm j
    have hi_eq : i = ex62eJson x := (ex62eJson.apply_symm_apply i).symm
    have hj_eq : j = ex62eJson y := (ex62eJson.apply_symm_apply j).symm
    rw [hi_eq, hj_eq]
    simp only [ex62A_bot, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    change 0 < ((vertexMatSigma ex62A0_perm ex62ns ex62As ex62us ex62vs x y : ex62K) : ℝ) ↔
      ((ex62eJson x).val, (ex62eJson y).val) ∈ ex62Edges
    have hA0_pos : 0 < ((ex62A0_perm x.1 y.1 : ex62K) : ℝ) ↔
        ((ex62σ.symm x.1).val, (ex62σ.symm y.1).val) ∈
          subdivEdgeListThr ex62HostSpec.r ex62HostSpec.L ex62HostSpec.dStar
            ex62HostSpec.aMin ex62HostSpec.d0Min ex62HostSpec.ks := by
      have h := hhost (ex62eHost.symm (ex62σ.symm x.1)) (ex62eHost.symm (ex62σ.symm y.1))
      have hm := congrFun (congrFun (ex62HostSpec.matQ_map_real ex62HostSpec_valid)
        (ex62eHost.symm (ex62σ.symm x.1))) (ex62eHost.symm (ex62σ.symm y.1))
      simp only [Matrix.map_apply] at hm
      change ((ex62HostSpec.matQ ex62HostSpec_valid) _ _ : ℝ) = ((ex62HostSpec.matBot ex62HostSpec_valid) _ _ : ℝ) at hm
      change 0 < ((ex62HostSpec.matBot ex62HostSpec_valid (ex62eHost.symm (ex62σ.symm x.1))
        (ex62eHost.symm (ex62σ.symm y.1)) : ex62K) : ℝ) ↔ _
      rw [← hm]; exact h
    unfold vertexMatSigma
    by_cases hxy : x.1 = y.1
    · simp only [hxy, ↓reduceDIte]
      have hxy_val : y.1.val = x.1.val := congrArg Fin.val hxy.symm
      have hval_x : (ex62eJson x).val = ex62idxToNat x := rfl
      have hval_y : (ex62eJson y).val = ex62idxToNat y := rfl
      by_cases hx0 : x.1.val < 1
      · have hx0' : x.1.val = 0 := by omega
        have hax : x.2.val < 100 := by simpa [vExtDim, ex62ns, hx0'] using x.2.isLt
        have hay : y.2.val < 100 := by simpa [vExtDim, ex62ns, hxy_val, hx0'] using y.2.isLt
        have hblk_pos : 0 < ((vExtBlock ex62A0_perm ex62ns ex62As x.1 x.2 (hxy ▸ y.2) : ex62K) : ℝ) ↔
            (x.2.val, y.2.val) ∈ subdivEdgeListThr ex62BlockSpec.r ex62BlockSpec.L ex62BlockSpec.dStar
              ex62BlockSpec.aMin ex62BlockSpec.d0Min ex62BlockSpec.ks := by
          rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
          dsimp only at hxy hx0 hx0' hax hay ⊢; subst hxy
          unfold vExtBlock; simp only [hx0, ↓reduceDIte]
          dsimp only [ex62As]
          have h := hblk (ex62eBlk.symm ⟨x2.val, hax⟩) (ex62eBlk.symm ⟨y2.val, hay⟩)
          have hm := congrFun (congrFun (ex62BlockSpec.matQ_map_real ex62BlockSpec_valid)
            (ex62eBlk.symm ⟨x2.val, hax⟩)) (ex62eBlk.symm ⟨y2.val, hay⟩)
          simp only [Matrix.map_apply] at hm
          change ((ex62BlockSpec.matQ ex62BlockSpec_valid) _ _ : ℝ) = ((ex62BlockSpec.matBot ex62BlockSpec_valid) _ _ : ℝ) at hm
          have hc1 : x2.cast (by simp [vExtDim, ex62ns, hx0]) = ⟨x2.val, hax⟩ := Fin.ext rfl
          have hc2 : y2.cast (by simp [vExtDim, ex62ns, hx0]) = ⟨y2.val, hay⟩ := Fin.ext rfl
          rw [hc1, hc2]
          change 0 < ((ex62BlockSpec.matBot ex62BlockSpec_valid (ex62eBlk.symm ⟨x2.val, hax⟩)
            (ex62eBlk.symm ⟨y2.val, hay⟩) : ex62K) : ℝ) ↔ _
          rw [← hm]; exact h
        rw [hblk_pos]
        simp only [ex62Edges, List.mem_append, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
        have hnot_off : ¬ ∃ p ∈ subdivEdgeListThr ex62HostSpec.r ex62HostSpec.L ex62HostSpec.dStar
            ex62HostSpec.aMin ex62HostSpec.d0Min ex62HostSpec.ks,
            ((ex62eJson x).val, (ex62eJson y).val) ∈
              (if p.1 == p.2 then if p.1 == 1 then [] else (ex62RepList p.1).map fun a => (a, a)
               else (ex62RepList p.1).flatMap fun a => (ex62RepList p.2).map fun b => (a, b)) := by
          rintro ⟨⟨u, v⟩, huv, hmem⟩
          obtain ⟨hu, hv⟩ := hhost_bounds (u, v) huv
          by_cases huv_eq : u = v
          · subst huv_eq
            simp only [beq_self_eq_true, ↓reduceIte] at hmem
            by_cases hu1 : u = 1
            · simp [hu1] at hmem
            · simp only [beq_false_of_ne hu1, Bool.false_eq_true, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hmem
              rcases hmem with ⟨a, ha, ha1, _⟩
              have h1 := (ex62_rep_iff x u hu).mp (ha1 ▸ ha)
              have hσ0 : (ex62σ.symm x.1).val = 1 := by
                have : x.1 = (0 : Fin 105) := Fin.ext hx0'; rw [this]; simp [ex62σ]
              omega
          · simp only [beq_false_of_ne huv_eq, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
              List.mem_map, Prod.mk.injEq] at hmem
            rcases hmem with ⟨a, ha, b, hb, rfl, rfl⟩
            have h1 := (ex62_rep_iff x u hu).mp ha
            have h2 := (ex62_rep_iff y v hv).mp hb
            rw [hxy] at h1; exact huv_eq (h1.symm.trans h2)
        rw [eq_false hnot_off, false_or]
        simp only [hval_x, hval_y, ex62idxToNat, hxy_val, hx0', ↓reduceIte]
        constructor
        · intro hm; exact ⟨(x.2.val, y.2.val), hm, rfl, rfl⟩
        · rintro ⟨⟨a, b⟩, hab, h1, h2⟩
          have ha : a = x.2.val := by omega
          have hb : b = y.2.val := by omega
          rw [← ha, ← hb]; exact hab
      · have hblock_eq : vExtBlock ex62A0_perm ex62ns ex62As x.1 x.2 (hxy ▸ y.2) = ex62A0_perm x.1 y.1 := by
          rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
          dsimp only at hxy hx0 ⊢; subst hxy
          unfold vExtBlock; simp [hx0]
        rw [hblock_eq, hA0_pos]
        simp only [ex62Edges, List.mem_append, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
        have hnot_blk : ¬ ∃ p ∈ subdivEdgeListThr ex62BlockSpec.r ex62BlockSpec.L ex62BlockSpec.dStar
            ex62BlockSpec.aMin ex62BlockSpec.d0Min ex62BlockSpec.ks,
            1 + p.1 = (ex62eJson x).val ∧ 1 + p.2 = (ex62eJson y).val := by
          rintro ⟨⟨a, b⟩, hab, h1, _⟩
          obtain ⟨ha, _⟩ := hblk_bounds (a, b) hab
          rw [hval_x] at h1; dsimp only [ex62idxToNat] at h1
          split_ifs at h1 <;> omega
        simp only [hnot_blk, or_false]
        have hσ_ne1 : (ex62σ.symm x.1).val ≠ 1 := by
          by_cases h1 : x.1.val = 1
          · have : x.1 = (1 : Fin 105) := Fin.ext h1; rw [this]; simp [ex62σ]
          · have hn0 : x.1 ≠ (0 : Fin 105) := fun h => hx0 (by have := congrArg Fin.val h; dsimp at this; omega)
            have hn1 : x.1 ≠ (1 : Fin 105) := fun h => h1 (congrArg Fin.val h)
            have hsw : ex62σ.symm x.1 = x.1 := by simp only [ex62σ, Equiv.symm_swap]; exact Equiv.swap_apply_of_ne_of_ne hn0 hn1
            rw [hsw]; exact h1
        constructor
        · intro hmem
          refine ⟨((ex62σ.symm x.1).val, (ex62σ.symm y.1).val), hmem, ?_⟩
          have heq : (ex62σ.symm y.1).val = (ex62σ.symm x.1).val := by rw [hxy]
          simp only [heq, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hσ_ne1, Bool.false_eq_true,
            List.mem_map, Prod.mk.injEq]
          have hx_eq_y : (ex62eJson x).val = (ex62eJson y).val := by
            have hax : x.2.val = 0 := by
              have hv1 : vExtDim ex62ns x.1 = 1 := by simp [vExtDim, hx0]
              have := x.2.isLt; omega
            have hay : y.2.val = 0 := by
              have hv1 : vExtDim ex62ns y.1 = 1 := by simp [vExtDim, hxy_val, hx0]
              have := y.2.isLt; omega
            rw [hval_x, hval_y]; dsimp only [ex62idxToNat]; rw [hxy_val]; split_ifs <;> omega
          exact ⟨(ex62eJson x).val, (ex62_rep_iff x _ (ex62σ.symm x.1).isLt).mpr rfl, rfl, hx_eq_y⟩
        · rintro ⟨⟨u, v⟩, huv, hmem⟩
          obtain ⟨hu, hv⟩ := hhost_bounds (u, v) huv
          by_cases huv_eq : u = v
          · subst huv_eq
            simp only [beq_self_eq_true, ↓reduceIte] at hmem
            by_cases hu1 : u = 1
            · simp [hu1] at hmem
            · simp only [beq_false_of_ne hu1, Bool.false_eq_true, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hmem
              rcases hmem with ⟨a, ha, ha1, _⟩
              have h1 := (ex62_rep_iff x u hu).mp (ha1 ▸ ha)
              rw [← hxy, h1]; exact huv
          · simp only [beq_false_of_ne huv_eq, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
              List.mem_map, Prod.mk.injEq] at hmem
            rcases hmem with ⟨a, ha, b, hb, rfl, rfl⟩
            have h1 := (ex62_rep_iff x u hu).mp ha
            have h2 := (ex62_rep_iff y v hv).mp hb
            rw [hxy] at h1; exact absurd (h1.symm.trans h2) huv_eq
    · simp only [hxy, ↓reduceDIte, Subfield.coe_mul]
      have hu := vExtU_pos (ns := ex62ns) (us := ex62us) (fun idx a => by fin_cases idx; exact ex62_u1_pos a) x.1 x.2
      have hv := vExtV_pos (ns := ex62ns) (vs := ex62vs) (fun idx a => by fin_cases idx; exact ex62_v1_pos a) y.1 y.2
      have hpos_iff_A0 : 0 < ((ex62A0_perm x.1 y.1 : ex62K) : ℝ) * ((vExtU ex62ns ex62us x.1 x.2 : ex62K) : ℝ) *
          ((vExtV ex62ns ex62vs y.1 y.2 : ex62K) : ℝ) ↔ 0 < ((ex62A0_perm x.1 y.1 : ex62K) : ℝ) :=
        ⟨fun h => pos_of_mul_pos_left (pos_of_mul_pos_left h (le_of_lt hv)) (le_of_lt hu),
         fun h => mul_pos (mul_pos h hu) hv⟩
      rw [hpos_iff_A0, hA0_pos]
      simp only [ex62Edges, List.mem_append, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
      have hnot_blk : ¬ ∃ p ∈ subdivEdgeListThr ex62BlockSpec.r ex62BlockSpec.L ex62BlockSpec.dStar
          ex62BlockSpec.aMin ex62BlockSpec.d0Min ex62BlockSpec.ks,
          1 + p.1 = (ex62eJson x).val ∧ 1 + p.2 = (ex62eJson y).val := by
        rintro ⟨⟨a, b⟩, hab, h1, h2⟩
        obtain ⟨ha, hb⟩ := hblk_bounds (a, b) hab
        change 1 + a = ex62idxToNat x at h1; change 1 + b = ex62idxToNat y at h2
        have hne : x.1.val ≠ y.1.val := fun h => hxy (Fin.ext h)
        dsimp only [ex62idxToNat] at h1 h2
        split_ifs at h1 <;> split_ifs at h2 <;> omega
      simp only [hnot_blk, or_false]
      have hne_sig : (ex62σ.symm x.1).val ≠ (ex62σ.symm y.1).val := fun h => hxy (ex62σ.symm.injective (Fin.ext h))
      constructor
      · intro hmem
        refine ⟨((ex62σ.symm x.1).val, (ex62σ.symm y.1).val), hmem, ?_⟩
        simp only [beq_false_of_ne hne_sig, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
          List.mem_map, Prod.mk.injEq]
        exact ⟨(ex62eJson x).val, (ex62_rep_iff x _ (ex62σ.symm x.1).isLt).mpr rfl,
          (ex62eJson y).val, (ex62_rep_iff y _ (ex62σ.symm y.1).isLt).mpr rfl, rfl, rfl⟩
      · rintro ⟨⟨u, v⟩, huv, hmem⟩
        obtain ⟨hu, hv⟩ := hhost_bounds (u, v) huv
        by_cases huv_eq : u = v
        · subst huv_eq
          simp only [beq_self_eq_true, ↓reduceIte] at hmem
          by_cases hu1 : u = 1
          · simp [hu1] at hmem
          · simp only [beq_false_of_ne hu1, Bool.false_eq_true, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hmem
            rcases hmem with ⟨a, ha, ha1, ha2⟩
            have h1 := (ex62_rep_iff x u hu).mp (ha1 ▸ ha)
            have h2 := (ex62_rep_iff y u hu).mp (ha2 ▸ ha)
            exact absurd (h1.trans h2.symm) hne_sig
        · simp only [beq_false_of_ne huv_eq, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
            List.mem_map, Prod.mk.injEq] at hmem
          rcases hmem with ⟨a, ha, b, hb, rfl, rfl⟩
          have h1 := (ex62_rep_iff x u hu).mp ha
          have h2 := (ex62_rep_iff y v hv).mp hb
          rw [h1, h2]; exact huv
  refine ⟨hpos, fun i j => ?_⟩
  rw [← hpos i j]
  exact ⟨fun hne => lt_of_le_of_ne (ex62_nn_R i j) hne.symm, ne_of_gt⟩

private lemma ex62_edges_bounds_prop : ∀ p ∈ ex62Edges, p.1 < 204 ∧ p.2 < 204 := by
  have h := ex62Edges_bounds; rw [List.all_eq_true] at h
  intro p hp; simpa [Bool.and_eq_true, decide_eq_true_eq] using h p hp

private lemma ex62_nnz : matrixNnz (ex62A.map (algebraMap ℚ ℝ)) = 723 := by
  rw [matrixNnz_eq_of_edgeList _ ex62Edges ex62_supp.2 ex62_edges_bounds_prop
    (edges_nodup_of_checkEdgesNodupT8 (by omega) ex62Edges ex62_edges_bounds_prop ex62Edges_nodup_chk),
    ex62Edges_len]

private lemma ex62_prim_k0 :
    IsPrimitive (ex62A.map (algebraMap ℚ ℝ)) ∧
    HasExactPrimitivityExp (ex62A.map (algebraMap ℚ ℝ)) 97 := by
  have hA97_pos : ∀ i j : Fin 204, 0 < ((ex62A.map (algebraMap ℚ ℝ)) ^ 97) i j :=
    all_pos_of_singleHubT8 (by omega) ex62_nn_R ex62Edges ex62_supp.1 ex62_edges_bounds_prop
      1 (by omega) 45 52 97 (by omega) ex62_hub_rev ex62_hub_fwd
  have hA96_zero : ((ex62A.map (algebraMap ℚ ℝ)) ^ 96) ⟨138, by omega⟩ ⟨189, by omega⟩ = 0 :=
    zero_entry_of_checkFalseT8 (by omega) ex62Edges ex62_supp.2 ex62_edges_bounds_prop
      96 138 189 (by omega) (by omega) ex62_zero_wit
  exact ⟨⟨by omega, ex62_nn_R, 97, by omega, hA97_pos⟩,
    ⟨by omega, hA97_pos, fun _ => ⟨⟨138, by omega⟩, ⟨189, by omega⟩, hA96_zero⟩⟩⟩

private lemma ex62_A0_char :
    ex62A0_Q.charpoly =
      Polynomial.X ^ 102 * ((Polynomial.X - Polynomial.C (21 / 10 : ℚ)) * (Polynomial.X ^ 2 + 1)) := by
  let Λ0 : Fin 3 → ℂ := ![(21 / 10 : ℂ), Complex.I, -Complex.I]
  let q0R : Polynomial ℝ := 1 - Polynomial.C (21 / 10) * Polynomial.X + Polynomial.X ^ 2 -
    Polynomial.C (21 / 10) * Polynomial.X ^ 3
  have hq0_int : intPolyToReal [10, -21, 10, -21] = Polynomial.C (10 : ℝ) * q0R := by
    simp only [intPolyToReal, q0R, Int.cast_ofNat, Int.cast_neg]
    have h10 : (Polynomial.C (10 : ℝ) : Polynomial ℝ) * Polynomial.C (21 / 10) = Polynomial.C 21 := by
      rw [← map_mul]; norm_num
    have hC21 : (Polynomial.C (-21 : ℝ) : Polynomial ℝ) = -Polynomial.C 21 := by rw [← map_neg]
    rw [hC21]
    linear_combination (Polynomial.X) * h10 + (Polynomial.X ^ 3) * h10
  have hdet0 := ex62HostSpec.det_eq ex62HostSpec_valid 10 (by norm_num) [10, -21, 10, -21] q0R hq0_int ex62HostSpec_det_chk
  have hA0_det : (charMatRecip (ex62A0_Q.map (algebraMap ℚ ℝ))).det = q0R := by
    have hre : charMatRecip (ex62A0_Q.map (algebraMap ℚ ℝ)) =
        (charMatRecip ((ex62HostSpec.matQ ex62HostSpec_valid).map (algebraMap ℚ ℝ))).reindex ex62eHost ex62eHost := by
      refine Matrix.ext fun i j => ?_
      have h1 := congrFun (congrFun (ex62HostSpec.matQ_map_real ex62HostSpec_valid) (ex62eHost.symm i)) (ex62eHost.symm j)
      simp only [charMatRecip, ex62A0_Q, ex62A0_bot, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        EmbeddingLike.apply_eq_iff_eq, eq_ratCast] at h1 ⊢
      have h2 := ratEquivBot_coe (ratEquivBot.symm (ex62HostSpec.matBot ex62HostSpec_valid (ex62eHost.symm i) (ex62eHost.symm j)))
      rw [ratEquivBot.apply_symm_apply] at h2
      rw [← h2, h1]; rfl
    rw [hre, Matrix.det_reindex_self, hdet0]
  have hnz0 : ∀ j : Fin 3, Λ0 j ≠ 0 := by intro j; fin_cases j <;> simp [Λ0, Complex.I_ne_zero]
  have hq0_map : q0R.map Complex.ofRealHom = qPoly Λ0 := by
    simp only [q0R, qPoly, Λ0, Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Complex.ofRealHom_eq_coe, Complex.ofReal_div, Complex.ofReal_ofNat]
    have hI2 : (Polynomial.C Complex.I : Polynomial ℂ) * Polynomial.C Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    have hCneg : (Polynomial.C (-Complex.I) : Polynomial ℂ) = -Polynomial.C Complex.I := by rw [map_neg]
    rw [hCneg]
    linear_combination (1 - Polynomial.C (21 / 10 : ℂ) * Polynomial.X) * Polynomial.X ^ 2 * hI2
  have hspec0 : HasNonzeroSpectrum (ex62A0_Q.map (algebraMap ℚ ℝ)) Λ0 := by
    rw [hasNonzeroSpectrum_iff_det_charMatRecip _ Λ0 hnz0, hA0_det, hq0_map]
  have hpQ0 : ((Polynomial.X - Polynomial.C (21 / 10 : ℚ)) * (Polynomial.X ^ 2 + 1)).map (algebraMap ℚ ℂ) = pPoly Λ0 := by
    simp only [pPoly, Λ0, Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one,
      eq_ratCast, Rat.cast_div, Rat.cast_ofNat]
    have hI2 : (Polynomial.C Complex.I : Polynomial ℂ) * Polynomial.C Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    have hCneg : (Polynomial.C (-Complex.I) : Polynomial ℂ) = -Polynomial.C Complex.I := by rw [map_neg]
    rw [hCneg]
    linear_combination (Polynomial.X - Polynomial.C (21 / 10 : ℂ)) * hI2
  exact charpoly_rat_of_hasNonzeroSpectrum ex62A0_Q Λ0 _ hspec0 hpQ0

private lemma ex62_A1_char :
    ex62A1_Q.charpoly =
      Polynomial.X ^ 97 * ((Polynomial.X - Polynomial.C (3 / 2 : ℚ)) * (Polynomial.X ^ 2 + 1)) := by
  let Λ1 : Fin 3 → ℂ := ![(3 / 2 : ℂ), Complex.I, -Complex.I]
  let q1R : Polynomial ℝ := 1 - Polynomial.C (3 / 2) * Polynomial.X + Polynomial.X ^ 2 -
    Polynomial.C (3 / 2) * Polynomial.X ^ 3
  have hq1_int : intPolyToReal [2, -3, 2, -3] = Polynomial.C (2 : ℝ) * q1R := by
    simp only [intPolyToReal, q1R, Int.cast_ofNat, Int.cast_neg]
    have h2 : (Polynomial.C (2 : ℝ) : Polynomial ℝ) * Polynomial.C (3 / 2) = Polynomial.C 3 := by
      rw [← map_mul]; norm_num
    have hC3 : (Polynomial.C (-3 : ℝ) : Polynomial ℝ) = -Polynomial.C 3 := by rw [← map_neg]
    rw [hC3]
    linear_combination (Polynomial.X) * h2 + (Polynomial.X ^ 3) * h2
  have hdet1 := ex62BlockSpec.det_eq ex62BlockSpec_valid 2 (by norm_num) [2, -3, 2, -3] q1R hq1_int ex62BlockSpec_det_chk
  have hA1_det : (charMatRecip (ex62A1_Q.map (algebraMap ℚ ℝ))).det = q1R := by
    have hre : charMatRecip (ex62A1_Q.map (algebraMap ℚ ℝ)) =
        (charMatRecip ((ex62BlockSpec.matQ ex62BlockSpec_valid).map (algebraMap ℚ ℝ))).reindex ex62eBlk ex62eBlk := by
      refine Matrix.ext fun i j => ?_
      have h1 := congrFun (congrFun (ex62BlockSpec.matQ_map_real ex62BlockSpec_valid) (ex62eBlk.symm i)) (ex62eBlk.symm j)
      simp only [charMatRecip, ex62A1_Q, ex62A1_bot, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        EmbeddingLike.apply_eq_iff_eq, eq_ratCast] at h1 ⊢
      have h2 := ratEquivBot_coe (ratEquivBot.symm (ex62BlockSpec.matBot ex62BlockSpec_valid (ex62eBlk.symm i) (ex62eBlk.symm j)))
      rw [ratEquivBot.apply_symm_apply] at h2
      rw [← h2, h1]; rfl
    rw [hre, Matrix.det_reindex_self, hdet1]
  have hnz1 : ∀ j : Fin 3, Λ1 j ≠ 0 := by intro j; fin_cases j <;> simp [Λ1, Complex.I_ne_zero]
  have hq1_map : q1R.map Complex.ofRealHom = qPoly Λ1 := by
    simp only [q1R, qPoly, Λ1, Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Complex.ofRealHom_eq_coe, Complex.ofReal_div, Complex.ofReal_ofNat]
    have hI2 : (Polynomial.C Complex.I : Polynomial ℂ) * Polynomial.C Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    have hCneg : (Polynomial.C (-Complex.I) : Polynomial ℂ) = -Polynomial.C Complex.I := by rw [map_neg]
    rw [hCneg]
    linear_combination (1 - Polynomial.C (3 / 2 : ℂ) * Polynomial.X) * Polynomial.X ^ 2 * hI2
  have hspec1 : HasNonzeroSpectrum (ex62A1_Q.map (algebraMap ℚ ℝ)) Λ1 := by
    rw [hasNonzeroSpectrum_iff_det_charMatRecip _ Λ1 hnz1, hA1_det, hq1_map]
  have hpQ1 : ((Polynomial.X - Polynomial.C (3 / 2 : ℚ)) * (Polynomial.X ^ 2 + 1)).map (algebraMap ℚ ℂ) = pPoly Λ1 := by
    simp only [pPoly, Λ1, Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one,
      eq_ratCast, Rat.cast_div, Rat.cast_ofNat]
    have hI2 : (Polynomial.C Complex.I : Polynomial ℂ) * Polynomial.C Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    have hCneg : (Polynomial.C (-Complex.I) : Polynomial ℂ) = -Polynomial.C Complex.I := by rw [map_neg]
    rw [hCneg]
    linear_combination (Polynomial.X - Polynomial.C (3 / 2 : ℂ)) * hI2
  exact charpoly_rat_of_hasNonzeroSpectrum ex62A1_Q Λ1 _ hspec1 hpQ1

private lemma ex62_sim_Q
    (hm99 : 100 - 1 + 1 = 100)
    (C1_bot : Matrix (Fin (100 - 1)) (Fin (100 - 1)) ex62K)
    (P1_bot : Matrix (Fin 100) (Fin 100) ex62K)
    (hP1_det : IsUnit P1_bot.det)
    (hP1_ker : ∀ j : Fin (100 - 1), ∑ t : Fin 100, ex62v1K t * P1_bot t (Fin.cast hm99 j.castSucc) = 0)
    (hP1_sim : ex62A1_bot * P1_bot = P1_bot * blockDiagMat hm99 C1_bot (fun _ _ => ex62betaK)) :
    MatrixSimilar ex62A (blockDiagMat (rfl : 105 + 99 = 204) ex62A0_Q (C1_bot.map ratEquivBot.symm)) := by
  let Cs : (i : Fin 1) → Matrix (Fin (ex62ns i - 1)) (Fin (ex62ns i - 1)) ex62K := fun _ => C1_bot
  obtain ⟨d_rem, hd_rem, C_all, ⟨eRem, hC_sim⟩, hVR_sim⟩ :=
    vertexMatSigma_similar (r := 1) (m := 105) (As := ex62As) (us := ex62us) (vs := ex62vs) (by omega) ex62_diag
      (fun i => by fin_cases i; exact ex62_right1)
      (fun i => by fin_cases i; exact ex62_norm1)
      Cs
      (fun i => by fin_cases i; exact ⟨hm99, P1_bot, hP1_det, hP1_ker, hP1_sim⟩)
  let C1_Q : Matrix (Fin 99) (Fin 99) ℚ := C1_bot.map ratEquivBot.symm
  let eIdx := Fintype.equivFin ex62Idx
  have hN_eq : Fintype.card ex62Idx = 204 := ex62_card_Idx
  let σ_fin : Equiv.Perm (Fin 204) := ((finCongr hN_eq).symm.trans eIdx.symm).trans ex62eJson
  have hd_rem_eq : d_rem = 99 := by rw [hN_eq] at hd_rem; omega
  have hC_sim_C1 : MatrixSimilar (C_all.reindex (finCongr hd_rem_eq) (finCongr hd_rem_eq)) C1_bot := by
    let e99 : (Σ i : Fin 1, Fin (ex62ns i - 1)) ≃ Fin 99 :=
      { toFun := fun x => x.2
        invFun := fun j => ⟨0, j⟩
        left_inv := by rintro ⟨i, a⟩; have : i = 0 := Subsingleton.elim _ _; subst this; rfl
        right_inv := fun j => rfl }
    have hre1 : MatrixSimilar (C_all.reindex (finCongr hd_rem_eq) (finCongr hd_rem_eq))
        (((directSumMat Cs).reindex eRem eRem).reindex (finCongr hd_rem_eq) (finCongr hd_rem_eq)) :=
      ex62_matrixSimilar_reindex_equiv (finCongr hd_rem_eq) hC_sim
    let τ : Equiv.Perm (Fin 99) := (e99.symm.trans (eRem.trans (finCongr hd_rem_eq))).symm
    have hre2 : (((directSumMat Cs).reindex eRem eRem).reindex (finCongr hd_rem_eq) (finCongr hd_rem_eq)).reindex τ τ = C1_bot := by
      refine Matrix.ext fun a b => ?_
      have hτ : ∀ j : Fin 99, eRem.symm ((finCongr hd_rem_eq).symm (τ.symm j)) = ⟨0, j⟩ := fun j => by
        simp [τ, e99]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [hτ a, hτ b]; simp [directSumMat, Cs]
    have hre3 := matrixSimilar_reindex_perm τ (((directSumMat Cs).reindex eRem eRem).reindex (finCongr hd_rem_eq) (finCongr hd_rem_eq))
    rw [hre2] at hre3
    exact matrixSimilar_trans hre1 (matrixSimilar_symm hre3)
  have hA_eq_perm : ex62A_bot = (((vertexMatSigma ex62A0_perm ex62ns ex62As ex62us ex62vs).reindex eIdx eIdx).reindex
      (finCongr hN_eq) (finCongr hN_eq)).reindex σ_fin σ_fin := by
    refine Matrix.ext fun i j => by simp [ex62A_bot, σ_fin, Matrix.reindex_apply, Matrix.submatrix_apply]
  have h1 : MatrixSimilar ex62A_bot
      (((vertexMatSigma ex62A0_perm ex62ns ex62As ex62us ex62vs).reindex eIdx eIdx).reindex (finCongr hN_eq) (finCongr hN_eq)) := by
    rw [hA_eq_perm]; exact matrixSimilar_reindex_perm σ_fin _
  have h2 : MatrixSimilar
      (((vertexMatSigma ex62A0_perm ex62ns ex62As ex62us ex62vs).reindex eIdx eIdx).reindex (finCongr hN_eq) (finCongr hN_eq))
      ((blockDiagMat hd_rem ex62A0_perm C_all).reindex (finCongr hN_eq) (finCongr hN_eq)) :=
    ex62_matrixSimilar_reindex_equiv (finCongr hN_eq) hVR_sim
  have h3 : (blockDiagMat hd_rem ex62A0_perm C_all).reindex (finCongr hN_eq) (finCongr hN_eq) =
      blockDiagMat (rfl : 105 + 99 = 204) ex62A0_perm (C_all.reindex (finCongr hd_rem_eq) (finCongr hd_rem_eq)) :=
    ex62_blockDiagMat_reindex_congr hd_rem (rfl : 105 + 99 = 204) hd_rem_eq hN_eq ex62A0_perm C_all
  have h4 : MatrixSimilar
      (blockDiagMat (rfl : 105 + 99 = 204) ex62A0_perm (C_all.reindex (finCongr hd_rem_eq) (finCongr hd_rem_eq)))
      (blockDiagMat (rfl : 105 + 99 = 204) ex62A0_bot C1_bot) :=
    ex62_matrixSimilar_blockDiagMat (rfl : 105 + 99 = 204) (matrixSimilar_reindex_perm ex62σ ex62A0_bot) hC_sim_C1
  have hbot_sim : MatrixSimilar ex62A_bot (blockDiagMat (rfl : 105 + 99 = 204) ex62A0_bot C1_bot) :=
    matrixSimilar_trans h1 (matrixSimilar_trans (h3 ▸ h2) h4)
  have hQ := matrixSimilar_map_ringEquiv ratEquivBot.symm hbot_sim
  have hmap_bd : (blockDiagMat (rfl : 105 + 99 = 204) ex62A0_bot C1_bot).map ratEquivBot.symm =
      blockDiagMat (rfl : 105 + 99 = 204) ex62A0_Q C1_Q := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.map_apply, blockDiagMat, ex62A0_Q, C1_Q]; split_ifs <;> simp
  rwa [hmap_bd] at hQ

private lemma ex62_charpoly_of_similar_blockDiag {m k N : ℕ} (h : m + k = N)
    (A : Matrix (Fin N) (Fin N) ℚ) (B : Matrix (Fin m) (Fin m) ℚ) (C : Matrix (Fin k) (Fin k) ℚ)
    (hsim : MatrixSimilar A (blockDiagMat h B C)) :
    A.charpoly = B.charpoly * C.charpoly :=
  (matrixSimilar_charpoly hsim).trans (charpoly_blockDiagMat_pub h B C)

private lemma ex62_hasNonzeroSpectrum_of_rat_charpoly {d k : ℕ} (M : Matrix (Fin d) (Fin d) ℚ)
    (Λ : Fin k → ℂ) (hk : k ≤ d) (hnz : ∀ j, Λ j ≠ 0) (p : Polynomial ℚ)
    (hchar : M.charpoly = Polynomial.X ^ (d - k) * p)
    (hp : p.map (algebraMap ℚ ℂ) = pPoly Λ) :
    HasNonzeroSpectrum (M.map (algebraMap ℚ ℝ)) Λ := by
  refine ⟨hnz, hk, ?_⟩
  have hmap : (M.map (algebraMap ℚ ℝ)).map Complex.ofReal = M.map (algebraMap ℚ ℂ) := by
    refine Matrix.ext fun i j => by simp
  rw [hmap, Matrix.charpoly_map, hchar, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, hp]

private lemma ex62_C1_char_of_sim {m N : ℕ} (hm : m + 1 = N)
    (A1 : Matrix (Fin N) (Fin N) ℚ) (C1 : Matrix (Fin m) (Fin m) ℚ) (β : ℚ)
    (hsim : MatrixSimilar A1 (blockDiagMat hm C1 (fun _ _ => β)))
    (p : Polynomial ℚ)
    (hA1 : A1.charpoly = p * (Polynomial.X - Polynomial.C β)) :
    C1.charpoly = p := by
  have hchar1 : A1.charpoly = C1.charpoly * (Polynomial.X - Polynomial.C β) := by
    let B1 : Matrix (Fin 1) (Fin 1) ℚ := fun _ _ => β
    rw [ex62_charpoly_of_similar_blockDiag hm A1 C1 B1 hsim]
    have h1 : B1.charpoly = Polynomial.X - Polynomial.C β := by
      simp [B1, Matrix.charpoly, Matrix.charmatrix]; rfl
    rw [h1]
  exact mul_right_cancel₀ (Polynomial.monic_X_sub_C β).ne_zero (hchar1.symm.trans hA1)

private lemma ex62_C1_char
    (hm99 : 99 + 1 = 100)
    (C1_bot : Matrix (Fin 99) (Fin 99) ex62K)
    (P1_bot : Matrix (Fin 100) (Fin 100) ex62K)
    (hP1_det : IsUnit P1_bot.det)
    (hP1_sim : ex62A1_bot * P1_bot = P1_bot * blockDiagMat hm99 C1_bot (fun _ _ => ex62betaK)) :
    (C1_bot.map ratEquivBot.symm).charpoly = Polynomial.X ^ 97 * (Polynomial.X ^ 2 + 1) := by
  let C1_Q : Matrix (Fin 99) (Fin 99) ℚ := C1_bot.map ratEquivBot.symm
  let B1_Q : Matrix (Fin 1) (Fin 1) ℚ := fun _ _ => (3 / 2 : ℚ)
  have hsim1 : MatrixSimilar ex62A1_Q (blockDiagMat hm99 C1_Q B1_Q) := by
    have h := matrixSimilar_map_ringEquiv ratEquivBot.symm (⟨P1_bot, hP1_det, hP1_sim⟩ : MatrixSimilar ex62A1_bot _)
    have hmap_bd : (blockDiagMat hm99 C1_bot (fun _ _ => ex62betaK)).map ratEquivBot.symm =
        blockDiagMat hm99 C1_Q B1_Q := by
      let B1_K : Matrix (Fin 1) (Fin 1) ex62K := fun _ _ => ex62betaK
      have hB1 : B1_K.map ratEquivBot.symm = B1_Q := by
        refine Matrix.ext fun x y => ?_
        rw [Matrix.map_apply]
        simp only [B1_K, B1_Q, ex62betaK, RingEquiv.symm_apply_apply]
      change (blockDiagMat hm99 C1_bot B1_K).map ratEquivBot.symm = _
      rw [ex62_blockDiagMat_map ratEquivBot.symm (map_zero _) hm99 C1_bot B1_K, hB1]
    rwa [hmap_bd] at h
  refine ex62_C1_char_of_sim hm99 ex62A1_Q C1_Q (3 / 2 : ℚ) hsim1 _ ?_
  rw [ex62_A1_char]
  generalize (Polynomial.X : Polynomial ℚ) ^ 97 = xPow
  ring

private lemma ex62_A_char
    (C1_Q : Matrix (Fin 99) (Fin 99) ℚ)
    (hA_sim_Q : MatrixSimilar ex62A (blockDiagMat (rfl : 105 + 99 = 204) ex62A0_Q C1_Q))
    (hC1_char : C1_Q.charpoly = Polynomial.X ^ 97 * (Polynomial.X ^ 2 + 1)) :
    ex62A.charpoly =
      Polynomial.X ^ (204 - 5) * ((Polynomial.X - Polynomial.C (21 / 10 : ℚ)) *
        (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 2 + 1)) := by
  have hpow : (Polynomial.X : Polynomial ℚ) ^ 102 * Polynomial.X ^ 97 = Polynomial.X ^ (204 - 5) := by
    rw [← pow_add]
  rw [ex62_charpoly_of_similar_blockDiag (rfl : 105 + 99 = 204) ex62A ex62A0_Q C1_Q hA_sim_Q,
    ex62_A0_char, hC1_char]
  calc Polynomial.X ^ 102 * ((Polynomial.X - Polynomial.C (21 / 10 : ℚ)) * (Polynomial.X ^ 2 + 1)) *
          (Polynomial.X ^ 97 * (Polynomial.X ^ 2 + 1))
      = (Polynomial.X ^ 102 * Polynomial.X ^ 97) *
          ((Polynomial.X - Polynomial.C (21 / 10 : ℚ)) * (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 2 + 1)) := by
        generalize (Polynomial.X : Polynomial ℚ) ^ 102 = xA
        generalize (Polynomial.X : Polynomial ℚ) ^ 97 = xB
        ring
    _ = _ := by rw [hpow]

private lemma ex62_spec_A
    (C1_Q : Matrix (Fin 99) (Fin 99) ℚ)
    (hA_sim_Q : MatrixSimilar ex62A (blockDiagMat (rfl : 105 + 99 = 204) ex62A0_Q C1_Q))
    (hC1_char : C1_Q.charpoly = Polynomial.X ^ 97 * (Polynomial.X ^ 2 + 1)) :
    HasNonzeroSpectrum (ex62A.map (algebraMap ℚ ℝ))
      ![(21 / 10 : ℂ), Complex.I, -Complex.I, Complex.I, -Complex.I] := by
  set Λ : Fin 5 → ℂ := ![(21 / 10 : ℂ), Complex.I, -Complex.I, Complex.I, -Complex.I]
  refine ex62_hasNonzeroSpectrum_of_rat_charpoly ex62A Λ (by omega)
    (by intro j; fin_cases j <;> simp [Λ, Complex.I_ne_zero]) _ (ex62_A_char C1_Q hA_sim_Q hC1_char) ?_
  simp only [pPoly, Λ, Fin.prod_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, eq_ratCast, Rat.cast_div, Rat.cast_ofNat]
  have hI2 : (Polynomial.C Complex.I : Polynomial ℂ) * Polynomial.C Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  have hCneg : (Polynomial.C (-Complex.I) : Polynomial ℂ) = -Polynomial.C Complex.I := by rw [map_neg]
  have hfacI : (Polynomial.X - Polynomial.C Complex.I) * (Polynomial.X + Polynomial.C Complex.I) =
      Polynomial.X ^ 2 + 1 := by linear_combination -hI2
  rw [hCneg, sub_neg_eq_add]
  calc (Polynomial.X - Polynomial.C (21 / 10 : ℂ)) * (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 2 + 1)
      = (Polynomial.X - Polynomial.C (21 / 10 : ℂ)) *
          ((Polynomial.X - Polynomial.C Complex.I) * (Polynomial.X + Polynomial.C Complex.I)) *
          ((Polynomial.X - Polynomial.C Complex.I) * (Polynomial.X + Polynomial.C Complex.I)) := by rw [hfacI]
    _ = _ := by ring

private lemma ex62_rank_A
    (C1_Q : Matrix (Fin 99) (Fin 99) ℚ)
    (hA_sim_Q : MatrixSimilar ex62A (blockDiagMat (rfl : 105 + 99 = 204) ex62A0_Q C1_Q))
    (hC1_char : C1_Q.charpoly = Polynomial.X ^ 97 * (Polynomial.X ^ 2 + 1)) :
    Matrix.rank (ex62A ^ 2 + (1 : Matrix (Fin 204) (Fin 204) ℚ)) = 200 := by
  let p : Polynomial ℚ := Polynomial.X ^ 2 + 1
  have haeval_eq : ∀ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ),
      Polynomial.aeval M p = M ^ 2 + (1 : Matrix (Fin d) (Fin d) ℚ) := fun M => by
    simp [p]
  rw [← haeval_eq ex62A, matrixSimilar_rank (matrixSimilar_aeval hA_sim_Q p),
    blockDiagMat_aeval (rfl : 105 + 99 = 204) ex62A0_Q C1_Q p,
    blockDiagMat_rank (rfl : 105 + 99 = 204)]
  have hpmon : p.Monic := by
    have : p = Polynomial.X ^ 2 + Polynomial.C (1 : ℚ) := by simp [p]
    rw [this]
    exact (Polynomial.monic_X_pow 2).add_of_left (by simp)
  have hpdeg : p.natDegree = 2 := by
    apply le_antisymm
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simp [p, Polynomial.coeff_one]
  have hcop_X : IsCoprime p (Polynomial.X : Polynomial ℚ) :=
    ⟨1, -Polynomial.X, by dsimp only [p]; ring⟩
  have hcop_21 : IsCoprime p (Polynomial.X - Polynomial.C (21 / 10 : ℚ)) :=
    ⟨Polynomial.C (100 / 541), -(Polynomial.C (100 / 541) * (Polynomial.X + Polynomial.C (21 / 10))), by
      have h1 : (Polynomial.C (100 / 541 : ℚ) : Polynomial ℚ) * (1 + Polynomial.C (21 / 10) * Polynomial.C (21 / 10)) = 1 := by
        rw [← map_mul, ← map_one Polynomial.C, ← map_add, ← map_mul]; norm_num
      dsimp only [p]; linear_combination h1⟩
  have hA0_fac : ex62A0_Q.charpoly = p * (Polynomial.X ^ 102 * (Polynomial.X - Polynomial.C (21 / 10 : ℚ))) := by
    rw [ex62_A0_char]; simp only [p]
    generalize (Polynomial.X : Polynomial ℚ) ^ 102 = xPow
    ring
  have hC1_fac : C1_Q.charpoly = p * Polynomial.X ^ 97 := by
    rw [hC1_char]; simp only [p]
    generalize (Polynomial.X : Polynomial ℚ) ^ 97 = xPow
    ring
  have hA0_rk := rank_aeval_of_charpoly_mul_coprime ex62A0_Q p _ hA0_fac
    ((hcop_X.pow_right (n := 102)).mul_right hcop_21) hpmon
  have hC1_rk := rank_aeval_of_charpoly_mul_coprime C1_Q p _ hC1_fac (hcop_X.pow_right (n := 97)) hpmon
  rw [hA0_rk, hC1_rk, hpdeg]

theorem example_6_2_complex_cert_proved :
    let Λ : Fin 5 → ℂ := ![(21 / 10 : ℂ), Complex.I, -Complex.I, Complex.I, -Complex.I]
    ∃ A : Matrix (Fin 204) (Fin 204) ℚ,
      (∀ i j : Fin 204, 0 ≤ A i j) ∧
      matrixNnz (A.map (algebraMap ℚ ℝ)) = 723 ∧
      IsPrimitive (A.map (algebraMap ℚ ℝ)) ∧
      HasExactPrimitivityExp (A.map (algebraMap ℚ ℝ)) 97 ∧
      HasNonzeroSpectrum (A.map (algebraMap ℚ ℝ)) Λ ∧
      Matrix.rank (A ^ 2 + (1 : Matrix (Fin 204) (Fin 204) ℚ)) = 200 := by
  have hv1_0_ne : ex62v1K ⟨0, by omega⟩ ≠ 0 := fun h => by
    have := ex62_v1_pos ⟨0, by omega⟩; rw [h] at this; simp at this
  obtain ⟨hm99, C1_bot, P1_bot, hP1_det, hP1_ker, hP1_sim⟩ :=
    exists_ker_block_of_left_right_eig (by omega : 1 ≤ 100) ex62A1_bot ex62betaK ex62u1K ex62v1K
      ex62_right1 ex62_left1 ex62_norm1 hv1_0_ne
  have hA_sim_Q := ex62_sim_Q hm99 C1_bot P1_bot hP1_det hP1_ker hP1_sim
  have hC1_char := ex62_C1_char hm99 C1_bot P1_bot hP1_det hP1_sim
  exact ⟨ex62A, ex62_nn_Q, ex62_nnz, ex62_prim_k0.1, ex62_prim_k0.2,
    ex62_spec_A _ hA_sim_Q hC1_char, ex62_rank_A _ hA_sim_Q hC1_char⟩

end BoyleHandelmanGSC.Examples
