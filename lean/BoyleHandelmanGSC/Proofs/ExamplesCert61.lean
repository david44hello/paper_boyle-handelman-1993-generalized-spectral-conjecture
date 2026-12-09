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
public import BoyleHandelmanGSC.Proofs.ExamplesDecide61
public import BoyleHandelmanGSC.Proofs.ExamplesDecide61Zero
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

private lemma ex61_matrixSimilar_reindex_equiv {α : Type*} [CommRing α] {m n : ℕ} (e : Fin m ≃ Fin n)
    {A B : Matrix (Fin m) (Fin m) α} (h : MatrixSimilar A B) :
    MatrixSimilar (A.reindex e e) (B.reindex e e) := by
  rcases h with ⟨P, hP, hAP⟩
  refine ⟨P.reindex e e, by simpa using hP, ?_⟩
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp e.symm (fun t => A (e.symm a) t * P t (e.symm b)),
      Equiv.sum_comp e.symm (fun t => P (e.symm a) t * B t (e.symm b))]
  exact congrFun (congrFun hAP (e.symm a)) (e.symm b)

private lemma ex61_blockDiagMat_reindex_congr {α : Type*} [Zero α] {m k₁ k₂ N₁ N₂ : ℕ}
    (h1 : m + k₁ = N₁) (h2 : m + k₂ = N₂) (hk : k₁ = k₂) (hN : N₁ = N₂)
    (A : Matrix (Fin m) (Fin m) α) (B : Matrix (Fin k₁) (Fin k₁) α) :
    (blockDiagMat h1 A B).reindex (finCongr hN) (finCongr hN) =
      blockDiagMat h2 A (B.reindex (finCongr hk) (finCongr hk)) := by
  subst hk; subst hN
  refine Matrix.ext fun a b => by
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, blockDiagMat]

private lemma ex61_blockDiagMat_eq_fromBlocks_reindex {α : Type*} [Zero α] {m k N : ℕ} (h : m + k = N)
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

private lemma ex61_matrixSimilar_blockDiagMat {α : Type*} [CommRing α] {m k N : ℕ} (h : m + k = N)
    {A₁ A₂ : Matrix (Fin m) (Fin m) α} {B₁ B₂ : Matrix (Fin k) (Fin k) α}
    (hA : MatrixSimilar A₁ A₂) (hB : MatrixSimilar B₁ B₂) :
    MatrixSimilar (blockDiagMat h A₁ B₁) (blockDiagMat h A₂ B₂) := by
  rcases hA with ⟨P₁, hP₁, hAP₁⟩
  rcases hB with ⟨P₂, hP₂, hAP₂⟩
  let e : (Fin m ⊕ Fin k) ≃ Fin N := finSumFinEquiv.trans (finCongr h)
  refine ⟨blockDiagMat h P₁ P₂, ?_, ?_⟩
  · rw [ex61_blockDiagMat_eq_fromBlocks_reindex h P₁ P₂, Matrix.det_reindex_self,
      Matrix.det_fromBlocks_zero₁₂]
    exact hP₁.mul hP₂
  · rw [ex61_blockDiagMat_eq_fromBlocks_reindex h A₁ B₁, ex61_blockDiagMat_eq_fromBlocks_reindex h P₁ P₂,
      ex61_blockDiagMat_eq_fromBlocks_reindex h A₂ B₂]
    have hmul : ∀ (X Y : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) α),
        X.reindex e e * Y.reindex e e = (X * Y).reindex e e := fun X Y => by
      refine Matrix.ext fun a b => ?_
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [Equiv.sum_comp e.symm (fun t => X (e.symm a) t * Y t (e.symm b))]
    rw [hmul, hmul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hAP₁, hAP₂]

private lemma ex61_blockDiagMat_map {α β : Type*} [Zero α] [Zero β] (f : α → β) (hf : f 0 = 0)
    {m k N : ℕ} (h : m + k = N) (A : Matrix (Fin m) (Fin m) α) (B : Matrix (Fin k) (Fin k) α) :
    (blockDiagMat h A B).map f = blockDiagMat h (A.map f) (B.map f) := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.map_apply, blockDiagMat]
  split_ifs <;> simp [hf]

/-! ### C23 — Example 6.1 (`D = 247, nnz = 457, k₀ = 233, rank(A + 2I) = 244`) -/

private noncomputable abbrev ex61K := (⊥ : Subfield ℝ)

private def ex61eDim : Fin ex61Spec.dim ≃ Fin 245 := finCongr ex61Spec_dim

private noncomputable def ex61A0_bot : Matrix (Fin 245) (Fin 245) ex61K :=
  (ex61Spec.matBot ex61Spec_valid).reindex ex61eDim ex61eDim

private noncomputable def ex61A0_Q : Matrix (Fin 245) (Fin 245) ℚ :=
  ex61A0_bot.map ratEquivBot.symm

private def ex61σ : Equiv.Perm (Fin 245) where
  toFun := fun i =>
    if i.val = 0 then ⟨2, by omega⟩
    else if i.val = 1 then ⟨0, by omega⟩
    else if i.val = 2 then ⟨1, by omega⟩
    else i
  invFun := fun i =>
    if i.val = 0 then ⟨1, by omega⟩
    else if i.val = 1 then ⟨2, by omega⟩
    else if i.val = 2 then ⟨0, by omega⟩
    else i
  left_inv := fun i => by ext; dsimp; split_ifs <;> omega
  right_inv := fun i => by ext; dsimp; split_ifs <;> omega

private noncomputable def ex61A0_perm : Matrix (Fin 245) (Fin 245) ex61K :=
  ex61A0_bot.reindex ex61σ ex61σ

private noncomputable def ex61twoK : ex61K := ratEquivBot 2
private noncomputable def ex61halfK : ex61K := ratEquivBot (1 / 2)
private noncomputable def ex61Aper : Matrix (Fin 2) (Fin 2) ex61K := !![0, ex61twoK; ex61twoK, 0]
private noncomputable def ex61uper : Fin 2 → ex61K := ![1, 1]
private noncomputable def ex61vper : Fin 2 → ex61K := ![ex61halfK, ex61halfK]
private abbrev ex61ns : Fin 2 → ℕ := fun _ => 2
private noncomputable def ex61As : (i : Fin 2) → Matrix (Fin (ex61ns i)) (Fin (ex61ns i)) ex61K := fun _ => ex61Aper
private noncomputable def ex61us : (i : Fin 2) → Fin (ex61ns i) → ex61K := fun _ => ex61uper
private noncomputable def ex61vs : (i : Fin 2) → Fin (ex61ns i) → ex61K := fun _ => ex61vper

private abbrev ex61Idx := Σ i : Fin 245, Fin (vExtDim ex61ns i)

private def ex61idxToNat : ex61Idx → ℕ := fun x =>
  if x.1.val = 0 then 1 + x.2.val
  else if x.1.val = 1 then 3 + x.2.val
  else if x.1.val = 2 then 0
  else x.1.val + 2

private lemma ex61_idx_lt : ∀ x : ex61Idx, ex61idxToNat x < 247 := by
  rintro ⟨i, a⟩
  dsimp only [ex61idxToNat]
  by_cases h0 : i.val = 0
  · have ha : a.val < 2 := by simpa [vExtDim, ex61ns, h0] using a.isLt
    simp [h0]; omega
  · by_cases h1 : i.val = 1
    · have ha : a.val < 2 := by simpa [vExtDim, ex61ns, h1] using a.isLt
      simp [h1]; omega
    · by_cases h2 : i.val = 2
      · simp [h2]
      · simp [h0, h1, h2]; omega

private lemma ex61_idx_inj : Function.Injective ex61idxToNat := by
  rintro ⟨i, a⟩ ⟨j, b⟩ hab
  dsimp only [ex61idxToNat] at hab
  have ha_lt : ∀ (k : Fin 245) (c : Fin (vExtDim ex61ns k)),
      (k.val = 0 → c.val < 2) ∧ (k.val = 1 → c.val < 2) ∧ (2 ≤ k.val → c.val = 0) := by
    intro k c
    refine ⟨fun h => by simpa [vExtDim, ex61ns, h] using c.isLt,
      fun h => by simpa [vExtDim, ex61ns, h] using c.isLt,
      fun h => by
        have hv1 : vExtDim ex61ns k = 1 := by simp [vExtDim, show ¬ k.val < 2 by omega]
        have := c.isLt; omega⟩
  have hai := ha_lt i a; have hbj := ha_lt j b
  split_ifs at hab with hi0 hj0 hj1 hj2 hi1 hj0' hj1' hj2' hi2 hj0'' hj1'' hj2''
  all_goals try omega
  · have hij : i = j := Fin.ext (by omega); subst hij; congr 1; exact Fin.ext (by omega)
  · have hij : i = j := Fin.ext (by omega); subst hij; congr 1; exact Fin.ext (by omega)
  · have hij : i = j := Fin.ext (by omega); subst hij; congr 1; exact Fin.ext (by omega)
  · have hij : i = j := Fin.ext (by omega); subst hij; congr 1; exact Fin.ext (by omega)

private lemma ex61_card_Idx : Fintype.card ex61Idx = 247 := by
  simp only [ex61Idx, Fintype.card_sigma, Fintype.card_fin]
  have hsplit : ∑ i : Fin 245, vExtDim ex61ns i =
      vExtDim ex61ns (0 : Fin 245) + vExtDim ex61ns (1 : Fin 245) +
        ∑ i ∈ ((Finset.univ.erase (0 : Fin 245)).erase 1), vExtDim ex61ns i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 245))]
    have h1mem : (1 : Fin 245) ∈ Finset.univ.erase (0 : Fin 245) := by simp
    rw [← Finset.add_sum_erase _ _ h1mem]; ring
  have hrest : ∑ i ∈ (Finset.univ.erase (0 : Fin 245)).erase 1, vExtDim ex61ns i = 243 := by
    have h1 : ∀ i ∈ (Finset.univ.erase (0 : Fin 245)).erase 1, vExtDim ex61ns i = 1 := by
      intro i hi
      simp only [Finset.mem_erase] at hi
      have hnot : ¬ i.val < 2 := by
        have h0 : i.val ≠ 0 := fun h => hi.2.1 (Fin.ext h)
        have h1 : i.val ≠ 1 := fun h => hi.1 (Fin.ext h)
        omega
      simp [vExtDim, hnot]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (by simp), Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 245)),
      Finset.card_univ, Fintype.card_fin]
  have hv0 : vExtDim ex61ns (0 : Fin 245) = 2 := by simp [vExtDim, ex61ns]
  have hv1 : vExtDim ex61ns (1 : Fin 245) = 2 := by simp [vExtDim, ex61ns]
  rw [hsplit, hv0, hv1, hrest]

private noncomputable def ex61eJson : ex61Idx ≃ Fin 247 :=
  Equiv.ofBijective (fun x => ⟨ex61idxToNat x, ex61_idx_lt x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x y h => ex61_idx_inj (congrArg Fin.val h), by rw [ex61_card_Idx, Fintype.card_fin]⟩)

private noncomputable def ex61A_bot : Matrix (Fin 247) (Fin 247) ex61K :=
  (vertexMatSigma ex61A0_perm ex61ns ex61As ex61us ex61vs).reindex ex61eJson ex61eJson

private noncomputable def ex61A : Matrix (Fin 247) (Fin 247) ℚ :=
  ex61A_bot.map ratEquivBot.symm

private def ex61M2_Q : Matrix (Fin 2) (Fin 2) ℚ :=
  blockDiagMat (rfl : 1 + 1 = 2) !![(-2 : ℚ)] !![(-2 : ℚ)]

private lemma ex61_A_map :
    ex61A.map (algebraMap ℚ ℝ) = ex61A_bot.map (algebraMap ex61K ℝ) := by
  refine Matrix.ext fun i j => ?_
  simp only [ex61A, Matrix.map_apply]
  have h1 := ratEquivBot_coe (ratEquivBot.symm (ex61A_bot i j))
  rw [ratEquivBot.apply_symm_apply] at h1
  exact h1.symm

private lemma ex61_diag :
    ∀ i : Fin 2, ex61A0_perm ⟨i.val, by omega⟩ ⟨i.val, by omega⟩ = ex61twoK := by
  intro i; fin_cases i
  · have h1 : ex61σ.symm ⟨0, by omega⟩ = ⟨1, by omega⟩ := rfl
    have h2 := ex61Spec.diag_eq_ws ex61Spec_valid ⟨0, by simp [ex61Spec, ex61HostR]⟩
      (by simp [SubdivCertSpec.ksFn, ex61Spec, ex61HostKs]) (by rw [ex61Spec_dim]; dsimp; omega)
    simp only [ex61A0_perm, ex61A0_bot, Matrix.reindex_apply, Matrix.submatrix_apply, h1, ex61eDim]
    change ex61Spec.matBot ex61Spec_valid ⟨1, _⟩ ⟨1, _⟩ = ex61twoK
    rw [h2]; apply ratEquivBot.symm.injective
    simp [SubdivCertSpec.wsBot, ex61Spec, ex61HostWsNum, ex61HostWsDen, ex61twoK]
  · have h1 : ex61σ.symm ⟨1, by omega⟩ = ⟨2, by omega⟩ := rfl
    have h2 := ex61Spec.diag_eq_ws ex61Spec_valid ⟨1, by simp [ex61Spec, ex61HostR]⟩
      (by simp [SubdivCertSpec.ksFn, ex61Spec, ex61HostKs]) (by rw [ex61Spec_dim]; dsimp; omega)
    simp only [ex61A0_perm, ex61A0_bot, Matrix.reindex_apply, Matrix.submatrix_apply, h1, ex61eDim]
    change ex61Spec.matBot ex61Spec_valid ⟨2, _⟩ ⟨2, _⟩ = ex61twoK
    rw [h2]; apply ratEquivBot.symm.injective
    simp [SubdivCertSpec.wsBot, ex61Spec, ex61HostWsNum, ex61HostWsDen, ex61twoK]

private lemma ex61_zHG :
    MatrixOverRNonneg (zHalfGamma (1 / 10 : ℝ)) (ex61A.map (algebraMap ℚ ℝ)) := by
  have hA0_zHG := ex61Spec.over_zHalfGamma ex61Spec_valid ex61Spec_25smooth
  have htwo_zHG : (2 : ℝ) ∈ zHalfGamma (1 / 10 : ℝ) := by
    have : (2 : ℝ) = 1 + 1 := by norm_num
    rw [this]; exact (zHalfGamma _).add_mem (zHalfGamma _).one_mem (zHalfGamma _).one_mem
  intro i j
  rw [ex61_A_map, Matrix.map_apply]
  change RNonneg (zHalfGamma (1 / 10 : ℝ)) ((ex61A_bot i j : ex61K) : ℝ)
  dsimp only [ex61A_bot, Matrix.reindex_apply, Matrix.submatrix_apply, vertexMatSigma]
  generalize ex61eJson.symm i = x; generalize ex61eJson.symm j = y
  have hA0p_zHG : ∀ a b : Fin 245, RNonneg (zHalfGamma (1 / 10 : ℝ)) ((ex61A0_perm a b : ex61K) : ℝ) := by
    intro a b
    have h := hA0_zHG (ex61eDim.symm (ex61σ.symm a)) (ex61eDim.symm (ex61σ.symm b))
    rw [ex61Spec.matQ_map_real ex61Spec_valid] at h
    exact h
  have hu_zHG : ∀ (a : Fin 245) (c : Fin (vExtDim ex61ns a)),
      RNonneg (zHalfGamma (1 / 10 : ℝ)) ((vExtU ex61ns ex61us a c : ex61K) : ℝ) := by
    intro a c; unfold vExtU; split_ifs with h
    · have : ((ex61us ⟨a.val, h⟩ (c.cast (by simp [vExtDim, h])) : ex61K) : ℝ) = 1 := by
        generalize (c.cast (by simp [vExtDim, ex61ns, h]) : Fin 2) = c'; fin_cases c' <;> simp [ex61us, ex61uper]
      rw [this]; exact ⟨(zHalfGamma _).one_mem, by norm_num⟩
    · exact ⟨(zHalfGamma _).one_mem, by norm_num⟩
  have hv_zHG : ∀ (a : Fin 245) (c : Fin (vExtDim ex61ns a)),
      RNonneg (zHalfGamma (1 / 10 : ℝ)) ((vExtV ex61ns ex61vs a c : ex61K) : ℝ) := by
    intro a c; unfold vExtV; split_ifs with h
    · have : ((ex61vs ⟨a.val, h⟩ (c.cast (by simp [vExtDim, h])) : ex61K) : ℝ) = 1 / 2 := by
        generalize (c.cast (by simp [vExtDim, ex61ns, h]) : Fin 2) = c'; fin_cases c' <;>
          (simp [ex61vs, ex61vper];
           have h := ratEquivBot_coe (1 / 2 : ℚ); push_cast at h; simpa [ex61halfK] using h)
      rw [this]; exact ⟨inv_two_mem_zHalfGamma_one_tenth, by norm_num⟩
    · exact ⟨(zHalfGamma _).one_mem, by norm_num⟩
  split_ifs with hxy
  · unfold vExtBlock; split_ifs with hx2
    · have hval : ((ex61As ⟨x.1.val, hx2⟩ (x.2.cast (by simp [vExtDim, hx2])) ((hxy ▸ y.2).cast (by simp [vExtDim, hx2])) : ex61K) : ℝ) = 0 ∨
          ((ex61As ⟨x.1.val, hx2⟩ (x.2.cast (by simp [vExtDim, hx2])) ((hxy ▸ y.2).cast (by simp [vExtDim, hx2])) : ex61K) : ℝ) = 2 := by
        generalize (x.2.cast (by simp [vExtDim, ex61ns, hx2]) : Fin 2) = c₁
        generalize ((hxy ▸ y.2).cast (by simp [vExtDim, ex61ns, hx2]) : Fin 2) = c₂
        have h2R : ((ex61twoK : ex61K) : ℝ) = 2 := by have h := ratEquivBot_coe (2 : ℚ); push_cast at h; exact h
        fin_cases c₁ <;> fin_cases c₂ <;> simp [ex61As, ex61Aper, h2R]
      rcases hval with h0 | h2
      · rw [h0]; exact ⟨(zHalfGamma _).zero_mem, le_rfl⟩
      · rw [h2]; exact ⟨htwo_zHG, by norm_num⟩
    · exact hA0p_zHG x.1 x.1
  · have h1 := hA0p_zHG x.1 y.1
    have h2 := hu_zHG x.1 x.2
    have h3 := hv_zHG y.1 y.2
    simp only [Subfield.coe_mul]
    exact ⟨(zHalfGamma _).mul_mem ((zHalfGamma _).mul_mem h1.1 h2.1) h3.1,
      mul_nonneg (mul_nonneg h1.2 h2.2) h3.2⟩

private lemma ex61_rep_iff : ∀ (x : ex61Idx) (u : ℕ), u < 245 →
    ((ex61eJson x).val ∈ ex61RepList u ↔ (ex61σ.symm x.1).val = u) := by
  rintro ⟨i, a⟩ u hu
  have hval : (ex61eJson ⟨i, a⟩).val = ex61idxToNat ⟨i, a⟩ := rfl
  rw [hval]
  have ha0 : i.val = 0 → a.val < 2 := fun h => by simpa [vExtDim, ex61ns, h] using a.isLt
  have ha1 : i.val = 1 → a.val < 2 := fun h => by simpa [vExtDim, ex61ns, h] using a.isLt
  by_cases hi0 : i.val = 0
  · have hlt := ha0 hi0
    have hσ : (ex61σ.symm i).val = 1 := by simp only [ex61σ, Equiv.symm, Equiv.coe_fn_mk, hi0, ↓reduceIte]
    have hid : ex61idxToNat ⟨i, a⟩ = 1 + a.val := by dsimp only [ex61idxToNat]; simp [hi0]
    rw [hσ, hid]; dsimp only [ex61RepList]
    by_cases hu0 : u = 0 <;> by_cases hu1 : u = 1 <;> by_cases hu2 : u = 2 <;>
      simp [hu0, hu1, hu2] <;> omega
  · by_cases hi1 : i.val = 1
    · have hlt := ha1 hi1
      have hσ : (ex61σ.symm i).val = 2 := by simp only [ex61σ, Equiv.symm, Equiv.coe_fn_mk, hi1, ↓reduceIte]; rfl
      have hid : ex61idxToNat ⟨i, a⟩ = 3 + a.val := by dsimp only [ex61idxToNat]; simp [hi1]
      rw [hσ, hid]; dsimp only [ex61RepList]
      by_cases hu0 : u = 0 <;> by_cases hu1 : u = 1 <;> by_cases hu2 : u = 2 <;>
        simp [hu0, hu1, hu2] <;> omega
    · by_cases hi2 : i.val = 2
      · have hσ : (ex61σ.symm i).val = 0 := by simp only [ex61σ, Equiv.symm, Equiv.coe_fn_mk, hi2, ↓reduceIte]; rfl
        have hid : ex61idxToNat ⟨i, a⟩ = 0 := by dsimp only [ex61idxToNat]; simp [hi2]
        rw [hσ, hid]; dsimp only [ex61RepList]
        by_cases hu0 : u = 0 <;> by_cases hu1 : u = 1 <;> by_cases hu2 : u = 2
        all_goals (simp [hu0, hu1, hu2]; try omega)
      · have hσ : (ex61σ.symm i).val = i.val := by simp only [ex61σ, Equiv.symm, Equiv.coe_fn_mk, hi0, hi1, hi2, ↓reduceIte]
        have hid : ex61idxToNat ⟨i, a⟩ = i.val + 2 := by dsimp only [ex61idxToNat]; simp [hi0, hi1, hi2]
        rw [hσ, hid]; dsimp only [ex61RepList]
        by_cases hu0 : u = 0 <;> by_cases hu1 : u = 1 <;> by_cases hu2 : u = 2
        all_goals (simp [hu0, hu1, hu2]; try omega)

private lemma ex61_supp :
    (∀ i j : Fin 247, 0 < (ex61A.map (algebraMap ℚ ℝ)) i j ↔ (i.val, j.val) ∈ ex61Edges) ∧
    (∀ i j : Fin 247, (ex61A.map (algebraMap ℚ ℝ)) i j ≠ 0 ↔ (i.val, j.val) ∈ ex61Edges) := by
  have hhost := (ex61Spec.pos_iff_mem_edges ex61Spec_valid).1
  have hu_pos : ∀ (a : Fin 245) (c : Fin (vExtDim ex61ns a)), 0 < ((vExtU ex61ns ex61us a c : ex61K) : ℝ) := by
    intro a c; unfold vExtU; split_ifs with h
    · generalize c.cast _ = c'; fin_cases c' <;> simp [ex61us, ex61uper]
    · simp
  have hhalf_R : ((ex61halfK : ex61K) : ℝ) = 1 / 2 := by
    have h := ratEquivBot_coe (1 / 2 : ℚ); push_cast at h; exact h
  have htwo_R : ((ex61twoK : ex61K) : ℝ) = 2 := by
    have h := ratEquivBot_coe (2 : ℚ); push_cast at h; exact h
  have hv_pos : ∀ (a : Fin 245) (c : Fin (vExtDim ex61ns a)), 0 < ((vExtV ex61ns ex61vs a c : ex61K) : ℝ) := by
    intro a c; unfold vExtV; split_ifs with h
    · generalize c.cast _ = c'; fin_cases c' <;>
        (simp [ex61vs, ex61vper]; rw [show ((ex61halfK : ex61K) : ℝ) = 1 / 2 from hhalf_R]; norm_num)
    · simp
  have hhost_edges_bounds : ∀ p ∈ subdivEdgeListThr ex61Spec.r ex61Spec.L ex61Spec.dStar ex61Spec.aMin ex61Spec.d0Min ex61Spec.ks,
      p.1 < 245 ∧ p.2 < 245 := by
    have hchk := ex61HostEdges_bounds
    rw [List.all_eq_true] at hchk
    intro p hp; simpa [Bool.and_eq_true, decide_eq_true_eq] using hchk p hp
  have hpos : ∀ i j : Fin 247, 0 < (ex61A.map (algebraMap ℚ ℝ)) i j ↔ (i.val, j.val) ∈ ex61Edges := by
    intro i j
    rw [ex61_A_map, Matrix.map_apply]
    change 0 < ((ex61A_bot i j : ex61K) : ℝ) ↔ _
    set x := ex61eJson.symm i; set y := ex61eJson.symm j
    have hi_eq : i = ex61eJson x := (ex61eJson.apply_symm_apply i).symm
    have hj_eq : j = ex61eJson y := (ex61eJson.apply_symm_apply j).symm
    rw [hi_eq, hj_eq]
    simp only [ex61A_bot, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    change 0 < ((vertexMatSigma ex61A0_perm ex61ns ex61As ex61us ex61vs x y : ex61K) : ℝ) ↔
      ((ex61eJson x).val, (ex61eJson y).val) ∈ ex61Edges
    have hA0_pos : 0 < ((ex61A0_perm x.1 y.1 : ex61K) : ℝ) ↔
        ((ex61σ.symm x.1).val, (ex61σ.symm y.1).val) ∈
          subdivEdgeListThr ex61Spec.r ex61Spec.L ex61Spec.dStar ex61Spec.aMin ex61Spec.d0Min ex61Spec.ks := by
      have h := hhost (ex61eDim.symm (ex61σ.symm x.1)) (ex61eDim.symm (ex61σ.symm y.1))
      have hmap := congrFun (congrFun (ex61Spec.matQ_map_real ex61Spec_valid)
        (ex61eDim.symm (ex61σ.symm x.1))) (ex61eDim.symm (ex61σ.symm y.1))
      simp only [Matrix.map_apply] at hmap
      change ((ex61Spec.matQ ex61Spec_valid) _ _ : ℝ) = ((ex61Spec.matBot ex61Spec_valid) _ _ : ℝ) at hmap
      change 0 < ((ex61Spec.matBot ex61Spec_valid (ex61eDim.symm (ex61σ.symm x.1))
        (ex61eDim.symm (ex61σ.symm y.1)) : ex61K) : ℝ) ↔ _
      rw [← hmap]; exact h
    unfold vertexMatSigma
    by_cases hxy : x.1 = y.1
    · simp only [hxy, ↓reduceDIte]
      have hxy_val : y.1.val = x.1.val := congrArg Fin.val hxy.symm
      have hval_x : (ex61eJson x).val = ex61idxToNat x := rfl
      have hval_y : (ex61eJson y).val = ex61idxToNat y := rfl
      by_cases hx2 : x.1.val < 2
      · have hblock_pos : 0 < ((vExtBlock ex61A0_perm ex61ns ex61As x.1 x.2 (hxy ▸ y.2) : ex61K) : ℝ) ↔
            x.2.val ≠ y.2.val := by
          rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
          dsimp only at hxy hx2 ⊢; subst hxy
          unfold vExtBlock; simp only [hx2, ↓reduceDIte]
          dsimp only [ex61As, ex61Aper]
          have hc : vExtDim ex61ns x1 = 2 := by simp [vExtDim, ex61ns, hx2]
          generalize hc1 : x2.cast hc = c₁
          generalize hc2 : y2.cast hc = c₂
          have h1 : c₁.val = x2.val := by rw [← hc1]; rfl
          have h2 : c₂.val = y2.val := by rw [← hc2]; rfl
          rw [← h1, ← h2]
          fin_cases c₁ <;> fin_cases c₂ <;> (simp [show ((ex61twoK : ex61K) : ℝ) = 2 from htwo_R])
        rw [hblock_pos]
        simp only [ex61Edges, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq]
        have hnot_off : ¬ ∃ p ∈ subdivEdgeListThr ex61Spec.r ex61Spec.L ex61Spec.dStar ex61Spec.aMin ex61Spec.d0Min ex61Spec.ks,
            ((ex61eJson x).val, (ex61eJson y).val) ∈
              (if p.1 == p.2 then if p.1 == 1 || p.1 == 2 then [] else (ex61RepList p.1).map fun a => (a, a)
               else (ex61RepList p.1).flatMap fun a => (ex61RepList p.2).map fun b => (a, b)) := by
          rintro ⟨⟨u, v⟩, huv, hmem⟩
          obtain ⟨hu, hv⟩ := hhost_edges_bounds (u, v) huv
          by_cases huv_eq : u = v
          · subst huv_eq
            have hbe : (u == u) = true := beq_self_eq_true u
            simp only [hbe, ↓reduceIte] at hmem
            by_cases hu12 : u = 1 ∨ u = 2
            · rcases hu12 with rfl | rfl <;> simp at hmem
            · have hbf : (u == 1 || u == 2) = false := by
                simp [beq_false_of_ne (fun h => hu12 (Or.inl h)), beq_false_of_ne (fun h => hu12 (Or.inr h))]
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hmem
              rcases hmem with ⟨a, ha, ha1, _⟩
              have hrep := (ex61_rep_iff x u hu).mp (ha1 ▸ ha)
              have hσ_12 : (ex61σ.symm x.1).val = 1 ∨ (ex61σ.symm x.1).val = 2 := by
                by_cases h0 : x.1.val = 0
                · left; simp only [ex61σ, Equiv.symm, Equiv.coe_fn_mk, h0, ↓reduceIte]
                · right; have h1 : x.1.val = 1 := by omega
                  simp only [ex61σ, Equiv.symm, Equiv.coe_fn_mk, h1, ↓reduceIte]; rfl
              omega
          · have hbf : (u == v) = false := beq_false_of_ne huv_eq
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hmem
            rcases hmem with ⟨a, ha, b, hb, rfl, rfl⟩
            have h1 := (ex61_rep_iff x u hu).mp ha
            have h2 := (ex61_rep_iff y v hv).mp hb
            rw [hxy] at h1; exact huv_eq (h1.symm.trans h2)
        rw [eq_false hnot_off, false_or]
        simp only [hval_x, hval_y, ex61idxToNat, hxy_val]
        have h01 : x.1.val = 0 ∨ x.1.val = 1 := by omega
        rcases h01 with h0 | h1
        · have ha : x.2.val < 2 := by simpa [vExtDim, ex61ns, h0] using x.2.isLt
          have hb : y.2.val < 2 := by simpa [vExtDim, ex61ns, hxy_val, h0] using y.2.isLt
          simp [h0]; omega
        · have ha : x.2.val < 2 := by simpa [vExtDim, ex61ns, h1] using x.2.isLt
          have hb : y.2.val < 2 := by simpa [vExtDim, ex61ns, hxy_val, h1] using y.2.isLt
          simp [h1]; omega
      · have hblock_eq : vExtBlock ex61A0_perm ex61ns ex61As x.1 x.2 (hxy ▸ y.2) = ex61A0_perm x.1 y.1 := by
          rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
          dsimp only at hxy hx2 ⊢; subst hxy
          unfold vExtBlock; simp [hx2]
        rw [hblock_eq, hA0_pos]
        simp only [ex61Edges, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq]
        have hnot_per : ¬ (((ex61eJson x).val = 1 ∧ (ex61eJson y).val = 2) ∨
            ((ex61eJson x).val = 2 ∧ (ex61eJson y).val = 1) ∨
            ((ex61eJson x).val = 3 ∧ (ex61eJson y).val = 4) ∨
            ((ex61eJson x).val = 4 ∧ (ex61eJson y).val = 3)) := by
          have hne0 : x.1.val ≠ 0 := by omega
          have hne1 : x.1.val ≠ 1 := by omega
          rw [hval_x, hval_y]; dsimp only [ex61idxToNat]; rw [hxy_val]
          simp only [hne0, hne1, ↓reduceIte]
          by_cases h2 : x.1.val = 2 <;> simp only [h2, ↓reduceIte] <;> omega
        simp only [hnot_per, or_false]
        constructor
        · intro hmem
          refine ⟨((ex61σ.symm x.1).val, (ex61σ.symm y.1).val), hmem, ?_⟩
          have heq : (ex61σ.symm y.1).val = (ex61σ.symm x.1).val := by rw [hxy]
          have hnot12 : (ex61σ.symm x.1).val ≠ 1 ∧ (ex61σ.symm x.1).val ≠ 2 := by
            have hne0 : x.1.val ≠ 0 := by omega
            have hne1 : x.1.val ≠ 1 := by omega
            by_cases h2 : x.1.val = 2
            · have h0 : (ex61σ.symm x.1).val = 0 := by simp only [ex61σ, Equiv.symm, Equiv.coe_fn_mk, h2, ↓reduceIte]; rfl
              omega
            · have hi : (ex61σ.symm x.1).val = x.1.val := by simp only [ex61σ, Equiv.symm, Equiv.coe_fn_mk, hne0, hne1, h2, ↓reduceIte]
              omega
          simp only [heq, beq_self_eq_true, ↓reduceIte,
            beq_false_of_ne hnot12.1, beq_false_of_ne hnot12.2, Bool.or_false, Bool.false_eq_true,
            List.mem_map, Prod.mk.injEq]
          have hx_eq_y : (ex61eJson x).val = (ex61eJson y).val := by
            have hax : x.2.val = 0 := by
              have hv1 : vExtDim ex61ns x.1 = 1 := by simp [vExtDim, hx2]
              have := x.2.isLt; omega
            have hay : y.2.val = 0 := by
              have hv1 : vExtDim ex61ns y.1 = 1 := by simp [vExtDim, hxy_val, hx2]
              have := y.2.isLt; omega
            rw [hval_x, hval_y]; dsimp only [ex61idxToNat]; rw [hxy_val]; split_ifs <;> omega
          exact ⟨(ex61eJson x).val, (ex61_rep_iff x _ (ex61σ.symm x.1).isLt).mpr rfl, rfl, hx_eq_y⟩
        · rintro ⟨⟨u, v⟩, huv, hmem⟩
          obtain ⟨hu, hv⟩ := hhost_edges_bounds (u, v) huv
          by_cases huv_eq : u = v
          · subst huv_eq
            simp only [beq_self_eq_true, ↓reduceIte] at hmem
            by_cases hu12 : u = 1 ∨ u = 2
            · rcases hu12 with rfl | rfl <;> simp at hmem
            · have hbf : (u == 1 || u == 2) = false := by
                simp [beq_false_of_ne (fun h => hu12 (Or.inl h)), beq_false_of_ne (fun h => hu12 (Or.inr h))]
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hmem
              rcases hmem with ⟨a, ha, ha1, _⟩
              have h1 := (ex61_rep_iff x u hu).mp (ha1 ▸ ha)
              rw [← hxy, h1]; exact huv
          · have hbf : (u == v) = false := beq_false_of_ne huv_eq
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hmem
            rcases hmem with ⟨a, ha, b, hb, rfl, rfl⟩
            have h1 := (ex61_rep_iff x u hu).mp ha
            have h2 := (ex61_rep_iff y v hv).mp hb
            rw [hxy] at h1; exact absurd (h1.symm.trans h2) huv_eq
    · simp only [hxy, ↓reduceDIte, Subfield.coe_mul]
      have hpos_iff_A0 : 0 < ((ex61A0_perm x.1 y.1 : ex61K) : ℝ) * ((vExtU ex61ns ex61us x.1 x.2 : ex61K) : ℝ) *
          ((vExtV ex61ns ex61vs y.1 y.2 : ex61K) : ℝ) ↔ 0 < ((ex61A0_perm x.1 y.1 : ex61K) : ℝ) := by
        have hu := hu_pos x.1 x.2; have hv := hv_pos y.1 y.2
        constructor
        · intro h; exact pos_of_mul_pos_left (pos_of_mul_pos_left h (le_of_lt hv)) (le_of_lt hu)
        · intro h; exact mul_pos (mul_pos h hu) hv
      rw [hpos_iff_A0, hA0_pos]
      simp only [ex61Edges, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false, Prod.mk.injEq]
      have hnot_per : ¬ (((ex61eJson x).val = 1 ∧ (ex61eJson y).val = 2) ∨
          ((ex61eJson x).val = 2 ∧ (ex61eJson y).val = 1) ∨
          ((ex61eJson x).val = 3 ∧ (ex61eJson y).val = 4) ∨
          ((ex61eJson x).val = 4 ∧ (ex61eJson y).val = 3)) := by
        change ¬ ((ex61idxToNat x = 1 ∧ ex61idxToNat y = 2) ∨ (ex61idxToNat x = 2 ∧ ex61idxToNat y = 1) ∨
          (ex61idxToNat x = 3 ∧ ex61idxToNat y = 4) ∨ (ex61idxToNat x = 4 ∧ ex61idxToNat y = 3))
        have hne_val : x.1.val ≠ y.1.val := fun h => hxy (Fin.ext h)
        have hcls : ∀ (z : ex61Idx), (ex61idxToNat z = 1 ∨ ex61idxToNat z = 2 → z.1.val = 0) ∧
            (ex61idxToNat z = 3 ∨ ex61idxToNat z = 4 → z.1.val = 1) := fun z => by
          dsimp only [ex61idxToNat]
          by_cases h0 : z.1.val = 0
          · have hz : z.2.val < 2 := by simpa [vExtDim, ex61ns, h0] using z.2.isLt
            simp [h0]; omega
          · by_cases h1 : z.1.val = 1
            · have hz : z.2.val < 2 := by simpa [vExtDim, ex61ns, h1] using z.2.isLt
              simp [h1]; omega
            · by_cases h2 : z.1.val = 2
              · simp [h2]
              · simp [h0, h1, h2]
        have hx := hcls x; have hy := hcls y
        omega
      simp only [hnot_per, or_false]
      have hne_sig : (ex61σ.symm x.1).val ≠ (ex61σ.symm y.1).val := fun h => hxy (ex61σ.symm.injective (Fin.ext h))
      constructor
      · intro hmem
        refine ⟨((ex61σ.symm x.1).val, (ex61σ.symm y.1).val), hmem, ?_⟩
        simp only [beq_false_of_ne hne_sig, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
          List.mem_map, Prod.mk.injEq]
        exact ⟨(ex61eJson x).val, (ex61_rep_iff x _ (ex61σ.symm x.1).isLt).mpr rfl,
          (ex61eJson y).val, (ex61_rep_iff y _ (ex61σ.symm y.1).isLt).mpr rfl, rfl, rfl⟩
      · rintro ⟨⟨u, v⟩, huv, hmem⟩
        obtain ⟨hu, hv⟩ := hhost_edges_bounds (u, v) huv
        by_cases huv_eq : u = v
        · subst huv_eq
          simp only [beq_self_eq_true, ↓reduceIte] at hmem
          by_cases hu12 : u = 1 ∨ u = 2
          · rcases hu12 with rfl | rfl <;> simp at hmem
          · have hbf : (u == 1 || u == 2) = false := by
              simp [beq_false_of_ne (fun h => hu12 (Or.inl h)), beq_false_of_ne (fun h => hu12 (Or.inr h))]
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hmem
            rcases hmem with ⟨a, ha, ha1, ha2⟩
            have h1 := (ex61_rep_iff x u hu).mp (ha1 ▸ ha)
            have h2 := (ex61_rep_iff y u hu).mp (ha2 ▸ ha)
            exact absurd (h1.trans h2.symm) hne_sig
        · have hbf : (u == v) = false := beq_false_of_ne huv_eq
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hmem
          rcases hmem with ⟨a, ha, b, hb, rfl, rfl⟩
          have h1 := (ex61_rep_iff x u hu).mp ha
          have h2 := (ex61_rep_iff y v hv).mp hb
          rw [h1, h2]; exact huv
  refine ⟨hpos, fun i j => ?_⟩
  rw [← hpos i j]
  exact ⟨fun hne => lt_of_le_of_ne (ex61_zHG i j).2 hne.symm, ne_of_gt⟩

private lemma ex61_edges_bounds_prop : ∀ p ∈ ex61Edges, p.1 < 247 ∧ p.2 < 247 := by
  have h := ex61Edges_bounds; rw [List.all_eq_true] at h
  intro p hp; simpa [Bool.and_eq_true, decide_eq_true_eq] using h p hp

private lemma ex61_nnz : matrixNnz (ex61A.map (algebraMap ℚ ℝ)) = 457 := by
  rw [matrixNnz_eq_of_edgeList _ ex61Edges ex61_supp.2 ex61_edges_bounds_prop
    (edges_nodup_of_checkEdgesNodupT8 (by omega) ex61Edges ex61_edges_bounds_prop ex61Edges_nodup_chk),
    ex61Edges_len]

private lemma ex61_prim_k0 :
    IsPrimitive (ex61A.map (algebraMap ℚ ℝ)) ∧
    HasExactPrimitivityExp (ex61A.map (algebraMap ℚ ℝ)) 233 := by
  have hA233_pos : ∀ i j : Fin 247, 0 < ((ex61A.map (algebraMap ℚ ℝ)) ^ 233) i j :=
    all_pos_of_singleHubT8 (by omega) (fun i j => (ex61_zHG i j).2) ex61Edges ex61_supp.1 ex61_edges_bounds_prop
      1 (by omega) 117 116 233 (by omega) ex61_hub_rev ex61_hub_fwd
  have hA232_zero : ((ex61A.map (algebraMap ℚ ℝ)) ^ 232) ⟨78, by omega⟩ ⟨224, by omega⟩ = 0 :=
    zero_entry_of_checkFalseT8 (by omega) ex61Edges ex61_supp.2 ex61_edges_bounds_prop
      232 78 224 (by omega) (by omega) ex61_zero_wit
  exact ⟨⟨by omega, fun i j => (ex61_zHG i j).2, 233, by omega, hA233_pos⟩,
    ⟨by omega, hA233_pos, fun _ => ⟨⟨78, by omega⟩, ⟨224, by omega⟩, hA232_zero⟩⟩⟩

private lemma ex61_sim_Q :
    MatrixSimilar ex61A (blockDiagMat (rfl : 245 + 2 = 247) ex61A0_Q ex61M2_Q) := by
  let Cs : (i : Fin 2) → Matrix (Fin (ex61ns i - 1)) (Fin (ex61ns i - 1)) ex61K := fun _ => !![-ex61twoK]
  have hright_per : ∀ (i : Fin 2) (j : Fin (ex61ns i)), ∑ t, ex61As i j t * ex61us i t = ex61twoK * ex61us i j := by
    intro i; fin_cases i <;>
      (intro j; fin_cases j <;> (dsimp only [ex61ns]; rw [Fin.sum_univ_two]; simp [ex61As, ex61Aper, ex61us, ex61uper]))
  have hnorm_per : ∀ i : Fin 2, ∑ t, ex61vs i t * ex61us i t = 1 := by
    intro i; fin_cases i <;>
      (change ∑ t : Fin 2, ex61vper t * ex61uper t = 1; rw [Fin.sum_univ_two];
       simp only [ex61vper, ex61uper, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one];
       apply ratEquivBot.symm.injective; simp only [map_add, map_one, ex61halfK, RingEquiv.symm_apply_apply]; norm_num)
  have hCs_per : ∀ i : Fin 2, ∃ (hm' : (ex61ns i - 1) + 1 = ex61ns i)
      (Pi : Matrix (Fin (ex61ns i)) (Fin (ex61ns i)) ex61K),
      IsUnit Pi.det ∧
      (∀ j : Fin (ex61ns i - 1), ∑ t, ex61vs i t * Pi t (Fin.cast hm' j.castSucc) = 0) ∧
      ex61As i * Pi = Pi * blockDiagMat hm' (Cs i) (fun _ _ => ex61twoK) := by
    let Pper : Matrix (Fin 2) (Fin 2) ex61K := !![1, 1; -1, 1]
    have hPdet : IsUnit Pper.det := by
      have hd : Pper.det = ex61twoK := by
        apply ratEquivBot.symm.injective
        simp only [Pper, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, map_sub, map_mul, map_neg, map_one, ex61twoK,
          RingEquiv.symm_apply_apply]
        norm_num
      rw [hd]; exact isUnit_iff_exists_inv.mpr ⟨ex61halfK, by apply ratEquivBot.symm.injective; simp [ex61twoK, ex61halfK]⟩
    intro i; fin_cases i <;> refine ⟨rfl, Pper, hPdet, ?_, ?_⟩
    · intro j; fin_cases j; dsimp only [ex61ns]; rw [Fin.sum_univ_two]; simp [ex61vs, ex61vper, Pper]
    · refine Matrix.ext fun a b => ?_; fin_cases a <;> fin_cases b <;>
        (dsimp only [ex61ns]; simp [ex61As, ex61Aper, Pper, Cs, blockDiagMat, Matrix.mul_apply, Fin.sum_univ_two])
    · intro j; fin_cases j; dsimp only [ex61ns]; rw [Fin.sum_univ_two]; simp [ex61vs, ex61vper, Pper]
    · refine Matrix.ext fun a b => ?_; fin_cases a <;> fin_cases b <;>
        (dsimp only [ex61ns]; simp [ex61As, ex61Aper, Pper, Cs, blockDiagMat, Matrix.mul_apply, Fin.sum_univ_two])
  obtain ⟨d_rem, hd_rem, C_all, ⟨eRem, hC_sim⟩, hVR_sim⟩ :=
    vertexMatSigma_similar (r := 2) (m := 245) (by omega) ex61_diag hright_per hnorm_per Cs hCs_per
  let eIdx := Fintype.equivFin ex61Idx
  have hN_eq : Fintype.card ex61Idx = 247 := ex61_card_Idx
  let σ_fin : Equiv.Perm (Fin 247) := ((finCongr hN_eq).symm.trans eIdx.symm).trans ex61eJson
  have hA_eq_perm : ex61A_bot = (((vertexMatSigma ex61A0_perm ex61ns ex61As ex61us ex61vs).reindex eIdx eIdx).reindex
      (finCongr hN_eq) (finCongr hN_eq)).reindex σ_fin σ_fin := by
    refine Matrix.ext fun i j => ?_
    simp [ex61A_bot, σ_fin, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hd_rem_eq : d_rem = 2 := by rw [hN_eq] at hd_rem; omega
  have hC_diag : MatrixSimilar (C_all.reindex (finCongr hd_rem_eq) (finCongr hd_rem_eq))
      (blockDiagMat (rfl : 1 + 1 = 2) !![-ex61twoK] !![-ex61twoK]) := by
    let e2 : (Σ i : Fin 2, Fin (ex61ns i - 1)) ≃ Fin 2 :=
      { toFun := fun x => x.1
        invFun := fun i => ⟨i, ⟨0, by dsimp [ex61ns]; omega⟩⟩
        left_inv := by
          rintro ⟨i, a⟩
          have : a = ⟨0, by dsimp [ex61ns]; omega⟩ := Fin.ext (by have := a.isLt; dsimp [ex61ns] at this; dsimp; omega)
          subst this; rfl
        right_inv := fun i => rfl }
    have hre1 : MatrixSimilar (C_all.reindex (finCongr hd_rem_eq) (finCongr hd_rem_eq))
        (((directSumMat Cs).reindex eRem eRem).reindex (finCongr hd_rem_eq) (finCongr hd_rem_eq)) :=
      ex61_matrixSimilar_reindex_equiv (finCongr hd_rem_eq) hC_sim
    let τ : Equiv.Perm (Fin 2) := (e2.symm.trans (eRem.trans (finCongr hd_rem_eq))).symm
    have hre2 : (((directSumMat Cs).reindex eRem eRem).reindex (finCongr hd_rem_eq) (finCongr hd_rem_eq)).reindex τ τ =
        blockDiagMat (rfl : 1 + 1 = 2) !![-ex61twoK] !![-ex61twoK] := by
      refine Matrix.ext fun a b => ?_
      fin_cases a <;> fin_cases b <;>
        simp [τ, e2, directSumMat, Cs, blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply]
    have hre3 := matrixSimilar_reindex_perm τ (((directSumMat Cs).reindex eRem eRem).reindex (finCongr hd_rem_eq) (finCongr hd_rem_eq))
    rw [hre2] at hre3
    exact matrixSimilar_trans hre1 (matrixSimilar_symm hre3)
  have h1 : MatrixSimilar ex61A_bot
      (((vertexMatSigma ex61A0_perm ex61ns ex61As ex61us ex61vs).reindex eIdx eIdx).reindex (finCongr hN_eq) (finCongr hN_eq)) := by
    rw [hA_eq_perm]; exact matrixSimilar_reindex_perm σ_fin _
  have h2 : MatrixSimilar
      (((vertexMatSigma ex61A0_perm ex61ns ex61As ex61us ex61vs).reindex eIdx eIdx).reindex (finCongr hN_eq) (finCongr hN_eq))
      ((blockDiagMat hd_rem ex61A0_perm C_all).reindex (finCongr hN_eq) (finCongr hN_eq)) :=
    ex61_matrixSimilar_reindex_equiv (finCongr hN_eq) hVR_sim
  have h3 : (blockDiagMat hd_rem ex61A0_perm C_all).reindex (finCongr hN_eq) (finCongr hN_eq) =
      blockDiagMat (rfl : 245 + 2 = 247) ex61A0_perm (C_all.reindex (finCongr hd_rem_eq) (finCongr hd_rem_eq)) :=
    ex61_blockDiagMat_reindex_congr hd_rem (rfl : 245 + 2 = 247) hd_rem_eq hN_eq ex61A0_perm C_all
  have hA0_sim : MatrixSimilar ex61A0_perm ex61A0_bot := matrixSimilar_reindex_perm ex61σ ex61A0_bot
  have h4 : MatrixSimilar
      (blockDiagMat (rfl : 245 + 2 = 247) ex61A0_perm (C_all.reindex (finCongr hd_rem_eq) (finCongr hd_rem_eq)))
      (blockDiagMat (rfl : 245 + 2 = 247) ex61A0_bot (blockDiagMat (rfl : 1 + 1 = 2) !![-ex61twoK] !![-ex61twoK])) :=
    ex61_matrixSimilar_blockDiagMat (rfl : 245 + 2 = 247) hA0_sim hC_diag
  have hbot_sim : MatrixSimilar ex61A_bot
      (blockDiagMat (rfl : 245 + 2 = 247) ex61A0_bot (blockDiagMat (rfl : 1 + 1 = 2) !![-ex61twoK] !![-ex61twoK])) :=
    matrixSimilar_trans h1 (matrixSimilar_trans (h3 ▸ h2) h4)
  have hQ := matrixSimilar_map_ringEquiv ratEquivBot.symm hbot_sim
  have hmap_bd : (blockDiagMat (rfl : 245 + 2 = 247) ex61A0_bot
      (blockDiagMat (rfl : 1 + 1 = 2) !![-ex61twoK] !![-ex61twoK])).map ratEquivBot.symm =
      blockDiagMat (rfl : 245 + 2 = 247) ex61A0_Q ex61M2_Q := by
    let M2_K : Matrix (Fin 2) (Fin 2) ex61K := blockDiagMat (rfl : 1 + 1 = 2) !![-ex61twoK] !![-ex61twoK]
    have hM2_map : M2_K.map ratEquivBot.symm = ex61M2_Q := by
      refine Matrix.ext fun x y => ?_
      rw [Matrix.map_apply]
      have hneg2 : ratEquivBot.symm (-ex61twoK) = -2 := by
        rw [map_neg]; exact congrArg Neg.neg (ratEquivBot.symm_apply_apply 2)
      fin_cases x <;> fin_cases y <;> simp [M2_K, ex61M2_Q, blockDiagMat, hneg2]
    change (blockDiagMat (rfl : 245 + 2 = 247) ex61A0_bot M2_K).map ratEquivBot.symm = _
    rw [ex61_blockDiagMat_map ratEquivBot.symm (map_zero _) (rfl : 245 + 2 = 247) ex61A0_bot M2_K, hM2_map]
    rfl
  rwa [hmap_bd] at hQ

private lemma ex61_A0_char :
    ex61A0_Q.charpoly =
      Polynomial.X ^ 242 * ((Polynomial.X - Polynomial.C (31 / 10 : ℚ)) *
        (Polynomial.X - Polynomial.C (29 / 10 : ℚ)) * (Polynomial.X + Polynomial.C (2 : ℚ))) := by
  let Λ0 : Fin 3 → ℂ := ![(31 / 10 : ℂ), (29 / 10 : ℂ), -2]
  let q0R : Polynomial ℝ := 1 - Polynomial.C 4 * Polynomial.X - Polynomial.C (301 / 100) * Polynomial.X ^ 2 +
    Polynomial.C (899 / 50) * Polynomial.X ^ 3
  have hq0_int : intPolyToReal [100, -400, -301, 1798] = Polynomial.C (100 : ℝ) * q0R := by
    simp only [intPolyToReal, q0R, Int.cast_ofNat, Int.cast_neg]
    have h100 : (Polynomial.C (100 : ℝ) : Polynomial ℝ) * Polynomial.C (301 / 100) = Polynomial.C 301 := by
      rw [← map_mul]; norm_num
    have h100b : (Polynomial.C (100 : ℝ) : Polynomial ℝ) * Polynomial.C (899 / 50) = Polynomial.C 1798 := by
      rw [← map_mul]; norm_num
    have h100c : (Polynomial.C (100 : ℝ) : Polynomial ℝ) * Polynomial.C 4 = Polynomial.C 400 := by
      rw [← map_mul]; norm_num
    have hC400 : (Polynomial.C (-400 : ℝ) : Polynomial ℝ) = -Polynomial.C 400 := by rw [← map_neg]
    have hC301 : (Polynomial.C (-301 : ℝ) : Polynomial ℝ) = -Polynomial.C 301 := by rw [← map_neg]
    rw [hC400, hC301]
    linear_combination (Polynomial.X) * h100c + (Polynomial.X ^ 2) * h100 - (Polynomial.X ^ 3) * h100b
  have hdet0 := ex61Spec.det_eq ex61Spec_valid 100 (by norm_num) [100, -400, -301, 1798] q0R hq0_int ex61Spec_det_chk
  have hA0_det : (charMatRecip (ex61A0_Q.map (algebraMap ℚ ℝ))).det = q0R := by
    have hre : charMatRecip (ex61A0_Q.map (algebraMap ℚ ℝ)) =
        (charMatRecip ((ex61Spec.matQ ex61Spec_valid).map (algebraMap ℚ ℝ))).reindex ex61eDim ex61eDim := by
      refine Matrix.ext fun i j => ?_
      have h1 := congrFun (congrFun (ex61Spec.matQ_map_real ex61Spec_valid) (ex61eDim.symm i)) (ex61eDim.symm j)
      simp only [charMatRecip, ex61A0_Q, ex61A0_bot, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        EmbeddingLike.apply_eq_iff_eq, eq_ratCast] at h1 ⊢
      have h2 := ratEquivBot_coe (ratEquivBot.symm (ex61Spec.matBot ex61Spec_valid (ex61eDim.symm i) (ex61eDim.symm j)))
      rw [ratEquivBot.apply_symm_apply] at h2
      rw [← h2, h1]; rfl
    rw [hre, Matrix.det_reindex_self, hdet0]
  have hnz0 : ∀ j : Fin 3, Λ0 j ≠ 0 := by intro j; fin_cases j <;> simp [Λ0]
  have hq0_map : q0R.map Complex.ofRealHom = qPoly Λ0 := by
    simp only [q0R, qPoly, Λ0, Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Complex.ofRealHom_eq_coe, Complex.ofReal_div, Complex.ofReal_ofNat]
    have h1 : (Polynomial.C (31 / 10 : ℂ) : Polynomial ℂ) + Polynomial.C (29 / 10) + Polynomial.C (-2) = Polynomial.C 4 := by
      rw [← map_add, ← map_add]; norm_num
    have h2 : (Polynomial.C (31 / 10 : ℂ) : Polynomial ℂ) * Polynomial.C (29 / 10) +
        Polynomial.C (31 / 10) * Polynomial.C (-2) + Polynomial.C (29 / 10) * Polynomial.C (-2) = -Polynomial.C (301 / 100) := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, ← map_neg]; norm_num
    have h3 : (Polynomial.C (31 / 10 : ℂ) : Polynomial ℂ) * Polynomial.C (29 / 10) * Polynomial.C (-2) = -Polynomial.C (899 / 50) := by
      rw [← map_mul, ← map_mul, ← map_neg]; norm_num
    linear_combination Polynomial.X * h1 - Polynomial.X ^ 2 * h2 + Polynomial.X ^ 3 * h3
  have hspec0 : HasNonzeroSpectrum (ex61A0_Q.map (algebraMap ℚ ℝ)) Λ0 := by
    rw [hasNonzeroSpectrum_iff_det_charMatRecip _ Λ0 hnz0, hA0_det, hq0_map]
  have hpQ0 : ((Polynomial.X - Polynomial.C (31 / 10 : ℚ)) *
      (Polynomial.X - Polynomial.C (29 / 10 : ℚ)) * (Polynomial.X + Polynomial.C (2 : ℚ))).map (algebraMap ℚ ℂ) = pPoly Λ0 := by
    simp [pPoly, Λ0, Fin.prod_univ_three, sub_eq_add_neg]
  exact charpoly_rat_of_hasNonzeroSpectrum ex61A0_Q Λ0 _ hspec0 hpQ0

private lemma ex61_charpoly_of_similar_blockDiag {m k N : ℕ} (h : m + k = N)
    (A : Matrix (Fin N) (Fin N) ℚ) (B : Matrix (Fin m) (Fin m) ℚ) (C : Matrix (Fin k) (Fin k) ℚ)
    (hsim : MatrixSimilar A (blockDiagMat h B C)) :
    A.charpoly = B.charpoly * C.charpoly :=
  (matrixSimilar_charpoly hsim).trans (charpoly_blockDiagMat_pub h B C)

private lemma ex61_hasNonzeroSpectrum_of_rat_charpoly {d k : ℕ} (M : Matrix (Fin d) (Fin d) ℚ)
    (Λ : Fin k → ℂ) (hk : k ≤ d) (hnz : ∀ j, Λ j ≠ 0) (p : Polynomial ℚ)
    (hchar : M.charpoly = Polynomial.X ^ (d - k) * p)
    (hp : p.map (algebraMap ℚ ℂ) = pPoly Λ) :
    HasNonzeroSpectrum (M.map (algebraMap ℚ ℝ)) Λ := by
  refine ⟨hnz, hk, ?_⟩
  have hmap : (M.map (algebraMap ℚ ℝ)).map Complex.ofReal = M.map (algebraMap ℚ ℂ) := by
    refine Matrix.ext fun i j => by simp
  rw [hmap, Matrix.charpoly_map, hchar, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, hp]

private lemma ex61_M2_char :
    ex61M2_Q.charpoly = (Polynomial.X + Polynomial.C (2 : ℚ)) * (Polynomial.X + Polynomial.C (2 : ℚ)) := by
  rw [ex61M2_Q, charpoly_blockDiagMat_pub (rfl : 1 + 1 = 2)]
  have h1 : (!![(-2 : ℚ)] : Matrix (Fin 1) (Fin 1) ℚ).charpoly = Polynomial.X + Polynomial.C 2 := by
    simp [Matrix.charpoly, Matrix.charmatrix, sub_eq_add_neg]
  rw [h1]

private lemma ex61_A_char :
    ex61A.charpoly =
      Polynomial.X ^ (247 - 5) * ((Polynomial.X - Polynomial.C (31 / 10 : ℚ)) *
        (Polynomial.X - Polynomial.C (29 / 10 : ℚ)) *
        (Polynomial.X + Polynomial.C (2 : ℚ)) * (Polynomial.X + Polynomial.C (2 : ℚ)) *
        (Polynomial.X + Polynomial.C (2 : ℚ))) := by
  rw [ex61_charpoly_of_similar_blockDiag (rfl : 245 + 2 = 247) ex61A ex61A0_Q ex61M2_Q ex61_sim_Q,
    ex61_A0_char, ex61_M2_char]
  change Polynomial.X ^ 242 * _ * _ = Polynomial.X ^ 242 * _
  generalize (Polynomial.X : Polynomial ℚ) ^ 242 = xPow
  ring

private lemma ex61_spec_A :
    HasNonzeroSpectrum (ex61A.map (algebraMap ℚ ℝ)) ![(31 / 10 : ℂ), (29 / 10 : ℂ), -2, -2, -2] := by
  set Λ : Fin 5 → ℂ := ![(31 / 10 : ℂ), (29 / 10 : ℂ), -2, -2, -2]
  refine ex61_hasNonzeroSpectrum_of_rat_charpoly ex61A Λ (by omega)
    (by intro j; fin_cases j <;> simp [Λ]) _ ex61_A_char ?_
  simp only [pPoly, Λ, Fin.prod_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, map_neg, eq_ratCast, Rat.cast_div, Rat.cast_ofNat, sub_neg_eq_add]

private lemma ex61_rank_A :
    Matrix.rank (ex61A + (2 : ℚ) • (1 : Matrix (Fin 247) (Fin 247) ℚ)) = 244 := by
  let p : Polynomial ℚ := Polynomial.X + Polynomial.C (2 : ℚ)
  have haeval_eq : ∀ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ),
      Polynomial.aeval M p = M + (2 : ℚ) • (1 : Matrix (Fin d) (Fin d) ℚ) := fun M => by
    simp [p, Algebra.algebraMap_eq_smul_one]
  rw [← haeval_eq ex61A, matrixSimilar_rank (matrixSimilar_aeval ex61_sim_Q p),
    blockDiagMat_aeval (rfl : 245 + 2 = 247) ex61A0_Q ex61M2_Q p,
    blockDiagMat_rank (rfl : 245 + 2 = 247)]
  have hM2_zero : Polynomial.aeval ex61M2_Q p = 0 := by
    rw [haeval_eq ex61M2_Q]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [ex61M2_Q, blockDiagMat]
  have hM2_rk : Matrix.rank (Polynomial.aeval ex61M2_Q p) = 0 := by
    rw [hM2_zero]; simp [Matrix.rank]
  let q0 : Polynomial ℚ := Polynomial.X ^ 242 * ((Polynomial.X - Polynomial.C (31 / 10 : ℚ)) *
    (Polynomial.X - Polynomial.C (29 / 10 : ℚ)))
  have hchar_fac : ex61A0_Q.charpoly = p * q0 := by
    rw [ex61_A0_char]; simp only [p, q0]
    generalize (Polynomial.X : Polynomial ℚ) ^ 242 = xPow
    ring
  have hcop_X : IsCoprime p (Polynomial.X : Polynomial ℚ) :=
    ⟨Polynomial.C (1 / 2), Polynomial.C (-1 / 2), by
      have h1 : (Polynomial.C (1 / 2 : ℚ) : Polynomial ℚ) * Polynomial.C 2 = 1 := by rw [← map_mul]; norm_num
      have h2 : (Polynomial.C (1 / 2 : ℚ) : Polynomial ℚ) + Polynomial.C (-1 / 2) = 0 := by rw [← map_add]; norm_num
      dsimp only [p]; linear_combination h1 + Polynomial.X * h2⟩
  have hcop_31 : IsCoprime p (Polynomial.X - Polynomial.C (31 / 10 : ℚ)) :=
    ⟨Polynomial.C (10 / 51), Polynomial.C (-10 / 51), by
      have h1 : (Polynomial.C (10 / 51 : ℚ) : Polynomial ℚ) * Polynomial.C 2 -
          Polynomial.C (-10 / 51) * Polynomial.C (31 / 10) = 1 := by rw [← map_mul, ← map_mul, ← map_sub]; norm_num
      have h2 : (Polynomial.C (10 / 51 : ℚ) : Polynomial ℚ) + Polynomial.C (-10 / 51) = 0 := by rw [← map_add]; norm_num
      dsimp only [p]; linear_combination h1 + Polynomial.X * h2⟩
  have hcop_29 : IsCoprime p (Polynomial.X - Polynomial.C (29 / 10 : ℚ)) :=
    ⟨Polynomial.C (10 / 49), Polynomial.C (-10 / 49), by
      have h1 : (Polynomial.C (10 / 49 : ℚ) : Polynomial ℚ) * Polynomial.C 2 -
          Polynomial.C (-10 / 49) * Polynomial.C (29 / 10) = 1 := by rw [← map_mul, ← map_mul, ← map_sub]; norm_num
      have h2 : (Polynomial.C (10 / 49 : ℚ) : Polynomial ℚ) + Polynomial.C (-10 / 49) = 0 := by rw [← map_add]; norm_num
      dsimp only [p]; linear_combination h1 + Polynomial.X * h2⟩
  have hcop : IsCoprime p q0 := (hcop_X.pow_right (n := 242)).mul_right (hcop_31.mul_right hcop_29)
  have hpmon : p.Monic := by
    have : p = Polynomial.X - Polynomial.C (-2 : ℚ) := by simp [p, sub_eq_add_neg]
    rw [this]; exact Polynomial.monic_X_sub_C (-2 : ℚ)
  have hpdeg : p.natDegree = 1 := by
    have : p = Polynomial.X - Polynomial.C (-2 : ℚ) := by simp [p, sub_eq_add_neg]
    rw [this]; exact Polynomial.natDegree_X_sub_C (-2 : ℚ)
  have hA0_rk := rank_aeval_of_charpoly_mul_coprime ex61A0_Q p q0 hchar_fac hcop hpmon
  rw [hA0_rk, hpdeg, hM2_rk]

theorem example_6_1_laffey_meehan_cert_proved :
    let Λ : Fin 5 → ℂ := ![(31 / 10 : ℂ), (29 / 10 : ℂ), -2, -2, -2]
    ∃ A : Matrix (Fin 247) (Fin 247) ℚ,
      MatrixOverRNonneg (zHalfGamma (1 / 10 : ℝ)) (A.map (algebraMap ℚ ℝ)) ∧
      matrixNnz (A.map (algebraMap ℚ ℝ)) = 457 ∧
      IsPrimitive (A.map (algebraMap ℚ ℝ)) ∧
      HasExactPrimitivityExp (A.map (algebraMap ℚ ℝ)) 233 ∧
      HasNonzeroSpectrum (A.map (algebraMap ℚ ℝ)) Λ ∧
      Matrix.rank (A + (2 : ℚ) • (1 : Matrix (Fin 247) (Fin 247) ℚ)) = 244 :=
  ⟨ex61A, ex61_zHG, ex61_nnz, ex61_prim_k0.1, ex61_prim_k0.2, ex61_spec_A, ex61_rank_A⟩

end BoyleHandelmanGSC.Examples
