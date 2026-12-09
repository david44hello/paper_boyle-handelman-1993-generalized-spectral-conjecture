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

/-! ### Part 1: Generic `SubdivCertSpec` -> `subdivAdj` over `ℚ`, support edges, determinant, and eigenvectors -/

/-- Computable certificate specification for a rational subdivision matrix (`1 ≤ ks j`). -/
structure SubdivCertSpec where
  r : ℕ
  L : ℕ
  dStar : ℕ
  aMin : ℕ
  d0Min : ℕ
  ks : List ℕ
  wsNum : List ℤ
  wsDen : List ℤ
  aDen : ℤ
  aNum : List ℤ
  d0Den : ℤ
  d0Num : List ℤ
  vDen : ℤ
  vsNum : List (List ℤ)
  vRNum : List ℤ

def checkAllPos (xs : List ℤ) : Bool :=
  xs.all (fun x => decide (0 < x))

def checkThreshList (thr : ℕ) : ℕ → List ℤ → Bool
  | _, [] => true
  | idx, x :: xs =>
    (if idx + 1 < thr then x == 0 else decide (0 < x)) && checkThreshList thr (idx + 1) xs

def checkVsList : List ℕ → List (List ℤ) → Bool
  | [], [] => true
  | k :: ks, v :: vs => (v.length == k) && checkAllPos v && checkVsList ks vs
  | _, _ => false

def SubdivCertSpec.valid (s : SubdivCertSpec) : Bool :=
  decide (3 ≤ s.L) && decide (2 ≤ s.dStar) && decide (s.dStar ≤ s.L - 1) &&
  decide (2 ≤ s.aMin) && decide (2 ≤ s.d0Min) &&
  (s.ks.length == s.r) && (s.wsNum.length == s.r) && (s.wsDen.length == s.r) &&
  (s.vsNum.length == s.r) &&
  (s.aNum.length == s.L - 1) && (s.d0Num.length == s.dStar) && (s.vRNum.length == s.dStar) &&
  decide (0 < s.aDen) && decide (0 < s.d0Den) && decide (0 < s.vDen) &&
  s.ks.all (fun k => decide (1 ≤ k) && decide (k ≤ s.dStar)) &&
  checkAllPos s.wsNum && checkAllPos s.wsDen &&
  checkAllPos s.vRNum &&
  checkVsList s.ks s.vsNum &&
  checkThreshList s.aMin 0 s.aNum &&
  checkThreshList s.d0Min 0 s.d0Num

/-- Computable `zOffset` on `List ℕ` matching `zOffsetGen`. -/
def zOffsetList : List ℕ → ℕ → ℕ
  | [], _ => 0
  | _, 0 => 0
  | k :: ks, j + 1 => (k - 1) + zOffsetList ks j

/-- Exact duplicate-free edge list of `subdivAdj` for `1 ≤ ks j` and threshold support `aMin, d0Min`. -/
def subdivEdgeListThr (r L dStar aMin d0Min : ℕ) (ks : List ℕ) : List (ℕ × ℕ) :=
  let yStart := r + 2
  let xStart := r + L
  let zStart := r + 2 * L - 2
  let uStart := ks.sum + 2 * L - 2
  let e_v0v0 : List (ℕ × ℕ) :=
    ((List.finRange r).flatMap fun j =>
      let k := ks.getD j.val 0
      if k == 1 then [(j.val + 1, 0), (j.val + 1, j.val + 1), (j.val + 1, j.val + 2)]
      else [(j.val + 1, 0)]) ++ [(r + 1, 0)]
  let e_0y : List (ℕ × ℕ) :=
    ((List.finRange (L - 2)).filter (fun p => decide (aMin ≤ p.val + 2))).map (fun p => (0, yStart + p.val))
  let e_jy : List (ℕ × ℕ) :=
    (List.finRange r).flatMap fun j =>
      (List.finRange (ks.getD j.val 0 - 1)).map (fun p => (j.val + 1, yStart + p.val))
  let e_R1y : List (ℕ × ℕ) :=
    (List.finRange (dStar - 1)).map (fun p => (r + 1, yStart + p.val))
  let e_0x : List (ℕ × ℕ) := [(0, xStart)]
  let e_jZ : List (ℕ × ℕ) :=
    (List.finRange r).flatMap fun j =>
      if 2 ≤ ks.getD j.val 0 then [(j.val + 1, zStart + zOffsetList ks j.val)] else []
  let e_R1u : List (ℕ × ℕ) :=
    ((List.finRange (dStar - 1)).filter (fun p => decide (d0Min ≤ p.val + 2))).map (fun p => (r + 1, uStart + p.val))
  let e_Y : List (ℕ × ℕ) :=
    (yStart, 0) :: (List.finRange (L - 3)).map (fun q => (yStart + q.val + 1, yStart + q.val))
  let e_X : List (ℕ × ℕ) :=
    (xStart + (L - 3), 1) :: (List.finRange (L - 3)).map (fun p => (xStart + p.val, xStart + p.val + 1))
  let e_Z : List (ℕ × ℕ) :=
    (List.finRange r).flatMap fun j =>
      let k := ks.getD j.val 0
      if 2 ≤ k then
        let b := zStart + zOffsetList ks j.val
        let last := b + (k - 2)
        (last, j.val + 1) :: (last, j.val + 2) ::
          (List.finRange (k - 2)).map (fun p => (b + p.val, b + p.val + 1))
      else []
  let e_U : List (ℕ × ℕ) :=
    (uStart, r + 1) :: (List.finRange (dStar - 2)).map (fun q => (uStart + q.val + 1, uStart + q.val))
  e_v0v0 ++ e_0y ++ e_jy ++ e_R1y ++ e_0x ++ e_jZ ++ e_R1u ++ e_Y ++ e_X ++ e_Z ++ e_U

/-- Helper lemmas connecting list checkers to element properties. -/
lemma list_getD_eq_getElem {α : Type*} (xs : List α) (d : α) (i : ℕ) (hi : i < xs.length) :
    xs.getD i d = xs[i]'hi := by
  simp [List.getD, hi]

lemma checkAllPos_spec (xs : List ℤ) (h : checkAllPos xs = true) :
    ∀ (i : ℕ) (hi : i < xs.length), 0 < xs[i]'hi := by
  unfold checkAllPos at h
  rw [List.all_eq_true] at h
  intro i hi
  exact of_decide_eq_true (h _ (List.getElem_mem hi))

private lemma checkThreshList_spec (thr : ℕ) :
    ∀ (base : ℕ) (xs : List ℤ), checkThreshList thr base xs = true →
      ∀ (i : ℕ) (hi : i < xs.length),
        (base + i + 1 < thr → xs[i]'hi = 0) ∧ (thr ≤ base + i + 1 → 0 < xs[i]'hi) := by
  intro base xs
  induction xs generalizing base with
  | nil => intro _ i hi; simp at hi
  | cons x tl ih =>
    intro h i hi
    simp only [checkThreshList, Bool.and_eq_true] at h
    rcases i with _ | i
    · simp only [Nat.add_zero, List.getElem_cons_zero]
      constructor
      · intro hlt; simpa [hlt] using h.1
      · intro hge; have hnot : ¬ base + 1 < thr := by omega
        simpa [hnot] using h.1
    · have hrec := ih (base + 1) h.2 i (by simpa using hi)
      have heq : base + 1 + i + 1 = base + (i + 1) + 1 := by omega
      rw [heq] at hrec
      simpa using hrec

private lemma checkVsList_spec :
    ∀ (ks : List ℕ) (vs : List (List ℤ)), checkVsList ks vs = true →
      ks.length = vs.length ∧
      ∀ (j : ℕ) (hj : j < ks.length),
        (vs.getD j []).length = ks[j]'hj ∧
        ∀ (m : ℕ), m < ks[j]'hj → 0 < (vs.getD j []).getD m 0 := by
  intro ks
  induction ks with
  | nil =>
    intro vs h
    cases vs with
    | nil => exact ⟨rfl, fun _ hj => by simp at hj⟩
    | cons _ _ => simp [checkVsList] at h
  | cons k kt ih =>
    intro vs h
    cases vs with
    | nil => simp [checkVsList] at h
    | cons v vt =>
      simp only [checkVsList, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hlen, hrec⟩ := ih vt h.2
      refine ⟨by simp [hlen], fun j hj => ?_⟩
      rcases j with _ | j
      · refine ⟨by simpa [List.getD] using h.1.1, fun m hm => ?_⟩
        have hm' : m < v.length := by simpa [h.1.1] using hm
        simpa [List.getD, hm'] using checkAllPos_spec v h.1.2 m hm'
      · simpa [List.getD] using hrec j (by simpa using hj)

private lemma zOffsetList_eq_zOffsetGen {r : ℕ} (ks : List ℕ) (hlen : ks.length = r) (j : Fin r) :
    zOffsetList ks j.val = zOffsetGen (fun i : Fin r => ks.getD i.val 0) j := by
  unfold zOffsetGen
  have hsum : ∀ (l : List ℕ) (n : ℕ), zOffsetList l n =
      ∑ i ∈ Finset.range (min n l.length), (l.getD i 0 - 1) := by
    intro l
    induction l with
    | nil => intro n; cases n <;> simp [zOffsetList]
    | cons k tl ih =>
      intro n
      cases n with
      | zero => simp [zOffsetList]
      | succ n =>
        have hmin : min (n + 1) (tl.length + 1) = min n tl.length + 1 := by omega
        rw [zOffsetList, List.length_cons, hmin, Finset.sum_range_succ', ih n]
        simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        omega
  rw [hsum ks j.val, min_eq_left (by omega : j.val ≤ ks.length)]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i hi => ⟨i, by rw [Finset.mem_range] at hi; omega⟩) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hi⟩
  · intro i₁ _ i₂ _ h; exact congrArg Fin.val h
  · intro i hi; rw [Finset.mem_filter] at hi; exact ⟨i.val, Finset.mem_range.mpr hi.2, Fin.ext rfl⟩
  · intro _ _; rfl

private lemma list_sum_eq_fin_sum_nat {r : ℕ} (ks : List ℕ) (hlen : ks.length = r) :
    ks.sum = ∑ j : Fin r, ks.getD j.val 0 := by
  have hgen : ∀ (l : List ℕ), l.sum = ∑ i : Fin l.length, l.getD i.val 0 := by
    intro l
    induction l with
    | nil => simp
    | cons k tl ih =>
      rw [List.sum_cons, ih]
      change k + ∑ i : Fin tl.length, tl.getD i.val 0 = ∑ i : Fin (tl.length + 1), (k :: tl).getD i.val 0
      rw [Fin.sum_univ_succ]
      simp [List.getD]
  rw [hgen ks]
  refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _; rfl

/-- Extract the rational `subdivAdj` parameters over `⊥ : Subfield ℝ` from a `SubdivCertSpec`. -/
noncomputable def SubdivCertSpec.ksFn (s : SubdivCertSpec) : Fin s.r → ℕ :=
  fun j => s.ks.getD j.val 0

noncomputable def SubdivCertSpec.wsBot (s : SubdivCertSpec) : Fin s.r → (⊥ : Subfield ℝ) :=
  fun j => ratEquivBot ((s.wsNum.getD j.val 0 : ℚ) / (s.wsDen.getD j.val 1 : ℚ))

noncomputable def SubdivCertSpec.acBot (s : SubdivCertSpec) : ℕ → (⊥ : Subfield ℝ) :=
  fun m => if m = 0 then 0 else ratEquivBot ((s.aNum.getD (m - 1) 0 : ℚ) / (s.aDen : ℚ))

noncomputable def SubdivCertSpec.vscBot (s : SubdivCertSpec) : Fin s.r → ℕ → (⊥ : Subfield ℝ) :=
  fun j m => ratEquivBot (((s.vsNum.getD j.val []).getD m 0 : ℚ) / (s.vDen : ℚ))

noncomputable def SubdivCertSpec.v0cBot (s : SubdivCertSpec) : ℕ → (⊥ : Subfield ℝ) :=
  fun m => ratEquivBot ((s.vRNum.getD m 0 : ℚ) / (s.vDen : ℚ))

noncomputable def SubdivCertSpec.d0cBot (s : SubdivCertSpec) : ℕ → (⊥ : Subfield ℝ) :=
  fun m => if m = 0 then 0 else ratEquivBot ((s.d0Num.getD (m - 1) 0 : ℚ) / (s.d0Den : ℚ))

def SubdivCertSpec.dim (s : SubdivCertSpec) : ℕ :=
  s.ks.sum + 2 * s.L + s.dStar - 3

/-- Extract all arithmetic validity facts from `s.valid = true`. -/
lemma SubdivCertSpec.valid_unpack (s : SubdivCertSpec) (hv : s.valid = true) :
    3 ≤ s.L ∧ 2 ≤ s.dStar ∧ s.dStar ≤ s.L - 1 ∧ 2 ≤ s.aMin ∧ 2 ≤ s.d0Min ∧
    s.ks.length = s.r ∧ s.wsNum.length = s.r ∧ s.wsDen.length = s.r ∧ s.vsNum.length = s.r ∧
    s.aNum.length = s.L - 1 ∧ s.d0Num.length = s.dStar ∧ s.vRNum.length = s.dStar ∧
    0 < s.aDen ∧ 0 < s.d0Den ∧ 0 < s.vDen ∧
    (∀ j : Fin s.r, 1 ≤ s.ksFn j ∧ s.ksFn j ≤ s.dStar) ∧
    (∀ j : Fin s.r, 0 < ((s.wsBot j : (⊥ : Subfield ℝ)) : ℝ)) ∧
    (∀ m : ℕ, (m < s.aMin ∨ s.L ≤ m → s.acBot m = 0) ∧
              (s.aMin ≤ m ∧ m < s.L → 0 < ((s.acBot m : (⊥ : Subfield ℝ)) : ℝ))) ∧
    (∀ j : Fin s.r, ∀ m : ℕ, (s.ksFn j ≤ m → s.vscBot j m = 0) ∧
              (m < s.ksFn j → 0 < ((s.vscBot j m : (⊥ : Subfield ℝ)) : ℝ))) ∧
    (∀ m : ℕ, (s.dStar ≤ m → s.v0cBot m = 0) ∧
              (m < s.dStar → 0 < ((s.v0cBot m : (⊥ : Subfield ℝ)) : ℝ))) ∧
    (∀ m : ℕ, (m < s.d0Min ∨ s.dStar < m → s.d0cBot m = 0) ∧
              (s.d0Min ≤ m ∧ m ≤ s.dStar → 0 < ((s.d0cBot m : (⊥ : Subfield ℝ)) : ℝ))) := by
  unfold SubdivCertSpec.valid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL, hdStar⟩, hdStarL⟩, haMin⟩, hd0Min⟩,
    hks_len⟩, hwn_len⟩, hwd_len⟩, hvs_len⟩, ha_len⟩, hd0_len⟩, hvR_len⟩,
    haDen⟩, hd0Den⟩, hvDen⟩, hks_all⟩, hwn_pos⟩, hwd_pos⟩, hvR_pos⟩, hvs_chk⟩, ha_chk⟩, hd0_chk⟩
  have hks_bd : ∀ j : Fin s.r, 1 ≤ s.ksFn j ∧ s.ksFn j ≤ s.dStar := by
    intro j
    have hj : j.val < s.ks.length := by omega
    have hmem := hks_all _ (List.getElem_mem hj)
    rw [SubdivCertSpec.ksFn, list_getD_eq_getElem s.ks 0 j.val hj]
    exact hmem
  have hws_p : ∀ j : Fin s.r, 0 < ((s.wsBot j : (⊥ : Subfield ℝ)) : ℝ) := by
    intro j
    simp only [SubdivCertSpec.wsBot, ratEquivBot_coe, Rat.cast_div, Rat.cast_intCast]
    have h1 := checkAllPos_spec s.wsNum hwn_pos j.val (by omega)
    have h2 := checkAllPos_spec s.wsDen hwd_pos j.val (by omega)
    rw [list_getD_eq_getElem s.wsNum 0 j.val (by omega), list_getD_eq_getElem s.wsDen 1 j.val (by omega)]
    exact div_pos (by exact_mod_cast h1) (by exact_mod_cast h2)
  have ha_sp := checkThreshList_spec s.aMin 0 s.aNum ha_chk
  have hd0_sp := checkThreshList_spec s.d0Min 0 s.d0Num hd0_chk
  have hvs_sp := checkVsList_spec s.ks s.vsNum hvs_chk
  have hac : ∀ m : ℕ, (m < s.aMin ∨ s.L ≤ m → s.acBot m = 0) ∧
      (s.aMin ≤ m ∧ m < s.L → 0 < ((s.acBot m : (⊥ : Subfield ℝ)) : ℝ)) := by
    intro m
    constructor
    · rintro (hlt | hge)
      · by_cases hm0 : m = 0
        · simp [SubdivCertSpec.acBot, hm0]
        · by_cases hmL : m - 1 < s.aNum.length
          · have hz := (ha_sp (m - 1) hmL).1 (by omega)
            simp only [SubdivCertSpec.acBot, hm0, ↓reduceIte]
            rw [list_getD_eq_getElem s.aNum 0 (m - 1) hmL, hz]; simp
          · have hgt : s.aNum.length ≤ m - 1 := by omega
            simp only [SubdivCertSpec.acBot, hm0, ↓reduceIte]
            rw [List.getD_eq_default s.aNum 0 hgt]; simp
      · have hm0 : m ≠ 0 := by omega
        have hgt : s.aNum.length ≤ m - 1 := by omega
        simp only [SubdivCertSpec.acBot, hm0, ↓reduceIte]
        rw [List.getD_eq_default s.aNum 0 hgt]; simp
    · intro ⟨hlo, hhi⟩
      have hm0 : m ≠ 0 := by omega
      have hlt : m - 1 < s.aNum.length := by omega
      have hp := (ha_sp (m - 1) hlt).2 (by omega)
      simp only [SubdivCertSpec.acBot, hm0, ↓reduceIte, ratEquivBot_coe, Rat.cast_div, Rat.cast_intCast,
        list_getD_eq_getElem s.aNum 0 (m - 1) hlt]
      exact div_pos (by exact_mod_cast hp) (by exact_mod_cast haDen)
  have hd0c : ∀ m : ℕ, (m < s.d0Min ∨ s.dStar < m → s.d0cBot m = 0) ∧
      (s.d0Min ≤ m ∧ m ≤ s.dStar → 0 < ((s.d0cBot m : (⊥ : Subfield ℝ)) : ℝ)) := by
    intro m
    constructor
    · rintro (hlt | hge)
      · by_cases hm0 : m = 0
        · simp [SubdivCertSpec.d0cBot, hm0]
        · by_cases hmD : m - 1 < s.d0Num.length
          · have hz := (hd0_sp (m - 1) hmD).1 (by omega)
            simp only [SubdivCertSpec.d0cBot, hm0, ↓reduceIte]
            rw [list_getD_eq_getElem s.d0Num 0 (m - 1) hmD, hz]; simp
          · have hgt : s.d0Num.length ≤ m - 1 := by omega
            simp only [SubdivCertSpec.d0cBot, hm0, ↓reduceIte]
            rw [List.getD_eq_default s.d0Num 0 hgt]; simp
      · have hm0 : m ≠ 0 := by omega
        have hgt : s.d0Num.length ≤ m - 1 := by omega
        simp only [SubdivCertSpec.d0cBot, hm0, ↓reduceIte]
        rw [List.getD_eq_default s.d0Num 0 hgt]; simp
    · intro ⟨hlo, hhi⟩
      have hm0 : m ≠ 0 := by omega
      have hlt : m - 1 < s.d0Num.length := by omega
      have hp := (hd0_sp (m - 1) hlt).2 (by omega)
      simp only [SubdivCertSpec.d0cBot, hm0, ↓reduceIte, ratEquivBot_coe, Rat.cast_div, Rat.cast_intCast,
        list_getD_eq_getElem s.d0Num 0 (m - 1) hlt]
      exact div_pos (by exact_mod_cast hp) (by exact_mod_cast hd0Den)
  have hvsc : ∀ j : Fin s.r, ∀ m : ℕ, (s.ksFn j ≤ m → s.vscBot j m = 0) ∧
      (m < s.ksFn j → 0 < ((s.vscBot j m : (⊥ : Subfield ℝ)) : ℝ)) := by
    intro j m
    have hj_ks : j.val < s.ks.length := by omega
    obtain ⟨hvj_len, hvj_pos⟩ := hvs_sp.2 j.val hj_ks
    have hkj : s.ksFn j = s.ks[j.val]'hj_ks := list_getD_eq_getElem s.ks 0 j.val hj_ks
    constructor
    · intro hge
      rw [hkj] at hge
      rw [SubdivCertSpec.vscBot, List.getD_eq_default (s.vsNum.getD j.val []) 0 (by omega)]; simp
    · intro hlt
      rw [hkj] at hlt
      have hp := hvj_pos m hlt
      simp only [SubdivCertSpec.vscBot, ratEquivBot_coe, Rat.cast_div, Rat.cast_intCast]
      exact div_pos (by exact_mod_cast hp) (by exact_mod_cast hvDen)
  have hv0c : ∀ m : ℕ, (s.dStar ≤ m → s.v0cBot m = 0) ∧
      (m < s.dStar → 0 < ((s.v0cBot m : (⊥ : Subfield ℝ)) : ℝ)) := by
    intro m
    constructor
    · intro hge
      rw [SubdivCertSpec.v0cBot, List.getD_eq_default s.vRNum 0 (by omega)]; simp
    · intro hlt
      have hp := checkAllPos_spec s.vRNum hvR_pos m (by omega)
      simp only [SubdivCertSpec.v0cBot, ratEquivBot_coe, Rat.cast_div, Rat.cast_intCast,
        list_getD_eq_getElem s.vRNum 0 m (by omega)]
      exact div_pos (by exact_mod_cast hp) (by exact_mod_cast hvDen)
  exact ⟨hL, hdStar, hdStarL, haMin, hd0Min, hks_len, hwn_len, hwd_len, hvs_len,
    ha_len, hd0_len, hvR_len, haDen, hd0Den, hvDen, hks_bd, hws_p, hac, hvsc, hv0c, hd0c⟩

/-- Concrete `Fin s.dim × Fin s.dim` matrix over `(⊥ : Subfield ℝ)` for a valid `SubdivCertSpec`. -/
noncomputable def SubdivCertSpec.equiv (s : SubdivCertSpec) (hv : s.valid = true) :
    (Fin (s.r + 2) ⊕ AuxVertex s.r s.L (s.L - 1) s.dStar s.ksFn) ≃ Fin s.dim :=
  let u := s.valid_unpack hv
  have hsum : (∑ j : Fin s.r, s.ksFn j) + 2 * s.L + s.dStar - 3 = s.dim := by
    unfold SubdivCertSpec.dim SubdivCertSpec.ksFn
    rw [list_sum_eq_fin_sum_nat s.ks u.2.2.2.2.2.1]
  (subdivEquivGen s.L s.dStar u.1 u.2.1 s.ksFn (fun j => (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j).1)).trans
    (finCongr hsum)

noncomputable def SubdivCertSpec.matBot (s : SubdivCertSpec) (hv : s.valid = true) :
    Matrix (Fin s.dim) (Fin s.dim) (⊥ : Subfield ℝ) :=
  (subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
    s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot).reindex (s.equiv hv) (s.equiv hv)

noncomputable def SubdivCertSpec.matQ (s : SubdivCertSpec) (hv : s.valid = true) :
    Matrix (Fin s.dim) (Fin s.dim) ℚ :=
  (s.matBot hv).map ratEquivBot.symm

lemma SubdivCertSpec.matQ_map_real (s : SubdivCertSpec) (hv : s.valid = true) :
    (s.matQ hv).map (algebraMap ℚ ℝ) = (s.matBot hv).map (algebraMap (⊥ : Subfield ℝ) ℝ) := by
  refine Matrix.ext fun i j => ?_
  simp only [SubdivCertSpec.matQ, Matrix.map_apply]
  have h1 : ratEquivBot (ratEquivBot.symm (s.matBot hv i j)) = s.matBot hv i j :=
    ratEquivBot.apply_symm_apply _
  have h2 := ratEquivBot_coe (ratEquivBot.symm (s.matBot hv i j))
  rw [h1] at h2
  exact h2.symm

lemma SubdivCertSpec.equiv_val (s : SubdivCertSpec) (hv : s.valid = true)
    (v : Fin (s.r + 2) ⊕ AuxVertex s.r s.L (s.L - 1) s.dStar s.ksFn) :
    (s.equiv hv v).val = subdivToNatGen s.L s.dStar s.ksFn v := by
  simp [SubdivCertSpec.equiv, subdivEquivGen]

lemma SubdivCertSpec.diag_eq_ws (s : SubdivCertSpec) (hv : s.valid = true)
    (j : Fin s.r) (hk1 : s.ksFn j = 1) (hidx : j.val + 1 < s.dim) :
    s.matBot hv ⟨j.val + 1, hidx⟩ ⟨j.val + 1, hidx⟩ = s.wsBot j := by
  have he : s.equiv hv (Sum.inl ⟨j.val + 1, by omega⟩) = ⟨j.val + 1, hidx⟩ := by
    apply Fin.ext; exact s.equiv_val hv (Sum.inl ⟨j.val + 1, by omega⟩)
  have hsym : (s.equiv hv).symm ⟨j.val + 1, hidx⟩ = Sum.inl ⟨j.val + 1, by omega⟩ := by
    rw [← he, Equiv.symm_apply_apply]
  have hjr : j.val ≠ s.r := Nat.ne_of_lt j.isLt
  have h1 : j.val + 1 ≠ 0 := Nat.succ_ne_zero j.val
  have h2 : j.val + 1 ≠ s.r + 1 := fun h => hjr (Nat.succ.inj h)
  have h3 : j.val + 1 ≠ j.val + 1 + 1 := by omega
  have h4 : (⟨j.val + 1 - 1, by omega⟩ : Fin s.r) = j := Fin.ext (by simp)
  simp only [SubdivCertSpec.matBot, Matrix.reindex_apply, Matrix.submatrix_apply, hsym, subdivAdj,
    h1, h2, ↓reduceDIte, h3, and_false, ↓reduceIte, zero_add, add_zero, h4, hk1, and_self]

private lemma subdivAdj_nonneg_bot {r L M0 dStar : ℕ} {ks : Fin r → ℕ}
    {ws : Fin r → (⊥ : Subfield ℝ).toSubring}
    {ac v0c d0c : ℕ → (⊥ : Subfield ℝ).toSubring}
    {vsc : Fin r → ℕ → (⊥ : Subfield ℝ).toSubring}
    (hws : ∀ j, 0 ≤ ((ws j : (⊥ : Subfield ℝ)) : ℝ))
    (hac : ∀ m, 0 ≤ ((ac m : (⊥ : Subfield ℝ)) : ℝ))
    (hvsc : ∀ j m, 0 ≤ ((vsc j m : (⊥ : Subfield ℝ)) : ℝ))
    (hv0c : ∀ m, 0 ≤ ((v0c m : (⊥ : Subfield ℝ)) : ℝ))
    (hd0c : ∀ m, 0 ≤ ((d0c m : (⊥ : Subfield ℝ)) : ℝ))
    (x y : Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks) :
    0 ≤ ((subdivAdj (R := (⊥ : Subfield ℝ).toSubring) L M0 dStar ks ws ac vsc v0c d0c x y :
      (⊥ : Subfield ℝ)) : ℝ) := by
  have h0 : (0 : ℝ) ≤ (((0 : (⊥ : Subfield ℝ).toSubring) : (⊥ : Subfield ℝ)) : ℝ) := le_rfl
  have h1 : (0 : ℝ) ≤ (((1 : (⊥ : Subfield ℝ).toSubring) : (⊥ : Subfield ℝ)) : ℝ) := zero_le_one
  have hadd : ∀ a b : (⊥ : Subfield ℝ).toSubring,
      0 ≤ ((a : (⊥ : Subfield ℝ)) : ℝ) → 0 ≤ ((b : (⊥ : Subfield ℝ)) : ℝ) →
      0 ≤ (((a + b : (⊥ : Subfield ℝ).toSubring) : (⊥ : Subfield ℝ)) : ℝ) :=
    fun a b ha hb => add_nonneg ha hb
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      dsimp only [subdivAdj]
      by_cases ha0 : a.val = 0
      · simp only [ha0, ↓reduceDIte]
        apply hadd
        · split_ifs <;> first | exact h0 | exact hac _
        · split_ifs <;> first | exact h0 | exact h1
      · by_cases haR : a.val = r + 1
        · simp only [haR, ↓reduceDIte]
          apply hadd
          · split_ifs <;> first | exact h0 | exact hv0c _
          · split_ifs <;> first | exact h0 | exact hd0c _
        · simp only [ha0, haR, ↓reduceDIte]
          apply hadd
          · apply hadd
            · split_ifs <;> first | exact h0 | exact hvsc _ _
            · split_ifs <;> first | exact h0 | exact hws _
          · split_ifs <;> first | exact h0 | exact h1
    | inr vy =>
      cases vy with
      | y q => dsimp only [subdivAdj]; split_ifs <;> first | exact hac _ | exact hv0c _ | exact hvsc _ _
      | x q => dsimp only [subdivAdj]; split_ifs <;> first | exact h0 | exact h1
      | z jj q => dsimp only [subdivAdj]; split_ifs <;> first | exact h0 | exact h1
      | u q => dsimp only [subdivAdj]; split_ifs <;> first | exact h0 | exact hd0c _
  | inr vx =>
    cases vx with
    | y p =>
      cases y with
      | inl b => dsimp only [subdivAdj]; split_ifs <;> first | exact h0 | exact h1
      | inr vy =>
        cases vy with
        | y q => dsimp only [subdivAdj]; split_ifs <;> first | exact h0 | exact h1
        | _ => exact h0
    | x p =>
      cases y with
      | inl b => dsimp only [subdivAdj]; split_ifs <;> first | exact h0 | exact h1
      | inr vy =>
        cases vy with
        | x q => dsimp only [subdivAdj]; split_ifs <;> first | exact h0 | exact h1
        | _ => exact h0
    | z jj p =>
      cases y with
      | inl b =>
        dsimp only [subdivAdj]
        apply hadd <;> (split_ifs <;> first | exact h0 | exact h1 | exact hws _)
      | inr vy =>
        cases vy with
        | z jj' q => dsimp only [subdivAdj]; split_ifs <;> first | exact h0 | exact h1
        | _ => exact h0
    | u p =>
      cases y with
      | inl b => dsimp only [subdivAdj]; split_ifs <;> first | exact h0 | exact h1
      | inr vy =>
        cases vy with
        | u q => dsimp only [subdivAdj]; split_ifs <;> first | exact h0 | exact h1
        | _ => exact h0

lemma SubdivCertSpec.nonneg_real (s : SubdivCertSpec) (hv : s.valid = true) :
    ∀ i j : Fin s.dim, 0 ≤ ((s.matQ hv) i j : ℝ) := by
  have u := s.valid_unpack hv
  have hws : ∀ j, 0 ≤ ((s.wsBot j : (⊥ : Subfield ℝ)) : ℝ) := fun j => le_of_lt (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j)
  have hac : ∀ m, 0 ≤ ((s.acBot m : (⊥ : Subfield ℝ)) : ℝ) := fun m => by
    have h := u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m
    by_cases hm : s.aMin ≤ m ∧ m < s.L
    · exact le_of_lt (h.2 hm)
    · rw [h.1 (by omega)]; simp
  have hvsc : ∀ j m, 0 ≤ ((s.vscBot j m : (⊥ : Subfield ℝ)) : ℝ) := fun j m => by
    have h := u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j m
    by_cases hm : m < s.ksFn j
    · exact le_of_lt (h.2 hm)
    · rw [h.1 (by omega)]; simp
  have hv0c : ∀ m, 0 ≤ ((s.v0cBot m : (⊥ : Subfield ℝ)) : ℝ) := fun m => by
    have h := u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m
    by_cases hm : m < s.dStar
    · exact le_of_lt (h.2 hm)
    · rw [h.1 (by omega)]; simp
  have hd0c : ∀ m, 0 ≤ ((s.d0cBot m : (⊥ : Subfield ℝ)) : ℝ) := fun m => by
    have h := u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 m
    by_cases hm : s.d0Min ≤ m ∧ m ≤ s.dStar
    · exact le_of_lt (h.2 hm)
    · rw [h.1 (by omega)]; simp
  intro i j
  have hmap := congrFun (congrFun (s.matQ_map_real hv) i) j
  simp only [Matrix.map_apply] at hmap
  change ((s.matQ hv) i j : ℝ) = ((s.matBot hv) i j : ℝ) at hmap
  rw [hmap]
  exact subdivAdj_nonneg_bot hws hac hvsc hv0c hd0c ((s.equiv hv).symm i) ((s.equiv hv).symm j)

private lemma subdivAdj_mem_subring (R : Subring ℝ) {r L M0 dStar : ℕ} {ks : Fin r → ℕ}
    {ws : Fin r → (⊥ : Subfield ℝ).toSubring}
    {ac v0c d0c : ℕ → (⊥ : Subfield ℝ).toSubring}
    {vsc : Fin r → ℕ → (⊥ : Subfield ℝ).toSubring}
    (hws : ∀ j, ((ws j : (⊥ : Subfield ℝ)) : ℝ) ∈ R)
    (hac : ∀ m, ((ac m : (⊥ : Subfield ℝ)) : ℝ) ∈ R)
    (hvsc : ∀ j m, ((vsc j m : (⊥ : Subfield ℝ)) : ℝ) ∈ R)
    (hv0c : ∀ m, ((v0c m : (⊥ : Subfield ℝ)) : ℝ) ∈ R)
    (hd0c : ∀ m, ((d0c m : (⊥ : Subfield ℝ)) : ℝ) ∈ R)
    (x y : Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks) :
    ((subdivAdj (R := (⊥ : Subfield ℝ).toSubring) L M0 dStar ks ws ac vsc v0c d0c x y :
      (⊥ : Subfield ℝ)) : ℝ) ∈ R := by
  have h0 : (((0 : (⊥ : Subfield ℝ).toSubring) : (⊥ : Subfield ℝ)) : ℝ) ∈ R := R.zero_mem
  have h1 : (((1 : (⊥ : Subfield ℝ).toSubring) : (⊥ : Subfield ℝ)) : ℝ) ∈ R := R.one_mem
  have hadd : ∀ a b : (⊥ : Subfield ℝ).toSubring,
      ((a : (⊥ : Subfield ℝ)) : ℝ) ∈ R → ((b : (⊥ : Subfield ℝ)) : ℝ) ∈ R →
      (((a + b : (⊥ : Subfield ℝ).toSubring) : (⊥ : Subfield ℝ)) : ℝ) ∈ R :=
    fun a b ha hb => R.add_mem ha hb
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      dsimp only [subdivAdj]
      by_cases ha0 : a.val = 0
      · simp only [ha0, ↓reduceDIte]
        apply hadd
        · split_ifs <;> first | exact h0 | exact hac _
        · split_ifs <;> first | exact h0 | exact h1
      · by_cases haR : a.val = r + 1
        · simp only [haR, ↓reduceDIte]
          apply hadd
          · split_ifs <;> first | exact h0 | exact hv0c _
          · split_ifs <;> first | exact h0 | exact hd0c _
        · simp only [ha0, haR, ↓reduceDIte]
          apply hadd
          · apply hadd
            · split_ifs <;> first | exact h0 | exact hvsc _ _
            · split_ifs <;> first | exact h0 | exact hws _
          · split_ifs <;> first | exact h0 | exact h1
    | inr vy =>
      cases vy with
      | y q => dsimp only [subdivAdj]; split_ifs <;> first | exact hac _ | exact hv0c _ | exact hvsc _ _
      | x q => dsimp only [subdivAdj]; split_ifs <;> first | exact h0 | exact h1
      | z jj q => dsimp only [subdivAdj]; split_ifs <;> first | exact h0 | exact h1
      | u q => dsimp only [subdivAdj]; split_ifs <;> first | exact h0 | exact hd0c _
  | inr vx =>
    cases vx with
    | y p =>
      cases y with
      | inl b => dsimp only [subdivAdj]; split_ifs <;> first | exact h0 | exact h1
      | inr vy =>
        cases vy with
        | y q => dsimp only [subdivAdj]; split_ifs <;> first | exact h0 | exact h1
        | _ => exact h0
    | x p =>
      cases y with
      | inl b => dsimp only [subdivAdj]; split_ifs <;> first | exact h0 | exact h1
      | inr vy =>
        cases vy with
        | x q => dsimp only [subdivAdj]; split_ifs <;> first | exact h0 | exact h1
        | _ => exact h0
    | z jj p =>
      cases y with
      | inl b =>
        dsimp only [subdivAdj]
        apply hadd <;> (split_ifs <;> first | exact h0 | exact h1 | exact hws _)
      | inr vy =>
        cases vy with
        | z jj' q => dsimp only [subdivAdj]; split_ifs <;> first | exact h0 | exact h1
        | _ => exact h0
    | u p =>
      cases y with
      | inl b => dsimp only [subdivAdj]; split_ifs <;> first | exact h0 | exact h1
      | inr vy =>
        cases vy with
        | u q => dsimp only [subdivAdj]; split_ifs <;> first | exact h0 | exact h1
        | _ => exact h0

lemma SubdivCertSpec.over_zHalfGamma (s : SubdivCertSpec) (hv : s.valid = true)
    (hsm : is25Smooth s.aDen.toNat && is25Smooth s.d0Den.toNat && is25Smooth s.vDen.toNat &&
      s.wsDen.all (fun d => is25Smooth d.toNat) = true) :
    MatrixOverRNonneg (zHalfGamma (1 / 10 : ℝ)) ((s.matQ hv).map (algebraMap ℚ ℝ)) := by
  have u := s.valid_unpack hv
  simp only [Bool.and_eq_true] at hsm
  rcases hsm with ⟨⟨⟨ha_sm, hd0_sm⟩, hv_sm⟩, hws_sm⟩
  simp only [List.all_eq_true, decide_eq_true_eq] at hws_sm
  have htoNat : ∀ (z : ℤ), 0 < z → ((z.toNat : ℕ) : ℝ) = (z : ℝ) := fun z hz => by
    have : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (le_of_lt hz)
    exact_mod_cast this
  have hmem_div : ∀ (n d : ℤ), 0 < d → is25Smooth d.toNat = true →
      ((n : ℝ) / (d : ℝ)) ∈ zHalfGamma (1 / 10 : ℝ) := fun n d hd h => by
    rw [← htoNat d hd]; exact div_mem_zHalfGamma_one_tenth n d.toNat h
  have hws_m : ∀ j : Fin s.r, ((s.wsBot j : (⊥ : Subfield ℝ)) : ℝ) ∈ zHalfGamma (1 / 10 : ℝ) := by
    intro j
    have hj : j.val < s.wsDen.length := by omega
    have hd_pos : 0 < s.wsDen.getD j.val 1 := by
      rw [list_getD_eq_getElem s.wsDen 1 j.val hj]
      have hv' := hv; unfold SubdivCertSpec.valid at hv'
      simp only [Bool.and_eq_true] at hv'
      exact checkAllPos_spec s.wsDen hv'.1.1.1.1.2 j.val hj
    have hd_sm : is25Smooth (s.wsDen.getD j.val 1).toNat = true := by
      rw [list_getD_eq_getElem s.wsDen 1 j.val hj]
      exact hws_sm _ (List.getElem_mem hj)
    simpa [SubdivCertSpec.wsBot, ratEquivBot_coe] using hmem_div _ _ hd_pos hd_sm
  have hac_m : ∀ m, ((s.acBot m : (⊥ : Subfield ℝ)) : ℝ) ∈ zHalfGamma (1 / 10 : ℝ) := by
    intro m; unfold SubdivCertSpec.acBot; split_ifs
    · simp [(zHalfGamma _).zero_mem]
    · simpa [ratEquivBot_coe] using hmem_div _ _ u.2.2.2.2.2.2.2.2.2.2.2.2.1 ha_sm
  have hvsc_m : ∀ j m, ((s.vscBot j m : (⊥ : Subfield ℝ)) : ℝ) ∈ zHalfGamma (1 / 10 : ℝ) := by
    intro j m; simpa [SubdivCertSpec.vscBot, ratEquivBot_coe] using
      hmem_div _ _ u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hv_sm
  have hv0c_m : ∀ m, ((s.v0cBot m : (⊥ : Subfield ℝ)) : ℝ) ∈ zHalfGamma (1 / 10 : ℝ) := by
    intro m; simpa [SubdivCertSpec.v0cBot, ratEquivBot_coe] using
      hmem_div _ _ u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hv_sm
  have hd0c_m : ∀ m, ((s.d0cBot m : (⊥ : Subfield ℝ)) : ℝ) ∈ zHalfGamma (1 / 10 : ℝ) := by
    intro m; unfold SubdivCertSpec.d0cBot; split_ifs
    · simp [(zHalfGamma _).zero_mem]
    · simpa [ratEquivBot_coe] using hmem_div _ _ u.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hd0_sm
  intro i j
  refine ⟨?_, s.nonneg_real hv i j⟩
  rw [s.matQ_map_real hv, Matrix.map_apply]
  change ((s.matBot hv i j : (⊥ : Subfield ℝ)) : ℝ) ∈ zHalfGamma (1 / 10 : ℝ)
  exact subdivAdj_mem_subring (zHalfGamma (1 / 10 : ℝ)) hws_m hac_m hvsc_m hv0c_m hd0c_m
    ((s.equiv hv).symm i) ((s.equiv hv).symm j)

/-- Computable `bidiagRecInt` row list for `SubdivCertSpec`. -/
def SubdivCertSpec.bidiagRows (s : SubdivCertSpec) : List (ℕ × ℤ × ℤ × List ℤ) :=
  (List.finRange s.r).map fun j =>
    (s.ks.getD j.val 0, s.wsNum.getD j.val 0, s.wsDen.getD j.val 1, s.vsNum.getD j.val [])

def SubdivCertSpec.checkDet (s : SubdivCertSpec) (D_tgt : ℤ) (tgt_int : List ℤ) : Bool :=
  let oneMinusA := s.aDen :: s.aNum.map (- ·)
  let q0 := s.d0Den :: s.d0Num.map (- ·)
  let b0 := intPolyScale s.d0Den s.vRNum
  checkBidiagDetInt s.L s.aDen s.vDen s.d0Den D_tgt oneMinusA q0 b0 tgt_int s.bidiagRows

private lemma intPolyToReal_eq_sum_range (xs : List ℤ) :
    intPolyToReal xs = ∑ k ∈ Finset.range xs.length, Polynomial.C (xs.getD k 0 : ℝ) * Polynomial.X ^ k := by
  induction xs with
  | nil => simp [intPolyToReal]
  | cons c tl ih =>
    rw [intPolyToReal_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, pow_zero, mul_one,
      List.getElem?_cons_succ, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ']; ring

lemma SubdivCertSpec.det_eq (s : SubdivCertSpec) (hv : s.valid = true)
    (D_tgt : ℤ) (_hDtgt : (D_tgt : ℝ) ≠ 0) (tgt_int : List ℤ) (tgt : Polynomial ℝ)
    (htgt : intPolyToReal tgt_int = Polynomial.C (D_tgt : ℝ) * tgt)
    (hchk : s.checkDet D_tgt tgt_int = true) :
    (charMatRecip ((s.matQ hv).map (algebraMap ℚ ℝ))).det = tgt := by
  have u := s.valid_unpack hv
  have haDen_ne : (s.aDen : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt u.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hd0Den_ne : (s.d0Den : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt u.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hvDen_ne : (s.vDen : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let aP : Polynomial ℝ := ∑ k ∈ Finset.range s.L, Polynomial.C ((s.acBot k : (⊥ : Subfield ℝ)) : ℝ) * Polynomial.X ^ k
  let vsP : Fin s.r → Polynomial ℝ := fun j =>
    ∑ k ∈ Finset.range (s.ksFn j), Polynomial.C ((s.vscBot j k : (⊥ : Subfield ℝ)) : ℝ) * Polynomial.X ^ k
  let v0P : Polynomial ℝ := ∑ k ∈ Finset.range s.dStar, Polynomial.C ((s.v0cBot k : (⊥ : Subfield ℝ)) : ℝ) * Polynomial.X ^ k
  let d0P : Polynomial ℝ := ∑ k ∈ Finset.range (s.dStar + 1), Polynomial.C ((s.d0cBot k : (⊥ : Subfield ℝ)) : ℝ) * Polynomial.X ^ k
  rw [s.matQ_map_real hv]
  have hsubdiv_det := det_charMatRecip_subdivAdj_reindex (⊥ : Subfield ℝ).toSubring
    s.L (s.L - 1) s.dStar (by omega) u.2.1 le_rfl u.2.2.1
    s.ksFn (fun j => (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j).1) (fun j => (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j).2)
    s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot aP vsP v0P d0P
    ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0).1 (Or.inl (by omega)))
    (fun k hk => (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k).1 (Or.inr hk))
    (fun j k hk => (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j k).1 hk)
    (fun k hk => (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k).1 hk)
    ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0).1 (Or.inl (by omega)))
    (fun k hk => (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k).1 (Or.inr hk))
    rfl (fun _ => rfl) rfl rfl (s.equiv hv)
  have hA_eq : (s.matBot hv).map (algebraMap (⊥ : Subfield ℝ) ℝ) =
      ((subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
        s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot).map (⊥ : Subfield ℝ).toSubring.subtype).reindex
        (s.equiv hv) (s.equiv hv) := by
    refine Matrix.ext fun i j => rfl
  rw [hA_eq, hsubdiv_det]
  -- Apply det_bidiagIB_eq_of_checkBidiagDetInt!
  have ha_int : intPolyToReal (s.aDen :: s.aNum.map (- ·)) = Polynomial.C (s.aDen : ℝ) * (1 - aP) := by
    rw [intPolyToReal_cons, intPolyToReal_neg_map, intPolyToReal_eq_sum_range, u.2.2.2.2.2.2.2.2.2.1]
    simp only [aP, mul_sub, mul_one, Finset.mul_sum]
    rw [show s.L = (s.L - 1) + 1 by omega, Finset.sum_range_succ']
    have ha0 : s.acBot 0 = 0 := (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0).1 (Or.inl (by omega))
    simp only [ha0, ZeroMemClass.coe_zero, map_zero, zero_mul]
    have hsum_eq : Polynomial.X * ∑ k ∈ Finset.range (s.L - 1), Polynomial.C (s.aNum.getD k 0 : ℝ) * Polynomial.X ^ k =
        ∑ k ∈ Finset.range (s.L - 1), Polynomial.C (s.aDen : ℝ) *
          (Polynomial.C ((s.acBot (k + 1) : (⊥ : Subfield ℝ)) : ℝ) * Polynomial.X ^ (k + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [SubdivCertSpec.acBot, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        ratEquivBot_coe, Rat.cast_div, Rat.cast_intCast]
      have hmul : (s.aDen : ℝ) * ((s.aNum.getD k 0 : ℝ) / (s.aDen : ℝ)) = (s.aNum.getD k 0 : ℝ) :=
        mul_div_cancel₀ _ haDen_ne
      rw [← mul_assoc (Polynomial.C (s.aDen : ℝ)), ← map_mul, hmul, pow_succ']
      ring
    have hLsub : s.L - 1 + 1 - 1 = s.L - 1 := by omega
    rw [hLsub, mul_neg, hsum_eq]; ring
  have hq0_int : intPolyToReal (s.d0Den :: s.d0Num.map (- ·)) = Polynomial.C (s.d0Den : ℝ) * (1 - d0P) := by
    rw [intPolyToReal_cons, intPolyToReal_neg_map, intPolyToReal_eq_sum_range, u.2.2.2.2.2.2.2.2.2.2.1]
    simp only [d0P, mul_sub, mul_one, Finset.mul_sum]
    rw [Finset.sum_range_succ']
    have hd00 : s.d0cBot 0 = 0 := (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0).1 (Or.inl (by omega))
    simp only [hd00, ZeroMemClass.coe_zero, map_zero, zero_mul]
    have hsum_eq : Polynomial.X * ∑ k ∈ Finset.range s.dStar, Polynomial.C (s.d0Num.getD k 0 : ℝ) * Polynomial.X ^ k =
        ∑ k ∈ Finset.range s.dStar, Polynomial.C (s.d0Den : ℝ) *
          (Polynomial.C ((s.d0cBot (k + 1) : (⊥ : Subfield ℝ)) : ℝ) * Polynomial.X ^ (k + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [SubdivCertSpec.d0cBot, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        ratEquivBot_coe, Rat.cast_div, Rat.cast_intCast]
      have hmul : (s.d0Den : ℝ) * ((s.d0Num.getD k 0 : ℝ) / (s.d0Den : ℝ)) = (s.d0Num.getD k 0 : ℝ) :=
        mul_div_cancel₀ _ hd0Den_ne
      rw [← mul_assoc (Polynomial.C (s.d0Den : ℝ)), ← map_mul, hmul, pow_succ']
      ring
    rw [mul_neg, hsum_eq]; ring
  have hb0_int : intPolyToReal (intPolyScale s.d0Den s.vRNum) =
      Polynomial.C ((s.vDen * s.d0Den : ℤ) : ℝ) * v0P := by
    rw [intPolyToReal_scale, intPolyToReal_eq_sum_range, u.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [v0P, Int.cast_mul, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [SubdivCertSpec.v0cBot, ratEquivBot_coe, Rat.cast_div, Rat.cast_intCast]
    have hmul : (s.vDen : ℝ) * ((s.vRNum.getD k 0 : ℝ) / (s.vDen : ℝ)) = (s.vRNum.getD k 0 : ℝ) :=
      mul_div_cancel₀ _ hvDen_ne
    have hCmul : Polynomial.C (s.vDen : ℝ) * Polynomial.C ((s.vRNum.getD k 0 : ℝ) / (s.vDen : ℝ)) =
        Polynomial.C (s.vRNum.getD k 0 : ℝ) := by rw [← map_mul, hmul]
    linear_combination -(Polynomial.C (s.d0Den : ℝ) * Polynomial.X ^ k) * hCmul
  have hrows_len : s.bidiagRows.length = s.r := by simp [SubdivCertSpec.bidiagRows]
  have hrows : ∀ j : Fin s.r,
      let row := s.bidiagRows.get (j.cast hrows_len.symm)
      row.1 = s.ksFn j ∧ (row.2.2.1 : ℝ) ≠ 0 ∧
      ((s.wsBot j : (⊥ : Subfield ℝ)) : ℝ) = (row.2.1 : ℝ) / (row.2.2.1 : ℝ) ∧
      intPolyToReal row.2.2.2 = Polynomial.C (s.vDen : ℝ) * vsP j := by
    intro j
    have hrow_eq : s.bidiagRows.get (j.cast hrows_len.symm) =
        (s.ks.getD j.val 0, s.wsNum.getD j.val 0, s.wsDen.getD j.val 1, s.vsNum.getD j.val []) := by
      simp only [SubdivCertSpec.bidiagRows, List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
      rfl
    rw [hrow_eq]
    have hwd_pos : 0 < s.wsDen.getD j.val 1 := by
      have hj : j.val < s.wsDen.length := by omega
      rw [list_getD_eq_getElem s.wsDen 1 j.val hj]
      have hv' := hv; unfold SubdivCertSpec.valid at hv'
      simp only [Bool.and_eq_true] at hv'
      exact checkAllPos_spec s.wsDen hv'.1.1.1.1.2 j.val hj
    refine ⟨rfl, by exact_mod_cast (ne_of_gt hwd_pos), by simp [SubdivCertSpec.wsBot], ?_⟩
    rw [intPolyToReal_eq_sum_range]
    have hvj_len : (s.vsNum.getD j.val []).length = s.ksFn j := by
      have hv' := hv; unfold SubdivCertSpec.valid at hv'
      simp only [Bool.and_eq_true] at hv'
      have hsp := checkVsList_spec s.ks s.vsNum hv'.1.1.2
      have hj1 : j.val < s.ks.length := by omega
      rw [SubdivCertSpec.ksFn, list_getD_eq_getElem s.ks 0 j.val hj1]
      exact (hsp.2 j.val hj1).1
    rw [hvj_len]
    simp only [vsP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [SubdivCertSpec.vscBot, ratEquivBot_coe, Rat.cast_div, Rat.cast_intCast]
    have hmul : (s.vDen : ℝ) * (((s.vsNum.getD j.val []).getD k 0 : ℝ) / (s.vDen : ℝ)) =
        ((s.vsNum.getD j.val []).getD k 0 : ℝ) := mul_div_cancel₀ _ hvDen_ne
    rw [← mul_assoc, ← map_mul, hmul]
  exact det_bidiagIB_eq_of_checkBidiagDetInt s.L (by omega) s.ksFn (fun j => (s.wsBot j : ℝ))
    aP vsP v0P d0P tgt s.aDen s.vDen s.d0Den D_tgt
    (s.aDen :: s.aNum.map (- ·)) (s.d0Den :: s.d0Num.map (- ·)) (intPolyScale s.d0Den s.vRNum)
    tgt_int s.bidiagRows ha_int hq0_int hb0_int htgt hrows_len hrows hchk

private def subdivEdgePred (s : SubdivCertSpec) (a b : ℕ) : Prop :=
  ((∃ j : Fin s.r, (a = j.val + 1 ∧ b = 0) ∨
      (s.ksFn j = 1 ∧ ((a = j.val + 1 ∧ b = j.val + 1) ∨ (a = j.val + 1 ∧ b = j.val + 2)))) ∨
    (a = s.r + 1 ∧ b = 0)) ∨
  (∃ p : Fin (s.L - 2), s.aMin ≤ p.val + 2 ∧ a = 0 ∧ b = (s.r + 2) + p.val) ∨
  (∃ j : Fin s.r, ∃ p : Fin (s.ksFn j - 1), a = j.val + 1 ∧ b = (s.r + 2) + p.val) ∨
  (∃ p : Fin (s.dStar - 1), a = s.r + 1 ∧ b = (s.r + 2) + p.val) ∨
  (a = 0 ∧ b = s.r + s.L) ∨
  (∃ j : Fin s.r, 2 ≤ s.ksFn j ∧ a = j.val + 1 ∧ b = (s.r + 2 * s.L - 2) + zOffsetGen s.ksFn j) ∨
  (∃ p : Fin (s.dStar - 1), s.d0Min ≤ p.val + 2 ∧ a = s.r + 1 ∧
    b = ((∑ j : Fin s.r, s.ksFn j) + 2 * s.L - 2) + p.val) ∨
  ((a = s.r + 2 ∧ b = 0) ∨ ∃ q : Fin (s.L - 3), a = (s.r + 2) + q.val + 1 ∧ b = (s.r + 2) + q.val) ∨
  ((a = (s.r + s.L) + (s.L - 3) ∧ b = 1) ∨ ∃ p : Fin (s.L - 3), a = (s.r + s.L) + p.val ∧ b = (s.r + s.L) + p.val + 1) ∨
  (∃ j : Fin s.r, 2 ≤ s.ksFn j ∧
    ((a = (s.r + 2 * s.L - 2) + zOffsetGen s.ksFn j + (s.ksFn j - 2) ∧ (b = j.val + 1 ∨ b = j.val + 2)) ∨
     ∃ p : Fin (s.ksFn j - 2),
       a = (s.r + 2 * s.L - 2) + zOffsetGen s.ksFn j + p.val ∧
       b = (s.r + 2 * s.L - 2) + zOffsetGen s.ksFn j + p.val + 1)) ∨
  ((a = (∑ j : Fin s.r, s.ksFn j) + 2 * s.L - 2 ∧ b = s.r + 1) ∨
   ∃ q : Fin (s.dStar - 2),
     a = ((∑ j : Fin s.r, s.ksFn j) + 2 * s.L - 2) + q.val + 1 ∧
     b = ((∑ j : Fin s.r, s.ksFn j) + 2 * s.L - 2) + q.val)

private lemma mem_subdivEdgeListThr_iff (s : SubdivCertSpec) (hks_len : s.ks.length = s.r) (a b : ℕ) :
    (a, b) ∈ subdivEdgeListThr s.r s.L s.dStar s.aMin s.d0Min s.ks ↔ subdivEdgePred s a b := by
  have hS_eq : s.ks.sum = ∑ j : Fin s.r, s.ksFn j := list_sum_eq_fin_sum_nat s.ks hks_len
  have hz_off : ∀ j : Fin s.r, zOffsetList s.ks j.val = zOffsetGen s.ksFn j :=
    fun j => zOffsetList_eq_zOffsetGen s.ks hks_len j
  simp only [subdivEdgeListThr, List.mem_append, List.mem_cons, List.mem_map,
    List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, List.not_mem_nil, or_false,
    Prod.mk.injEq, decide_eq_true_eq, hS_eq, hz_off]
  unfold subdivEdgePred
  constructor
  · intro h
    rcases h with ((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11)
    · left
      rcases h1 with ⟨j, hj⟩ | ⟨rfl, rfl⟩
      · left; refine ⟨j, ?_⟩
        by_cases hk1 : s.ksFn j = 1
        · have hb : (s.ks.getD j.val 0 == 1) = true := beq_iff_eq.mpr hk1
          simp only [hb, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hj
          rcases hj with h | h | h
          · exact Or.inl h
          · exact Or.inr ⟨hk1, Or.inl h⟩
          · exact Or.inr ⟨hk1, Or.inr h⟩
        · have hb : (s.ks.getD j.val 0 == 1) = false := beq_false_of_ne hk1
          simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at hj
          exact Or.inl hj
      · exact Or.inr ⟨rfl, rfl⟩
    · right; left; rcases h2 with ⟨p, hp, h1, h2⟩; exact ⟨p, hp, h1.symm, h2.symm⟩
    · right; right; left; rcases h3 with ⟨j, p, h1, h2⟩; exact ⟨j, p, h1.symm, h2.symm⟩
    · right; right; right; left; rcases h4 with ⟨p, h1, h2⟩; exact ⟨p, h1.symm, h2.symm⟩
    · right; right; right; right; left; exact ⟨h5.1, h5.2⟩
    · right; right; right; right; right; left
      rcases h6 with ⟨j, hj⟩
      split_ifs at hj with hk2
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hj
        exact ⟨j, hk2, hj.1, hj.2⟩
      · simp at hj
    · right; right; right; right; right; right; left
      rcases h7 with ⟨p, hp, h1, h2⟩; exact ⟨p, hp, h1.symm, h2.symm⟩
    · right; right; right; right; right; right; right; left
      rcases h8 with ⟨rfl, rfl⟩ | ⟨q, h1, h2⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨q, h1.symm, h2.symm⟩
    · right; right; right; right; right; right; right; right; left
      rcases h9 with ⟨rfl, rfl⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨p, h1.symm, h2.symm⟩
    · right; right; right; right; right; right; right; right; right; left
      rcases h10 with ⟨j, hj⟩
      split_ifs at hj with hk2
      · simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at hj
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨p, h1, h2⟩
        · exact ⟨j, hk2, Or.inl ⟨rfl, Or.inl rfl⟩⟩
        · exact ⟨j, hk2, Or.inl ⟨rfl, Or.inr rfl⟩⟩
        · exact ⟨j, hk2, Or.inr ⟨p, h1.symm, h2.symm⟩⟩
      · simp at hj
    · right; right; right; right; right; right; right; right; right; right
      rcases h11 with ⟨rfl, rfl⟩ | ⟨q, h1, h2⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨q, h1.symm, h2.symm⟩
  · intro h
    rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
    · left; left; left; left; left; left; left; left; left; left
      rcases h1 with ⟨j, hj⟩ | ⟨rfl, rfl⟩
      · left; refine ⟨j, ?_⟩
        by_cases hk1 : s.ksFn j = 1
        · have hb : (s.ks.getD j.val 0 == 1) = true := beq_iff_eq.mpr hk1
          simp only [hb, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
          rcases hj with ⟨rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · have hb : (s.ks.getD j.val 0 == 1) = false := beq_false_of_ne hk1
          simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq]
          rcases hj with ⟨rfl, rfl⟩ | ⟨hk1', _⟩
          · exact ⟨rfl, rfl⟩
          · exact absurd hk1' hk1
      · exact Or.inr ⟨rfl, rfl⟩
    · left; left; left; left; left; left; left; left; left; right
      rcases h2 with ⟨p, hp, rfl, rfl⟩; exact ⟨p, hp, rfl, rfl⟩
    · left; left; left; left; left; left; left; left; right
      rcases h3 with ⟨j, p, rfl, rfl⟩; exact ⟨j, p, rfl, rfl⟩
    · left; left; left; left; left; left; left; right
      rcases h4 with ⟨p, rfl, rfl⟩; exact ⟨p, rfl, rfl⟩
    · left; left; left; left; left; left; right; exact h5
    · left; left; left; left; left; right
      rcases h6 with ⟨j, hk2, rfl, rfl⟩
      exact ⟨j, by simp; exact hk2⟩
    · left; left; left; left; right
      rcases h7 with ⟨p, hp, rfl, rfl⟩; exact ⟨p, hp, rfl, rfl⟩
    · left; left; left; right
      rcases h8 with ⟨rfl, rfl⟩ | ⟨q, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨q, rfl, rfl⟩
    · left; left; right
      rcases h9 with ⟨rfl, rfl⟩ | ⟨p, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨p, rfl, rfl⟩
    · left; right
      rcases h10 with ⟨j, hk2, hcase⟩
      refine ⟨j, ?_⟩
      simp only [show 2 ≤ s.ks.getD j.val 0 from hk2, ↓reduceIte, List.mem_cons,
        List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
      rcases hcase with ⟨rfl, rfl | rfl⟩ | ⟨p, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨p, rfl, rfl⟩)
    · right
      rcases h11 with ⟨rfl, rfl⟩ | ⟨q, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨q, rfl, rfl⟩

private lemma hz_lt_aux (s : SubdivCertSpec) (j : Fin s.r) (p : Fin (s.ksFn j - 1)) :
    zOffsetGen s.ksFn j + p.val < ∑ i : Fin s.r, (s.ksFn i - 1) := by
  unfold zOffsetGen
  have hle : (∑ i : Fin s.r, if i.val < j.val then s.ksFn i - 1 else 0) + (s.ksFn j - 1) ≤
      ∑ i : Fin s.r, (s.ksFn i - 1) := by
    rw [← Finset.add_sum_erase (s := Finset.univ) (a := j) (f := fun i : Fin s.r => s.ksFn i - 1) (Finset.mem_univ j)]
    have hsplit : ∑ i : Fin s.r, (if i.val < j.val then s.ksFn i - 1 else 0) =
        ∑ i ∈ Finset.univ.erase j, (if i.val < j.val then s.ksFn i - 1 else 0) := by
      rw [← Finset.add_sum_erase (s := Finset.univ) (a := j)
        (f := fun i : Fin s.r => if i.val < j.val then s.ksFn i - 1 else 0) (Finset.mem_univ j)]
      simp
    rw [hsplit, add_comm]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => by split_ifs <;> omega) _
  omega

private lemma hz_ord_aux (s : SubdivCertSpec) (j₁ j₂ : Fin s.r) (p₁ : Fin (s.ksFn j₁ - 1))
    (hlt : j₁.val < j₂.val) : zOffsetGen s.ksFn j₁ + p₁.val < zOffsetGen s.ksFn j₂ := by
  have hle : zOffsetGen s.ksFn j₁ + (s.ksFn j₁ - 1) ≤ zOffsetGen s.ksFn j₂ := by
    unfold zOffsetGen
    rw [← Finset.add_sum_erase (s := Finset.univ) (a := j₁)
      (f := fun i => if i.val < j₂.val then s.ksFn i - 1 else 0) (Finset.mem_univ j₁)]
    simp only [hlt, ↓reduceIte]; rw [add_comm (s.ksFn j₁ - 1)]
    refine Nat.add_le_add_right ?_ _
    rw [← Finset.add_sum_erase (s := Finset.univ) (a := j₁)
      (f := fun i => if i.val < j₁.val then s.ksFn i - 1 else 0) (Finset.mem_univ j₁)]
    simp only [lt_irrefl, ↓reduceIte, zero_add]
    exact Finset.sum_le_sum fun i _ => by split_ifs <;> omega
  omega

private lemma pos_iff_edges_base (s : SubdivCertSpec) (hv : s.valid = true)
    (a : Fin (s.r + 2)) (y : Fin (s.r + 2) ⊕ AuxVertex s.r s.L (s.L - 1) s.dStar s.ksFn) :
    0 < ((subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
      s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inl a) y : (⊥ : Subfield ℝ)) : ℝ) ↔
      subdivEdgePred s (subdivToNatGen s.L s.dStar s.ksFn (.inl a))
        (subdivToNatGen s.L s.dStar s.ksFn y) := by
  have u := s.valid_unpack hv
  have hL := u.1; have hdStar := u.2.1; have hdStarL := u.2.2.1
  have haMin := u.2.2.2.1; have hd0Min := u.2.2.2.2.1
  have hks_bd := u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hws_pos := u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hac := u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvsc := u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hv0c := u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd0c := u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hS_sub : s.r + ∑ j : Fin s.r, (s.ksFn j - 1) = ∑ j : Fin s.r, s.ksFn j := by
    have h1 : ∑ j : Fin s.r, (1 + (s.ksFn j - 1)) = ∑ j : Fin s.r, s.ksFn j :=
      Finset.sum_congr rfl fun j _ => by have := (hks_bd j).1; omega
    rw [Finset.sum_add_distrib] at h1; simpa using h1
  unfold subdivEdgePred
  rcases y with b | (q | q | ⟨jj', q⟩ | q)
  · -- Base -> Base
    dsimp only [subdivToNatGen]
    by_cases ha0 : a.val = 0
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inl a) (.inl b) = 0 := by
        have ha1 : s.acBot 1 = 0 := (hac 1).1 (Or.inl (by omega))
        have hL2 : s.L ≠ 2 := by omega
        simp [subdivAdj, ha0, ha1, hL2]
      rw [hA, ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
      rintro (((⟨j, h⟩ | h) | h | h | h | h | h | h | h | h | h | h))
      · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
      all_goals omega
    · by_cases haR : a.val = s.r + 1
      · have hd01 : s.d0cBot 1 = 0 := (hd0c 1).1 (Or.inl (by omega))
        by_cases hb0 : b.val = 0
        · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
              s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inl a) (.inl b) = s.v0cBot 0 := by
            simp [subdivAdj, haR, hb0]
          rw [hA]
          exact ⟨fun _ => Or.inl (Or.inr ⟨haR, hb0⟩), fun _ => (hv0c 0).2 (by omega)⟩
        · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
              s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inl a) (.inl b) = 0 := by
            simp [subdivAdj, haR, hd01, hb0]
          rw [hA, ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
          rintro (((⟨j, h⟩ | h) | h | h | h | h | h | h | h | h | h | h))
          · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
          · omega
          all_goals omega
      · let idx : Fin s.r := ⟨a.val - 1, by omega⟩
        have hidx_val : idx.val + 1 = a.val := by dsimp [idx]; omega
        by_cases hb0 : b.val = 0
        · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
              s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inl a) (.inl b) = s.vscBot idx 0 := by
            have h0a : (0 : ℕ) ≠ a.val := by omega
            have h0a1 : (0 : ℕ) ≠ a.val + 1 := by omega
            simp [subdivAdj, ha0, haR, hb0, h0a, idx]
          rw [hA]
          exact ⟨fun _ => Or.inl (Or.inl ⟨idx, Or.inl ⟨hidx_val.symm, hb0⟩⟩),
            fun _ => (hvsc idx 0).2 (hks_bd idx).1⟩
        · by_cases hba : b.val = a.val
          · by_cases hk1 : s.ksFn idx = 1
            · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
                  s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inl a) (.inl b) = s.wsBot idx := by
                have hba1 : a.val ≠ a.val + 1 := by omega
                have hidx_eq : (⟨a.val - 1, by omega⟩ : Fin s.r) = idx := rfl
                simp [subdivAdj, ha0, haR, hidx_eq, hba, hk1]
              rw [hA]
              exact ⟨fun _ => Or.inl (Or.inl ⟨idx, Or.inr ⟨hk1, Or.inl ⟨hidx_val.symm, hba.trans hidx_val.symm⟩⟩⟩),
                fun _ => hws_pos idx⟩
            · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
                  s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inl a) (.inl b) = 0 := by
                have hba1 : a.val ≠ a.val + 1 := by omega
                have hidx_eq : (⟨a.val - 1, by omega⟩ : Fin s.r) = idx := rfl
                simp [subdivAdj, ha0, haR, hidx_eq, hba, hk1]
              rw [hA, ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
              rintro (((⟨j, h⟩ | h) | h | h | h | h | h | h | h | h | h | h))
              · rcases h with ⟨_, h2⟩ | ⟨hkj, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
                · omega
                · have : j = idx := Fin.ext (by omega); subst this; exact hk1 hkj
                · omega
              · omega
              all_goals omega
          · by_cases hba1 : b.val = a.val + 1
            · by_cases hk1 : s.ksFn idx = 1
              · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
                    s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inl a) (.inl b) = 1 := by
                  have hidx_eq : (⟨a.val - 1, by omega⟩ : Fin s.r) = idx := rfl
                  have hne0 : a.val + 1 ≠ 0 := by omega
                  have hnea : a.val + 1 ≠ a.val := by omega
                  simp [subdivAdj, ha0, haR, hidx_eq, hba1, hk1]
                rw [hA, OneMemClass.coe_one]
                exact ⟨fun _ => Or.inl (Or.inl ⟨idx, Or.inr ⟨hk1, Or.inr ⟨hidx_val.symm, by omega⟩⟩⟩),
                  fun _ => zero_lt_one⟩
              · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
                    s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inl a) (.inl b) = 0 := by
                  have hidx_eq : (⟨a.val - 1, by omega⟩ : Fin s.r) = idx := rfl
                  have hne0 : a.val + 1 ≠ 0 := by omega
                  have hnea : a.val + 1 ≠ a.val := by omega
                  simp [subdivAdj, ha0, haR, hidx_eq, hba1, hk1]
                rw [hA, ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
                rintro (((⟨j, h⟩ | h) | h | h | h | h | h | h | h | h | h | h))
                · rcases h with ⟨_, h2⟩ | ⟨hkj, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
                  · omega
                  · omega
                  · have : j = idx := Fin.ext (by omega); subst this; exact hk1 hkj
                · omega
                all_goals omega
            · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
                  s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inl a) (.inl b) = 0 := by
                simp only [subdivAdj, ha0, haR, ↓reduceDIte, hb0, hba, hba1, and_false, ↓reduceIte, add_zero]
              rw [hA, ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
              rintro (((⟨j, h⟩ | h) | h | h | h | h | h | h | h | h | h | h))
              · rcases h with ⟨_, h2⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega
              · omega
              all_goals omega
  · -- Base -> Y
    dsimp only [subdivToNatGen]
    by_cases ha0 : a.val = 0
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inl a) (.inr (.y q)) = s.acBot (q.val + 2) := by
        simp [subdivAdj, ha0]
      rw [hA]
      constructor
      · intro hpos
        have hge : s.aMin ≤ q.val + 2 := by
          by_contra hlt; push Not at hlt
          rw [(hac (q.val + 2)).1 (Or.inl hlt)] at hpos; simp at hpos
        exact Or.inr (Or.inl ⟨⟨q.val, by have := q.isLt; omega⟩, hge, ha0, rfl⟩)
      · intro hmem
        have hge : s.aMin ≤ q.val + 2 := by
          rcases hmem with (((⟨j, h⟩ | h) | ⟨p', hp', _, heq⟩ | ⟨j, p', h1, _⟩ | ⟨p', h1, _⟩ |
            ⟨_, h1⟩ | ⟨j, _, h1, _⟩ | ⟨p', _, h1, _⟩ | h | h | ⟨j, _, h⟩ | h))
          · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
          · omega
          · have : p'.val = q.val := by omega
            rw [← this]; exact hp'
          all_goals omega
        exact (hac (q.val + 2)).2 ⟨hge, by have := q.isLt; omega⟩
    · by_cases haR : a.val = s.r + 1
      · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
            s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inl a) (.inr (.y q)) = s.v0cBot (q.val + 1) := by
          simp [subdivAdj, haR]
        rw [hA]
        by_cases hq : q.val + 1 < s.dStar
        · exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨q.val, by omega⟩, haR, rfl⟩))),
            fun _ => (hv0c (q.val + 1)).2 hq⟩
        · rw [(hv0c (q.val + 1)).1 (by omega), ZeroMemClass.coe_zero,
            lt_self_iff_false, false_iff]
          rintro (((⟨j, h⟩ | h) | ⟨p', _, h1, _⟩ | ⟨j, p', h1, _⟩ | ⟨p', _, heq⟩ |
            ⟨h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨p', _, _, heq⟩ | h | h | ⟨j, _, h⟩ | h))
          · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
          · omega
          · omega
          · omega
          · have := p'.isLt; omega
          · omega
          · omega
          · have := hS_sub; omega
          all_goals rcases h with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> omega
      · let idx : Fin s.r := ⟨a.val - 1, by omega⟩
        have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
            s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inl a) (.inr (.y q)) = s.vscBot idx (q.val + 1) := by
          simp only [subdivAdj, ha0, haR, ↓reduceDIte]; rfl
        rw [hA]
        by_cases hq : q.val + 1 < s.ksFn idx
        · exact ⟨fun _ => Or.inr (Or.inr (Or.inl ⟨idx, ⟨q.val, by omega⟩, by dsimp [idx]; omega, rfl⟩)),
            fun _ => (hvsc idx (q.val + 1)).2 hq⟩
        · rw [(hvsc idx (q.val + 1)).1 (by omega), ZeroMemClass.coe_zero,
            lt_self_iff_false, false_iff]
          rintro (((⟨j, h⟩ | h) | ⟨p', _, h1, _⟩ | ⟨j, p', h1, heq⟩ | ⟨p', h1, _⟩ |
            ⟨h1, _⟩ | ⟨j, _, _, heq⟩ | ⟨p', _, h1, _⟩ | h | h | ⟨j, _, h⟩ | h))
          · rcases h with ⟨_, h2⟩ | ⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;> omega
          · omega
          · omega
          · have hj : j = idx := Fin.ext (by dsimp [idx]; omega); subst hj; have := p'.isLt; omega
          all_goals omega
  · -- Base -> X
    dsimp only [subdivToNatGen]
    by_cases h0 : a.val = 0 ∧ q.val = 0
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inl a) (.inr (.x q)) = 1 := by
        simp [subdivAdj, h0]
      rw [hA, OneMemClass.coe_one]
      exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0.1, by omega⟩)))), fun _ => zero_lt_one⟩
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inl a) (.inr (.x q)) = 0 := by
        simp only [subdivAdj]; split_ifs; simp_all
      rw [hA, ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
      rintro (((⟨j, h⟩ | h) | ⟨p', _, _, heq⟩ | ⟨j, p', _, heq⟩ | ⟨p', _, heq⟩ |
        ⟨h1, h2⟩ | ⟨j, _, _, heq⟩ | ⟨p', _, _, heq⟩ | h | h | ⟨j, _, h⟩ | h))
      · rcases h with ⟨_, h2⟩ | ⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;> omega
      · omega
      · have := p'.isLt; omega
      · have := p'.isLt; have := (hks_bd j).2; omega
      · have := p'.isLt; omega
      · exact h0 ⟨h1, by omega⟩
      · omega
      · have := hS_sub; omega
      all_goals rcases h with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> omega
  · -- Base -> Z
    dsimp only [subdivToNatGen]
    by_cases h0 : a.val = jj'.val + 1 ∧ q.val = 0
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inl a) (.inr (.z jj' q)) = 1 := by
        simp [subdivAdj, h0]
      rw [hA, OneMemClass.coe_one]
      have hk2 : 2 ≤ s.ksFn jj' := by have := q.isLt; omega
      exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨jj', hk2, h0.1, by omega⟩))))),
        fun _ => zero_lt_one⟩
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inl a) (.inr (.z jj' q)) = 0 := by
        simp [subdivAdj, h0]
      rw [hA, ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
      have hqlt := hz_lt_aux s jj' q
      rintro (((⟨j, h⟩ | h) | ⟨p', _, _, heq⟩ | ⟨j, p', _, heq⟩ | ⟨p', _, heq⟩ |
        ⟨_, heq⟩ | ⟨j, _, h1, heq⟩ | ⟨p', _, _, heq⟩ | h | h | ⟨j, _, h⟩ | h))
      · rcases h with ⟨_, h2⟩ | ⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;> omega
      · omega
      · have := p'.isLt; omega
      · have := p'.isLt; have := (hks_bd j).2; omega
      · have := p'.isLt; omega
      · omega
      · by_cases hjj : j = jj'
        · subst hjj; exact h0 ⟨h1, by omega⟩
        · rcases lt_or_gt_of_ne (fun hc => hjj (Fin.ext hc)) with hlt | hgt
          · have := hz_ord_aux s j jj' ⟨0, by have := q.isLt; omega⟩ hlt; omega
          · have := hz_ord_aux s jj' j q hgt; omega
      · omega
      all_goals rcases h with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> omega
  · -- Base -> U
    dsimp only [subdivToNatGen]
    by_cases haR : a.val = s.r + 1
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inl a) (.inr (.u q)) = s.d0cBot (q.val + 2) := by
        simp [subdivAdj, haR]
      rw [hA]
      constructor
      · intro hpos
        have hge : s.d0Min ≤ q.val + 2 := by
          by_contra hlt; push Not at hlt
          rw [(hd0c (q.val + 2)).1 (Or.inl hlt)] at hpos; simp at hpos
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hge, haR, rfl⟩))))))
      · intro hmem
        have hge : s.d0Min ≤ q.val + 2 := by
          rcases hmem with (((⟨j, h⟩ | h) | ⟨p', _, h1, _⟩ | ⟨j, p', h1, _⟩ | ⟨p', _, heq⟩ |
            ⟨h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨p', hp', _, heq⟩ | h | h | ⟨j, _, h⟩ | h))
          · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
          · omega
          · omega
          · omega
          · have := p'.isLt; omega
          · omega
          · omega
          · have : p' = q := Fin.ext (by omega); subst this; exact hp'
          all_goals rcases h with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> omega
        exact (hd0c (q.val + 2)).2 ⟨hge, by omega⟩
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inl a) (.inr (.u q)) = 0 := by
        simp [subdivAdj, haR]
      rw [hA, ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
      rintro (((⟨j, h⟩ | h) | ⟨p', _, _, heq⟩ | ⟨j, p', _, heq⟩ | ⟨p', h1, _⟩ |
        ⟨_, heq⟩ | ⟨j, _, _, heq⟩ | ⟨p', _, h1, _⟩ | h | h | ⟨j, _, h⟩ | h))
      · rcases h with ⟨_, h2⟩ | ⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;> omega
      · omega
      · have := p'.isLt; omega
      · have := p'.isLt; have := (hks_bd j).2; omega
      · omega
      · omega
      · have := hz_lt_aux s j ⟨0, by omega⟩; omega
      · omega
      all_goals rcases h with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> omega

private lemma pos_iff_edges_y (s : SubdivCertSpec) (hv : s.valid = true)
    (p : Fin (s.L - 1 - 1)) (y : Fin (s.r + 2) ⊕ AuxVertex s.r s.L (s.L - 1) s.dStar s.ksFn) :
    0 < ((subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
      s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.y p)) y : (⊥ : Subfield ℝ)) : ℝ) ↔
      subdivEdgePred s (subdivToNatGen s.L s.dStar s.ksFn (.inr (.y p)))
        (subdivToNatGen s.L s.dStar s.ksFn y) := by
  have u := s.valid_unpack hv
  have hL := u.1; have hdStar := u.2.1; have hdStarL := u.2.2.1
  have hks_bd := u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS_sub : s.r + ∑ j : Fin s.r, (s.ksFn j - 1) = ∑ j : Fin s.r, s.ksFn j := by
    have h1 : ∑ j : Fin s.r, (1 + (s.ksFn j - 1)) = ∑ j : Fin s.r, s.ksFn j :=
      Finset.sum_congr rfl fun j _ => by have := (hks_bd j).1; omega
    rw [Finset.sum_add_distrib] at h1; simpa using h1
  unfold subdivEdgePred
  rcases y with b | (q | q | ⟨jj', q⟩ | q)
  · dsimp only [subdivToNatGen]
    by_cases h0 : p.val = 0 ∧ b.val = 0
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.y p)) (.inl b) = 1 := by simp [subdivAdj, h0]
      rw [hA, OneMemClass.coe_one]
      exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨by omega, h0.2⟩)))))))),
        fun _ => zero_lt_one⟩
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.y p)) (.inl b) = 0 := by
        simp only [subdivAdj]; split_ifs; simp_all
      rw [hA, ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
      rintro (((⟨j, h⟩ | h) | ⟨_, _, h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, h1, _⟩ |
        ⟨h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, _, h1, _⟩ | (⟨h1, h2⟩ | ⟨_, _, h2⟩) |
        (⟨h1, _⟩ | ⟨_, h1, _⟩) | ⟨j, _, (⟨h1, _⟩ | ⟨_, h1, _⟩)⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩)))
      · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
      all_goals omega
  · dsimp only [subdivToNatGen]
    by_cases h0 : p.val = q.val + 1
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.y p)) (.inr (.y q)) = 1 := by simp [subdivAdj, h0]
      rw [hA, OneMemClass.coe_one]
      exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨⟨q.val, by have := p.isLt; omega⟩, by dsimp; omega, rfl⟩)))))))),
        fun _ => zero_lt_one⟩
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.y p)) (.inr (.y q)) = 0 := by simp [subdivAdj, h0]
      rw [hA, ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
      rintro (((⟨j, h⟩ | h) | ⟨_, _, h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, h1, _⟩ |
        ⟨h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, _, h1, _⟩ | (⟨_, h2⟩ | ⟨q', h1, h2⟩) |
        (⟨h1, _⟩ | ⟨_, h1, _⟩) | ⟨j, _, (⟨h1, _⟩ | ⟨_, h1, _⟩)⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩)))
      · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
      all_goals omega
  all_goals (
      dsimp only [subdivAdj, subdivToNatGen]
      rw [ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
      rintro (((⟨j, h⟩ | h) | ⟨_, _, h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, h1, _⟩ |
        ⟨h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, _, h1, _⟩ | (⟨_, h2⟩ | ⟨q', _, h2⟩) |
        (⟨h1, _⟩ | ⟨_, h1, _⟩) | ⟨j, _, (⟨h1, _⟩ | ⟨_, h1, _⟩)⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩)))
      · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
      all_goals omega)

private lemma pos_iff_edges_x (s : SubdivCertSpec) (hv : s.valid = true)
    (p : Fin (s.L - 2)) (y : Fin (s.r + 2) ⊕ AuxVertex s.r s.L (s.L - 1) s.dStar s.ksFn) :
    0 < ((subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
      s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.x p)) y : (⊥ : Subfield ℝ)) : ℝ) ↔
      subdivEdgePred s (subdivToNatGen s.L s.dStar s.ksFn (.inr (.x p)))
        (subdivToNatGen s.L s.dStar s.ksFn y) := by
  have u := s.valid_unpack hv
  have hL := u.1; have hdStar := u.2.1; have hdStarL := u.2.2.1
  have hks_bd := u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS_sub : s.r + ∑ j : Fin s.r, (s.ksFn j - 1) = ∑ j : Fin s.r, s.ksFn j := by
    have h1 : ∑ j : Fin s.r, (1 + (s.ksFn j - 1)) = ∑ j : Fin s.r, s.ksFn j :=
      Finset.sum_congr rfl fun j _ => by have := (hks_bd j).1; omega
    rw [Finset.sum_add_distrib] at h1; simpa using h1
  unfold subdivEdgePred
  rcases y with b | (q | q | ⟨jj', q⟩ | q)
  · dsimp only [subdivToNatGen]
    by_cases h0 : p.val + 1 = s.L - 2 ∧ b.val = 1
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.x p)) (.inl b) = 1 := by simp [subdivAdj, h0]
      rw [hA, OneMemClass.coe_one]
      exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨by omega, h0.2⟩))))))))),
        fun _ => zero_lt_one⟩
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.x p)) (.inl b) = 0 := by simp [subdivAdj, h0]
      rw [hA, ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
      rintro (((⟨j, h⟩ | h) | ⟨_, _, h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, h1, _⟩ |
        ⟨h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, _, h1, _⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩) |
        (⟨h1, h2⟩ | ⟨_, _, h2⟩) | ⟨j, _, (⟨h1, _⟩ | ⟨_, h1, _⟩)⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩)))
      · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
      all_goals omega
  · dsimp only [subdivAdj, subdivToNatGen]
    rw [ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
    rintro (((⟨j, h⟩ | h) | ⟨_, _, h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, h1, _⟩ |
      ⟨h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, _, h1, _⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩) |
      (⟨_, h2⟩ | ⟨_, _, h2⟩) | ⟨j, _, (⟨h1, _⟩ | ⟨_, h1, _⟩)⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩)))
    · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
    all_goals omega
  · dsimp only [subdivToNatGen]
    by_cases h0 : q.val = p.val + 1
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.x p)) (.inr (.x q)) = 1 := by simp [subdivAdj, h0]
      rw [hA, OneMemClass.coe_one]
      exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨⟨p.val, by have := q.isLt; omega⟩, rfl, by dsimp; omega⟩))))))))),
        fun _ => zero_lt_one⟩
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.x p)) (.inr (.x q)) = 0 := by simp [subdivAdj, h0]
      rw [hA, ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
      rintro (((⟨j, h⟩ | h) | ⟨_, _, h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, h1, _⟩ |
        ⟨h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, _, h1, _⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩) |
        (⟨_, h2⟩ | ⟨p', h1, h2⟩) | ⟨j, _, (⟨h1, _⟩ | ⟨_, h1, _⟩)⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩)))
      · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
      all_goals omega
  all_goals (
      dsimp only [subdivAdj, subdivToNatGen]
      rw [ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
      rintro (((⟨j, h⟩ | h) | ⟨_, _, h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, h1, _⟩ |
        ⟨h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, _, h1, _⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩) |
        (⟨_, h2⟩ | ⟨_, _, h2⟩) | ⟨j, _, (⟨h1, _⟩ | ⟨_, h1, _⟩)⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩)))
      · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
      all_goals omega)

private lemma pos_iff_edges_z (s : SubdivCertSpec) (hv : s.valid = true)
    (jj : Fin s.r) (p : Fin (s.ksFn jj - 1))
    (y : Fin (s.r + 2) ⊕ AuxVertex s.r s.L (s.L - 1) s.dStar s.ksFn) :
    0 < ((subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
      s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.z jj p)) y : (⊥ : Subfield ℝ)) : ℝ) ↔
      subdivEdgePred s (subdivToNatGen s.L s.dStar s.ksFn (.inr (.z jj p)))
        (subdivToNatGen s.L s.dStar s.ksFn y) := by
  have u := s.valid_unpack hv
  have hL := u.1; have hdStar := u.2.1; have hdStarL := u.2.2.1
  have hks_bd := u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hws_pos := u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS_sub : s.r + ∑ j : Fin s.r, (s.ksFn j - 1) = ∑ j : Fin s.r, s.ksFn j := by
    have h1 : ∑ j : Fin s.r, (1 + (s.ksFn j - 1)) = ∑ j : Fin s.r, s.ksFn j :=
      Finset.sum_congr rfl fun j _ => by have := (hks_bd j).1; omega
    rw [Finset.sum_add_distrib] at h1; simpa using h1
  have hplt := hz_lt_aux s jj p
  have hk2 : 2 ≤ s.ksFn jj := by have := p.isLt; omega
  unfold subdivEdgePred
  rcases y with b | (q | q | ⟨jj', q⟩ | q)
  · dsimp only [subdivToNatGen]
    by_cases hlast : p.val + 1 = s.ksFn jj - 1
    · by_cases hb1 : b.val = jj.val + 1
      · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
            s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.z jj p)) (.inl b) = s.wsBot jj := by
          have hb2 : b.val ≠ jj.val + 2 := by omega
          simp [subdivAdj, hlast, hb1]
        rw [hA]
        exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨jj, hk2, Or.inl ⟨by omega, Or.inl hb1⟩⟩))))))))),
          fun _ => hws_pos jj⟩
      · by_cases hb2 : b.val = jj.val + 2
        · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
              s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.z jj p)) (.inl b) = 1 := by
            simp [subdivAdj, hlast, hb2]
          rw [hA, OneMemClass.coe_one]
          exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨jj, hk2, Or.inl ⟨by omega, Or.inr hb2⟩⟩))))))))),
            fun _ => zero_lt_one⟩
        · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
              s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.z jj p)) (.inl b) = 0 := by
            simp [subdivAdj, hlast, hb1, hb2]
          rw [hA, ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
          rintro (((⟨j, h⟩ | h) | ⟨_, _, h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, h1, _⟩ |
            ⟨h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, _, h1, _⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩) |
            (⟨h1, _⟩ | ⟨_, h1, _⟩) | ⟨j, hkj2, (⟨h1, h2⟩ | ⟨_, _, h2⟩)⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩)))
          · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · by_cases hjj : j = jj
            · subst hjj; rcases h2 with h2 | h2 <;> [exact hb1 h2; exact hb2 h2]
            · rcases lt_or_gt_of_ne (fun hc => hjj (Fin.ext hc)) with hlt | hgt
              · have := hz_ord_aux s j jj ⟨s.ksFn j - 2, by omega⟩ hlt; dsimp at this; omega
              · have := hz_ord_aux s jj j p hgt; omega
          · omega
          · omega
          · omega
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.z jj p)) (.inl b) = 0 := by
        simp [subdivAdj, hlast]
      rw [hA, ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
      rintro (((⟨j, h⟩ | h) | ⟨_, _, h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, h1, _⟩ |
        ⟨h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, _, h1, _⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩) |
        (⟨h1, _⟩ | ⟨_, h1, _⟩) | ⟨j, hkj2, (⟨h1, _⟩ | ⟨_, _, h2⟩)⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩)))
      · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · by_cases hjj : j = jj
        · subst hjj; omega
        · rcases lt_or_gt_of_ne (fun hc => hjj (Fin.ext hc)) with hlt | hgt
          · have := hz_ord_aux s j jj ⟨s.ksFn j - 2, by omega⟩ hlt; dsimp at this; omega
          · have := hz_ord_aux s jj j p hgt; omega
      · omega
      · omega
      · omega
  · dsimp only [subdivAdj, subdivToNatGen]
    rw [ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
    rintro (((⟨j, h⟩ | h) | ⟨_, _, h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, h1, _⟩ |
      ⟨h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, _, h1, _⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩) |
      (⟨h1, _⟩ | ⟨_, h1, _⟩) | ⟨j, _, (⟨_, h2⟩ | ⟨_, _, h2⟩)⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩)))
    · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
    all_goals omega
  · dsimp only [subdivAdj, subdivToNatGen]
    rw [ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
    rintro (((⟨j, h⟩ | h) | ⟨_, _, h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, h1, _⟩ |
      ⟨h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, _, h1, _⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩) |
      (⟨h1, _⟩ | ⟨_, h1, _⟩) | ⟨j, _, (⟨_, h2⟩ | ⟨_, _, h2⟩)⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩)))
    · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
    all_goals omega
  · dsimp only [subdivToNatGen]
    have hqlt := hz_lt_aux s jj' q
    by_cases h0 : jj = jj' ∧ q.val = p.val + 1
    · rcases h0 with ⟨rfl, hqp⟩
      have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.z jj p)) (.inr (.z jj q)) = 1 := by
        simp [subdivAdj, hqp]
      rw [hA, OneMemClass.coe_one]
      exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨jj, hk2, Or.inr ⟨⟨p.val, by have := q.isLt; omega⟩, rfl, by dsimp; omega⟩⟩))))))))),
        fun _ => zero_lt_one⟩
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.z jj p)) (.inr (.z jj' q)) = 0 := by
        simp [subdivAdj, h0]
      rw [hA, ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
      rintro (((⟨j, h⟩ | h) | ⟨_, _, h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, h1, _⟩ |
        ⟨h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, _, h1, _⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩) |
        (⟨h1, _⟩ | ⟨_, h1, _⟩) | ⟨j, hkj2, (⟨_, h2⟩ | ⟨p', h1, h2⟩)⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩)))
      · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · have hj1 : j = jj := by
          by_contra hne
          rcases lt_or_gt_of_ne (fun hc => hne (Fin.ext hc)) with hlt | hgt
          · have := hz_ord_aux s j jj ⟨p'.val, by have := p'.isLt; omega⟩ hlt; dsimp at this; omega
          · have := hz_ord_aux s jj j p hgt; omega
        have hj2 : j = jj' := by
          by_contra hne
          rcases lt_or_gt_of_ne (fun hc => hne (Fin.ext hc)) with hlt | hgt
          · have := hz_ord_aux s j jj' ⟨p'.val + 1, by have := p'.isLt; omega⟩ hlt; dsimp at this; omega
          · have := hz_ord_aux s jj' j q hgt; omega
        subst hj1; subst hj2
        exact h0 ⟨rfl, by omega⟩
      · omega
      · omega
  · dsimp only [subdivAdj, subdivToNatGen]
    rw [ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
    rintro (((⟨j, h⟩ | h) | ⟨_, _, h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, h1, _⟩ |
      ⟨h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, _, h1, _⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩) |
      (⟨h1, _⟩ | ⟨_, h1, _⟩) | ⟨j, hkj2, (⟨_, h2⟩ | ⟨p', _, h2⟩)⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩)))
    · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
    all_goals first | omega | (have := hz_lt_aux s j ⟨p'.val + 1, by have := p'.isLt; omega⟩; dsimp at this; omega)

private lemma pos_iff_edges_u (s : SubdivCertSpec) (hv : s.valid = true)
    (p : Fin (s.dStar - 1))
    (y : Fin (s.r + 2) ⊕ AuxVertex s.r s.L (s.L - 1) s.dStar s.ksFn) :
    0 < ((subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
      s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.u p)) y : (⊥ : Subfield ℝ)) : ℝ) ↔
      subdivEdgePred s (subdivToNatGen s.L s.dStar s.ksFn (.inr (.u p)))
        (subdivToNatGen s.L s.dStar s.ksFn y) := by
  have u := s.valid_unpack hv
  have hL := u.1; have hdStar := u.2.1; have hdStarL := u.2.2.1
  have hks_bd := u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS_sub : s.r + ∑ j : Fin s.r, (s.ksFn j - 1) = ∑ j : Fin s.r, s.ksFn j := by
    have h1 : ∑ j : Fin s.r, (1 + (s.ksFn j - 1)) = ∑ j : Fin s.r, s.ksFn j :=
      Finset.sum_congr rfl fun j _ => by have := (hks_bd j).1; omega
    rw [Finset.sum_add_distrib] at h1; simpa using h1
  unfold subdivEdgePred
  rcases y with b | (q | q | ⟨jj', q⟩ | q)
  · dsimp only [subdivToNatGen]
    by_cases h0 : p.val = 0 ∧ b.val = s.r + 1
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.u p)) (.inl b) = 1 := by simp [subdivAdj, h0]
      rw [hA, OneMemClass.coe_one]
      exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [h0.1], h0.2⟩)))))))))),
        fun _ => zero_lt_one⟩
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.u p)) (.inl b) = 0 := by simp [subdivAdj, h0]
      rw [hA, ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
      rintro (((⟨j, h⟩ | h) | ⟨_, _, h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, h1, _⟩ |
        ⟨h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, _, h1, _⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩) |
        (⟨h1, _⟩ | ⟨_, h1, _⟩) | ⟨j, hkj2, (⟨h1, _⟩ | ⟨p', h1, _⟩)⟩ | (⟨h1, h2⟩ | ⟨_, _, h2⟩)))
      · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
      all_goals first | omega | (have := hz_lt_aux s j ⟨s.ksFn j - 2, by omega⟩; dsimp at this; omega)
  · dsimp only [subdivAdj, subdivToNatGen]
    rw [ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
    rintro (((⟨j, h⟩ | h) | ⟨_, _, h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, h1, _⟩ |
      ⟨h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, _, h1, _⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩) |
      (⟨h1, _⟩ | ⟨_, h1, _⟩) | ⟨j, hkj2, (⟨h1, _⟩ | ⟨p', h1, _⟩)⟩ | (⟨_, h2⟩ | ⟨_, _, h2⟩)))
    · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
    all_goals omega
  · dsimp only [subdivAdj, subdivToNatGen]
    rw [ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
    rintro (((⟨j, h⟩ | h) | ⟨_, _, h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, h1, _⟩ |
      ⟨h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, _, h1, _⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩) |
      (⟨h1, _⟩ | ⟨_, h1, _⟩) | ⟨j, hkj2, (⟨h1, _⟩ | ⟨p', h1, _⟩)⟩ | (⟨_, h2⟩ | ⟨_, _, h2⟩)))
    · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
    all_goals omega
  · dsimp only [subdivAdj, subdivToNatGen]
    rw [ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
    have hqlt := hz_lt_aux s jj' q
    rintro (((⟨j, h⟩ | h) | ⟨_, _, h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, h1, _⟩ |
      ⟨h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, _, h1, _⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩) |
      (⟨h1, _⟩ | ⟨_, h1, _⟩) | ⟨j, hkj2, (⟨h1, _⟩ | ⟨p', h1, _⟩)⟩ | (⟨_, h2⟩ | ⟨_, _, h2⟩)))
    · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
    all_goals omega
  · dsimp only [subdivToNatGen]
    by_cases h0 : p.val = q.val + 1
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.u p)) (.inr (.u q)) = 1 := by simp [subdivAdj, h0]
      rw [hA, OneMemClass.coe_one]
      exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨q.val, by have := p.isLt; omega⟩, by dsimp; omega, rfl⟩)))))))))),
        fun _ => zero_lt_one⟩
    · have hA : subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
          s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot (.inr (.u p)) (.inr (.u q)) = 0 := by simp [subdivAdj, h0]
      rw [hA, ZeroMemClass.coe_zero, lt_self_iff_false, false_iff]
      rintro (((⟨j, h⟩ | h) | ⟨_, _, h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, h1, _⟩ |
        ⟨h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, _, h1, _⟩ | (⟨h1, _⟩ | ⟨_, h1, _⟩) |
        (⟨h1, _⟩ | ⟨_, h1, _⟩) | ⟨j, hkj2, (⟨h1, _⟩ | ⟨p', h1, _⟩)⟩ | (⟨_, h2⟩ | ⟨q', h1, h2⟩)))
      · rcases h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
      all_goals first | omega | (have := hz_lt_aux s j ⟨s.ksFn j - 2, by omega⟩; dsimp at this; omega)

/-- Exact support equivalence for `SubdivCertSpec.matQ`: `0 < A i j ↔ (i.val, j.val) ∈ subdivEdgeListThr`. -/
lemma SubdivCertSpec.pos_iff_mem_edges (s : SubdivCertSpec) (hv : s.valid = true) :
    let edges := subdivEdgeListThr s.r s.L s.dStar s.aMin s.d0Min s.ks
    (∀ i j : Fin s.dim, 0 < ((s.matQ hv) i j : ℝ) ↔ (i.val, j.val) ∈ edges) ∧
    (∀ i j : Fin s.dim, ((s.matQ hv) i j : ℝ) ≠ 0 ↔ (i.val, j.val) ∈ edges) := by
  intro edges
  have hks_len := (s.valid_unpack hv).2.2.2.2.2.1
  have hpos_iff : ∀ i j : Fin s.dim, 0 < ((s.matQ hv) i j : ℝ) ↔ (i.val, j.val) ∈ edges := by
    intro i j
    have hmap := congrFun (congrFun (s.matQ_map_real hv) i) j
    simp only [Matrix.map_apply] at hmap
    change ((s.matQ hv) i j : ℝ) = ((s.matBot hv) i j : ℝ) at hmap
    rw [hmap]
    set x := (s.equiv hv).symm i
    set y := (s.equiv hv).symm j
    have hi_val : i.val = subdivToNatGen s.L s.dStar s.ksFn x := by
      have h := s.equiv_val hv x; rw [Equiv.apply_symm_apply] at h; exact h
    have hj_val : j.val = subdivToNatGen s.L s.dStar s.ksFn y := by
      have h := s.equiv_val hv y; rw [Equiv.apply_symm_apply] at h; exact h
    rw [hi_val, hj_val, mem_subdivEdgeListThr_iff s hks_len]
    change 0 < ((subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
      s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot x y : (⊥ : Subfield ℝ)) : ℝ) ↔
      subdivEdgePred s (subdivToNatGen s.L s.dStar s.ksFn x) (subdivToNatGen s.L s.dStar s.ksFn y)
    rcases x with a | (p | p | ⟨jj, p⟩ | p)
    · exact pos_iff_edges_base s hv a y
    · exact pos_iff_edges_y s hv p y
    · exact pos_iff_edges_x s hv p y
    · exact pos_iff_edges_z s hv jj p y
    · exact pos_iff_edges_u s hv p y
  refine ⟨hpos_iff, fun i j => ?_⟩
  rw [← hpos_iff i j]
  exact ⟨fun hne => lt_of_le_of_ne (s.nonneg_real hv i j) hne.symm, ne_of_gt⟩

/-! ### Part 2: Closed-form `Int` right/left eigenvector checker for `SubdivCertSpec` (`decide +kernel`) -/

def checkSubdivRightEig (s : SubdivCertSpec) (bN bD : ℤ) (uNum : Array ℤ) : Bool :=
  let yStart := s.r + 2
  let xStart := s.r + s.L
  let zStart := s.r + 2 * s.L - 2
  let uStart := s.ks.sum + 2 * s.L - 2
  let ok0 :=
    let sY := ((List.finRange (s.L - 2)).map fun m =>
      s.aNum.getD (m.val + 1) 0 * uNum.getD (yStart + m.val) 0).sum
    bD * (sY + s.aDen * uNum.getD xStart 0) == bN * s.aDen * uNum.getD 0 0
  let okJ := (List.finRange s.r).all fun j =>
    let k := s.ks.getD j.val 0
    let wn := s.wsNum.getD j.val 0
    let wd := s.wsDen.getD j.val 1
    let vrow := s.vsNum.getD j.val []
    if k == 1 then
      bD * (wd * vrow.getD 0 0 * uNum.getD 0 0 + s.vDen * wn * uNum.getD (j.val + 1) 0 +
            s.vDen * wd * uNum.getD (j.val + 2) 0) ==
        bN * s.vDen * wd * uNum.getD (j.val + 1) 0
    else
      let sY := ((List.finRange (k - 1)).map fun m =>
        vrow.getD (m.val + 1) 0 * uNum.getD (yStart + m.val) 0).sum
      bD * (vrow.getD 0 0 * uNum.getD 0 0 + sY + s.vDen * uNum.getD (zStart + zOffsetList s.ks j.val) 0) ==
        bN * s.vDen * uNum.getD (j.val + 1) 0
  let okR1 :=
    let sY := ((List.finRange (s.dStar - 1)).map fun m =>
      s.vRNum.getD (m.val + 1) 0 * uNum.getD (yStart + m.val) 0).sum
    let sU := ((List.finRange (s.dStar - 1)).map fun m =>
      s.d0Num.getD (m.val + 1) 0 * uNum.getD (uStart + m.val) 0).sum
    bD * (s.d0Den * s.vRNum.getD 0 0 * uNum.getD 0 0 + s.d0Den * sY + s.vDen * sU) ==
      bN * s.vDen * s.d0Den * uNum.getD (s.r + 1) 0
  let okY := (List.finRange (s.L - 2)).all fun m =>
    let prev := if m.val == 0 then uNum.getD 0 0 else uNum.getD (yStart + m.val - 1) 0
    bD * prev == bN * uNum.getD (yStart + m.val) 0
  let okX := (List.finRange (s.L - 2)).all fun m =>
    let nxt := if m.val + 1 == s.L - 2 then uNum.getD 1 0 else uNum.getD (xStart + m.val + 1) 0
    bD * nxt == bN * uNum.getD (xStart + m.val) 0
  let okZ := (List.finRange s.r).all fun j =>
    let k := s.ks.getD j.val 0
    let wn := s.wsNum.getD j.val 0
    let wd := s.wsDen.getD j.val 1
    let zb := zStart + zOffsetList s.ks j.val
    (List.finRange (k - 1)).all fun m =>
      if m.val + 1 == k - 1 then
        bD * (wn * uNum.getD (j.val + 1) 0 + wd * uNum.getD (j.val + 2) 0) ==
          bN * wd * uNum.getD (zb + m.val) 0
      else
        bD * uNum.getD (zb + m.val + 1) 0 == bN * uNum.getD (zb + m.val) 0
  let okU := (List.finRange (s.dStar - 1)).all fun m =>
    let prev := if m.val == 0 then uNum.getD (s.r + 1) 0 else uNum.getD (uStart + m.val - 1) 0
    bD * prev == bN * uNum.getD (uStart + m.val) 0
  ok0 && okJ && okR1 && okY && okX && okZ && okU

def checkSubdivLeftEig (s : SubdivCertSpec) (bN bD : ℤ) (vNum : Array ℤ) : Bool :=
  let yStart := s.r + 2
  let xStart := s.r + s.L
  let zStart := s.r + 2 * s.L - 2
  let uStart := s.ks.sum + 2 * s.L - 2
  let ok0 :=
    let sJ := ((List.finRange s.r).map fun j =>
      vNum.getD (j.val + 1) 0 * (s.vsNum.getD j.val []).getD 0 0).sum
    bD * (sJ + vNum.getD (s.r + 1) 0 * s.vRNum.getD 0 0 + s.vDen * vNum.getD yStart 0) ==
      bN * s.vDen * vNum.getD 0 0
  let okJ := (List.finRange s.r).all fun j =>
    let k := s.ks.getD j.val 0
    let wn := s.wsNum.getD j.val 0
    let wd := s.wsDen.getD j.val 1
    let prevV :=
      if j.val == 0 then vNum.getD (xStart + s.L - 3) 0
      else
        let kp := s.ks.getD (j.val - 1) 0
        if kp == 1 then vNum.getD j.val 0
        else vNum.getD (zStart + zOffsetList s.ks (j.val - 1) + kp - 2) 0
    let cycV :=
      if k == 1 then vNum.getD (j.val + 1) 0
      else vNum.getD (zStart + zOffsetList s.ks j.val + k - 2) 0
    bD * (wd * prevV + wn * cycV) == bN * wd * vNum.getD (j.val + 1) 0
  let okR1 :=
    let prevV :=
      if s.r == 0 then 0
      else
        let kp := s.ks.getD (s.r - 1) 0
        if kp == 1 then vNum.getD s.r 0
        else vNum.getD (zStart + zOffsetList s.ks (s.r - 1) + kp - 2) 0
    bD * (prevV + vNum.getD uStart 0) == bN * vNum.getD (s.r + 1) 0
  let okY := (List.finRange (s.L - 2)).all fun m =>
    let sJ := ((List.finRange s.r).map fun j =>
      vNum.getD (j.val + 1) 0 * (s.vsNum.getD j.val []).getD (m.val + 1) 0).sum
    let vR := vNum.getD (s.r + 1) 0 * s.vRNum.getD (m.val + 1) 0
    let nxt := if m.val + 1 < s.L - 2 then vNum.getD (yStart + m.val + 1) 0 else 0
    bD * (s.vDen * vNum.getD 0 0 * s.aNum.getD (m.val + 1) 0 + s.aDen * (sJ + vR) + s.aDen * s.vDen * nxt) ==
      bN * s.aDen * s.vDen * vNum.getD (yStart + m.val) 0
  let okX := (List.finRange (s.L - 2)).all fun m =>
    let prev := if m.val == 0 then vNum.getD 0 0 else vNum.getD (xStart + m.val - 1) 0
    bD * prev == bN * vNum.getD (xStart + m.val) 0
  let okZ := (List.finRange s.r).all fun j =>
    let k := s.ks.getD j.val 0
    let zb := zStart + zOffsetList s.ks j.val
    (List.finRange (k - 1)).all fun m =>
      let prev := if m.val == 0 then vNum.getD (j.val + 1) 0 else vNum.getD (zb + m.val - 1) 0
      bD * prev == bN * vNum.getD (zb + m.val) 0
  let okU := (List.finRange (s.dStar - 1)).all fun m =>
    let nxt := if m.val + 1 < s.dStar - 1 then vNum.getD (uStart + m.val + 1) 0 else 0
    bD * (vNum.getD (s.r + 1) 0 * s.d0Num.getD (m.val + 1) 0 + s.d0Den * nxt) ==
      bN * s.d0Den * vNum.getD (uStart + m.val) 0
  ok0 && okJ && okR1 && okY && okX && okZ && okU

def checkDotOne (D : ℕ) (uNum vNum : Array ℤ) (uDen vDen : ℤ) : Bool :=
  (((List.finRange D).map fun i => vNum.getD i.val 0 * uNum.getD i.val 0).sum == vDen * uDen)

private lemma list_finRange_map_sum_int (n : ℕ) (f : Fin n → ℤ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  have h1 : ∀ (l : List (Fin n)), (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
    intro l; induction l with
    | nil => simp
    | cons hd tl ih =>
      rw [List.map_cons, List.sum_cons, ih]
      change f hd + ∑ i : Fin tl.length, f (tl.get i) = ∑ i : Fin (tl.length + 1), f ((hd :: tl).get i)
      rw [Fin.sum_univ_succ]; rfl
  rw [h1]
  refine Finset.sum_bij (fun i _ => (List.finRange n).get i) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ _ i₂ _ h
    have hv := congrArg Fin.val h
    simp only [List.get_eq_getElem, List.getElem_finRange, Fin.val_cast] at hv
    exact Fin.ext hv
  · intro k _
    refine ⟨⟨k.val, by simp [k.isLt]⟩, Finset.mem_univ _, ?_⟩
    simp [List.get_eq_getElem]
  · intro _ _; rfl

/-- Soundness of `checkDotOne`: proves `∑ t, v t * u t = 1` over `(⊥ : Subfield ℝ)`. -/
lemma dot_eq_one_of_check {D : ℕ} (uNum vNum : Array ℤ) (uDen vDen : ℤ)
    (huDen : 0 < uDen) (hvDen : 0 < vDen)
    (hchk : checkDotOne D uNum vNum uDen vDen = true) :
    ∑ t : Fin D, ratEquivBot ((vNum.getD t.val 0 : ℚ) / (vDen : ℚ)) *
      ratEquivBot ((uNum.getD t.val 0 : ℚ) / (uDen : ℚ)) = 1 := by
  unfold checkDotOne at hchk
  rw [beq_iff_eq, list_finRange_map_sum_int] at hchk
  apply ratEquivBot.symm.injective
  simp only [map_sum, map_mul, map_one, RingEquiv.symm_apply_apply]
  have hu : (uDen : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt huDen)
  have hv : (vDen : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hvDen)
  have hQ : (∑ t : Fin D, (vNum.getD t.val 0 : ℚ) * (uNum.getD t.val 0 : ℚ)) = (vDen : ℚ) * (uDen : ℚ) := by
    exact_mod_cast hchk
  have hdiv : ∑ t : Fin D, ((vNum.getD t.val 0 : ℚ) / (vDen : ℚ)) * ((uNum.getD t.val 0 : ℚ) / (uDen : ℚ)) =
      (∑ t : Fin D, (vNum.getD t.val 0 : ℚ) * (uNum.getD t.val 0 : ℚ)) / ((vDen : ℚ) * (uDen : ℚ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hdiv, hQ, div_self (mul_ne_zero hv hu)]

/-- Soundness of `checkSubdivRightEig`: proves `A * u = (bN / bD) * u` over `(⊥ : Subfield ℝ)`. -/
lemma subdivRightEig_of_check (s : SubdivCertSpec) (hv : s.valid = true)
    (bN bD : ℤ) (hbD : 0 < bD) (uNum : Array ℤ) (uDen : ℤ) (huDen : 0 < uDen)
    (hchk : checkSubdivRightEig s bN bD uNum = true) :
    let u : Fin s.dim → (⊥ : Subfield ℝ) := fun i => ratEquivBot ((uNum.getD i.val 0 : ℚ) / (uDen : ℚ))
    let β : (⊥ : Subfield ℝ) := ratEquivBot ((bN : ℚ) / (bD : ℚ))
    ∀ i : Fin s.dim, ∑ t : Fin s.dim, s.matBot hv i t * u t = β * u i := by
  intro u β i
  have uP := s.valid_unpack hv
  have hL := uP.1; have hdStar := uP.2.1; have hdStarL := uP.2.2.1
  have hks_len := uP.2.2.2.2.2.1
  have haDen_pos := uP.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd0Den_pos := uP.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvDen_pos := uP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hks_bd := uP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hac := uP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvsc := uP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hv0c := uP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd0c := uP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hS_eq : s.ks.sum = ∑ j : Fin s.r, s.ksFn j := list_sum_eq_fin_sum_nat s.ks hks_len
  have hz_off : ∀ j : Fin s.r, zOffsetList s.ks j.val = zOffsetGen s.ksFn j :=
    fun j => zOffsetList_eq_zOffsetGen s.ks hks_len j
  unfold checkSubdivRightEig at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_true_left, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hok0, hokJ⟩, hokR1⟩, hokY⟩, hokX⟩, hokZ⟩, hokU⟩
  -- Pull sum back along s.equiv hv to V = Fin (r + 2) ⊕ AuxVertex!
  let e := s.equiv hv
  let A_v := subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
    s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot
  let uV : Fin (s.r + 2) ⊕ AuxVertex s.r s.L (s.L - 1) s.dStar s.ksFn → ℚ :=
    fun x => (uNum.getD (subdivToNatGen s.L s.dStar s.ksFn x) 0 : ℚ) / (uDen : ℚ)
  have hu_e : ∀ x, ratEquivBot.symm (u (e x)) = uV x := fun x => by
    simp [u, uV, e, SubdivCertSpec.equiv_val]
  -- Move equality to ℚ via ratEquivBot.symm
  apply ratEquivBot.symm.injective
  simp only [β, map_sum, map_mul, RingEquiv.symm_apply_apply]
  rw [← Equiv.sum_comp e]
  set x := e.symm i
  have hi_eq : i = e x := (e.apply_symm_apply i).symm
  have hA_ent : ∀ y, s.matBot hv i (e y) = A_v x y := fun y => by
    simp [SubdivCertSpec.matBot, A_v, x, e]
  simp_rw [hA_ent, hu_e, hi_eq, hu_e]
  -- Expand ∑ y : Fin (r+2) ⊕ AuxVertex into base + y + x + z + u
  have hsum_split : ∀ (f : Fin (s.r + 2) ⊕ AuxVertex s.r s.L (s.L - 1) s.dStar s.ksFn → ℚ),
      ∑ y, f y = (∑ b : Fin (s.r + 2), f (.inl b)) +
        (∑ m : Fin (s.L - 1 - 1), f (.inr (.y m))) +
        (∑ m : Fin (s.L - 2), f (.inr (.x m))) +
        (∑ j : Fin s.r, ∑ m : Fin (s.ksFn j - 1), f (.inr (.z j m))) +
        (∑ m : Fin (s.dStar - 1), f (.inr (.u m))) := by
    intro f
    rw [Fintype.sum_sum_type]
    rw [← Equiv.sum_comp (auxVertexEquivSum s.r s.L (s.L - 1) s.dStar s.ksFn).symm]
    simp only [Fintype.sum_sum_type, Fintype.sum_sigma, auxVertexEquivSum, Equiv.coe_fn_symm_mk]
    ring
  rw [hsum_split]
  have hbD_ne : (bD : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hbD)
  have huDen_ne : (uDen : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt huDen)
  have haDen_ne : (s.aDen : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt haDen_pos)
  have hd0Den_ne : (s.d0Den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hd0Den_pos)
  have hvDen_ne : (s.vDen : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hvDen_pos)
  have hwsDen_pos : ∀ j : Fin s.r, 0 < s.wsDen.getD j.val 1 := by
    intro j
    have hj : j.val < s.wsDen.length := by omega
    rw [list_getD_eq_getElem s.wsDen 1 j.val hj]
    have hv' := hv; unfold SubdivCertSpec.valid at hv'
    simp only [Bool.and_eq_true] at hv'
    exact checkAllPos_spec s.wsDen hv'.1.1.1.1.2 j.val hj
  rcases x with a | (p | p | ⟨jj, p⟩ | p)
  · -- Base row a : Fin (r + 2)
    by_cases ha0 : a.val = 0
    · have ha1 : s.acBot 1 = 0 := (hac 1).1 (Or.inl (by omega))
      have hL2 : s.L ≠ 2 := by omega
      have hbase0 : ∑ b : Fin (s.r + 2), ratEquivBot.symm (A_v (.inl a) (.inl b)) * uV (.inl b) = 0 :=
        Finset.sum_eq_zero fun b _ => by simp [A_v, subdivAdj, ha0, ha1, hL2]
      have hZ0 : ∑ j : Fin s.r, ∑ m : Fin (s.ksFn j - 1), ratEquivBot.symm (A_v (.inl a) (.inr (.z j m))) * uV (.inr (.z j m)) = 0 :=
        Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun m _ => by simp [A_v, subdivAdj, ha0]
      have hU0 : ∑ m : Fin (s.dStar - 1), ratEquivBot.symm (A_v (.inl a) (.inr (.u m))) * uV (.inr (.u m)) = 0 :=
        Finset.sum_eq_zero fun m _ => by simp [A_v, subdivAdj, ha0]
      have hX0 : ∑ m : Fin (s.L - 2), ratEquivBot.symm (A_v (.inl a) (.inr (.x m))) * uV (.inr (.x m)) =
          uV (.inr (.x ⟨0, by omega⟩)) := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [A_v, subdivAdj, ha0]
        · intro m _ hm; have : m.val ≠ 0 := fun h => hm (Fin.ext h); simp [A_v, subdivAdj, ha0, this]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hbase0, hZ0, hU0, hX0, zero_add, add_zero, add_zero]
      rw [list_finRange_map_sum_int] at hok0
      have hQ : (bD : ℚ) * ((∑ m : Fin (s.L - 2), (s.aNum.getD (m.val + 1) 0 : ℚ) *
          (uNum.getD (s.r + 2 + m.val) 0 : ℚ)) + (s.aDen : ℚ) * (uNum.getD (s.r + s.L) 0 : ℚ)) =
          (bN : ℚ) * (s.aDen : ℚ) * (uNum.getD 0 0 : ℚ) := by exact_mod_cast hok0
      have hY : ∑ m : Fin (s.L - 1 - 1), ratEquivBot.symm (A_v (.inl a) (.inr (.y m))) * uV (.inr (.y m)) =
          (∑ m : Fin (s.L - 2), (s.aNum.getD (m.val + 1) 0 : ℚ) * (uNum.getD (s.r + 2 + m.val) 0 : ℚ)) /
            ((s.aDen : ℚ) * (uDen : ℚ)) := by
        rw [← Equiv.sum_comp (finCongr (show s.L - 2 = s.L - 1 - 1 by omega)), Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [A_v, subdivAdj, ha0, ↓reduceDIte, SubdivCertSpec.acBot, Nat.add_eq_zero_iff,
          OfNat.ofNat_ne_zero, and_false, ↓reduceIte, finCongr_apply, Fin.val_cast,
          show m.val + 2 - 1 = m.val + 1 by omega,
          RingEquiv.symm_apply_apply, uV, subdivToNatGen]
        ring
      rw [hY]
      simp only [uV, subdivToNatGen, ha0, Nat.add_zero]
      field_simp [hbD_ne, huDen_ne, haDen_ne]
      linarith
    · by_cases haR : a.val = s.r + 1
      · have hd01 : s.d0cBot 1 = 0 := (hd0c 1).1 (Or.inl (by omega))
        have hX0 : ∑ m : Fin (s.L - 2), ratEquivBot.symm (A_v (.inl a) (.inr (.x m))) * uV (.inr (.x m)) = 0 :=
          Finset.sum_eq_zero fun m _ => by simp [A_v, subdivAdj, ha0]
        have hZ0 : ∑ j : Fin s.r, ∑ m : Fin (s.ksFn j - 1), ratEquivBot.symm (A_v (.inl a) (.inr (.z j m))) * uV (.inr (.z j m)) = 0 :=
          Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun m _ => by
            have : a.val ≠ j.val + 1 := by omega
            simp [A_v, subdivAdj, this]
        have hbase : ∑ b : Fin (s.r + 2), ratEquivBot.symm (A_v (.inl a) (.inl b)) * uV (.inl b) =
            ((s.vRNum.getD 0 0 : ℚ) * (uNum.getD 0 0 : ℚ)) / ((s.vDen : ℚ) * (uDen : ℚ)) := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [A_v, subdivAdj, haR, SubdivCertSpec.v0cBot, uV, subdivToNatGen]
            ring
          · intro b _ hb
            have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext h)
            simp [A_v, subdivAdj, haR, hd01, hb0]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hY : ∑ m : Fin (s.L - 1 - 1), ratEquivBot.symm (A_v (.inl a) (.inr (.y m))) * uV (.inr (.y m)) =
            (∑ m : Fin (s.dStar - 1), (s.vRNum.getD (m.val + 1) 0 : ℚ) * (uNum.getD (s.r + 2 + m.val) 0 : ℚ)) /
              ((s.vDen : ℚ) * (uDen : ℚ)) := by
          let g : Fin (s.L - 1 - 1) → ℚ := fun m => ratEquivBot.symm (A_v (.inl a) (.inr (.y m))) * uV (.inr (.y m))
          have htrunc : ∑ m : Fin (s.L - 1 - 1), g m = ∑ m : Fin (s.dStar - 1), g ⟨m.val, by omega⟩ := by
            rw [← Finset.sum_subset (s₁ := (Finset.univ : Finset (Fin (s.dStar - 1))).image
                (fun m : Fin (s.dStar - 1) => (⟨m.val, by omega⟩ : Fin (s.L - 1 - 1)))) (Finset.subset_univ _)]
            · exact Finset.sum_image (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))
            · intro m _ hm
              have hge : s.dStar ≤ m.val + 1 := by
                by_contra hlt; push Not at hlt
                exact hm (Finset.mem_image.mpr ⟨⟨m.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              dsimp only [g]
              simp [A_v, subdivAdj, haR, (hv0c (m.val + 1)).1 hge]
          change ∑ m : Fin (s.L - 1 - 1), g m = _
          rw [htrunc, Finset.sum_div]
          refine Finset.sum_congr rfl fun m _ => ?_
          dsimp only [g]
          have hA : A_v (.inl a) (.inr (.y ⟨m.val, by omega⟩)) = s.v0cBot (m.val + 1) := by
            simp [A_v, subdivAdj, haR]
          rw [hA]
          simp only [SubdivCertSpec.v0cBot, RingEquiv.symm_apply_apply, uV, subdivToNatGen]
          ring
        have hU : ∑ m : Fin (s.dStar - 1), ratEquivBot.symm (A_v (.inl a) (.inr (.u m))) * uV (.inr (.u m)) =
            (∑ m : Fin (s.dStar - 1), (s.d0Num.getD (m.val + 1) 0 : ℚ) *
              (uNum.getD ((s.ks.sum + 2 * s.L - 2) + m.val) 0 : ℚ)) / ((s.d0Den : ℚ) * (uDen : ℚ)) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [A_v, subdivAdj, haR, ↓reduceIte, SubdivCertSpec.d0cBot, Nat.add_eq_zero_iff,
            OfNat.ofNat_ne_zero, and_false, show m.val + 2 - 1 = m.val + 1 by omega,
            RingEquiv.symm_apply_apply, uV, subdivToNatGen, hS_eq]
          ring
        rw [hbase, hY, hX0, hZ0, hU, add_zero, add_zero]
        rw [list_finRange_map_sum_int, list_finRange_map_sum_int] at hokR1
        have hQ : (bD : ℚ) * ((s.d0Den : ℚ) * (s.vRNum.getD 0 0 : ℚ) * (uNum.getD 0 0 : ℚ) +
            (s.d0Den : ℚ) * (∑ m : Fin (s.dStar - 1), (s.vRNum.getD (m.val + 1) 0 : ℚ) *
              (uNum.getD (s.r + 2 + m.val) 0 : ℚ)) +
            (s.vDen : ℚ) * (∑ m : Fin (s.dStar - 1), (s.d0Num.getD (m.val + 1) 0 : ℚ) *
              (uNum.getD ((s.ks.sum + 2 * s.L - 2) + m.val) 0 : ℚ))) =
            (bN : ℚ) * (s.vDen : ℚ) * (s.d0Den : ℚ) * (uNum.getD (s.r + 1) 0 : ℚ) := by exact_mod_cast hokR1
        simp only [uV, subdivToNatGen, haR]
        field_simp [hbD_ne, huDen_ne, hvDen_ne, hd0Den_ne]
        linarith
      · -- Base row j + 1 for j : Fin s.r
        let j : Fin s.r := ⟨a.val - 1, by omega⟩
        have hj_val : j.val + 1 = a.val := by dsimp [j]; omega
        have hX0 : ∑ m : Fin (s.L - 2), ratEquivBot.symm (A_v (.inl a) (.inr (.x m))) * uV (.inr (.x m)) = 0 :=
          Finset.sum_eq_zero fun m _ => by simp [A_v, subdivAdj, ha0]
        have hU0 : ∑ m : Fin (s.dStar - 1), ratEquivBot.symm (A_v (.inl a) (.inr (.u m))) * uV (.inr (.u m)) = 0 :=
          Finset.sum_eq_zero fun m _ => by simp [A_v, subdivAdj, haR]
        have hokj := hokJ j
        have hwd_ne : (s.wsDen.getD j.val 1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hwsDen_pos j))
        by_cases hk1 : s.ksFn j = 1
        · simp only [show s.ks.getD j.val 0 = 1 from hk1, ↓reduceIte, beq_iff_eq] at hokj
          have hY0 : ∑ m : Fin (s.L - 1 - 1), ratEquivBot.symm (A_v (.inl a) (.inr (.y m))) * uV (.inr (.y m)) = 0 :=
            Finset.sum_eq_zero fun m _ => by
              have hge : s.ksFn j ≤ m.val + 1 := by omega
              simp [A_v, subdivAdj, ha0, haR, (hvsc j (m.val + 1)).1 hge, j]
          have hZ0 : ∑ j' : Fin s.r, ∑ m : Fin (s.ksFn j' - 1),
              ratEquivBot.symm (A_v (.inl a) (.inr (.z j' m))) * uV (.inr (.z j' m)) = 0 :=
            Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun m _ => by
              by_cases hjj : j' = j
              · subst hjj; exfalso; have := m.isLt; omega
              · have hne : a.val ≠ j'.val + 1 := fun h => hjj (Fin.ext (by omega))
                simp [A_v, subdivAdj, hne]
          let b0 : Fin (s.r + 2) := ⟨0, by omega⟩
          let b1 : Fin (s.r + 2) := a
          let b2 : Fin (s.r + 2) := ⟨a.val + 1, by omega⟩
          have hne01 : b0 ≠ b1 := fun h => ha0 (congrArg Fin.val h).symm
          have hne02 : b0 ≠ b2 := fun h => by have := congrArg Fin.val h; simp [b0, b2] at this
          have hne12 : b1 ≠ b2 := fun h => by have := congrArg Fin.val h; simp [b1, b2] at this
          have hbase : ∑ b : Fin (s.r + 2), ratEquivBot.symm (A_v (.inl a) (.inl b)) * uV (.inl b) =
              ((s.vsNum.getD j.val []).getD 0 0 : ℚ) * (uNum.getD 0 0 : ℚ) / ((s.vDen : ℚ) * (uDen : ℚ)) +
              (s.wsNum.getD j.val 0 : ℚ) * (uNum.getD (j.val + 1) 0 : ℚ) / ((s.wsDen.getD j.val 1 : ℚ) * (uDen : ℚ)) +
              (uNum.getD (j.val + 2) 0 : ℚ) / (uDen : ℚ) := by
            rw [← Finset.sum_subset (Finset.subset_univ ({b0, b1, b2} : Finset (Fin (s.r + 2))))]
            · rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12]
              have h0_val : ratEquivBot.symm (A_v (.inl a) (.inl b0)) * uV (.inl b0) =
                  ((s.vsNum.getD j.val []).getD 0 0 : ℚ) * (uNum.getD 0 0 : ℚ) / ((s.vDen : ℚ) * (uDen : ℚ)) := by
                have hne1 : (0 : ℕ) ≠ a.val := by omega
                have hne2 : (0 : ℕ) ≠ a.val + 1 := by omega
                simp only [A_v, subdivAdj, ha0, haR, ↓reduceDIte, b0, hne1, hne2, and_false,
                  ↓reduceIte, add_zero, SubdivCertSpec.vscBot, RingEquiv.symm_apply_apply, uV, subdivToNatGen]
                change (((s.vsNum.getD j.val []).getD 0 0 : ℚ) / (s.vDen : ℚ)) * ((uNum.getD 0 0 : ℚ) / (uDen : ℚ)) = _
                ring
              have h1_val : ratEquivBot.symm (A_v (.inl a) (.inl b1)) * uV (.inl b1) =
                  (s.wsNum.getD j.val 0 : ℚ) * (uNum.getD (j.val + 1) 0 : ℚ) / ((s.wsDen.getD j.val 1 : ℚ) * (uDen : ℚ)) := by
                have hA : A_v (.inl a) (.inl b1) = s.wsBot j := by
                  have hne2 : a.val ≠ a.val + 1 := by omega
                  have hj_eq : (⟨a.val - 1, by omega⟩ : Fin s.r) = j := rfl
                  simp only [A_v, subdivAdj, ha0, haR, ↓reduceDIte, b1, hne2, hj_eq, hk1,
                    and_self, and_false, ↓reduceIte, zero_add, add_zero]
                rw [hA]
                simp only [SubdivCertSpec.wsBot, RingEquiv.symm_apply_apply, uV, subdivToNatGen, b1, ← hj_val]
                ring
              have h2_val : ratEquivBot.symm (A_v (.inl a) (.inl b2)) * uV (.inl b2) =
                  (uNum.getD (j.val + 2) 0 : ℚ) / (uDen : ℚ) := by
                have hne0 : a.val + 1 ≠ 0 := by omega
                have hne1 : a.val + 1 ≠ a.val := by omega
                simp only [A_v, subdivAdj, ha0, haR, ↓reduceDIte, b2, hne0, hne1, and_false,
                  ↓reduceIte, zero_add, show (⟨a.val - 1, by omega⟩ : Fin s.r) = j from rfl,
                  hk1, and_self, map_one, one_mul, uV, subdivToNatGen]
                rw [show a.val + 1 = j.val + 2 by omega]
              rw [h0_val, h1_val, h2_val]; ring
            · intro b _ hb
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
              have h0 : b.val ≠ 0 := fun h => hb.1 (Fin.ext h)
              have h1 : b.val ≠ a.val := fun h => hb.2.1 (Fin.ext h)
              have h2 : b.val ≠ a.val + 1 := fun h => hb.2.2 (Fin.ext h)
              simp [A_v, subdivAdj, ha0, haR, h0, h1, h2]
          rw [hbase, hY0, hX0, hZ0, hU0, add_zero, add_zero, add_zero, add_zero]
          have hQ : (bD : ℚ) * ((s.wsDen.getD j.val 1 : ℚ) * ((s.vsNum.getD j.val []).getD 0 0 : ℚ) * (uNum.getD 0 0 : ℚ) +
              (s.vDen : ℚ) * (s.wsNum.getD j.val 0 : ℚ) * (uNum.getD (j.val + 1) 0 : ℚ) +
              (s.vDen : ℚ) * (s.wsDen.getD j.val 1 : ℚ) * (uNum.getD (j.val + 2) 0 : ℚ)) =
              (bN : ℚ) * (s.vDen : ℚ) * (s.wsDen.getD j.val 1 : ℚ) * (uNum.getD (j.val + 1) 0 : ℚ) := by
            exact_mod_cast hokj
          simp only [uV, subdivToNatGen, ← hj_val]
          field_simp [hbD_ne, huDen_ne, hvDen_ne, hwd_ne]
          linarith
        · simp only [show s.ks.getD j.val 0 ≠ 1 from hk1, ↓reduceIte, beq_iff_eq] at hokj
          have hk2 : 2 ≤ s.ksFn j := by have := (hks_bd j).1; omega
          have hbase : ∑ b : Fin (s.r + 2), ratEquivBot.symm (A_v (.inl a) (.inl b)) * uV (.inl b) =
              ((s.vsNum.getD j.val []).getD 0 0 : ℚ) * (uNum.getD 0 0 : ℚ) / ((s.vDen : ℚ) * (uDen : ℚ)) := by
            rw [Finset.sum_eq_single ⟨0, by omega⟩]
            · simp only [A_v, subdivAdj, ha0, haR, ↓reduceDIte, show (⟨a.val - 1, by omega⟩ : Fin s.r) = j from rfl,
                hk1, false_and, ↓reduceIte, add_zero, SubdivCertSpec.vscBot, RingEquiv.symm_apply_apply,
                uV, subdivToNatGen]
              ring
            · intro b _ hb; have h0 : b.val ≠ 0 := fun h => hb (Fin.ext h)
              simp [A_v, subdivAdj, ha0, haR, show (⟨a.val - 1, by omega⟩ : Fin s.r) = j from rfl, hk1, h0]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have hY : ∑ m : Fin (s.L - 1 - 1), ratEquivBot.symm (A_v (.inl a) (.inr (.y m))) * uV (.inr (.y m)) =
              (∑ m : Fin (s.ksFn j - 1), ((s.vsNum.getD j.val []).getD (m.val + 1) 0 : ℚ) *
                (uNum.getD (s.r + 2 + m.val) 0 : ℚ)) / ((s.vDen : ℚ) * (uDen : ℚ)) := by
            have hkjL : s.ksFn j - 1 ≤ s.L - 1 - 1 := by have := (hks_bd j).2; omega
            let g : Fin (s.L - 1 - 1) → ℚ := fun m => ratEquivBot.symm (A_v (.inl a) (.inr (.y m))) * uV (.inr (.y m))
            have htrunc : ∑ m : Fin (s.L - 1 - 1), g m = ∑ m : Fin (s.ksFn j - 1), g ⟨m.val, by omega⟩ := by
              rw [← Finset.sum_subset (s₁ := (Finset.univ : Finset (Fin (s.ksFn j - 1))).image
                  (fun m : Fin (s.ksFn j - 1) => (⟨m.val, by omega⟩ : Fin (s.L - 1 - 1)))) (Finset.subset_univ _)]
              · exact Finset.sum_image (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))
              · intro m _ hm
                have hge : s.ksFn j ≤ m.val + 1 := by
                  by_contra hlt; push Not at hlt
                  exact hm (Finset.mem_image.mpr ⟨⟨m.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                dsimp only [g]
                simp [A_v, subdivAdj, ha0, haR, (hvsc j (m.val + 1)).1 hge, j]
            change ∑ m : Fin (s.L - 1 - 1), g m = _
            rw [htrunc, Finset.sum_div]
            refine Finset.sum_congr rfl fun m _ => ?_
            dsimp only [g]
            have hA : A_v (.inl a) (.inr (.y ⟨m.val, by omega⟩)) = s.vscBot j (m.val + 1) := by
              simp only [A_v, subdivAdj, ha0, haR, ↓reduceDIte]; rfl
            rw [hA]
            simp only [SubdivCertSpec.vscBot, RingEquiv.symm_apply_apply, uV, subdivToNatGen]
            ring
          have hZ : ∑ j' : Fin s.r, ∑ m : Fin (s.ksFn j' - 1),
              ratEquivBot.symm (A_v (.inl a) (.inr (.z j' m))) * uV (.inr (.z j' m)) =
              (uNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks j.val) 0 : ℚ) / (uDen : ℚ) := by
            rw [Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single ⟨0, by omega⟩]
              · simp [A_v, subdivAdj, hj_val, uV, subdivToNatGen, hz_off j]
              · intro m _ hm; have : m.val ≠ 0 := fun h => hm (Fin.ext h); simp [A_v, subdivAdj, this]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            · intro j' _ hjj
              refine Finset.sum_eq_zero fun m _ => ?_
              have : a.val ≠ j'.val + 1 := fun h => hjj (Fin.ext (by omega))
              simp [A_v, subdivAdj, this]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [hbase, hY, hX0, hZ, hU0, add_zero, add_zero]
          rw [list_finRange_map_sum_int] at hokj
          have hQ : (bD : ℚ) * (((s.vsNum.getD j.val []).getD 0 0 : ℚ) * (uNum.getD 0 0 : ℚ) +
              (∑ m : Fin (s.ksFn j - 1), ((s.vsNum.getD j.val []).getD (m.val + 1) 0 : ℚ) *
                (uNum.getD (s.r + 2 + m.val) 0 : ℚ)) +
              (s.vDen : ℚ) * (uNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks j.val) 0 : ℚ)) =
              (bN : ℚ) * (s.vDen : ℚ) * (uNum.getD (j.val + 1) 0 : ℚ) := by exact_mod_cast hokj
          simp only [uV, subdivToNatGen, ← hj_val]
          field_simp [hbD_ne, huDen_ne, hvDen_ne]
          linarith
  · -- Row y p
    have hX0 : ∑ m : Fin (s.L - 2), ratEquivBot.symm (A_v (.inr (.y p)) (.inr (.x m))) * uV (.inr (.x m)) = 0 := by simp [A_v, subdivAdj]
    have hZ0 : ∑ j : Fin s.r, ∑ m : Fin (s.ksFn j - 1), ratEquivBot.symm (A_v (.inr (.y p)) (.inr (.z j m))) * uV (.inr (.z j m)) = 0 := by simp [A_v, subdivAdj]
    have hU0 : ∑ m : Fin (s.dStar - 1), ratEquivBot.symm (A_v (.inr (.y p)) (.inr (.u m))) * uV (.inr (.u m)) = 0 := by simp [A_v, subdivAdj]
    rw [hX0, hZ0, hU0, add_zero, add_zero, add_zero]
    have hok := hokY ⟨p.val, by have := p.isLt; omega⟩
    dsimp only at hok
    by_cases hp0 : p.val = 0
    · have hbase : ∑ b : Fin (s.r + 2), ratEquivBot.symm (A_v (.inr (.y p)) (.inl b)) * uV (.inl b) =
          (uNum.getD 0 0 : ℚ) / (uDen : ℚ) := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [A_v, subdivAdj, hp0, uV, subdivToNatGen]
        · intro b _ hb; have : b.val ≠ 0 := fun h => hb (Fin.ext h); simp [A_v, subdivAdj, this]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hY0 : ∑ m : Fin (s.L - 1 - 1), ratEquivBot.symm (A_v (.inr (.y p)) (.inr (.y m))) * uV (.inr (.y m)) = 0 :=
        Finset.sum_eq_zero fun m _ => by simp [A_v, subdivAdj, hp0]
      rw [hbase, hY0, add_zero]
      have hQ : (bD : ℚ) * (uNum.getD 0 0 : ℚ) = (bN : ℚ) * (uNum.getD (s.r + 2 + p.val) 0 : ℚ) := by
        simp only [hp0, ↓reduceIte] at hok ⊢; exact_mod_cast hok
      simp only [uV, subdivToNatGen]
      field_simp [hbD_ne, huDen_ne]; linarith
    · have hbase0 : ∑ b : Fin (s.r + 2), ratEquivBot.symm (A_v (.inr (.y p)) (.inl b)) * uV (.inl b) = 0 :=
        Finset.sum_eq_zero fun b _ => by simp [A_v, subdivAdj, hp0]
      have hY : ∑ m : Fin (s.L - 1 - 1), ratEquivBot.symm (A_v (.inr (.y p)) (.inr (.y m))) * uV (.inr (.y m)) =
          (uNum.getD (s.r + 2 + p.val - 1) 0 : ℚ) / (uDen : ℚ) := by
        rw [Finset.sum_eq_single ⟨p.val - 1, by have := p.isLt; omega⟩]
        · have hA1 : A_v (.inr (.y p)) (.inr (.y ⟨p.val - 1, by have := p.isLt; omega⟩)) = 1 := by
            simp only [A_v, subdivAdj]; exact ite_eq_left_iff.mpr (fun h => absurd (by omega) h)
          rw [hA1, map_one, one_mul]; dsimp only [uV, subdivToNatGen]
          rw [show s.r + 2 + (p.val - 1) = s.r + 2 + p.val - 1 by omega]
        · intro m _ hm
          have hne : p.val ≠ m.val + 1 := fun h => hm (Fin.ext (by dsimp; omega))
          simp [A_v, subdivAdj, hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hbase0, hY, zero_add]
      have hQ : (bD : ℚ) * (uNum.getD (s.r + 2 + p.val - 1) 0 : ℚ) = (bN : ℚ) * (uNum.getD (s.r + 2 + p.val) 0 : ℚ) := by
        simp only [hp0, ↓reduceIte] at hok; exact_mod_cast hok
      simp only [uV, subdivToNatGen]
      field_simp [hbD_ne, huDen_ne]; linarith
  · -- Row x p
    have hY0 : ∑ m : Fin (s.L - 1 - 1), ratEquivBot.symm (A_v (.inr (.x p)) (.inr (.y m))) * uV (.inr (.y m)) = 0 := by simp [A_v, subdivAdj]
    have hZ0 : ∑ j : Fin s.r, ∑ m : Fin (s.ksFn j - 1), ratEquivBot.symm (A_v (.inr (.x p)) (.inr (.z j m))) * uV (.inr (.z j m)) = 0 := by simp [A_v, subdivAdj]
    have hU0 : ∑ m : Fin (s.dStar - 1), ratEquivBot.symm (A_v (.inr (.x p)) (.inr (.u m))) * uV (.inr (.u m)) = 0 := by simp [A_v, subdivAdj]
    rw [hY0, hZ0, hU0, add_zero, add_zero, add_zero]
    have hok := hokX p
    by_cases hlast : p.val + 1 = s.L - 2
    · have hbase : ∑ b : Fin (s.r + 2), ratEquivBot.symm (A_v (.inr (.x p)) (.inl b)) * uV (.inl b) =
          (uNum.getD 1 0 : ℚ) / (uDen : ℚ) := by
        rw [Finset.sum_eq_single ⟨1, by omega⟩]
        · simp [A_v, subdivAdj, hlast, uV, subdivToNatGen]
        · intro b _ hb
          have hb1 : b.val ≠ 1 := fun h => hb (Fin.ext h)
          simp [A_v, subdivAdj, hb1]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hX0 : ∑ m : Fin (s.L - 2), ratEquivBot.symm (A_v (.inr (.x p)) (.inr (.x m))) * uV (.inr (.x m)) = 0 :=
        Finset.sum_eq_zero fun m _ => by
          have hne : m.val ≠ p.val + 1 := by have := m.isLt; omega
          simp [A_v, subdivAdj, hne]
      rw [hbase, hX0, add_zero]
      have hQ : (bD : ℚ) * (uNum.getD 1 0 : ℚ) = (bN : ℚ) * (uNum.getD (s.r + s.L + p.val) 0 : ℚ) := by
        simp only [hlast, ↓reduceIte] at hok; exact_mod_cast hok
      simp only [uV, subdivToNatGen]
      field_simp [hbD_ne, huDen_ne]; linarith
    · have hbase0 : ∑ b : Fin (s.r + 2), ratEquivBot.symm (A_v (.inr (.x p)) (.inl b)) * uV (.inl b) = 0 :=
        Finset.sum_eq_zero fun b _ => by simp [A_v, subdivAdj, hlast]
      have hX : ∑ m : Fin (s.L - 2), ratEquivBot.symm (A_v (.inr (.x p)) (.inr (.x m))) * uV (.inr (.x m)) =
          (uNum.getD (s.r + s.L + p.val + 1) 0 : ℚ) / (uDen : ℚ) := by
        rw [Finset.sum_eq_single ⟨p.val + 1, by omega⟩]
        · simp [A_v, subdivAdj, uV, subdivToNatGen, add_assoc]
        · intro m _ hm; have : m.val ≠ p.val + 1 := fun h => hm (Fin.ext h); simp [A_v, subdivAdj, this]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hbase0, hX, zero_add]
      have hQ : (bD : ℚ) * (uNum.getD (s.r + s.L + p.val + 1) 0 : ℚ) = (bN : ℚ) * (uNum.getD (s.r + s.L + p.val) 0 : ℚ) := by
        simp only [hlast, ↓reduceIte] at hok; exact_mod_cast hok
      simp only [uV, subdivToNatGen]
      field_simp [hbD_ne, huDen_ne]; linarith
  · -- Row z jj p
    have hY0 : ∑ m : Fin (s.L - 1 - 1), ratEquivBot.symm (A_v (.inr (.z jj p)) (.inr (.y m))) * uV (.inr (.y m)) = 0 := by simp [A_v, subdivAdj]
    have hX0 : ∑ m : Fin (s.L - 2), ratEquivBot.symm (A_v (.inr (.z jj p)) (.inr (.x m))) * uV (.inr (.x m)) = 0 := by simp [A_v, subdivAdj]
    have hU0 : ∑ m : Fin (s.dStar - 1), ratEquivBot.symm (A_v (.inr (.z jj p)) (.inr (.u m))) * uV (.inr (.u m)) = 0 := by simp [A_v, subdivAdj]
    rw [hY0, hX0, hU0, add_zero, add_zero, add_zero]
    have hok := hokZ jj p
    have hwd_ne : (s.wsDen.getD jj.val 1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hwsDen_pos jj))
    by_cases hlast : p.val + 1 = s.ksFn jj - 1
    · have hZ0 : ∑ j' : Fin s.r, ∑ m : Fin (s.ksFn j' - 1),
          ratEquivBot.symm (A_v (.inr (.z jj p)) (.inr (.z j' m))) * uV (.inr (.z j' m)) = 0 :=
        Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun m _ => by
          by_cases hjj : jj = j'
          · subst hjj
            have hne : m.val ≠ p.val + 1 := by have := m.isLt; omega
            simp [A_v, subdivAdj, hne]
          · simp [A_v, subdivAdj, hjj]
      let b1 : Fin (s.r + 2) := ⟨jj.val + 1, by omega⟩
      let b2 : Fin (s.r + 2) := ⟨jj.val + 2, by omega⟩
      have hne12 : b1 ≠ b2 := fun h => by have := congrArg Fin.val h; simp [b1, b2] at this
      have hbase : ∑ b : Fin (s.r + 2), ratEquivBot.symm (A_v (.inr (.z jj p)) (.inl b)) * uV (.inl b) =
          (s.wsNum.getD jj.val 0 : ℚ) * (uNum.getD (jj.val + 1) 0 : ℚ) / ((s.wsDen.getD jj.val 1 : ℚ) * (uDen : ℚ)) +
          (uNum.getD (jj.val + 2) 0 : ℚ) / (uDen : ℚ) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({b1, b2} : Finset (Fin (s.r + 2))))]
        · rw [Finset.sum_pair hne12]
          have h1 : ratEquivBot.symm (A_v (.inr (.z jj p)) (.inl b1)) * uV (.inl b1) =
              (s.wsNum.getD jj.val 0 : ℚ) * (uNum.getD (jj.val + 1) 0 : ℚ) / ((s.wsDen.getD jj.val 1 : ℚ) * (uDen : ℚ)) := by
            have hne : jj.val + 1 ≠ jj.val + 2 := by omega
            simp only [A_v, subdivAdj, hlast, b1, hne, and_self, and_false, ↓reduceIte, add_zero,
              SubdivCertSpec.wsBot, RingEquiv.symm_apply_apply, uV, subdivToNatGen]
            ring
          have h2 : ratEquivBot.symm (A_v (.inr (.z jj p)) (.inl b2)) * uV (.inl b2) =
              (uNum.getD (jj.val + 2) 0 : ℚ) / (uDen : ℚ) := by
            have hne : jj.val + 2 ≠ jj.val + 1 := by omega
            simp [A_v, subdivAdj, hlast, b2, uV, subdivToNatGen]
          rw [h1, h2]
        · intro b _ hb
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
          have h1 : b.val ≠ jj.val + 1 := fun h => hb.1 (Fin.ext h)
          have h2 : b.val ≠ jj.val + 2 := fun h => hb.2 (Fin.ext h)
          simp [A_v, subdivAdj, h1, h2]
      rw [hbase, hZ0, add_zero]
      have hQ : (bD : ℚ) * ((s.wsNum.getD jj.val 0 : ℚ) * (uNum.getD (jj.val + 1) 0 : ℚ) +
          (s.wsDen.getD jj.val 1 : ℚ) * (uNum.getD (jj.val + 2) 0 : ℚ)) =
          (bN : ℚ) * (s.wsDen.getD jj.val 1 : ℚ) * (uNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks jj.val + p.val) 0 : ℚ) := by
        simp only [show p.val + 1 = s.ks.getD jj.val 0 - 1 from hlast, ↓reduceIte, beq_iff_eq] at hok; exact_mod_cast hok
      simp only [uV, subdivToNatGen, ← hz_off jj]
      field_simp [hbD_ne, huDen_ne, hwd_ne]; linarith
    · have hbase0 : ∑ b : Fin (s.r + 2), ratEquivBot.symm (A_v (.inr (.z jj p)) (.inl b)) * uV (.inl b) = 0 :=
        Finset.sum_eq_zero fun b _ => by simp [A_v, subdivAdj, hlast]
      have hZ : ∑ j' : Fin s.r, ∑ m : Fin (s.ksFn j' - 1),
          ratEquivBot.symm (A_v (.inr (.z jj p)) (.inr (.z j' m))) * uV (.inr (.z j' m)) =
          (uNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks jj.val + p.val + 1) 0 : ℚ) / (uDen : ℚ) := by
        rw [Finset.sum_eq_single jj]
        · rw [Finset.sum_eq_single ⟨p.val + 1, by omega⟩]
          · simp [A_v, subdivAdj, uV, subdivToNatGen, ← hz_off jj, add_assoc]
          · intro m _ hm; have : m.val ≠ p.val + 1 := fun h => hm (Fin.ext h); simp [A_v, subdivAdj, this]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro j' _ hjj; refine Finset.sum_eq_zero fun m _ => by simp [A_v, subdivAdj, Ne.symm hjj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hbase0, hZ, zero_add]
      have hQ : (bD : ℚ) * (uNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks jj.val + p.val + 1) 0 : ℚ) =
          (bN : ℚ) * (uNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks jj.val + p.val) 0 : ℚ) := by
        simp only [show p.val + 1 ≠ s.ks.getD jj.val 0 - 1 from hlast, ↓reduceIte, beq_iff_eq] at hok; exact_mod_cast hok
      simp only [uV, subdivToNatGen, ← hz_off jj]
      field_simp [hbD_ne, huDen_ne]; linarith
  · -- Row u p
    have hY0 : ∑ m : Fin (s.L - 1 - 1), ratEquivBot.symm (A_v (.inr (.u p)) (.inr (.y m))) * uV (.inr (.y m)) = 0 := by simp [A_v, subdivAdj]
    have hX0 : ∑ m : Fin (s.L - 2), ratEquivBot.symm (A_v (.inr (.u p)) (.inr (.x m))) * uV (.inr (.x m)) = 0 := by simp [A_v, subdivAdj]
    have hZ0 : ∑ j : Fin s.r, ∑ m : Fin (s.ksFn j - 1), ratEquivBot.symm (A_v (.inr (.u p)) (.inr (.z j m))) * uV (.inr (.z j m)) = 0 := by simp [A_v, subdivAdj]
    rw [hY0, hX0, hZ0, add_zero, add_zero, add_zero]
    have hok := hokU p
    by_cases hp0 : p.val = 0
    · have hbase : ∑ b : Fin (s.r + 2), ratEquivBot.symm (A_v (.inr (.u p)) (.inl b)) * uV (.inl b) =
          (uNum.getD (s.r + 1) 0 : ℚ) / (uDen : ℚ) := by
        rw [Finset.sum_eq_single ⟨s.r + 1, by omega⟩]
        · simp [A_v, subdivAdj, hp0, uV, subdivToNatGen]
        · intro b _ hb; have : b.val ≠ s.r + 1 := fun h => hb (Fin.ext h); simp [A_v, subdivAdj, this]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hU0 : ∑ m : Fin (s.dStar - 1), ratEquivBot.symm (A_v (.inr (.u p)) (.inr (.u m))) * uV (.inr (.u m)) = 0 :=
        Finset.sum_eq_zero fun m _ => by simp [A_v, subdivAdj, hp0]
      rw [hbase, hU0, add_zero]
      have hQ : (bD : ℚ) * (uNum.getD (s.r + 1) 0 : ℚ) =
          (bN : ℚ) * (uNum.getD ((s.ks.sum + 2 * s.L - 2) + p.val) 0 : ℚ) := by
        simp only [hp0, ↓reduceIte] at hok ⊢; exact_mod_cast hok
      simp only [uV, subdivToNatGen, ← hS_eq]
      field_simp [hbD_ne, huDen_ne]; linarith
    · have hbase0 : ∑ b : Fin (s.r + 2), ratEquivBot.symm (A_v (.inr (.u p)) (.inl b)) * uV (.inl b) = 0 :=
        Finset.sum_eq_zero fun b _ => by simp [A_v, subdivAdj, hp0]
      have hU : ∑ m : Fin (s.dStar - 1), ratEquivBot.symm (A_v (.inr (.u p)) (.inr (.u m))) * uV (.inr (.u m)) =
          (uNum.getD ((s.ks.sum + 2 * s.L - 2) + p.val - 1) 0 : ℚ) / (uDen : ℚ) := by
        rw [Finset.sum_eq_single ⟨p.val - 1, by omega⟩]
        · have hA1 : A_v (.inr (.u p)) (.inr (.u ⟨p.val - 1, by omega⟩)) = 1 := by
            simp only [A_v, subdivAdj]; exact ite_eq_left_iff.mpr (fun h => absurd (by omega) h)
          rw [hA1, map_one, one_mul]; dsimp only [uV, subdivToNatGen]; rw [← hS_eq]
          rw [show s.ks.sum + 2 * s.L - 2 + (p.val - 1) = s.ks.sum + 2 * s.L - 2 + p.val - 1 by omega]
        · intro m _ hm
          have hne : p.val ≠ m.val + 1 := fun h => hm (Fin.ext (by dsimp; omega))
          simp [A_v, subdivAdj, hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hbase0, hU, zero_add]
      have hQ : (bD : ℚ) * (uNum.getD ((s.ks.sum + 2 * s.L - 2) + p.val - 1) 0 : ℚ) =
          (bN : ℚ) * (uNum.getD ((s.ks.sum + 2 * s.L - 2) + p.val) 0 : ℚ) := by
        simp only [hp0, ↓reduceIte] at hok; exact_mod_cast hok
      simp only [uV, subdivToNatGen, ← hS_eq]
      field_simp [hbD_ne, huDen_ne]; linarith

private lemma subdivLeftEig_base (s : SubdivCertSpec) (hv : s.valid = true) (hr_pos : 1 ≤ s.r)
    (bN bD : ℤ) (hbD : 0 < bD) (vNum : Array ℤ) (vDen : ℤ) (hvDen : 0 < vDen)
    (hok0 : bD * ((List.map (fun j : Fin s.r => vNum.getD (j.val + 1) 0 * (s.vsNum.getD j.val []).getD 0 0) (List.finRange s.r)).sum +
        vNum.getD (s.r + 1) 0 * s.vRNum.getD 0 0 + s.vDen * vNum.getD (s.r + 2) 0) =
      bN * s.vDen * vNum.getD 0 0)
    (hokJ : ∀ jj : Fin s.r,
      let prevV : ℤ :=
        if jj.val = 0 then vNum.getD ((s.r + s.L) + s.L - 3) 0
        else if s.ks.getD (jj.val - 1) 0 = 1 then vNum.getD jj.val 0
        else vNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks (jj.val - 1) + s.ks.getD (jj.val - 1) 0 - 2) 0
      let cycV : ℤ :=
        if s.ks.getD jj.val 0 = 1 then vNum.getD (jj.val + 1) 0
        else vNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks jj.val + s.ks.getD jj.val 0 - 2) 0
      bD * (s.wsDen.getD jj.val 1 * prevV + s.wsNum.getD jj.val 0 * cycV) =
        bN * s.wsDen.getD jj.val 1 * vNum.getD (jj.val + 1) 0)
    (hokR1 : bD * ((if s.r = 0 then 0
        else if s.ks.getD (s.r - 1) 0 = 1 then vNum.getD s.r 0
        else vNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks (s.r - 1) + s.ks.getD (s.r - 1) 0 - 2) 0) +
        vNum.getD (s.ks.sum + 2 * s.L - 2) 0) =
      bN * vNum.getD (s.r + 1) 0)
    (b : Fin (s.r + 2)) :
    let A_v := subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
      s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot
    let vV : Fin (s.r + 2) ⊕ AuxVertex s.r s.L (s.L - 1) s.dStar s.ksFn → ℚ :=
      fun x => (vNum.getD (subdivToNatGen s.L s.dStar s.ksFn x) 0 : ℚ) / (vDen : ℚ)
    (∑ a : Fin (s.r + 2), vV (.inl a) * ratEquivBot.symm (A_v (.inl a) (.inl b))) +
      (∑ m : Fin (s.L - 1 - 1), vV (.inr (.y m)) * ratEquivBot.symm (A_v (.inr (.y m)) (.inl b))) +
      (∑ m : Fin (s.L - 2), vV (.inr (.x m)) * ratEquivBot.symm (A_v (.inr (.x m)) (.inl b))) +
      (∑ idx : Fin s.r, ∑ m : Fin (s.ksFn idx - 1), vV (.inr (.z idx m)) * ratEquivBot.symm (A_v (.inr (.z idx m)) (.inl b))) +
      (∑ m : Fin (s.dStar - 1), vV (.inr (.u m)) * ratEquivBot.symm (A_v (.inr (.u m)) (.inl b))) =
      ((bN : ℚ) / (bD : ℚ)) * vV (.inl b) := by
  intro A_v vV
  have uP := s.valid_unpack hv
  have hL := uP.1; have hdStar := uP.2.1
  have hks_len := uP.2.2.2.2.2.1
  have hvDen_pos := uP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hks_bd := uP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hac := uP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd0c := uP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hS_eq : s.ks.sum = ∑ i : Fin s.r, s.ksFn i := list_sum_eq_fin_sum_nat s.ks hks_len
  have hz_off : ∀ i : Fin s.r, zOffsetList s.ks i.val = zOffsetGen s.ksFn i :=
    fun i => zOffsetList_eq_zOffsetGen s.ks hks_len i
  have hbD_ne : (bD : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hbD)
  have hvDen_v_ne : (vDen : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hvDen)
  have hvDen_s_ne : (s.vDen : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hvDen_pos)
  have hwsDen_pos : ∀ idx : Fin s.r, 0 < s.wsDen.getD idx.val 1 := by
    intro idx
    have hi : idx.val < s.wsDen.length := by omega
    rw [list_getD_eq_getElem s.wsDen 1 idx.val hi]
    have hv' := hv; unfold SubdivCertSpec.valid at hv'
    simp only [Bool.and_eq_true] at hv'
    exact checkAllPos_spec s.wsDen hv'.1.1.1.1.2 idx.val hi
  have ha1 : s.acBot 1 = 0 := (hac 1).1 (Or.inl (by omega))
  have hd01 : s.d0cBot 1 = 0 := (hd0c 1).1 (Or.inl (by omega))
  have hL2 : s.L ≠ 2 := by omega
  by_cases hb0 : b.val = 0
  · have hX0 : ∑ m : Fin (s.L - 2), vV (.inr (.x m)) * ratEquivBot.symm (A_v (.inr (.x m)) (.inl b)) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [A_v, subdivAdj, hb0]
    have hZ0 : ∑ idx : Fin s.r, ∑ m : Fin (s.ksFn idx - 1),
        vV (.inr (.z idx m)) * ratEquivBot.symm (A_v (.inr (.z idx m)) (.inl b)) = 0 :=
      Finset.sum_eq_zero fun idx _ => Finset.sum_eq_zero fun m _ => by simp [A_v, subdivAdj, hb0]
    have hU0 : ∑ m : Fin (s.dStar - 1), vV (.inr (.u m)) * ratEquivBot.symm (A_v (.inr (.u m)) (.inl b)) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [A_v, subdivAdj, hb0]
    have hY : ∑ m : Fin (s.L - 1 - 1), vV (.inr (.y m)) * ratEquivBot.symm (A_v (.inr (.y m)) (.inl b)) =
        (vNum.getD (s.r + 2) 0 : ℚ) / (vDen : ℚ) := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [A_v, subdivAdj, hb0, vV, subdivToNatGen]
      · intro m _ hm; have : m.val ≠ 0 := fun h => hm (Fin.ext h); simp [A_v, subdivAdj, this]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hbase : ∑ a : Fin (s.r + 2), vV (.inl a) * ratEquivBot.symm (A_v (.inl a) (.inl b)) =
        ((∑ idx : Fin s.r, (vNum.getD (idx.val + 1) 0 : ℚ) * ((s.vsNum.getD idx.val []).getD 0 0 : ℚ)) +
         (vNum.getD (s.r + 1) 0 : ℚ) * (s.vRNum.getD 0 0 : ℚ)) / ((s.vDen : ℚ) * (vDen : ℚ)) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have h0_term : vV (.inl 0) * ratEquivBot.symm (A_v (.inl 0) (.inl b)) = 0 := by
        simp [A_v, subdivAdj, ha1, hL2]
      have hlast_term : vV (.inl (Fin.last s.r).succ) * ratEquivBot.symm (A_v (.inl (Fin.last s.r).succ) (.inl b)) =
          (vNum.getD (s.r + 1) 0 : ℚ) * (s.vRNum.getD 0 0 : ℚ) / ((s.vDen : ℚ) * (vDen : ℚ)) := by
        simp only [A_v, subdivAdj, Fin.val_succ, Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte,
          hb0, ↓reduceIte, hd01, ite_self, add_zero, SubdivCertSpec.v0cBot, RingEquiv.symm_apply_apply,
          vV, subdivToNatGen]
        ring
      have hmid_term : ∑ idx : Fin s.r,
          vV (.inl idx.castSucc.succ) * ratEquivBot.symm (A_v (.inl idx.castSucc.succ) (.inl b)) =
          (∑ idx : Fin s.r, (vNum.getD (idx.val + 1) 0 : ℚ) * ((s.vsNum.getD idx.val []).getD 0 0 : ℚ)) /
            ((s.vDen : ℚ) * (vDen : ℚ)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun idx _ => ?_
        have h1 : idx.val + 1 ≠ 0 := by omega
        have h2 : idx.val + 1 ≠ s.r + 1 := by omega
        have h3 : (0 : ℕ) ≠ idx.val + 1 := by omega
        have h4 : (0 : ℕ) ≠ idx.val + 1 + 1 := by omega
        simp only [A_v, subdivAdj, Fin.val_succ, Fin.val_castSucc, h1, h2, ↓reduceDIte, hb0, h3, h4,
          and_false, ↓reduceIte, add_zero, Nat.add_sub_cancel, SubdivCertSpec.vscBot,
          RingEquiv.symm_apply_apply, vV, subdivToNatGen]
        ring
      rw [h0_term, zero_add, hlast_term, hmid_term]; ring
    rw [hbase, hY, hX0, hZ0, hU0, add_zero, add_zero, add_zero]
    rw [list_finRange_map_sum_int] at hok0
    have hQ : (bD : ℚ) * ((∑ idx : Fin s.r, (vNum.getD (idx.val + 1) 0 : ℚ) * ((s.vsNum.getD idx.val []).getD 0 0 : ℚ)) +
        (vNum.getD (s.r + 1) 0 : ℚ) * (s.vRNum.getD 0 0 : ℚ) + (s.vDen : ℚ) * (vNum.getD (s.r + 2) 0 : ℚ)) =
        (bN : ℚ) * (s.vDen : ℚ) * (vNum.getD 0 0 : ℚ) := by exact_mod_cast hok0
    simp only [vV, subdivToNatGen, hb0]
    field_simp [hbD_ne, hvDen_v_ne, hvDen_s_ne]; linarith
  · by_cases hbR : b.val = s.r + 1
    · have hY0 : ∑ m : Fin (s.L - 1 - 1), vV (.inr (.y m)) * ratEquivBot.symm (A_v (.inr (.y m)) (.inl b)) = 0 :=
        Finset.sum_eq_zero fun m _ => by simp [A_v, subdivAdj, hb0]
      have hX0 : ∑ m : Fin (s.L - 2), vV (.inr (.x m)) * ratEquivBot.symm (A_v (.inr (.x m)) (.inl b)) = 0 :=
        Finset.sum_eq_zero fun m _ => by
          have hb1 : b.val ≠ 1 := by omega
          simp [A_v, subdivAdj, hb1]
      have hU : ∑ m : Fin (s.dStar - 1), vV (.inr (.u m)) * ratEquivBot.symm (A_v (.inr (.u m)) (.inl b)) =
          (vNum.getD (s.ks.sum + 2 * s.L - 2) 0 : ℚ) / (vDen : ℚ) := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [A_v, subdivAdj, hbR, vV, subdivToNatGen, ← hS_eq]
        · intro m _ hm; have : m.val ≠ 0 := fun h => hm (Fin.ext h); simp [A_v, subdivAdj, this]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      let idxLast : Fin s.r := ⟨s.r - 1, by omega⟩
      have hbase_and_Z : (∑ a : Fin (s.r + 2), vV (.inl a) * ratEquivBot.symm (A_v (.inl a) (.inl b))) +
          (∑ idx : Fin s.r, ∑ m : Fin (s.ksFn idx - 1),
            vV (.inr (.z idx m)) * ratEquivBot.symm (A_v (.inr (.z idx m)) (.inl b))) =
          ((if s.ks.getD (s.r - 1) 0 = 1 then vNum.getD s.r 0
            else vNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks (s.r - 1) + s.ks.getD (s.r - 1) 0 - 2) 0 : ℤ) : ℚ) / (vDen : ℚ) := by
        by_cases hk1 : s.ksFn idxLast = 1
        · simp only [show s.ks.getD (s.r - 1) 0 = 1 from hk1, ↓reduceIte]
          have hZ0 : ∑ idx : Fin s.r, ∑ m : Fin (s.ksFn idx - 1),
              vV (.inr (.z idx m)) * ratEquivBot.symm (A_v (.inr (.z idx m)) (.inl b)) = 0 :=
            Finset.sum_eq_zero fun idx _ => Finset.sum_eq_zero fun m _ => by
              by_cases hi : idx = idxLast
              · subst hi; exfalso; have := m.isLt; omega
              · have h1 : b.val ≠ idx.val + 1 := by omega
                have h2 : b.val ≠ idx.val + 2 := fun h => hi (Fin.ext (by dsimp [idxLast]; omega))
                simp [A_v, subdivAdj, h1, h2]
          have hbase : ∑ a : Fin (s.r + 2), vV (.inl a) * ratEquivBot.symm (A_v (.inl a) (.inl b)) =
              (vNum.getD s.r 0 : ℚ) / (vDen : ℚ) := by
            rw [Finset.sum_eq_single ⟨s.r, by omega⟩]
            · have hA1 : A_v (.inl ⟨s.r, by omega⟩) (.inl b) = 1 := by
                have h1 : s.r ≠ 0 := by omega
                have h2 : s.r ≠ s.r + 1 := by omega
                have h3 : b.val ≠ s.r := by omega
                have hidx_eq : (⟨s.r - 1, by omega⟩ : Fin s.r) = idxLast := rfl
                simp only [A_v, subdivAdj, h1, h2, ↓reduceDIte, hidx_eq, hk1, hbR,
                  Nat.succ_ne_zero, and_self, ↓reduceIte, zero_add]
                simp 
              rw [hA1, map_one, mul_one]; simp [vV, subdivToNatGen]
            · intro a _ ha
              by_cases ha0 : a.val = 0
              · simp [A_v, subdivAdj, ha0, ha1, hL2]
              · by_cases haR : a.val = s.r + 1
                · simp [A_v, subdivAdj, haR, hb0, hd01]
                · have h1 : b.val ≠ a.val := by omega
                  have h2 : b.val ≠ a.val + 1 := fun h => ha (Fin.ext (by dsimp; omega))
                  simp [A_v, subdivAdj, ha0, haR, hb0, h1, h2]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [hbase, hZ0, add_zero]
        · simp only [show s.ks.getD (s.r - 1) 0 ≠ 1 from hk1, ↓reduceIte]
          have hk2 : 2 ≤ s.ksFn idxLast := by have := (hks_bd idxLast).1; omega
          have hbase0 : ∑ a : Fin (s.r + 2), vV (.inl a) * ratEquivBot.symm (A_v (.inl a) (.inl b)) = 0 :=
            Finset.sum_eq_zero fun a _ => by
              by_cases ha0 : a.val = 0
              · simp [A_v, subdivAdj, ha0, ha1, hL2]
              · by_cases haR : a.val = s.r + 1
                · simp [A_v, subdivAdj, haR, hb0, hd01]
                · by_cases hlast : a.val = s.r
                  · have hA0 : A_v (.inl a) (.inl b) = 0 := by
                      have h1 : b.val ≠ a.val := by omega
                      have hidx : (⟨a.val - 1, by omega⟩ : Fin s.r) = idxLast := Fin.ext (by dsimp [idxLast]; omega)
                      simp only [A_v, subdivAdj, ha0, haR, ↓reduceDIte, hb0, h1, hidx, hk1,
                        false_and, ↓reduceIte, add_zero]
                    rw [hA0, map_zero, mul_zero]
                  · have h1 : b.val ≠ a.val := by omega
                    have h2 : b.val ≠ a.val + 1 := by omega
                    simp [A_v, subdivAdj, ha0, haR, hb0, h1, h2]
          have hZ : ∑ idx : Fin s.r, ∑ m : Fin (s.ksFn idx - 1),
              vV (.inr (.z idx m)) * ratEquivBot.symm (A_v (.inr (.z idx m)) (.inl b)) =
              (vNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks (s.r - 1) + s.ks.getD (s.r - 1) 0 - 2) 0 : ℚ) / (vDen : ℚ) := by
            rw [Finset.sum_eq_single idxLast]
            · rw [Finset.sum_eq_single ⟨s.ksFn idxLast - 2, by omega⟩]
              · have hA1 : A_v (.inr (.z idxLast ⟨s.ksFn idxLast - 2, by omega⟩)) (.inl b) = 1 := by
                  have h1 : b.val ≠ idxLast.val + 1 := by dsimp [idxLast]; omega
                  have h2 : b.val = idxLast.val + 2 := by dsimp [idxLast]; omega
                  have h3 : s.ksFn idxLast - 2 + 1 = s.ksFn idxLast - 1 := by omega
                  simp [A_v, subdivAdj, h3, h2]
                rw [hA1, map_one, mul_one]
                simp only [vV, subdivToNatGen, ← hz_off idxLast]
                have heq : (s.r + 2 * s.L - 2) + zOffsetList s.ks idxLast.val + (s.ksFn idxLast - 2) =
                    (s.r + 2 * s.L - 2) + zOffsetList s.ks (s.r - 1) + s.ks.getD (s.r - 1) 0 - 2 := by
                  have hk2' : 2 ≤ s.ks.getD (s.r - 1) 0 := hk2
                  change (s.r + 2 * s.L - 2) + zOffsetList s.ks (s.r - 1) + (s.ks.getD (s.r - 1) 0 - 2) = _
                  omega
                rw [heq]
              · intro m _ hm
                have : m.val + 1 ≠ s.ksFn idxLast - 1 := fun h => hm (Fin.ext (by dsimp; omega))
                simp [A_v, subdivAdj, this]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            · intro idx _ hne; refine Finset.sum_eq_zero fun m _ => ?_
              have h1 : b.val ≠ idx.val + 1 := by omega
              have h2 : b.val ≠ idx.val + 2 := fun h => hne (Fin.ext (by dsimp [idxLast]; omega))
              simp [A_v, subdivAdj, h1, h2]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [hbase0, hZ, zero_add]
      simp only [show s.r ≠ 0 by omega, ↓reduceIte] at hokR1
      have hQ : (bD : ℚ) * (((if s.ks.getD (s.r - 1) 0 = 1 then vNum.getD s.r 0
          else vNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks (s.r - 1) + s.ks.getD (s.r - 1) 0 - 2) 0 : ℤ) : ℚ) +
          (vNum.getD (s.ks.sum + 2 * s.L - 2) 0 : ℚ)) = (bN : ℚ) * (vNum.getD (s.r + 1) 0 : ℚ) := by
        exact_mod_cast hokR1
      rw [hY0, hX0, add_zero, add_zero, hbase_and_Z, hU]
      simp only [vV, subdivToNatGen, hbR]
      field_simp [hbD_ne, hvDen_v_ne]; linarith
    · -- Base column jj + 1 for jj : Fin s.r
      let jj : Fin s.r := ⟨b.val - 1, by omega⟩
      have hjj_val : jj.val + 1 = b.val := by dsimp [jj]; omega
      have hY0 : ∑ m : Fin (s.L - 1 - 1), vV (.inr (.y m)) * ratEquivBot.symm (A_v (.inr (.y m)) (.inl b)) = 0 :=
        Finset.sum_eq_zero fun m _ => by simp [A_v, subdivAdj, hb0]
      have hU0 : ∑ m : Fin (s.dStar - 1), vV (.inr (.u m)) * ratEquivBot.symm (A_v (.inr (.u m)) (.inl b)) = 0 :=
        Finset.sum_eq_zero fun m _ => by simp [A_v, subdivAdj, hbR]
      have hokj := hokJ jj
      have hwd_ne : (s.wsDen.getD jj.val 1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hwsDen_pos jj))
      let prevV : ℤ :=
        if jj.val = 0 then vNum.getD ((s.r + s.L) + s.L - 3) 0
        else if s.ks.getD (jj.val - 1) 0 = 1 then vNum.getD jj.val 0
        else vNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks (jj.val - 1) + s.ks.getD (jj.val - 1) 0 - 2) 0
      let cycV : ℤ :=
        if s.ks.getD jj.val 0 = 1 then vNum.getD (jj.val + 1) 0
        else vNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks jj.val + s.ks.getD jj.val 0 - 2) 0
      have hsum_j : (∑ a : Fin (s.r + 2), vV (.inl a) * ratEquivBot.symm (A_v (.inl a) (.inl b))) +
          (∑ m : Fin (s.L - 2), vV (.inr (.x m)) * ratEquivBot.symm (A_v (.inr (.x m)) (.inl b))) +
          (∑ idx : Fin s.r, ∑ m : Fin (s.ksFn idx - 1),
            vV (.inr (.z idx m)) * ratEquivBot.symm (A_v (.inr (.z idx m)) (.inl b))) =
          (prevV : ℚ) / (vDen : ℚ) +
            (cycV : ℚ) * (s.wsNum.getD jj.val 0 : ℚ) / ((s.wsDen.getD jj.val 1 : ℚ) * (vDen : ℚ)) := by
        have hX : ∑ m : Fin (s.L - 2), vV (.inr (.x m)) * ratEquivBot.symm (A_v (.inr (.x m)) (.inl b)) =
            if jj.val = 0 then (vNum.getD ((s.r + s.L) + s.L - 3) 0 : ℚ) / (vDen : ℚ) else 0 := by
          by_cases hj0 : jj.val = 0
          · simp only [hj0, ↓reduceIte]
            rw [Finset.sum_eq_single ⟨s.L - 3, by omega⟩]
            · have hb1 : b.val = 1 := by omega
              simp [A_v, subdivAdj, hb1, show s.L - 3 + 1 = s.L - 2 by omega, vV, subdivToNatGen,
                show s.r + s.L + (s.L - 3) = s.r + s.L + s.L - 3 by omega]
            · intro m _ hm
              have : m.val + 1 ≠ s.L - 2 := fun h => hm (Fin.ext (by dsimp; omega))
              simp [A_v, subdivAdj, this]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · simp only [hj0, ↓reduceIte]
            refine Finset.sum_eq_zero fun m _ => ?_
            have : b.val ≠ 1 := by omega
            simp [A_v, subdivAdj, this]
        have hbase_self : vV (.inl b) * ratEquivBot.symm (A_v (.inl b) (.inl b)) =
            if s.ksFn jj = 1 then
              (vNum.getD (jj.val + 1) 0 : ℚ) * (s.wsNum.getD jj.val 0 : ℚ) / ((s.wsDen.getD jj.val 1 : ℚ) * (vDen : ℚ))
            else 0 := by
          have h1 : b.val ≠ b.val + 1 := by omega
          have hjj_eq : (⟨b.val - 1, by omega⟩ : Fin s.r) = jj := rfl
          simp only [A_v, subdivAdj, hb0, hbR, ↓reduceDIte, h1, and_false, and_true, ↓reduceIte,
            zero_add, add_zero, hjj_eq]
          by_cases hk1 : s.ksFn jj = 1
          · simp only [hk1, ↓reduceIte, SubdivCertSpec.wsBot, RingEquiv.symm_apply_apply,
              vV, subdivToNatGen, ← hjj_val]
            ring
          · simp [hk1]
        have hZ_self : ∑ m : Fin (s.ksFn jj - 1),
            vV (.inr (.z jj m)) * ratEquivBot.symm (A_v (.inr (.z jj m)) (.inl b)) =
            if s.ksFn jj = 1 then 0 else
              (vNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks jj.val + s.ks.getD jj.val 0 - 2) 0 : ℚ) *
                (s.wsNum.getD jj.val 0 : ℚ) / ((s.wsDen.getD jj.val 1 : ℚ) * (vDen : ℚ)) := by
          by_cases hk1 : s.ksFn jj = 1
          · simp only [hk1, ↓reduceIte]
            refine Finset.sum_eq_zero fun m _ => by exfalso; have := m.isLt; omega
          · simp only [hk1, ↓reduceIte]
            have hk2 : 2 ≤ s.ksFn jj := by have := (hks_bd jj).1; omega
            rw [Finset.sum_eq_single ⟨s.ksFn jj - 2, by omega⟩]
            · have hA_ws : A_v (.inr (.z jj ⟨s.ksFn jj - 2, by omega⟩)) (.inl b) = s.wsBot jj := by
                have h1 : b.val ≠ jj.val + 2 := by omega
                have h2 : s.ksFn jj - 2 + 1 = s.ksFn jj - 1 := by omega
                simp only [A_v, subdivAdj, h2, hjj_val, h1, and_self, and_false, ↓reduceIte, add_zero]
              rw [hA_ws]
              simp only [SubdivCertSpec.wsBot, RingEquiv.symm_apply_apply, vV, subdivToNatGen, ← hz_off jj]
              have heq : (s.r + 2 * s.L - 2) + zOffsetList s.ks jj.val + (s.ksFn jj - 2) =
                  (s.r + 2 * s.L - 2) + zOffsetList s.ks jj.val + s.ks.getD jj.val 0 - 2 := by
                have hk2' : 2 ≤ s.ks.getD jj.val 0 := hk2
                have : s.ksFn jj = s.ks.getD jj.val 0 := rfl
                omega
              rw [heq]; ring
            · intro m _ hm
              have : m.val + 1 ≠ s.ksFn jj - 1 := fun h => hm (Fin.ext (by dsimp; omega))
              simp [A_v, subdivAdj, this]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
        by_cases hj0 : jj.val = 0
        · have hbase_all : ∑ a : Fin (s.r + 2), vV (.inl a) * ratEquivBot.symm (A_v (.inl a) (.inl b)) =
              vV (.inl b) * ratEquivBot.symm (A_v (.inl b) (.inl b)) := by
            rw [Finset.sum_eq_single b]
            · intro a _ hab
              by_cases ha0 : a.val = 0
              · simp [A_v, subdivAdj, ha0, ha1, hL2]
              · by_cases haR : a.val = s.r + 1
                · simp [A_v, subdivAdj, haR, hb0, hd01]
                · have h1 : b.val ≠ a.val := fun h => hab (Fin.ext h.symm)
                  have h2 : b.val ≠ a.val + 1 := by omega
                  simp [A_v, subdivAdj, ha0, haR, hb0, h1, h2]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have hZ_all : ∑ idx : Fin s.r, ∑ m : Fin (s.ksFn idx - 1),
              vV (.inr (.z idx m)) * ratEquivBot.symm (A_v (.inr (.z idx m)) (.inl b)) =
              ∑ m : Fin (s.ksFn jj - 1), vV (.inr (.z jj m)) * ratEquivBot.symm (A_v (.inr (.z jj m)) (.inl b)) := by
            rw [Finset.sum_eq_single jj]
            · intro idx _ hne; refine Finset.sum_eq_zero fun m _ => ?_
              have h1 : b.val ≠ idx.val + 1 := fun h => hne (Fin.ext (by omega))
              have h2 : b.val ≠ idx.val + 2 := by omega
              simp [A_v, subdivAdj, h1, h2]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [hbase_all, hX, hZ_all, hbase_self, hZ_self]
          dsimp only [prevV, cycV]
          by_cases hk1 : s.ksFn jj = 1
          · have hk1' : s.ks.getD jj.val 0 = 1 := hk1
            simp only [hk1, hk1', ↓reduceIte]; simp only [hj0, ↓reduceIte]; ring
          · have hk1' : s.ks.getD jj.val 0 ≠ 1 := hk1
            simp only [hk1, hk1', ↓reduceIte]; simp only [hj0, ↓reduceIte]; ring
        · let jp : Fin s.r := ⟨jj.val - 1, by omega⟩
          let ap : Fin (s.r + 2) := ⟨jj.val, by omega⟩
          have hne_ab : ap ≠ b := fun h => by have := congrArg Fin.val h; dsimp [ap] at this; omega
          have hne_jp : jp ≠ jj := fun h => by have := congrArg Fin.val h; dsimp [jp] at this; omega
          have hbase_all : ∑ a : Fin (s.r + 2), vV (.inl a) * ratEquivBot.symm (A_v (.inl a) (.inl b)) =
              vV (.inl ap) * ratEquivBot.symm (A_v (.inl ap) (.inl b)) +
              vV (.inl b) * ratEquivBot.symm (A_v (.inl b) (.inl b)) := by
            rw [← Finset.sum_subset (Finset.subset_univ ({ap, b} : Finset (Fin (s.r + 2))))]
            · rw [Finset.sum_pair hne_ab]
            · intro a _ ha
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
              by_cases ha0 : a.val = 0
              · simp [A_v, subdivAdj, ha0, ha1, hL2]
              · by_cases haR : a.val = s.r + 1
                · simp [A_v, subdivAdj, haR, hb0, hd01]
                · have h1 : b.val ≠ a.val := fun h => ha.2 (Fin.ext h.symm)
                  have h2 : b.val ≠ a.val + 1 := fun h => ha.1 (Fin.ext (by dsimp [ap]; omega))
                  simp [A_v, subdivAdj, ha0, haR, hb0, h1, h2]
          have hZ_all : ∑ idx : Fin s.r, ∑ m : Fin (s.ksFn idx - 1),
              vV (.inr (.z idx m)) * ratEquivBot.symm (A_v (.inr (.z idx m)) (.inl b)) =
              (∑ m : Fin (s.ksFn jp - 1), vV (.inr (.z jp m)) * ratEquivBot.symm (A_v (.inr (.z jp m)) (.inl b))) +
              (∑ m : Fin (s.ksFn jj - 1), vV (.inr (.z jj m)) * ratEquivBot.symm (A_v (.inr (.z jj m)) (.inl b))) := by
            rw [← Finset.sum_subset (Finset.subset_univ ({jp, jj} : Finset (Fin s.r)))]
            · rw [Finset.sum_pair hne_jp]
            · intro idx _ hidx
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hidx
              refine Finset.sum_eq_zero fun m _ => ?_
              have h1 : b.val ≠ idx.val + 1 := fun h => hidx.2 (Fin.ext (by omega))
              have h2 : b.val ≠ idx.val + 2 := fun h => hidx.1 (Fin.ext (by dsimp [jp]; omega))
              simp [A_v, subdivAdj, h1, h2]
          have hbase_prev : vV (.inl ap) * ratEquivBot.symm (A_v (.inl ap) (.inl b)) =
              if s.ksFn jp = 1 then (vNum.getD jj.val 0 : ℚ) / (vDen : ℚ) else 0 := by
            have h1 : ap.val ≠ 0 := by dsimp [ap]; omega
            have h2 : ap.val ≠ s.r + 1 := by dsimp [ap]; omega
            have h3 : b.val ≠ ap.val := by dsimp [ap]; omega
            have h4 : b.val = ap.val + 1 := by dsimp [ap]; omega
            have hjp_eq : (⟨ap.val - 1, by omega⟩ : Fin s.r) = jp := rfl
            by_cases hkp : s.ksFn jp = 1
            · have hA1 : A_v (.inl ap) (.inl b) = 1 := by
                simp [A_v, subdivAdj, h1, h2, hjp_eq, hkp, h4]
              rw [hA1, map_one, mul_one]; simp [hkp, vV, subdivToNatGen, ap]
            · have hA0 : A_v (.inl ap) (.inl b) = 0 := by
                simp only [A_v, subdivAdj, h1, h2, ↓reduceDIte, hb0, h3, hjp_eq, hkp,
                  false_and, ↓reduceIte, add_zero]
              rw [hA0, map_zero, mul_zero]; simp [hkp]
          have hZ_prev : ∑ m : Fin (s.ksFn jp - 1),
              vV (.inr (.z jp m)) * ratEquivBot.symm (A_v (.inr (.z jp m)) (.inl b)) =
              if s.ksFn jp = 1 then 0 else
                (vNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks (jj.val - 1) + s.ks.getD (jj.val - 1) 0 - 2) 0 : ℚ) / (vDen : ℚ) := by
            by_cases hkp : s.ksFn jp = 1
            · simp only [hkp, ↓reduceIte]
              refine Finset.sum_eq_zero fun m _ => by exfalso; have := m.isLt; omega
            · simp only [hkp, ↓reduceIte]
              have hkp2 : 2 ≤ s.ksFn jp := by have := (hks_bd jp).1; omega
              rw [Finset.sum_eq_single ⟨s.ksFn jp - 2, by omega⟩]
              · have hA1 : A_v (.inr (.z jp ⟨s.ksFn jp - 2, by omega⟩)) (.inl b) = 1 := by
                  have h1 : b.val ≠ jp.val + 1 := by dsimp [jp]; omega
                  have h2 : b.val = jp.val + 2 := by dsimp [jp]; omega
                  have h3 : s.ksFn jp - 2 + 1 = s.ksFn jp - 1 := by omega
                  simp [A_v, subdivAdj, h3, h2]
                rw [hA1, map_one, mul_one]
                simp only [vV, subdivToNatGen, ← hz_off jp]
                have heq : (s.r + 2 * s.L - 2) + zOffsetList s.ks jp.val + (s.ksFn jp - 2) =
                    (s.r + 2 * s.L - 2) + zOffsetList s.ks (jj.val - 1) + s.ks.getD (jj.val - 1) 0 - 2 := by
                  have hkp2' : 2 ≤ s.ks.getD (jj.val - 1) 0 := hkp2
                  change (s.r + 2 * s.L - 2) + zOffsetList s.ks (jj.val - 1) + (s.ks.getD (jj.val - 1) 0 - 2) = _
                  omega
                rw [heq]
              · intro m _ hm
                have : m.val + 1 ≠ s.ksFn jp - 1 := fun h => hm (Fin.ext (by dsimp; omega))
                simp [A_v, subdivAdj, this]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [hbase_all, hX, hZ_all, hbase_self, hZ_self, hbase_prev, hZ_prev]
          dsimp only [prevV, cycV]
          by_cases hkp : s.ksFn jp = 1 <;> by_cases hk1 : s.ksFn jj = 1
          · have hkp' : s.ks.getD (jj.val - 1) 0 = 1 := hkp
            have hk1' : s.ks.getD jj.val 0 = 1 := hk1
            simp only [hj0, hkp, hkp', hk1, hk1', ↓reduceIte]; ring
          · have hkp' : s.ks.getD (jj.val - 1) 0 = 1 := hkp
            have hk1' : s.ks.getD jj.val 0 ≠ 1 := hk1
            simp only [hj0, hkp, hkp', hk1, hk1', ↓reduceIte]; ring
          · have hkp' : s.ks.getD (jj.val - 1) 0 ≠ 1 := hkp
            have hk1' : s.ks.getD jj.val 0 = 1 := hk1
            simp only [hj0, hkp, hkp', hk1, hk1', ↓reduceIte]; ring
          · have hkp' : s.ks.getD (jj.val - 1) 0 ≠ 1 := hkp
            have hk1' : s.ks.getD jj.val 0 ≠ 1 := hk1
            simp only [hj0, hkp, hkp', hk1, hk1', ↓reduceIte]; ring
      rw [hY0, hU0, add_zero, add_zero, hsum_j]
      have hQ : (bD : ℚ) * ((s.wsDen.getD jj.val 1 : ℚ) * (prevV : ℚ) +
          (s.wsNum.getD jj.val 0 : ℚ) * (cycV : ℚ)) =
          (bN : ℚ) * (s.wsDen.getD jj.val 1 : ℚ) * (vNum.getD (jj.val + 1) 0 : ℚ) := by
        exact_mod_cast hokj
      simp only [vV, subdivToNatGen, ← hjj_val]
      field_simp [hbD_ne, hvDen_v_ne, hwd_ne]; linarith

private lemma subdivLeftEig_y (s : SubdivCertSpec) (hv : s.valid = true)
    (bN bD : ℤ) (hbD : 0 < bD) (vNum : Array ℤ) (vDen : ℤ) (hvDen : 0 < vDen)
    (hokY : ∀ m : Fin (s.L - 2),
      bD * (s.vDen * vNum.getD 0 0 * s.aNum.getD (m.val + 1) 0 +
        s.aDen * ((List.map (fun j : Fin s.r => vNum.getD (j.val + 1) 0 * (s.vsNum.getD j.val []).getD (m.val + 1) 0) (List.finRange s.r)).sum +
          vNum.getD (s.r + 1) 0 * s.vRNum.getD (m.val + 1) 0) +
        s.aDen * s.vDen * (if m.val + 1 < s.L - 2 then vNum.getD (s.r + 2 + m.val + 1) 0 else 0)) =
        bN * s.aDen * s.vDen * vNum.getD (s.r + 2 + m.val) 0)
    (q : Fin (s.L - 1 - 1)) :
    let A_v := subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
      s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot
    let vV : Fin (s.r + 2) ⊕ AuxVertex s.r s.L (s.L - 1) s.dStar s.ksFn → ℚ :=
      fun x => (vNum.getD (subdivToNatGen s.L s.dStar s.ksFn x) 0 : ℚ) / (vDen : ℚ)
    (∑ a : Fin (s.r + 2), vV (.inl a) * ratEquivBot.symm (A_v (.inl a) (.inr (.y q)))) +
      (∑ m : Fin (s.L - 1 - 1), vV (.inr (.y m)) * ratEquivBot.symm (A_v (.inr (.y m)) (.inr (.y q)))) +
      (∑ m : Fin (s.L - 2), vV (.inr (.x m)) * ratEquivBot.symm (A_v (.inr (.x m)) (.inr (.y q)))) +
      (∑ idx : Fin s.r, ∑ m : Fin (s.ksFn idx - 1), vV (.inr (.z idx m)) * ratEquivBot.symm (A_v (.inr (.z idx m)) (.inr (.y q)))) +
      (∑ m : Fin (s.dStar - 1), vV (.inr (.u m)) * ratEquivBot.symm (A_v (.inr (.u m)) (.inr (.y q)))) =
      ((bN : ℚ) / (bD : ℚ)) * vV (.inr (.y q)) := by
  intro A_v vV
  have uP := s.valid_unpack hv
  have haDen_pos := uP.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvDen_pos := uP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbD_ne : (bD : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hbD)
  have hvDen_v_ne : (vDen : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hvDen)
  have haDen_ne : (s.aDen : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt haDen_pos)
  have hvDen_s_ne : (s.vDen : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hvDen_pos)
  have hX0 : ∑ m : Fin (s.L - 2), vV (.inr (.x m)) * ratEquivBot.symm (A_v (.inr (.x m)) (.inr (.y q))) = 0 := by simp [A_v, subdivAdj]
  have hZ0 : ∑ idx : Fin s.r, ∑ m : Fin (s.ksFn idx - 1), vV (.inr (.z idx m)) * ratEquivBot.symm (A_v (.inr (.z idx m)) (.inr (.y q))) = 0 := by simp [A_v, subdivAdj]
  have hU0 : ∑ m : Fin (s.dStar - 1), vV (.inr (.u m)) * ratEquivBot.symm (A_v (.inr (.u m)) (.inr (.y q))) = 0 := by simp [A_v, subdivAdj]
  rw [hX0, hZ0, hU0, add_zero, add_zero, add_zero]
  have hbase : ∑ a : Fin (s.r + 2), vV (.inl a) * ratEquivBot.symm (A_v (.inl a) (.inr (.y q))) =
      (vNum.getD 0 0 : ℚ) * (s.aNum.getD (q.val + 1) 0 : ℚ) / ((s.aDen : ℚ) * (vDen : ℚ)) +
      ((∑ idx : Fin s.r, (vNum.getD (idx.val + 1) 0 : ℚ) * ((s.vsNum.getD idx.val []).getD (q.val + 1) 0 : ℚ)) +
       (vNum.getD (s.r + 1) 0 : ℚ) * (s.vRNum.getD (q.val + 1) 0 : ℚ)) / ((s.vDen : ℚ) * (vDen : ℚ)) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0_t : vV (.inl 0) * ratEquivBot.symm (A_v (.inl 0) (.inr (.y q))) =
        (vNum.getD 0 0 : ℚ) * (s.aNum.getD (q.val + 1) 0 : ℚ) / ((s.aDen : ℚ) * (vDen : ℚ)) := by
      simp only [A_v, subdivAdj, Fin.val_zero, ↓reduceDIte, SubdivCertSpec.acBot,
        Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        show q.val + 2 - 1 = q.val + 1 by omega, RingEquiv.symm_apply_apply, vV, subdivToNatGen]
      ring
    have hlast_t : vV (.inl (Fin.last s.r).succ) * ratEquivBot.symm (A_v (.inl (Fin.last s.r).succ) (.inr (.y q))) =
        (vNum.getD (s.r + 1) 0 : ℚ) * (s.vRNum.getD (q.val + 1) 0 : ℚ) / ((s.vDen : ℚ) * (vDen : ℚ)) := by
      simp only [A_v, subdivAdj, Fin.val_succ, Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte,
        SubdivCertSpec.v0cBot, RingEquiv.symm_apply_apply, vV, subdivToNatGen]
      ring
    have hmid_t : ∑ idx : Fin s.r,
        vV (.inl idx.castSucc.succ) * ratEquivBot.symm (A_v (.inl idx.castSucc.succ) (.inr (.y q))) =
        (∑ idx : Fin s.r, (vNum.getD (idx.val + 1) 0 : ℚ) * ((s.vsNum.getD idx.val []).getD (q.val + 1) 0 : ℚ)) /
          ((s.vDen : ℚ) * (vDen : ℚ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have h1 : idx.val + 1 ≠ 0 := by omega
      have h2 : idx.val + 1 ≠ s.r + 1 := by omega
      simp only [A_v, subdivAdj, Fin.val_succ, Fin.val_castSucc, h1, h2, ↓reduceDIte,
        Nat.add_sub_cancel, SubdivCertSpec.vscBot, RingEquiv.symm_apply_apply, vV, subdivToNatGen]
      ring
    rw [h0_t, hlast_t, hmid_t]; ring
  have hY : ∑ m : Fin (s.L - 1 - 1), vV (.inr (.y m)) * ratEquivBot.symm (A_v (.inr (.y m)) (.inr (.y q))) =
      ((if q.val + 1 < s.L - 2 then vNum.getD (s.r + 2 + q.val + 1) 0 else 0 : ℤ) : ℚ) / (vDen : ℚ) := by
    by_cases hlt : q.val + 1 < s.L - 2
    · simp only [hlt, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨q.val + 1, by omega⟩]
      · simp [A_v, subdivAdj, vV, subdivToNatGen, add_assoc]
      · intro m _ hm; have : m.val ≠ q.val + 1 := fun h => hm (Fin.ext h); simp [A_v, subdivAdj, this]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hlt, ↓reduceIte, Int.cast_zero, zero_div]
      refine Finset.sum_eq_zero fun m _ => by
        have hne : m.val ≠ q.val + 1 := by have := m.isLt; omega
        simp [A_v, subdivAdj, hne]
  rw [hbase, hY]
  have hok := hokY ⟨q.val, by have := q.isLt; omega⟩
  dsimp only at hok
  rw [list_finRange_map_sum_int] at hok
  have hQ : (bD : ℚ) * ((s.vDen : ℚ) * (vNum.getD 0 0 : ℚ) * (s.aNum.getD (q.val + 1) 0 : ℚ) +
      (s.aDen : ℚ) * ((∑ idx : Fin s.r, (vNum.getD (idx.val + 1) 0 : ℚ) * ((s.vsNum.getD idx.val []).getD (q.val + 1) 0 : ℚ)) +
        (vNum.getD (s.r + 1) 0 : ℚ) * (s.vRNum.getD (q.val + 1) 0 : ℚ)) +
      (s.aDen : ℚ) * (s.vDen : ℚ) *
        ((if q.val + 1 < s.L - 2 then vNum.getD (s.r + 2 + q.val + 1) 0 else 0 : ℤ) : ℚ)) =
      (bN : ℚ) * (s.aDen : ℚ) * (s.vDen : ℚ) * (vNum.getD (s.r + 2 + q.val) 0 : ℚ) := by
    exact_mod_cast hok
  simp only [vV, subdivToNatGen]
  field_simp [hbD_ne, hvDen_v_ne, haDen_ne, hvDen_s_ne]; linarith

private lemma subdivLeftEig_x (s : SubdivCertSpec)
    (bN bD : ℤ) (hbD : 0 < bD) (vNum : Array ℤ) (vDen : ℤ) (hvDen : 0 < vDen)
    (hokX : ∀ p : Fin (s.L - 2),
      bD * (if p.val = 0 then vNum.getD 0 0 else vNum.getD ((s.r + s.L) + p.val - 1) 0) =
        bN * vNum.getD ((s.r + s.L) + p.val) 0)
    (q : Fin (s.L - 2)) :
    let A_v := subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
      s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot
    let vV : Fin (s.r + 2) ⊕ AuxVertex s.r s.L (s.L - 1) s.dStar s.ksFn → ℚ :=
      fun x => (vNum.getD (subdivToNatGen s.L s.dStar s.ksFn x) 0 : ℚ) / (vDen : ℚ)
    (∑ a : Fin (s.r + 2), vV (.inl a) * ratEquivBot.symm (A_v (.inl a) (.inr (.x q)))) +
      (∑ m : Fin (s.L - 1 - 1), vV (.inr (.y m)) * ratEquivBot.symm (A_v (.inr (.y m)) (.inr (.x q)))) +
      (∑ m : Fin (s.L - 2), vV (.inr (.x m)) * ratEquivBot.symm (A_v (.inr (.x m)) (.inr (.x q)))) +
      (∑ idx : Fin s.r, ∑ m : Fin (s.ksFn idx - 1), vV (.inr (.z idx m)) * ratEquivBot.symm (A_v (.inr (.z idx m)) (.inr (.x q)))) +
      (∑ m : Fin (s.dStar - 1), vV (.inr (.u m)) * ratEquivBot.symm (A_v (.inr (.u m)) (.inr (.x q)))) =
      ((bN : ℚ) / (bD : ℚ)) * vV (.inr (.x q)) := by
  intro A_v vV
  have hbD_ne : (bD : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hbD)
  have hvDen_v_ne : (vDen : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hvDen)
  have hY0 : ∑ m : Fin (s.L - 1 - 1), vV (.inr (.y m)) * ratEquivBot.symm (A_v (.inr (.y m)) (.inr (.x q))) = 0 := by simp [A_v, subdivAdj]
  have hZ0 : ∑ idx : Fin s.r, ∑ m : Fin (s.ksFn idx - 1), vV (.inr (.z idx m)) * ratEquivBot.symm (A_v (.inr (.z idx m)) (.inr (.x q))) = 0 := by simp [A_v, subdivAdj]
  have hU0 : ∑ m : Fin (s.dStar - 1), vV (.inr (.u m)) * ratEquivBot.symm (A_v (.inr (.u m)) (.inr (.x q))) = 0 := by simp [A_v, subdivAdj]
  rw [hY0, hZ0, hU0, add_zero, add_zero, add_zero]
  have hok := hokX q
  by_cases hq0 : q.val = 0
  · have hbase : ∑ a : Fin (s.r + 2), vV (.inl a) * ratEquivBot.symm (A_v (.inl a) (.inr (.x q))) =
        (vNum.getD 0 0 : ℚ) / (vDen : ℚ) := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [A_v, subdivAdj, hq0, vV, subdivToNatGen]
      · intro a _ ha; have : a.val ≠ 0 := fun h => ha (Fin.ext h); simp [A_v, subdivAdj, this]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hX0 : ∑ m : Fin (s.L - 2), vV (.inr (.x m)) * ratEquivBot.symm (A_v (.inr (.x m)) (.inr (.x q))) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [A_v, subdivAdj, hq0]
    rw [hbase, hX0, add_zero]
    have hQ : (bD : ℚ) * (vNum.getD 0 0 : ℚ) = (bN : ℚ) * (vNum.getD (s.r + s.L + q.val) 0 : ℚ) := by
      simp only [hq0, ↓reduceIte] at hok ⊢; exact_mod_cast hok
    simp only [vV, subdivToNatGen]
    field_simp [hbD_ne, hvDen_v_ne]; linarith
  · have hbase0 : ∑ a : Fin (s.r + 2), vV (.inl a) * ratEquivBot.symm (A_v (.inl a) (.inr (.x q))) = 0 :=
      Finset.sum_eq_zero fun a _ => by simp [A_v, subdivAdj, hq0]
    have hX : ∑ m : Fin (s.L - 2), vV (.inr (.x m)) * ratEquivBot.symm (A_v (.inr (.x m)) (.inr (.x q))) =
        (vNum.getD (s.r + s.L + q.val - 1) 0 : ℚ) / (vDen : ℚ) := by
      rw [Finset.sum_eq_single ⟨q.val - 1, by omega⟩]
      · have hA1 : A_v (.inr (.x ⟨q.val - 1, by omega⟩)) (.inr (.x q)) = 1 := by
          simp only [A_v, subdivAdj]; exact ite_eq_left_iff.mpr (fun h => absurd (by omega) h)
        rw [hA1, map_one, mul_one]; dsimp only [vV, subdivToNatGen]
        rw [show s.r + s.L + (q.val - 1) = s.r + s.L + q.val - 1 by omega]
      · intro m _ hm
        have hne : q.val ≠ m.val + 1 := fun h => hm (Fin.ext (by dsimp; omega))
        simp [A_v, subdivAdj, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hbase0, hX, zero_add]
    have hQ : (bD : ℚ) * (vNum.getD (s.r + s.L + q.val - 1) 0 : ℚ) = (bN : ℚ) * (vNum.getD (s.r + s.L + q.val) 0 : ℚ) := by
      simp only [hq0, ↓reduceIte] at hok; exact_mod_cast hok
    simp only [vV, subdivToNatGen]
    field_simp [hbD_ne, hvDen_v_ne]; linarith

private lemma subdivLeftEig_z (s : SubdivCertSpec) (hv : s.valid = true)
    (bN bD : ℤ) (hbD : 0 < bD) (vNum : Array ℤ) (vDen : ℤ) (hvDen : 0 < vDen)
    (hokZ : ∀ (jj : Fin s.r) (p : Fin (s.ks.getD jj.val 0 - 1)),
      bD * (if p.val = 0 then vNum.getD (jj.val + 1) 0
        else vNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks jj.val + p.val - 1) 0) =
      bN * vNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks jj.val + p.val) 0)
    (jj : Fin s.r) (q : Fin (s.ksFn jj - 1)) :
    let A_v := subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
      s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot
    let vV : Fin (s.r + 2) ⊕ AuxVertex s.r s.L (s.L - 1) s.dStar s.ksFn → ℚ :=
      fun x => (vNum.getD (subdivToNatGen s.L s.dStar s.ksFn x) 0 : ℚ) / (vDen : ℚ)
    (∑ a : Fin (s.r + 2), vV (.inl a) * ratEquivBot.symm (A_v (.inl a) (.inr (.z jj q)))) +
      (∑ m : Fin (s.L - 1 - 1), vV (.inr (.y m)) * ratEquivBot.symm (A_v (.inr (.y m)) (.inr (.z jj q)))) +
      (∑ m : Fin (s.L - 2), vV (.inr (.x m)) * ratEquivBot.symm (A_v (.inr (.x m)) (.inr (.z jj q)))) +
      (∑ idx : Fin s.r, ∑ m : Fin (s.ksFn idx - 1), vV (.inr (.z idx m)) * ratEquivBot.symm (A_v (.inr (.z idx m)) (.inr (.z jj q)))) +
      (∑ m : Fin (s.dStar - 1), vV (.inr (.u m)) * ratEquivBot.symm (A_v (.inr (.u m)) (.inr (.z jj q)))) =
      ((bN : ℚ) / (bD : ℚ)) * vV (.inr (.z jj q)) := by
  intro A_v vV
  have hks_len := (s.valid_unpack hv).2.2.2.2.2.1
  have hz_off : zOffsetList s.ks jj.val = zOffsetGen s.ksFn jj := zOffsetList_eq_zOffsetGen s.ks hks_len jj
  have hbD_ne : (bD : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hbD)
  have hvDen_v_ne : (vDen : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hvDen)
  have hY0 : ∑ m : Fin (s.L - 1 - 1), vV (.inr (.y m)) * ratEquivBot.symm (A_v (.inr (.y m)) (.inr (.z jj q))) = 0 := by simp [A_v, subdivAdj]
  have hX0 : ∑ m : Fin (s.L - 2), vV (.inr (.x m)) * ratEquivBot.symm (A_v (.inr (.x m)) (.inr (.z jj q))) = 0 := by simp [A_v, subdivAdj]
  have hU0 : ∑ m : Fin (s.dStar - 1), vV (.inr (.u m)) * ratEquivBot.symm (A_v (.inr (.u m)) (.inr (.z jj q))) = 0 := by simp [A_v, subdivAdj]
  rw [hY0, hX0, hU0, add_zero, add_zero, add_zero]
  have hok := hokZ jj q
  by_cases hq0 : q.val = 0
  · have hbase : ∑ a : Fin (s.r + 2), vV (.inl a) * ratEquivBot.symm (A_v (.inl a) (.inr (.z jj q))) =
        (vNum.getD (jj.val + 1) 0 : ℚ) / (vDen : ℚ) := by
      rw [Finset.sum_eq_single ⟨jj.val + 1, by omega⟩]
      · simp [A_v, subdivAdj, hq0, vV, subdivToNatGen]
      · intro a _ ha
        have hne : a.val ≠ jj.val + 1 := fun h => ha (Fin.ext h)
        simp [A_v, subdivAdj, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hZ0 : ∑ idx : Fin s.r, ∑ m : Fin (s.ksFn idx - 1),
        vV (.inr (.z idx m)) * ratEquivBot.symm (A_v (.inr (.z idx m)) (.inr (.z jj q))) = 0 :=
      Finset.sum_eq_zero fun idx _ => Finset.sum_eq_zero fun m _ => by simp [A_v, subdivAdj, hq0]
    rw [hbase, hZ0, add_zero]
    have hQ : (bD : ℚ) * (vNum.getD (jj.val + 1) 0 : ℚ) =
        (bN : ℚ) * (vNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks jj.val + q.val) 0 : ℚ) := by
      simp only [hq0, ↓reduceIte] at hok ⊢; exact_mod_cast hok
    simp only [vV, subdivToNatGen, ← hz_off]
    field_simp [hbD_ne, hvDen_v_ne]; linarith
  · have hbase0 : ∑ a : Fin (s.r + 2), vV (.inl a) * ratEquivBot.symm (A_v (.inl a) (.inr (.z jj q))) = 0 :=
      Finset.sum_eq_zero fun a _ => by simp [A_v, subdivAdj, hq0]
    have hZ : ∑ idx : Fin s.r, ∑ m : Fin (s.ksFn idx - 1),
        vV (.inr (.z idx m)) * ratEquivBot.symm (A_v (.inr (.z idx m)) (.inr (.z jj q))) =
        (vNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks jj.val + q.val - 1) 0 : ℚ) / (vDen : ℚ) := by
      rw [Finset.sum_eq_single jj]
      · rw [Finset.sum_eq_single ⟨q.val - 1, by omega⟩]
        · have hA1 : A_v (.inr (.z jj ⟨q.val - 1, by omega⟩)) (.inr (.z jj q)) = 1 := by
            simp only [A_v, subdivAdj, true_and]; exact ite_eq_left_iff.mpr (fun h => absurd (by omega) h)
          rw [hA1, map_one, mul_one]; dsimp only [vV, subdivToNatGen]; rw [← hz_off]
          rw [show s.r + 2 * s.L - 2 + zOffsetList s.ks jj.val + (q.val - 1) =
              s.r + 2 * s.L - 2 + zOffsetList s.ks jj.val + q.val - 1 by omega]
        · intro m _ hm
          have hne : q.val ≠ m.val + 1 := fun h => hm (Fin.ext (by dsimp; omega))
          simp [A_v, subdivAdj, hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro idx _ hne; refine Finset.sum_eq_zero fun m _ => by simp [A_v, subdivAdj, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hbase0, hZ, zero_add]
    have hQ : (bD : ℚ) * (vNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks jj.val + q.val - 1) 0 : ℚ) =
        (bN : ℚ) * (vNum.getD ((s.r + 2 * s.L - 2) + zOffsetList s.ks jj.val + q.val) 0 : ℚ) := by
      simp only [hq0, ↓reduceIte] at hok; exact_mod_cast hok
    simp only [vV, subdivToNatGen, ← hz_off]
    field_simp [hbD_ne, hvDen_v_ne]; linarith

private lemma subdivLeftEig_u (s : SubdivCertSpec) (hv : s.valid = true)
    (bN bD : ℤ) (hbD : 0 < bD) (vNum : Array ℤ) (vDen : ℤ) (hvDen : 0 < vDen)
    (hokU : ∀ p : Fin (s.dStar - 1),
      bD * (vNum.getD (s.r + 1) 0 * s.d0Num.getD (p.val + 1) 0 +
        s.d0Den * (if p.val + 1 < s.dStar - 1 then vNum.getD ((s.ks.sum + 2 * s.L - 2) + p.val + 1) 0 else 0)) =
      bN * s.d0Den * vNum.getD ((s.ks.sum + 2 * s.L - 2) + p.val) 0)
    (q : Fin (s.dStar - 1)) :
    let A_v := subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
      s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot
    let vV : Fin (s.r + 2) ⊕ AuxVertex s.r s.L (s.L - 1) s.dStar s.ksFn → ℚ :=
      fun x => (vNum.getD (subdivToNatGen s.L s.dStar s.ksFn x) 0 : ℚ) / (vDen : ℚ)
    (∑ a : Fin (s.r + 2), vV (.inl a) * ratEquivBot.symm (A_v (.inl a) (.inr (.u q)))) +
      (∑ m : Fin (s.L - 1 - 1), vV (.inr (.y m)) * ratEquivBot.symm (A_v (.inr (.y m)) (.inr (.u q)))) +
      (∑ m : Fin (s.L - 2), vV (.inr (.x m)) * ratEquivBot.symm (A_v (.inr (.x m)) (.inr (.u q)))) +
      (∑ idx : Fin s.r, ∑ m : Fin (s.ksFn idx - 1), vV (.inr (.z idx m)) * ratEquivBot.symm (A_v (.inr (.z idx m)) (.inr (.u q)))) +
      (∑ m : Fin (s.dStar - 1), vV (.inr (.u m)) * ratEquivBot.symm (A_v (.inr (.u m)) (.inr (.u q)))) =
      ((bN : ℚ) / (bD : ℚ)) * vV (.inr (.u q)) := by
  intro A_v vV
  have uP := s.valid_unpack hv
  have hks_len := uP.2.2.2.2.2.1
  have hd0Den_pos := uP.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS_eq : s.ks.sum = ∑ i : Fin s.r, s.ksFn i := list_sum_eq_fin_sum_nat s.ks hks_len
  have hbD_ne : (bD : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hbD)
  have hvDen_v_ne : (vDen : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hvDen)
  have hd0Den_ne : (s.d0Den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hd0Den_pos)
  have hY0 : ∑ m : Fin (s.L - 1 - 1), vV (.inr (.y m)) * ratEquivBot.symm (A_v (.inr (.y m)) (.inr (.u q))) = 0 := by simp [A_v, subdivAdj]
  have hX0 : ∑ m : Fin (s.L - 2), vV (.inr (.x m)) * ratEquivBot.symm (A_v (.inr (.x m)) (.inr (.u q))) = 0 := by simp [A_v, subdivAdj]
  have hZ0 : ∑ idx : Fin s.r, ∑ m : Fin (s.ksFn idx - 1), vV (.inr (.z idx m)) * ratEquivBot.symm (A_v (.inr (.z idx m)) (.inr (.u q))) = 0 := by simp [A_v, subdivAdj]
  rw [hY0, hX0, hZ0, add_zero, add_zero, add_zero]
  have hbase : ∑ a : Fin (s.r + 2), vV (.inl a) * ratEquivBot.symm (A_v (.inl a) (.inr (.u q))) =
      (vNum.getD (s.r + 1) 0 : ℚ) * (s.d0Num.getD (q.val + 1) 0 : ℚ) / ((s.d0Den : ℚ) * (vDen : ℚ)) := by
    rw [Finset.sum_eq_single ⟨s.r + 1, by omega⟩]
    · simp only [A_v, subdivAdj, ↓reduceIte, SubdivCertSpec.d0cBot, Nat.add_eq_zero_iff,
        OfNat.ofNat_ne_zero, and_false, show q.val + 2 - 1 = q.val + 1 by omega,
        RingEquiv.symm_apply_apply, vV, subdivToNatGen]
      ring
    · intro a _ ha; have : a.val ≠ s.r + 1 := fun h => ha (Fin.ext h); simp [A_v, subdivAdj, this]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hU : ∑ m : Fin (s.dStar - 1), vV (.inr (.u m)) * ratEquivBot.symm (A_v (.inr (.u m)) (.inr (.u q))) =
      ((if q.val + 1 < s.dStar - 1 then vNum.getD ((s.ks.sum + 2 * s.L - 2) + q.val + 1) 0 else 0 : ℤ) : ℚ) / (vDen : ℚ) := by
    by_cases hlt : q.val + 1 < s.dStar - 1
    · simp only [hlt, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨q.val + 1, hlt⟩]
      · have hA1 : A_v (.inr (.u ⟨q.val + 1, hlt⟩)) (.inr (.u q)) = 1 := by simp [A_v, subdivAdj]
        rw [hA1, map_one, mul_one]; dsimp only [vV, subdivToNatGen]; rw [← hS_eq, add_assoc]
      · intro m _ hm; have : m.val ≠ q.val + 1 := fun h => hm (Fin.ext h); simp [A_v, subdivAdj, this]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hlt, ↓reduceIte, Int.cast_zero, zero_div]
      refine Finset.sum_eq_zero fun m _ => by
        have : m.val ≠ q.val + 1 := by have := m.isLt; omega
        simp [A_v, subdivAdj, this]
  rw [hbase, hU]
  have hok := hokU q
  have hQ : (bD : ℚ) * ((vNum.getD (s.r + 1) 0 : ℚ) * (s.d0Num.getD (q.val + 1) 0 : ℚ) +
      (s.d0Den : ℚ) * ((if q.val + 1 < s.dStar - 1 then vNum.getD ((s.ks.sum + 2 * s.L - 2) + q.val + 1) 0 else 0 : ℤ) : ℚ)) =
      (bN : ℚ) * (s.d0Den : ℚ) * (vNum.getD ((s.ks.sum + 2 * s.L - 2) + q.val) 0 : ℚ) := by
    exact_mod_cast hok
  simp only [vV, subdivToNatGen, ← hS_eq]
  field_simp [hbD_ne, hvDen_v_ne, hd0Den_ne]; linarith

/-- Soundness of `checkSubdivLeftEig`: proves `vᵀ * A = (bN / bD) * vᵀ` over `(⊥ : Subfield ℝ)`. -/
lemma subdivLeftEig_of_check (s : SubdivCertSpec) (hv : s.valid = true) (hr_pos : 1 ≤ s.r)
    (bN bD : ℤ) (hbD : 0 < bD) (vNum : Array ℤ) (vDen : ℤ) (hvDen : 0 < vDen)
    (hchk : checkSubdivLeftEig s bN bD vNum = true) :
    let v : Fin s.dim → (⊥ : Subfield ℝ) := fun i => ratEquivBot ((vNum.getD i.val 0 : ℚ) / (vDen : ℚ))
    let β : (⊥ : Subfield ℝ) := ratEquivBot ((bN : ℚ) / (bD : ℚ))
    ∀ j : Fin s.dim, ∑ t : Fin s.dim, v t * s.matBot hv t j = β * v j := by
  intro v β j
  unfold checkSubdivLeftEig at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_true_left, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hok0, hokJ⟩, hokR1⟩, hokY⟩, hokX⟩, hokZ⟩, hokU⟩
  let e := s.equiv hv
  let A_v := subdivAdj (R := (⊥ : Subfield ℝ).toSubring) s.L (s.L - 1) s.dStar s.ksFn
    s.wsBot s.acBot s.vscBot s.v0cBot s.d0cBot
  let vV : Fin (s.r + 2) ⊕ AuxVertex s.r s.L (s.L - 1) s.dStar s.ksFn → ℚ :=
    fun x => (vNum.getD (subdivToNatGen s.L s.dStar s.ksFn x) 0 : ℚ) / (vDen : ℚ)
  have hv_e : ∀ x, ratEquivBot.symm (v (e x)) = vV x := fun x => by
    simp [v, vV, e, SubdivCertSpec.equiv_val]
  apply ratEquivBot.symm.injective
  simp only [β, map_sum, map_mul, RingEquiv.symm_apply_apply]
  rw [← Equiv.sum_comp e]
  set y := e.symm j
  have hj_eq : j = e y := (e.apply_symm_apply j).symm
  have hA_ent : ∀ x, s.matBot hv (e x) j = A_v x y := fun x => by
    simp [SubdivCertSpec.matBot, A_v, y, e]
  simp_rw [hA_ent, hv_e, hj_eq, hv_e]
  have hsum_split : ∀ (f : Fin (s.r + 2) ⊕ AuxVertex s.r s.L (s.L - 1) s.dStar s.ksFn → ℚ),
      ∑ x, f x = (∑ a : Fin (s.r + 2), f (.inl a)) +
        (∑ m : Fin (s.L - 1 - 1), f (.inr (.y m))) +
        (∑ m : Fin (s.L - 2), f (.inr (.x m))) +
        (∑ idx : Fin s.r, ∑ m : Fin (s.ksFn idx - 1), f (.inr (.z idx m))) +
        (∑ m : Fin (s.dStar - 1), f (.inr (.u m))) := by
    intro f
    rw [Fintype.sum_sum_type]
    rw [← Equiv.sum_comp (auxVertexEquivSum s.r s.L (s.L - 1) s.dStar s.ksFn).symm]
    simp only [Fintype.sum_sum_type, Fintype.sum_sigma, auxVertexEquivSum, Equiv.coe_fn_symm_mk]
    ring
  rw [hsum_split]
  rcases y with b | (q | q | ⟨jj, q⟩ | q)
  · exact subdivLeftEig_base s hv hr_pos bN bD hbD vNum vDen hvDen hok0 hokJ hokR1 b
  · exact subdivLeftEig_y s hv bN bD hbD vNum vDen hvDen hokY q
  · exact subdivLeftEig_x s bN bD hbD vNum vDen hvDen hokX q
  · exact subdivLeftEig_z s hv bN bD hbD vNum vDen hvDen hokZ jj q
  · exact subdivLeftEig_u s hv bN bD hbD vNum vDen hvDen hokU q

/-! ### Part 3: Similarity, charpoly, and `vertexReplace` support helpers -/

lemma matrixSimilar_map_ringEquiv {α β : Type*} [CommRing α] [CommRing β]
    (e : α ≃+* β) {n : ℕ} {A B : Matrix (Fin n) (Fin n) α}
    (h : MatrixSimilar A B) : MatrixSimilar (A.map e) (B.map e) := by
  rcases h with ⟨P, hP, hAP⟩
  refine ⟨P.map e, ?_, ?_⟩
  · have hdet : (P.map e).det = e P.det := by
      simpa [RingHom.mapMatrix_apply] using (RingHom.map_det e.toRingHom P).symm
    rw [hdet]
    exact hP.map e.toRingHom
  · have hmul : ∀ X Y : Matrix (Fin n) (Fin n) α, (X * Y).map e = X.map e * Y.map e := fun X Y => by
      refine Matrix.ext fun i j => by simp [Matrix.mul_apply]
    rw [← hmul, hAP, hmul]

lemma matrixSimilar_reindex_perm {α : Type*} [CommRing α] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) α) :
    MatrixSimilar (A.reindex σ σ) A := by
  let P : Matrix (Fin n) (Fin n) α := fun i j => if σ.symm i = j then 1 else 0
  let Q : Matrix (Fin n) (Fin n) α := fun i j => if σ i = j then 1 else 0
  have hPQ : P * Q = 1 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · by_cases hij : i = j
      · subst hij; simp [P, Q]
      · have : σ (σ.symm i) ≠ j := by simpa using hij
        simp [P, Q, hij]
    · intro k _ hk; simp [P, Ne.symm hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  refine ⟨P, isUnit_iff_exists_inv.mpr ⟨Q.det, by rw [← Matrix.det_mul, hPQ, Matrix.det_one]⟩, ?_⟩
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (σ j), Finset.sum_eq_single (σ.symm i)]
  · simp [P, Matrix.reindex_apply, Matrix.submatrix_apply]
  · intro k _ hk; simp [P, Ne.symm hk]
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro k _ hk; have : σ.symm k ≠ j := fun h => hk (by rw [← h, Equiv.apply_symm_apply])
    simp [P, this]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma matrixSimilar_charpoly {F : Type*} [Field F] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) F} (h : MatrixSimilar A B) :
    A.charpoly = B.charpoly := by
  rcases h with ⟨P, hP, hAP⟩
  have hB : A = P * B * P⁻¹ := by
    calc A = (A * P) * P⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP, Matrix.mul_one]
      _ = P * B * P⁻¹ := by rw [hAP]
  rw [hB]
  have h2 := Matrix.charpoly_mul_comm (P * B) P⁻¹
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul P hP, Matrix.one_mul] at h2
  simpa [Matrix.mul_assoc] using h2

lemma charpoly_blockDiagMat_pub {F : Type*} [Field F] {a b n : ℕ} (h : a + b = n)
    (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F) :
    (blockDiagMat h A B).charpoly = A.charpoly * B.charpoly := by
  let e : (Fin a ⊕ Fin b) ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  have hre : blockDiagMat h A B = (Matrix.fromBlocks A 0 0 B).reindex e e := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, blockDiagMat]
    by_cases hi : i.val < a <;> by_cases hj : j.val < a
    · have hsi : e.symm i = Sum.inl ⟨i.val, hi⟩ := by apply e.injective; simp [e]
      have hsj : e.symm j = Sum.inl ⟨j.val, hj⟩ := by apply e.injective; simp [e]
      simp [hi, hj, hsi, hsj]
    · have hj' : j.val - a < b := by omega
      have hsi : e.symm i = Sum.inl ⟨i.val, hi⟩ := by apply e.injective; simp [e]
      have hsj : e.symm j = Sum.inr ⟨j.val - a, hj'⟩ := by apply e.injective; simp [e, Fin.ext_iff]; omega
      simp [hi, hj, hsi, hsj]
    · have hi' : i.val - a < b := by omega
      have hsi : e.symm i = Sum.inr ⟨i.val - a, hi'⟩ := by apply e.injective; simp [e, Fin.ext_iff]; omega
      have hsj : e.symm j = Sum.inl ⟨j.val, hj⟩ := by apply e.injective; simp [e]
      simp [hi, hj, hsi, hsj]
    · have hi' : i.val - a < b := by omega
      have hj' : j.val - a < b := by omega
      have hsi : e.symm i = Sum.inr ⟨i.val - a, hi'⟩ := by apply e.injective; simp [e, Fin.ext_iff]; omega
      have hsj : e.symm j = Sum.inr ⟨j.val - a, hj'⟩ := by apply e.injective; simp [e, Fin.ext_iff]; omega
      simp [hi, hj, hi', hj', hsi, hsj]
  rw [hre, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]


end BoyleHandelmanGSC.Examples
