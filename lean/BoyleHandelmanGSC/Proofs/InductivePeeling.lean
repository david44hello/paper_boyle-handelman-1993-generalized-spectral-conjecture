/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
public import BoyleHandelmanGSC.Defs.Construction
public import BoyleHandelmanGSC.Companion.Bidiag
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace BoyleHandelmanGSC.Proofs

open BoyleHandelmanGSC

/-!
# Inductive Peeling for Derogatory Generalized Spectral Theorem (Lemma A.1, `C04`)

This module proves:
1. Exact determinant formula `det_derogIB_eq` for `derogIB` via `Companion.det_genBidiag_formula`;
2. Pure-algebra uniform `O(η^M)` remainder bounds (`poly_mod_inv_X_pow_bound`), CRT coefficient
   bounds, Bézout uniqueness & `K`-rationality descent, and the Poincaré positive remainder
   identity `poincare_pos_remainder` (zero complex analysis);
3. Base case, inductive step, and terminal positivity for Lemma A.1 (`C04`).
-/

/-! ### Part 1: Determinant identity for `derogIB` -/

/-- `derogIB` equals `Companion.genBidiag` on `Fin (R + r_derog + 2)` with explicit column-0,
diagonal, and superdiagonal data. -/
lemma derogIB_eq_genBidiag {K : Subfield ℝ} {R r_derog : ℕ}
    (L : ℕ) (ks : Fin R → ℕ) (ws : Fin R → K)
    (a : Polynomial K) (vs : Fin R → Polynomial K) (d0 : Polynomial K)
    (vstar : Fin (r_derog + 1) → Polynomial K)
    (Us Ds : Fin r_derog → Polynomial K) :
    derogIB L ks ws a vs d0 vstar Us Ds =
      Companion.genBidiag (n := R + r_derog + 1)
        (fun i : Fin (R + r_derog + 2) =>
          if hi0 : i.val = 0 then 0
          else if hiR : i.val ≤ R then -(Polynomial.X * vs ⟨i.val - 1, by omega⟩)
          else if hiR1 : i.val = R + 1 then -(Polynomial.X * vstar 0)
          else -(Polynomial.X * vstar ⟨i.val - (R + 2) + 1, by omega⟩))
        (fun i : Fin (R + r_derog + 2) =>
          if hi0 : i.val = 0 then 1 - a
          else if hiR : i.val ≤ R then
            1 - Polynomial.C (ws ⟨i.val - 1, by omega⟩) *
              Polynomial.X ^ (ks ⟨i.val - 1, by omega⟩)
          else if hiR1 : i.val = R + 1 then 1 - d0
          else 1 - Ds ⟨i.val - (R + 2), by omega⟩)
        (fun i : Fin (R + r_derog + 1) =>
          if hi0 : i.val = 0 then -Polynomial.X ^ (L - 1)
          else if hiR : i.val ≤ R then -Polynomial.X ^ (ks ⟨i.val - 1, by omega⟩)
          else -(Us ⟨i.val - (R + 1), by omega⟩)) := by
  funext i j
  unfold derogIB Companion.genBidiag
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceDIte, ↓reduceIte]
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · simp only [hj0, ↓reduceIte]
      by_cases hj1 : j.val = 1
      · have hpos : 0 < R + r_derog + 1 := by omega
        simp [hj1, hpos]
      · simp [hj1]
  · simp only [hi0, ↓reduceDIte, ↓reduceIte]
    by_cases hiR : i.val ≤ R
    · simp only [hiR, ↓reduceDIte]
      by_cases hj0 : j.val = 0
      · simp [hj0]
      · simp only [hj0, ↓reduceIte]
        by_cases hji : j.val = i.val
        · simp [hji]
        · simp only [hji, ↓reduceIte]
          by_cases hji1 : j.val = i.val + 1
          · have hlt : i.val < R + r_derog + 1 := by omega
            simp [hji1, hlt]
          · simp [hji1]
    · simp only [hiR, ↓reduceDIte]
      by_cases hiR1 : i.val = R + 1
      · simp only [hiR1, ↓reduceDIte, ↓reduceIte]
        by_cases hj0 : j.val = 0
        · simp [hj0]
        · simp only [hj0, ↓reduceIte]
          by_cases hjR1 : j.val = R + 1
          · simp [hjR1]
          · simp only [hjR1, ↓reduceIte]
            by_cases hjR2 : j.val = R + 2
            · simp only [hjR2, show R + 2 = R + 1 + 1 from rfl, ↓reduceIte]
              by_cases hr0 : 0 < r_derog
              · have hlt : R + 1 < R + r_derog + 1 := by omega
                simp [hr0, hlt]
              · have hnotlt : ¬ (R + 1 < R + r_derog + 1) := by omega
                simp [hr0, hnotlt]
            · simp [hjR2]
      · simp only [hiR1, ↓reduceDIte, ↓reduceIte]
        have hd : i.val - (R + 2) < r_derog := by omega
        simp only [hd, ↓reduceDIte]
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceIte]; rfl
        · simp only [hj0, ↓reduceIte]
          by_cases hji : j.val = i.val
          · simp [hji]
          · simp only [hji, ↓reduceIte]
            by_cases hji1 : j.val = i.val + 1
            · simp only [hji1, ↓reduceIte]
              by_cases hnext : i.val - (R + 2) + 1 < r_derog
              · have hlt : i.val < R + r_derog + 1 := by omega
                have hidx : i.val - (R + 1) = i.val - (R + 2) + 1 := by omega
                simp only [hnext, hlt, ↓reduceDIte]
                have hfin : (⟨i.val - (R + 2) + 1, hnext⟩ : Fin r_derog) = ⟨i.val - (R + 1), by omega⟩ :=
                  Fin.ext hidx.symm
                exact congrArg Neg.neg (congrArg Us hfin)
              · have hnotlt : ¬ (i.val < R + r_derog + 1) := by omega
                simp [hnext, hnotlt]
            · simp [hji1]

/-- Exact determinant formula for `derogIB` over `Polynomial K`. -/
theorem det_derogIB_eq {K : Subfield ℝ} {R r_derog : ℕ}
    (L : ℕ) (hL : 1 ≤ L) (ks : Fin R → ℕ) (ws : Fin R → K)
    (a : Polynomial K) (vs : Fin R → Polynomial K) (d0 : Polynomial K)
    (vstar : Fin (r_derog + 1) → Polynomial K)
    (Us Ds : Fin r_derog → Polynomial K) :
    (derogIB L ks ws a vs d0 vstar Us Ds).det =
      ((1 - a) * (∏ j : Fin R, (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j))) * (1 - d0) -
       ∑ r : Fin R,
         Polynomial.X ^ (L + ∑ s : Fin R, if s.val < r.val then ks s else 0) * vs r *
         (∏ s : Fin R, if r.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
         (1 - d0)) *
        (∏ d : Fin r_derog, (1 - Ds d)) -
      Polynomial.X ^ (L + ∑ s : Fin R, ks s) * vstar 0 * (∏ d : Fin r_derog, (1 - Ds d)) -
      ∑ d : Fin r_derog,
        Polynomial.X ^ (L + ∑ s : Fin R, ks s) *
        (∏ ℓ : Fin r_derog, if ℓ.val ≤ d.val then Us ℓ else 1) *
        vstar d.succ *
        (∏ j : Fin r_derog, if d.val < j.val then (1 - Ds j) else 1) := by
  rw [derogIB_eq_genBidiag, Companion.det_genBidiag_formula]
  let c : Fin (R + r_derog + 2) → Polynomial K := fun i =>
    if hi0 : i.val = 0 then 0
    else if hiR : i.val ≤ R then -(Polynomial.X * vs ⟨i.val - 1, by omega⟩)
    else if hiR1 : i.val = R + 1 then -(Polynomial.X * vstar 0)
    else -(Polynomial.X * vstar ⟨i.val - (R + 2) + 1, by omega⟩)
  let d : Fin (R + r_derog + 2) → Polynomial K := fun i =>
    if hi0 : i.val = 0 then 1 - a
    else if hiR : i.val ≤ R then
      1 - Polynomial.C (ws ⟨i.val - 1, by omega⟩) * Polynomial.X ^ (ks ⟨i.val - 1, by omega⟩)
    else if hiR1 : i.val = R + 1 then 1 - d0
    else 1 - Ds ⟨i.val - (R + 2), by omega⟩
  let u : Fin (R + r_derog + 1) → Polynomial K := fun i =>
    if hi0 : i.val = 0 then -Polynomial.X ^ (L - 1)
    else if hiR : i.val ≤ R then -Polynomial.X ^ (ks ⟨i.val - 1, by omega⟩)
    else -(Us ⟨i.val - (R + 1), by omega⟩)
  change (∏ i : Fin (R + r_derog + 2), d i) +
      ∑ k : Fin (R + r_derog + 1),
        (-1 : Polynomial K) ^ (k.val + 1) * c k.succ *
        (∏ j : Fin (R + r_derog + 1), if j.val ≤ k.val then u j else 1) *
        (∏ j : Fin (R + r_derog + 1), if k.val < j.val then d j.succ else 1) = _
  -- Helper: split product over Fin (a + b) via Fin.prod_univ_add
  have hdiag : (∏ i : Fin (R + r_derog + 2), d i) =
      (1 - a) * (∏ j : Fin R, (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j))) * (1 - d0) *
      (∏ idx : Fin r_derog, (1 - Ds idx)) := by
    have hsplit : (∏ i : Fin (R + r_derog + 2), d i) =
        (∏ i : Fin (R + 2), d ⟨i.val, by omega⟩) *
        (∏ idx : Fin r_derog, d ⟨R + 2 + idx.val, by omega⟩) := by
      have heq : (∏ i : Fin (R + r_derog + 2), d i) =
          ∏ i : Fin ((R + 2) + r_derog), d ⟨i.val, by omega⟩ := by
        refine Fintype.prod_equiv (finCongr (by omega)) _ _ fun i => ?_
        simp
      rw [heq, Fin.prod_univ_add]
      congr 1
    rw [hsplit]
    have hfirst : (∏ i : Fin (R + 2), d ⟨i.val, by omega⟩) =
        (1 - a) * (∏ j : Fin R, (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j))) * (1 - d0) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
      have h0 : d ⟨(0 : Fin (R + 2)).val, by omega⟩ = 1 - a := by simp [d]
      have hlast : d ⟨(Fin.last R).succ.val, by omega⟩ = 1 - d0 := by
        have h1 : R + 1 ≠ 0 := by omega
        have h2 : ¬ (R + 1 ≤ R) := by omega
        simp [d, Fin.val_last, h2]
      have hmid : (∏ j : Fin R, d ⟨j.castSucc.succ.val, by omega⟩) =
          ∏ j : Fin R, (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        have h2 : j.val + 1 ≤ R := by omega
        simp [d, h2]
      rw [h0, hlast, hmid, mul_assoc]
    have hsec : (∏ idx : Fin r_derog, d ⟨R + 2 + idx.val, by omega⟩) =
        ∏ idx : Fin r_derog, (1 - Ds idx) := by
      refine Finset.prod_congr rfl fun idx _ => ?_
      have h2 : ¬ (R + 2 + idx.val ≤ R) := by omega
      have h3 : R + 2 + idx.val ≠ R + 1 := by omega
      simp [d, h2, h3]
    rw [hfirst, hsec]
  -- Helper: evaluate prefix product of u up to index k
  have hu_prod_R : ∀ (r : Fin R),
      (∏ j : Fin (R + r_derog + 1), if j.val ≤ r.val then u j else 1) =
        (-1 : Polynomial K) ^ (r.val + 1) *
        Polynomial.X ^ (L - 1 + ∑ s : Fin R, if s.val < r.val then ks s else 0) := by
    intro r
    have hsplit : (∏ j : Fin (R + r_derog + 1), if j.val ≤ r.val then u j else 1) =
        (∏ j : Fin (R + 1), if j.val ≤ r.val then u ⟨j.val, by omega⟩ else 1) *
        (∏ j : Fin r_derog, if (R + 1 + j.val) ≤ r.val then u ⟨R + 1 + j.val, by omega⟩ else 1) := by
      have heq : (∏ j : Fin (R + r_derog + 1), if j.val ≤ r.val then u j else 1) =
          ∏ j : Fin ((R + 1) + r_derog), if j.val ≤ r.val then u ⟨j.val, by omega⟩ else 1 := by
        refine Fintype.prod_equiv (finCongr (by omega)) _ _ fun j => ?_; simp
      rw [heq, Fin.prod_univ_add]; congr 1
    rw [hsplit]
    have htail : (∏ j : Fin r_derog, if (R + 1 + j.val) ≤ r.val then u ⟨R + 1 + j.val, by omega⟩ else 1) = 1 :=
      Finset.prod_eq_one fun j _ => by simp [show ¬ (R + 1 + j.val ≤ r.val) by omega]
    rw [htail, mul_one, Fin.prod_univ_succ]
    have h0 : (if (0 : Fin (R + 1)).val ≤ r.val then u ⟨(0 : Fin (R + 1)).val, by omega⟩ else 1) = -Polynomial.X ^ (L - 1) := by
      simp [u]
    rw [h0]
    have hmid : (∏ s : Fin R, if s.succ.val ≤ r.val then u ⟨s.succ.val, by omega⟩ else 1) =
        ∏ s : Fin R, (if s.val < r.val then (-1 : Polynomial K) else 1) *
          (Polynomial.X ^ (if s.val < r.val then ks s else 0)) := by
      refine Finset.prod_congr rfl fun s _ => ?_
      by_cases hsr : s.val < r.val
      · have h1 : s.val + 1 ≤ r.val := by omega
        have h3 : s.val + 1 ≤ R := by omega
        simp only [u, hsr, h1, h3, ↓reduceIte, ↓reduceDIte, Fin.val_succ,
          Nat.succ_ne_zero, Nat.add_sub_cancel]
        ring
      · have h1 : ¬ (s.val + 1 ≤ r.val) := by omega
        simp [hsr, h1]
    rw [hmid, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hsign : (∏ s : Fin R, if s.val < r.val then (-1 : Polynomial K) else 1) = (-1 : Polynomial K) ^ r.val := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1
      have hcard : (Finset.univ.filter (fun s : Fin R => s.val < r.val)).card = r.val := by
        have hbij : Finset.univ.filter (fun s : Fin R => s.val < r.val) =
            (Finset.range r.val).attach.image (fun x => ⟨x.1, Nat.lt_trans (Finset.mem_range.mp x.2) r.isLt⟩) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · intro hs; exact ⟨s.val, Finset.mem_range.mpr hs, Fin.ext rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact Finset.mem_range.mp ha
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      exact hcard
    rw [hsign]
    have hneg : (-Polynomial.X ^ (L - 1) : Polynomial K) = (-1 : Polynomial K) * Polynomial.X ^ (L - 1) := by ring
    rw [hneg, pow_succ', pow_add]
    ring
  have hu_prod_allR :
      (∏ j : Fin (R + r_derog + 1), if j.val ≤ R then u j else 1) =
        (-1 : Polynomial K) ^ (R + 1) * Polynomial.X ^ (L - 1 + ∑ s : Fin R, ks s) := by
    have hsplit : (∏ j : Fin (R + r_derog + 1), if j.val ≤ R then u j else 1) =
        (∏ j : Fin (R + 1), if j.val ≤ R then u ⟨j.val, by omega⟩ else 1) *
        (∏ j : Fin r_derog, if (R + 1 + j.val) ≤ R then u ⟨R + 1 + j.val, by omega⟩ else 1) := by
      have heq : (∏ j : Fin (R + r_derog + 1), if j.val ≤ R then u j else 1) =
          ∏ j : Fin ((R + 1) + r_derog), if j.val ≤ R then u ⟨j.val, by omega⟩ else 1 := by
        refine Fintype.prod_equiv (finCongr (by omega)) _ _ fun j => ?_; simp
      rw [heq, Fin.prod_univ_add]; congr 1
    rw [hsplit]
    have htail : (∏ j : Fin r_derog, if (R + 1 + j.val) ≤ R then u ⟨R + 1 + j.val, by omega⟩ else 1) = 1 :=
      Finset.prod_eq_one fun j _ => by simp [show ¬ (R + 1 + j.val ≤ R) by omega]
    rw [htail, mul_one, Fin.prod_univ_succ]
    have h0 : (if (0 : Fin (R + 1)).val ≤ R then u ⟨(0 : Fin (R + 1)).val, by omega⟩ else 1) = -Polynomial.X ^ (L - 1) := by simp [u]
    rw [h0]
    have hmid : (∏ s : Fin R, if s.succ.val ≤ R then u ⟨s.succ.val, by omega⟩ else 1) =
        ∏ s : Fin R, ((-1 : Polynomial K) * Polynomial.X ^ (ks s)) := by
      refine Finset.prod_congr rfl fun s _ => ?_
      have h1 : s.val + 1 ≤ R := by omega
      simp only [u, h1, ↓reduceIte, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
      ring
    rw [hmid, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum]
    have hneg : (-Polynomial.X ^ (L - 1) : Polynomial K) = (-1 : Polynomial K) * Polynomial.X ^ (L - 1) := by ring
    rw [hneg, pow_succ', pow_add]
    ring
  have hu_prod_D : ∀ (idx : Fin r_derog),
      (∏ j : Fin (R + r_derog + 1), if j.val ≤ R + 1 + idx.val then u j else 1) =
        (-1 : Polynomial K) ^ (R + 2 + idx.val) * Polynomial.X ^ (L - 1 + ∑ s : Fin R, ks s) *
        (∏ ℓ : Fin r_derog, if ℓ.val ≤ idx.val then Us ℓ else 1) := by
    intro idx
    have hsplit : (∏ j : Fin (R + r_derog + 1), if j.val ≤ R + 1 + idx.val then u j else 1) =
        (∏ j : Fin (R + 1), if j.val ≤ R + 1 + idx.val then u ⟨j.val, by omega⟩ else 1) *
        (∏ ℓ : Fin r_derog, if R + 1 + ℓ.val ≤ R + 1 + idx.val then u ⟨R + 1 + ℓ.val, by omega⟩ else 1) := by
      have heq : (∏ j : Fin (R + r_derog + 1), if j.val ≤ R + 1 + idx.val then u j else 1) =
          ∏ j : Fin ((R + 1) + r_derog), if j.val ≤ R + 1 + idx.val then u ⟨j.val, by omega⟩ else 1 := by
        refine Fintype.prod_equiv (finCongr (by omega)) _ _ fun j => ?_; simp
      rw [heq, Fin.prod_univ_add]; congr 1
    rw [hsplit]
    have hfirst : (∏ j : Fin (R + 1), if j.val ≤ R + 1 + idx.val then u ⟨j.val, by omega⟩ else 1) =
        (-1 : Polynomial K) ^ (R + 1) * Polynomial.X ^ (L - 1 + ∑ s : Fin R, ks s) := by
      have hsame : (∏ j : Fin (R + 1), if j.val ≤ R + 1 + idx.val then u ⟨j.val, by omega⟩ else 1) =
          ∏ j : Fin (R + r_derog + 1), if j.val ≤ R then u j else 1 := by
        have hs : (∏ j : Fin (R + r_derog + 1), if j.val ≤ R then u j else 1) =
            (∏ j : Fin (R + 1), if j.val ≤ R then u ⟨j.val, by omega⟩ else 1) *
            (∏ ℓ : Fin r_derog, if R + 1 + ℓ.val ≤ R then u ⟨R + 1 + ℓ.val, by omega⟩ else 1) := by
          have heq : (∏ j : Fin (R + r_derog + 1), if j.val ≤ R then u j else 1) =
              ∏ j : Fin ((R + 1) + r_derog), if j.val ≤ R then u ⟨j.val, by omega⟩ else 1 := by
            refine Fintype.prod_equiv (finCongr (by omega)) _ _ fun j => ?_; simp
          rw [heq, Fin.prod_univ_add]; congr 1
        rw [hs]
        have ht : (∏ ℓ : Fin r_derog, if R + 1 + ℓ.val ≤ R then u ⟨R + 1 + ℓ.val, by omega⟩ else 1) = 1 :=
          Finset.prod_eq_one fun ℓ _ => by simp [show ¬ (R + 1 + ℓ.val ≤ R) by omega]
        rw [ht, mul_one]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [show j.val ≤ R + 1 + idx.val by omega, show j.val ≤ R by omega]
      rw [hsame, hu_prod_allR]
    have hsec : (∏ ℓ : Fin r_derog, if R + 1 + ℓ.val ≤ R + 1 + idx.val then u ⟨R + 1 + ℓ.val, by omega⟩ else 1) =
        (-1 : Polynomial K) ^ (idx.val + 1) * (∏ ℓ : Fin r_derog, if ℓ.val ≤ idx.val then Us ℓ else 1) := by
      have heq : (∏ ℓ : Fin r_derog, if R + 1 + ℓ.val ≤ R + 1 + idx.val then u ⟨R + 1 + ℓ.val, by omega⟩ else 1) =
          ∏ ℓ : Fin r_derog, (if ℓ.val ≤ idx.val then (-1 : Polynomial K) else 1) *
            (if ℓ.val ≤ idx.val then Us ℓ else 1) := by
        refine Finset.prod_congr rfl fun ℓ _ => ?_
        by_cases hℓ : ℓ.val ≤ idx.val
        · have h1 : R + 1 + ℓ.val ≤ R + 1 + idx.val := by omega
          have h3 : ¬ (R + 1 + ℓ.val ≤ R) := by omega
          simp only [u, hℓ, h1, h3, ↓reduceIte, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, false_and, Nat.add_sub_cancel_left]
          ring
        · have h1 : ¬ (R + 1 + ℓ.val ≤ R + 1 + idx.val) := by omega
          simp [hℓ, h1]
      rw [heq, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1
      have hcard : (Finset.univ.filter (fun ℓ : Fin r_derog => ℓ.val ≤ idx.val)).card = idx.val + 1 := by
        have hbij : Finset.univ.filter (fun ℓ : Fin r_derog => ℓ.val ≤ idx.val) =
            (Finset.range (idx.val + 1)).attach.image
              (fun x => ⟨x.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp x.2) idx.isLt⟩) := by
          ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · intro hℓ; exact ⟨ℓ.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
          · rintro ⟨a, ha, h_eq⟩
            have ha_lt := Finset.mem_range.mp ha
            have hval : a = ℓ.val := congrArg Fin.val h_eq
            omega
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      exact hcard
    rw [hfirst, hsec]
    have hpow : (-1 : Polynomial K) ^ (R + 2 + idx.val) =
        (-1 : Polynomial K) ^ (R + 1) * (-1 : Polynomial K) ^ (idx.val + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; ring
  -- Split the sum over k : Fin (R + r_derog + 1) into k < R, k = R, and k = R + 1 + idx
  have hsum_split :
      (∑ k : Fin (R + r_derog + 1),
        (-1 : Polynomial K) ^ (k.val + 1) * c k.succ *
        (∏ j : Fin (R + r_derog + 1), if j.val ≤ k.val then u j else 1) *
        (∏ j : Fin (R + r_derog + 1), if k.val < j.val then d j.succ else 1)) =
      (∑ r : Fin R,
        (-1 : Polynomial K) ^ (r.val + 1) * c ⟨r.val + 1, by omega⟩ *
        (∏ j : Fin (R + r_derog + 1), if j.val ≤ r.val then u j else 1) *
        (∏ j : Fin (R + r_derog + 1), if r.val < j.val then d j.succ else 1)) +
      ((-1 : Polynomial K) ^ (R + 1) * c ⟨R + 1, by omega⟩ *
        (∏ j : Fin (R + r_derog + 1), if j.val ≤ R then u j else 1) *
        (∏ j : Fin (R + r_derog + 1), if R < j.val then d j.succ else 1)) +
      (∑ idx : Fin r_derog,
        (-1 : Polynomial K) ^ (R + 1 + idx.val + 1) * c ⟨R + 1 + idx.val + 1, by omega⟩ *
        (∏ j : Fin (R + r_derog + 1), if j.val ≤ R + 1 + idx.val then u j else 1) *
        (∏ j : Fin (R + r_derog + 1), if R + 1 + idx.val < j.val then d j.succ else 1)) := by
    have heq : (∑ k : Fin (R + r_derog + 1),
          (-1 : Polynomial K) ^ (k.val + 1) * c k.succ *
          (∏ j : Fin (R + r_derog + 1), if j.val ≤ k.val then u j else 1) *
          (∏ j : Fin (R + r_derog + 1), if k.val < j.val then d j.succ else 1)) =
        ∑ k : Fin ((R + 1) + r_derog),
          (-1 : Polynomial K) ^ (k.val + 1) * c ⟨k.val + 1, by omega⟩ *
          (∏ j : Fin (R + r_derog + 1), if j.val ≤ k.val then u j else 1) *
          (∏ j : Fin (R + r_derog + 1), if k.val < j.val then d j.succ else 1) := by
      refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun k => ?_
      have hcs : k.succ = ⟨k.val + 1, by omega⟩ := Fin.ext rfl
      simp [hcs]
    rw [heq, Fin.sum_univ_add, Fin.sum_univ_castSucc]
    simp [Fin.val_last]
  -- Evaluate suffix products of d
  have hd_suf_R : ∀ (r : Fin R),
      (∏ j : Fin (R + r_derog + 1), if r.val < j.val then d j.succ else 1) =
        (∏ s : Fin R, if r.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
        (1 - d0) * (∏ idx : Fin r_derog, (1 - Ds idx)) := by
    intro r
    have hsplit : (∏ j : Fin (R + r_derog + 1), if r.val < j.val then d j.succ else 1) =
        (∏ j : Fin (R + 1), if r.val < j.val then d ⟨j.val + 1, by omega⟩ else 1) *
        (∏ idx : Fin r_derog, if r.val < R + 1 + idx.val then d ⟨R + 1 + idx.val + 1, by omega⟩ else 1) := by
      have heq : (∏ j : Fin (R + r_derog + 1), if r.val < j.val then d j.succ else 1) =
          ∏ j : Fin ((R + 1) + r_derog), if r.val < j.val then d ⟨j.val + 1, by omega⟩ else 1 := by
        refine Fintype.prod_equiv (finCongr (by omega)) _ _ fun j => ?_
        have hjs : j.succ = ⟨j.val + 1, by omega⟩ := Fin.ext rfl
        simp [hjs]
      rw [heq, Fin.prod_univ_add]; congr 1
    rw [hsplit, Fin.prod_univ_castSucc]
    have hlast : (if r.val < (Fin.last R).val then d ⟨(Fin.last R).val + 1, by omega⟩ else 1) = 1 - d0 := by
      have h1 : r.val < R := r.isLt
      have h3 : ¬ (R + 1 ≤ R) := by omega
      simp [d, Fin.val_last, h1, h3]
    have hmid : (∏ s : Fin R, if r.val < s.castSucc.val then d ⟨s.castSucc.val + 1, by omega⟩ else 1) =
        ∏ s : Fin R, if r.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1 := by
      refine Finset.prod_congr rfl fun s _ => ?_
      by_cases hsr : r.val < s.val
      · have h2 : s.val + 1 ≤ R := by omega
        simp [d, hsr, h2]
      · simp [hsr]
    have hsec : (∏ idx : Fin r_derog, if r.val < R + 1 + idx.val then d ⟨R + 1 + idx.val + 1, by omega⟩ else 1) =
        ∏ idx : Fin r_derog, (1 - Ds idx) := by
      refine Finset.prod_congr rfl fun idx _ => ?_
      have hlt : r.val < R + 1 + idx.val := by omega
      have h1 : R + 1 + idx.val + 1 ≠ 0 := by omega
      have h2 : ¬ (R + 1 + idx.val + 1 ≤ R) := by omega
      have h3 : R + 1 + idx.val + 1 ≠ R + 1 := by omega
      have h4 : R + 1 + idx.val + 1 - (R + 2) = idx.val := by omega
      simp only [hlt, ↓reduceIte, d, h1, h2, h3, ↓reduceDIte]
      congr 2; exact Fin.ext h4
    rw [hlast, hmid, hsec]
  have hd_suf_allR :
      (∏ j : Fin (R + r_derog + 1), if R < j.val then d j.succ else 1) =
        ∏ idx : Fin r_derog, (1 - Ds idx) := by
    have hsplit : (∏ j : Fin (R + r_derog + 1), if R < j.val then d j.succ else 1) =
        (∏ j : Fin (R + 1), if R < j.val then d ⟨j.val + 1, by omega⟩ else 1) *
        (∏ idx : Fin r_derog, if R < R + 1 + idx.val then d ⟨R + 1 + idx.val + 1, by omega⟩ else 1) := by
      have heq : (∏ j : Fin (R + r_derog + 1), if R < j.val then d j.succ else 1) =
          ∏ j : Fin ((R + 1) + r_derog), if R < j.val then d ⟨j.val + 1, by omega⟩ else 1 := by
        refine Fintype.prod_equiv (finCongr (by omega)) _ _ fun j => ?_
        have hjs : j.succ = ⟨j.val + 1, by omega⟩ := Fin.ext rfl
        simp [hjs]
      rw [heq, Fin.prod_univ_add]; congr 1
    rw [hsplit]
    have hfirst : (∏ j : Fin (R + 1), if R < j.val then d ⟨j.val + 1, by omega⟩ else 1) = 1 :=
      Finset.prod_eq_one fun j _ => by simp [show ¬ (R < j.val) by omega]
    rw [hfirst, one_mul]
    refine Finset.prod_congr rfl fun idx _ => ?_
    have hlt : R < R + 1 + idx.val := by omega
    have h1 : R + 1 + idx.val + 1 ≠ 0 := by omega
    have h2 : ¬ (R + 1 + idx.val + 1 ≤ R) := by omega
    have h3 : R + 1 + idx.val + 1 ≠ R + 1 := by omega
    have h4 : R + 1 + idx.val + 1 - (R + 2) = idx.val := by omega
    simp only [hlt, ↓reduceIte, d, h1, h2, h3, ↓reduceDIte]
    congr 2; exact Fin.ext h4
  have hd_suf_D : ∀ (idx : Fin r_derog),
      (∏ j : Fin (R + r_derog + 1), if R + 1 + idx.val < j.val then d j.succ else 1) =
        ∏ j : Fin r_derog, if idx.val < j.val then (1 - Ds j) else 1 := by
    intro idx
    have hsplit : (∏ j : Fin (R + r_derog + 1), if R + 1 + idx.val < j.val then d j.succ else 1) =
        (∏ j : Fin (R + 1), if R + 1 + idx.val < j.val then d ⟨j.val + 1, by omega⟩ else 1) *
        (∏ j : Fin r_derog, if R + 1 + idx.val < R + 1 + j.val then d ⟨R + 1 + j.val + 1, by omega⟩ else 1) := by
      have heq : (∏ j : Fin (R + r_derog + 1), if R + 1 + idx.val < j.val then d j.succ else 1) =
          ∏ j : Fin ((R + 1) + r_derog), if R + 1 + idx.val < j.val then d ⟨j.val + 1, by omega⟩ else 1 := by
        refine Fintype.prod_equiv (finCongr (by omega)) _ _ fun j => ?_
        have hjs : j.succ = ⟨j.val + 1, by omega⟩ := Fin.ext rfl
        simp [hjs]
      rw [heq, Fin.prod_univ_add]; congr 1
    rw [hsplit]
    have hfirst : (∏ j : Fin (R + 1), if R + 1 + idx.val < j.val then d ⟨j.val + 1, by omega⟩ else 1) = 1 :=
      Finset.prod_eq_one fun j _ => by simp [show ¬ (R + 1 + idx.val < j.val) by omega]
    rw [hfirst, one_mul]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hij : idx.val < j.val
    · have hlt : R + 1 + idx.val < R + 1 + j.val := by omega
      have h1 : R + 1 + j.val + 1 ≠ 0 := by omega
      have h2 : ¬ (R + 1 + j.val + 1 ≤ R) := by omega
      have h3 : R + 1 + j.val + 1 ≠ R + 1 := by omega
      have h4 : R + 1 + j.val + 1 - (R + 2) = j.val := by omega
      simp only [hij, hlt, ↓reduceIte, d, h1, h2, h3, ↓reduceDIte]
      congr 2; exact Fin.ext h4
    · have hnot : ¬ (R + 1 + idx.val < R + 1 + j.val) := by omega
      simp [hij, hnot]
  rw [hdiag, hsum_split]
  -- Simplify each of the three pieces of hsum_split
  have hsq1 : ∀ n : ℕ, (-1 : Polynomial K) ^ n * (-1 : Polynomial K) ^ n = 1 := fun n => by
    rw [← mul_pow]; norm_num
  have hpiece1 :
      (∑ r : Fin R,
        (-1 : Polynomial K) ^ (r.val + 1) * c ⟨r.val + 1, by omega⟩ *
        (∏ j : Fin (R + r_derog + 1), if j.val ≤ r.val then u j else 1) *
        (∏ j : Fin (R + r_derog + 1), if r.val < j.val then d j.succ else 1)) =
      -(∑ r : Fin R,
        Polynomial.X ^ (L + ∑ s : Fin R, if s.val < r.val then ks s else 0) * vs r *
        (∏ s : Fin R, if r.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
        (1 - d0)) * (∏ idx : Fin r_derog, (1 - Ds idx)) := by
    have hrew :
        -(∑ r : Fin R,
          Polynomial.X ^ (L + ∑ s : Fin R, if s.val < r.val then ks s else 0) * vs r *
          (∏ s : Fin R, if r.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
          (1 - d0)) * (∏ idx : Fin r_derog, (1 - Ds idx)) =
        ∑ r : Fin R, -(
          Polynomial.X ^ (L + ∑ s : Fin R, if s.val < r.val then ks s else 0) * vs r *
          (∏ s : Fin R, if r.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
          (1 - d0) * (∏ idx : Fin r_derog, (1 - Ds idx))) := by
      calc -(∑ r : Fin R,
              Polynomial.X ^ (L + ∑ s : Fin R, if s.val < r.val then ks s else 0) * vs r *
              (∏ s : Fin R, if r.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
              (1 - d0)) * (∏ idx : Fin r_derog, (1 - Ds idx))
          = -((∑ r : Fin R,
              Polynomial.X ^ (L + ∑ s : Fin R, if s.val < r.val then ks s else 0) * vs r *
              (∏ s : Fin R, if r.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
              (1 - d0)) * (∏ idx : Fin r_derog, (1 - Ds idx))) := by ring
        _ = -(∑ r : Fin R,
              Polynomial.X ^ (L + ∑ s : Fin R, if s.val < r.val then ks s else 0) * vs r *
              (∏ s : Fin R, if r.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
              (1 - d0) * (∏ idx : Fin r_derog, (1 - Ds idx))) := by rw [Finset.sum_mul]
        _ = ∑ r : Fin R, -(
              Polynomial.X ^ (L + ∑ s : Fin R, if s.val < r.val then ks s else 0) * vs r *
              (∏ s : Fin R, if r.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
              (1 - d0) * (∏ idx : Fin r_derog, (1 - Ds idx))) := by
            rw [← Finset.sum_neg_distrib]
    rw [hrew]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hu_prod_R r, hd_suf_R r]
    have hc_r : c ⟨r.val + 1, by omega⟩ = -(Polynomial.X * vs r) := by
      have h2 : r.val + 1 ≤ R := by omega
      simp [c, h2]
    rw [hc_r]
    have hX : (Polynomial.X : Polynomial K) * Polynomial.X ^ (L - 1 + ∑ s : Fin R, if s.val < r.val then ks s else 0) =
        Polynomial.X ^ (L + ∑ s : Fin R, if s.val < r.val then ks s else 0) := by
      rw [← pow_succ']; congr 1; omega
    calc (-1 : Polynomial K) ^ (r.val + 1) * -(Polynomial.X * vs r) *
          ((-1 : Polynomial K) ^ (r.val + 1) *
            Polynomial.X ^ (L - 1 + ∑ s : Fin R, if s.val < r.val then ks s else 0)) *
          ((∏ s : Fin R, if r.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
            (1 - d0) * (∏ idx : Fin r_derog, (1 - Ds idx)))
        = -(((-1 : Polynomial K) ^ (r.val + 1) * (-1 : Polynomial K) ^ (r.val + 1)) *
            (Polynomial.X * Polynomial.X ^ (L - 1 + ∑ s : Fin R, if s.val < r.val then ks s else 0)) * vs r *
            (∏ s : Fin R, if r.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
            (1 - d0) * (∏ idx : Fin r_derog, (1 - Ds idx))) := by ring
      _ = _ := by rw [hsq1, one_mul, hX]
  have hpiece2 :
      (-1 : Polynomial K) ^ (R + 1) * c ⟨R + 1, by omega⟩ *
      (∏ j : Fin (R + r_derog + 1), if j.val ≤ R then u j else 1) *
      (∏ j : Fin (R + r_derog + 1), if R < j.val then d j.succ else 1) =
      -(Polynomial.X ^ (L + ∑ s : Fin R, ks s) * vstar 0 * (∏ idx : Fin r_derog, (1 - Ds idx))) := by
    rw [hu_prod_allR, hd_suf_allR]
    have hc_R : c ⟨R + 1, by omega⟩ = -(Polynomial.X * vstar 0) := by
      have h2 : ¬ (R + 1 ≤ R) := by omega
      simp [c, h2]
    rw [hc_R]
    have hX : (Polynomial.X : Polynomial K) * Polynomial.X ^ (L - 1 + ∑ s : Fin R, ks s) =
        Polynomial.X ^ (L + ∑ s : Fin R, ks s) := by
      rw [← pow_succ']; congr 1; omega
    calc (-1 : Polynomial K) ^ (R + 1) * -(Polynomial.X * vstar 0) *
          ((-1 : Polynomial K) ^ (R + 1) * Polynomial.X ^ (L - 1 + ∑ s : Fin R, ks s)) *
          (∏ idx : Fin r_derog, (1 - Ds idx))
        = -(((-1 : Polynomial K) ^ (R + 1) * (-1 : Polynomial K) ^ (R + 1)) *
            (Polynomial.X * Polynomial.X ^ (L - 1 + ∑ s : Fin R, ks s)) * vstar 0 *
            (∏ idx : Fin r_derog, (1 - Ds idx))) := by ring
      _ = _ := by rw [hsq1, one_mul, hX]
  have hpiece3 :
      (∑ idx : Fin r_derog,
        (-1 : Polynomial K) ^ (R + 1 + idx.val + 1) * c ⟨R + 1 + idx.val + 1, by omega⟩ *
        (∏ j : Fin (R + r_derog + 1), if j.val ≤ R + 1 + idx.val then u j else 1) *
        (∏ j : Fin (R + r_derog + 1), if R + 1 + idx.val < j.val then d j.succ else 1)) =
      -(∑ idx : Fin r_derog,
        Polynomial.X ^ (L + ∑ s : Fin R, ks s) *
        (∏ ℓ : Fin r_derog, if ℓ.val ≤ idx.val then Us ℓ else 1) *
        vstar idx.succ *
        (∏ j : Fin r_derog, if idx.val < j.val then (1 - Ds j) else 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [hu_prod_D idx, hd_suf_D idx]
    have hc_D : c ⟨R + 1 + idx.val + 1, by omega⟩ = -(Polynomial.X * vstar idx.succ) := by
      have h1 : R + 1 + idx.val + 1 ≠ 0 := by omega
      have h2 : ¬ (R + 1 + idx.val + 1 ≤ R) := by omega
      have h3 : R + 1 + idx.val + 1 ≠ R + 1 := by omega
      have h4 : R + 1 + idx.val + 1 - (R + 2) + 1 = idx.val + 1 := by omega
      simp only [c, h1, h2, h3, ↓reduceDIte]
      congr 3; exact Fin.ext h4
    rw [hc_D]
    have hX : (Polynomial.X : Polynomial K) * Polynomial.X ^ (L - 1 + ∑ s : Fin R, ks s) =
        Polynomial.X ^ (L + ∑ s : Fin R, ks s) := by
      rw [← pow_succ']; congr 1; omega
    have hexp : R + 1 + idx.val + 1 = R + 2 + idx.val := by omega
    rw [hexp]
    calc (-1 : Polynomial K) ^ (R + 2 + idx.val) * -(Polynomial.X * vstar idx.succ) *
          ((-1 : Polynomial K) ^ (R + 2 + idx.val) * Polynomial.X ^ (L - 1 + ∑ s : Fin R, ks s) *
            (∏ ℓ : Fin r_derog, if ℓ.val ≤ idx.val then Us ℓ else 1)) *
          (∏ j : Fin r_derog, if idx.val < j.val then (1 - Ds j) else 1)
        = -(((-1 : Polynomial K) ^ (R + 2 + idx.val) * (-1 : Polynomial K) ^ (R + 2 + idx.val)) *
            (Polynomial.X * Polynomial.X ^ (L - 1 + ∑ s : Fin R, ks s)) *
            (∏ ℓ : Fin r_derog, if ℓ.val ≤ idx.val then Us ℓ else 1) * vstar idx.succ *
            (∏ j : Fin r_derog, if idx.val < j.val then (1 - Ds j) else 1)) := by ring
      _ = _ := by rw [hsq1, one_mul, hX]
  rw [hpiece1, hpiece2, hpiece3]
  ring

/-! ### Part 2: Pure-Algebra `O(η^M)` Remainder Bounds, CRT, Bézout Descent, & Poincaré Remainder -/

/-- Factor any complex polynomial `Q \in \mathbb{C}[X]` with `Q(0) = 1` into `\prod (1 - \beta X)`. -/
private lemma complex_poly_factor_one_sub' (Q : Polynomial ℂ) (hQ0 : Q.eval 0 = 1) :
    ∃ l : List ℂ,
      Q = (l.map fun β => (1 - Polynomial.C β * Polynomial.X : Polynomial ℂ)).prod ∧
      ∀ β ∈ l, β ≠ 0 ∧ Q.eval β⁻¹ = 0 := by
  have hQ_ne : Q ≠ 0 := fun h => by rw [h, Polynomial.eval_zero] at hQ0; exact zero_ne_one hQ0
  have hsplit : Q.Splits := IsAlgClosed.splits Q
  have hfact := hsplit.eq_prod_roots
  have hroots_nz : ∀ ξ ∈ Q.roots, ξ ≠ 0 := by
    intro ξ hξ h0; subst h0
    have := (Polynomial.mem_roots hQ_ne).mp hξ
    rw [Polynomial.IsRoot, hQ0] at this; exact one_ne_zero this
  rcases Quotient.exists_rep Q.roots with ⟨rs, hrs⟩
  have hQ_eq_rs : Q = Polynomial.C Q.leadingCoeff * (rs.map fun ξ => Polynomial.X - Polynomial.C ξ).prod := by
    conv_lhs => rw [hfact, ← hrs]
    simp [Multiset.map_coe, Multiset.prod_coe]
  have hrs_nz : ∀ ξ ∈ rs, ξ ≠ 0 := fun ξ hξ => hroots_nz ξ (by rw [← hrs]; exact Multiset.mem_coe.mpr hξ)
  have h0_eval : Q.leadingCoeff * (rs.map fun ξ => -ξ).prod = 1 := by
    have h := congrArg (Polynomial.eval 0) hQ_eq_rs
    rw [hQ0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_list_prod] at h
    simpa [List.map_map, Function.comp_def] using h.symm
  refine ⟨rs.map (·⁻¹), ?_, ?_⟩
  · have hprod_rel : (rs.map fun ξ => Polynomial.X - Polynomial.C ξ).prod =
        Polynomial.C ((rs.map fun ξ => -ξ).prod) *
          ((rs.map (·⁻¹)).map fun β => (1 - Polynomial.C β * Polynomial.X : Polynomial ℂ)).prod := by
      clear hQ_eq_rs h0_eval hfact hsplit hrs
      induction rs with
      | nil => simp
      | cons ξ t ih =>
        have hξ : ξ ≠ 0 := hrs_nz ξ List.mem_cons_self
        have ht : ∀ γ ∈ t, γ ≠ 0 := fun γ hγ => hrs_nz γ (List.mem_cons_of_mem ξ hγ)
        simp only [List.map_cons, List.prod_cons, map_mul]
        rw [ih ht]
        have hfac : Polynomial.X - Polynomial.C ξ =
            Polynomial.C (-ξ) * (1 - Polynomial.C ξ⁻¹ * Polynomial.X) := by
          rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul, mul_inv_cancel₀ hξ]
          simp [sub_eq_add_neg, add_comm]
        rw [hfac]; ring
    rw [hQ_eq_rs, hprod_rel, ← mul_assoc, ← map_mul, h0_eval, map_one, one_mul]
  · intro β hβ
    rw [List.mem_map] at hβ
    rcases hβ with ⟨ξ, hξ, rfl⟩
    refine ⟨inv_ne_zero (hrs_nz ξ hξ), ?_⟩
    rw [inv_inv]
    exact (Polynomial.mem_roots hQ_ne).mp (by rw [← hrs]; exact Multiset.mem_coe.mpr hξ)

/-- Purely algebraic coefficient bound for rational power series `F * \prod (1 - \beta_i t) = B`
over `\mathbb{C}` when every `\|\beta_i\| < \eta` (`0 < \eta`). -/
private lemma rational_series_coeff_bound' (η : ℝ) (hη : 0 < η) :
    ∀ (l : List ℂ), (∀ β ∈ l, ‖β‖ < η) →
    ∀ (B : Polynomial ℂ) (F : PowerSeries ℂ),
    F * ((l.map fun β => (1 - Polynomial.C β * Polynomial.X : Polynomial ℂ)).prod : PowerSeries ℂ) =
      (B : PowerSeries ℂ) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖PowerSeries.coeff n F‖ ≤ C * η ^ n := by
  intro l
  induction l with
  | nil =>
    intro _ B F hF
    simp only [List.map_nil, List.prod_nil, Polynomial.coe_one, mul_one] at hF
    let C : ℝ := ∑ k ∈ Finset.range (B.natDegree + 1), ‖B.coeff k‖ * η⁻¹ ^ k
    refine ⟨C, Finset.sum_nonneg fun k _ => by positivity, fun n => ?_⟩
    rw [hF, Polynomial.coeff_coe]
    by_cases hn : n ≤ B.natDegree
    · have hterm : ‖B.coeff n‖ * η⁻¹ ^ n ≤ C :=
        Finset.single_le_sum (f := fun k => ‖B.coeff k‖ * η⁻¹ ^ k)
          (fun k _ => by positivity) (Finset.mem_range.mpr (by omega))
      calc ‖B.coeff n‖ = (‖B.coeff n‖ * η⁻¹ ^ n) * η ^ n := by
              rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hη.ne', one_pow, mul_one]
        _ ≤ C * η ^ n := mul_le_mul_of_nonneg_right hterm (pow_nonneg hη.le n)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
      exact mul_nonneg (Finset.sum_nonneg fun k _ => by positivity) (pow_nonneg hη.le n)
  | cons β t ih =>
    intro hlt B F hF
    have hβ : ‖β‖ < η := hlt β List.mem_cons_self
    have ht : ∀ γ ∈ t, ‖γ‖ < η := fun γ hγ => hlt γ (List.mem_cons_of_mem β hγ)
    set F₁ : PowerSeries ℂ := F * ((1 - Polynomial.C β * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ)
    have hF₁ : F₁ * ((t.map fun γ => (1 - Polynomial.C γ * Polynomial.X : Polynomial ℂ)).prod : PowerSeries ℂ) =
        (B : PowerSeries ℂ) := by
      dsimp [F₁]; rw [mul_assoc]
      simpa [List.map_cons, List.prod_cons, Polynomial.coe_mul] using hF
    rcases ih ht B F₁ hF₁ with ⟨C₁, hC₁, hF₁_bd⟩
    set geom : PowerSeries ℂ := PowerSeries.mk fun m => β ^ m
    have hgeom_mul : ((1 - Polynomial.C β * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) * geom = 1 := by
      ext m
      have hcoe : ((1 - Polynomial.C β * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) =
          1 - PowerSeries.C β * PowerSeries.X := by
        simp [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
      rw [hcoe, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
      cases m with
      | zero => simp [geom]
      | succ k =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one]
        simp [pow_succ']
    have hF_eq : F = F₁ * geom := by dsimp [F₁]; rw [mul_assoc, hgeom_mul, mul_one]
    set q : ℝ := ‖β‖ / η
    have hq_nn : 0 ≤ q := div_nonneg (norm_nonneg β) hη.le
    have hq_lt1 : q < 1 := (div_lt_one hη).mpr hβ
    have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
    refine ⟨C₁ / (1 - q), div_nonneg hC₁ h1q_pos.le, fun n => ?_⟩
    rw [hF_eq, PowerSeries.coeff_mul]
    have hsum_bd : ‖∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 F₁ * PowerSeries.coeff p.2 geom‖ ≤
        ∑ p ∈ Finset.antidiagonal n, C₁ * η ^ p.1 * ‖β‖ ^ p.2 := by
      calc ‖∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 F₁ * PowerSeries.coeff p.2 geom‖
          ≤ ∑ p ∈ Finset.antidiagonal n, ‖PowerSeries.coeff p.1 F₁ * PowerSeries.coeff p.2 geom‖ :=
            norm_sum_le _ _
        _ = ∑ p ∈ Finset.antidiagonal n, ‖PowerSeries.coeff p.1 F₁‖ * ‖β‖ ^ p.2 := by
            refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, PowerSeries.coeff_mk, norm_pow]
        _ ≤ ∑ p ∈ Finset.antidiagonal n, C₁ * η ^ p.1 * ‖β‖ ^ p.2 :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hF₁_bd p.1) (pow_nonneg (norm_nonneg β) p.2)
    have hsum_geom : ∑ p ∈ Finset.antidiagonal n, C₁ * η ^ p.1 * ‖β‖ ^ p.2 =
        C₁ * η ^ n * ∑ k ∈ Finset.range (n + 1), q ^ k := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => C₁ * η ^ i * ‖β‖ ^ j),
        Finset.mul_sum, ← Finset.sum_range_reflect (fun k => C₁ * η ^ n * q ^ k) (n + 1)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + 1 - 1 - k = n - k by omega]
      dsimp [q]; rw [div_pow]
      have hpow : η ^ n = η ^ k * η ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk_le]
      rw [hpow]; field_simp [pow_ne_zero _ hη.ne']
    have hgeom_le : ∑ k ∈ Finset.range (n + 1), q ^ k ≤ (1 - q)⁻¹ := by
      have h1 := geom_sum_mul_neg q (n + 1)
      have h2 : 1 - q ^ (n + 1) ≤ 1 := by linarith [pow_nonneg hq_nn (n + 1)]
      rw [← one_div, le_div_iff₀ h1q_pos]; linarith
    calc ‖∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 F₁ * PowerSeries.coeff p.2 geom‖
        ≤ C₁ * η ^ n * ∑ k ∈ Finset.range (n + 1), q ^ k := by rw [← hsum_geom]; exact hsum_bd
      _ ≤ C₁ * η ^ n * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hgeom_le (mul_nonneg hC₁ (pow_nonneg hη.le n))
      _ = (C₁ / (1 - q)) * η ^ n := by ring

/-- Real rational power-series coefficient bound: if `H ∈ ℝ[X]` has `H.coeff 0 ≠ 0` and every
complex root `ζ` of `H` satisfies `1 / η < ‖ζ‖` (`η > 0`), and `F * H = B` in `PowerSeries ℝ`,
then `|PowerSeries.coeff n F| ≤ C * η ^ n` for all `n`. -/
lemma real_rational_series_bound (H B : Polynomial ℝ) (η : ℝ) (hη : 0 < η)
    (hH0 : H.coeff 0 ≠ 0)
    (hroots : ∀ ζ : ℂ, (H.map Complex.ofRealHom).eval ζ = 0 → 1 / η < ‖ζ‖)
    (F : PowerSeries ℝ) (hFH : F * (H : PowerSeries ℝ) = (B : PowerSeries ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |PowerSeries.coeff n F| ≤ C * η ^ n := by
  let c0 : ℝ := H.coeff 0
  let H₁ : Polynomial ℝ := Polynomial.C c0⁻¹ * H
  have hH₁0 : (H₁.map Complex.ofRealHom).eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    simp [H₁, c0, inv_mul_cancel₀ hH0]
  rcases complex_poly_factor_one_sub' (H₁.map Complex.ofRealHom) hH₁0 with ⟨l, hl_eq, hl_roots⟩
  have hl_lt : ∀ β ∈ l, ‖β‖ < η := by
    intro β hβ
    rcases hl_roots β hβ with ⟨hβnz, hH1ev⟩
    have hHev : (H.map Complex.ofRealHom).eval β⁻¹ = 0 := by
      have h1 : (H₁.map Complex.ofRealHom) = Polynomial.C (c0⁻¹ : ℂ) * (H.map Complex.ofRealHom) := by
        simp [H₁]
      rw [h1, Polynomial.eval_mul, Polynomial.eval_C] at hH1ev
      exact (mul_eq_zero.mp hH1ev).resolve_left (by exact_mod_cast inv_ne_zero hH0)
    have hgt : 1 / η < ‖β⁻¹‖ := hroots β⁻¹ hHev
    rw [norm_inv, one_div] at hgt
    exact (inv_lt_inv₀ hη (norm_pos_iff.mpr hβnz)).mp hgt
  let Fc : PowerSeries ℂ := PowerSeries.map Complex.ofRealHom F
  let Bc : Polynomial ℂ := (Polynomial.C c0⁻¹ * B).map Complex.ofRealHom
  have hFc_mul : Fc * ((l.map fun β => (1 - Polynomial.C β * Polynomial.X : Polynomial ℂ)).prod : PowerSeries ℂ) =
      (Bc : PowerSeries ℂ) := by
    rw [← hl_eq]
    have h1 : F * (H₁ : PowerSeries ℝ) = ((Polynomial.C c0⁻¹ * B : Polynomial ℝ) : PowerSeries ℝ) := by
      calc F * (H₁ : PowerSeries ℝ)
          = (Polynomial.C c0⁻¹ : PowerSeries ℝ) * (F * (H : PowerSeries ℝ)) := by
              dsimp [H₁]; rw [Polynomial.coe_mul]; ring
        _ = (Polynomial.C c0⁻¹ : PowerSeries ℝ) * (B : PowerSeries ℝ) := by rw [hFH]
        _ = ((Polynomial.C c0⁻¹ * B : Polynomial ℝ) : PowerSeries ℝ) := by rw [Polynomial.coe_mul]
    have h2 := congrArg (PowerSeries.map Complex.ofRealHom) h1
    rw [map_mul] at h2
    have hpm : ∀ P : Polynomial ℝ,
        PowerSeries.map Complex.ofRealHom (P : PowerSeries ℝ) =
        ((P.map Complex.ofRealHom : Polynomial ℂ) : PowerSeries ℂ) := fun P => by
      ext n; simp [PowerSeries.coeff_map, Polynomial.coeff_coe]
    rwa [hpm H₁, hpm (Polynomial.C c0⁻¹ * B)] at h2
  rcases rational_series_coeff_bound' η hη l hl_lt Bc Fc hFc_mul with ⟨C, hC, hbd⟩
  refine ⟨C, hC, fun n => ?_⟩
  have hnorm : |PowerSeries.coeff n F| = ‖PowerSeries.coeff n Fc‖ := by
    simp [Fc, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  exact hbd n

/-- Pure-algebra uniform `O(η^M)` modular-inverse remainder bound:
given `H ∈ ℝ[X]` with `H.coeff 0 ≠ 0` and all complex roots `1 / η < ‖ζ‖` (`η > 0`), and fixed
`B ∈ ℝ[X]`, there exists `C ≥ 0` (independent of `M`) such that for EVERY `M : ℕ` and any
remainder `Q ∈ ℝ[X]` with `(H.natDegree = 0 ∧ Q = 0 ∨ Q.natDegree < H.natDegree)` and
`H ∣ (X^M * Q - B)`, we have `∀ j, |Q.coeff j| ≤ C * η ^ M`! -/
lemma poly_mod_inv_X_pow_bound (H B : Polynomial ℝ) (η : ℝ) (hη : 0 < η)
    (hH0 : H.coeff 0 ≠ 0)
    (hroots : ∀ ζ : ℂ, (H.map Complex.ofRealHom).eval ζ = 0 → 1 / η < ‖ζ‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) (Q : Polynomial ℝ),
      ((H.natDegree = 0 ∧ Q = 0) ∨ Q.natDegree < H.natDegree) →
      H ∣ (Polynomial.X ^ M * Q - B) →
      ∀ j : ℕ, |Q.coeff j| ≤ C * η ^ M := by
  have hH_ne : H ≠ 0 := fun h => hH0 (by simp [h])
  -- Power series F = B * H⁻¹ in PowerSeries ℝ
  have hH_cc : PowerSeries.constantCoeff (H : PowerSeries ℝ) ≠ 0 := by
    rwa [Polynomial.constantCoeff_coe]
  let F : PowerSeries ℝ := (B : PowerSeries ℝ) * (H : PowerSeries ℝ)⁻¹
  have hFH : F * (H : PowerSeries ℝ) = (B : PowerSeries ℝ) := by
    dsimp [F]; rw [mul_assoc, PowerSeries.inv_mul_cancel _ hH_cc, mul_one]
  rcases real_rational_series_bound H B η hη hH0 hroots F hFH with ⟨C₀, hC₀, hF_bd⟩
  -- For M > B.natDegree, the canonical remainder Q_M := tail_M(F) * H obeys |Q_M.coeff j| ≤ C_hi * η^M.
  let C_hi : ℝ := (∑ a ∈ Finset.range (H.natDegree + 1), |H.coeff a|) * C₀ * max 1 (η ^ H.natDegree)
  have hC_hi_nn : 0 ≤ C_hi := by
    have hsum_nn : 0 ≤ ∑ a ∈ Finset.range (H.natDegree + 1), |H.coeff a| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hmax_nn : 0 ≤ max 1 (η ^ H.natDegree) := le_trans zero_le_one (le_max_left _ _)
    positivity
  -- Also handle the finite set of small M ≤ B.natDegree uniformly!
  -- Notice: for each M, the remainder Q is UNIQUE (by IsCoprime (X^M) H and deg Q < deg H).
  have hcop : ∀ M : ℕ, IsCoprime (Polynomial.X ^ M : Polynomial ℝ) H := fun M => by
    apply IsCoprime.pow_left
    -- X and H are coprime since H.coeff 0 ≠ 0
    have hdiv : H = Polynomial.C (H.coeff 0) + Polynomial.X * H.divX := by
      ext n; cases n with
      | zero => simp
      | succ k => simp [Polynomial.coeff_X_mul]
    refine ⟨-(Polynomial.C (H.coeff 0)⁻¹ * H.divX), Polynomial.C (H.coeff 0)⁻¹, ?_⟩
    calc -(Polynomial.C (H.coeff 0)⁻¹ * H.divX) * Polynomial.X + Polynomial.C (H.coeff 0)⁻¹ * H
        = Polynomial.C (H.coeff 0)⁻¹ * (H - Polynomial.X * H.divX) := by ring
      _ = Polynomial.C (H.coeff 0)⁻¹ * Polynomial.C (H.coeff 0) := by
            congr 1; linear_combination hdiv
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hH0, map_one]
  have huniq_Q : ∀ (M : ℕ) (Q₁ Q₂ : Polynomial ℝ),
      ((H.natDegree = 0 ∧ Q₁ = 0) ∨ Q₁.natDegree < H.natDegree) →
      ((H.natDegree = 0 ∧ Q₂ = 0) ∨ Q₂.natDegree < H.natDegree) →
      H ∣ (Polynomial.X ^ M * Q₁ - B) →
      H ∣ (Polynomial.X ^ M * Q₂ - B) →
      Q₁ = Q₂ := by
    intro M Q₁ Q₂ hdeg1 hdeg2 hd1 hd2
    have hsub : H ∣ Polynomial.X ^ M * (Q₁ - Q₂) := by
      have heq : Polynomial.X ^ M * (Q₁ - Q₂) = (Polynomial.X ^ M * Q₁ - B) - (Polynomial.X ^ M * Q₂ - B) := by ring
      rw [heq]; exact dvd_sub hd1 hd2
    have hdvd : H ∣ (Q₁ - Q₂) := (hcop M).symm.dvd_of_dvd_mul_left hsub
    rcases hdeg1 with ⟨hHdeg0, rfl⟩ | h1
    · rcases hdeg2 with ⟨_, rfl⟩ | h2
      · rfl
      · omega
    · rcases hdeg2 with ⟨hHdeg0, _⟩ | h2
      · omega
      · by_contra hne
        have hsub_ne : Q₁ - Q₂ ≠ 0 := sub_ne_zero.mpr hne
        have hle := Polynomial.natDegree_le_of_dvd hdvd hsub_ne
        have hlt : (Q₁ - Q₂).natDegree < H.natDegree :=
          lt_of_le_of_lt (Polynomial.natDegree_sub_le Q₁ Q₂) (max_lt h1 h2)
        omega
  -- Construct explicit Q_M for every M: for M > B.natDegree use tail_M(F) * H;
  -- for M ≤ B.natDegree use Bezout inverse modByMonic H_monic!
  let H_mon : Polynomial ℝ := Polynomial.C H.leadingCoeff⁻¹ * H
  have hH_mon : H_mon.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hH_ne)]
  have hH_mon_deg : H_mon.natDegree = H.natDegree := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hH_ne))]
  have hH_dvd_mon : ∀ P : Polynomial ℝ, H ∣ P ↔ H_mon ∣ P := fun P => by
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨Polynomial.C H.leadingCoeff * q, ?_⟩
      dsimp only [H_mon]
      have hlc : Polynomial.C H.leadingCoeff⁻¹ * Polynomial.C H.leadingCoeff = (1 : Polynomial ℝ) := by
        rw [← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hH_ne), map_one]
      linear_combination -H * q * hlc
    · rintro ⟨q, rfl⟩
      exact ⟨Polynomial.C H.leadingCoeff⁻¹ * q, by dsimp only [H_mon]; ring⟩
  have hex_all : ∀ M : ℕ, ∃ Q₀ : Polynomial ℝ,
      ((H.natDegree = 0 ∧ Q₀ = 0) ∨ Q₀.natDegree < H.natDegree) ∧
      H ∣ (Polynomial.X ^ M * Q₀ - B) := by
    intro M
    by_cases hHdeg0 : H.natDegree = 0
    · refine ⟨0, Or.inl ⟨hHdeg0, rfl⟩, ?_⟩
      have hH_unit : IsUnit H := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hHdeg0]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hH0)
      exact hH_unit.dvd
    · rcases hcop M with ⟨u, v, huv⟩
      let Q₀ : Polynomial ℝ := (u * B) %ₘ H_mon
      refine ⟨Q₀, Or.inr ?_, ?_⟩
      · by_cases hQ0 : Q₀ = 0
        · rw [hQ0, Polynomial.natDegree_zero]; omega
        · have hlt := Polynomial.degree_modByMonic_lt (u * B) hH_mon
          rw [Polynomial.degree_eq_natDegree hQ0, Polynomial.degree_eq_natDegree hH_mon.ne_zero, hH_mon_deg] at hlt
          exact_mod_cast hlt
      · have hmod : H_mon ∣ (u * B - Q₀) := by
          refine ⟨(u * B) /ₘ H_mon, ?_⟩
          have hdiv := Polynomial.modByMonic_add_div (u * B) H_mon
          dsimp only [Q₀]; linear_combination -hdiv
        have hmodH : H ∣ (u * B - Q₀) := (hH_dvd_mon _).mpr hmod
        have h1 : Polynomial.X ^ M * Q₀ - B =
            -(Polynomial.X ^ M * (u * B - Q₀)) - v * B * H := by
          linear_combination B * huv
        rw [h1]
        exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right hmodH _)) (dvd_mul_left H _)
  choose Q_canon hQ_canon_deg hQ_canon_dvd using hex_all
  -- Bound the finite set of small M ≤ B.natDegree
  let C_sm : ℝ :=
    (Finset.range (B.natDegree + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      (fun M => (∑ j ∈ Finset.range (H.natDegree + 1), |(Q_canon M).coeff j|) * η⁻¹ ^ M)
  have hC_sm_nn : 0 ≤ C_sm := by
    have h0 : 0 ≤ (∑ j ∈ Finset.range (H.natDegree + 1), |(Q_canon 0).coeff j|) * η⁻¹ ^ 0 :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    exact le_trans h0 (Finset.le_sup' (f := fun M =>
      (∑ j ∈ Finset.range (H.natDegree + 1), |(Q_canon M).coeff j|) * η⁻¹ ^ M)
      (Finset.mem_range.mpr (Nat.succ_pos _)))
  let C : ℝ := max C_hi C_sm
  refine ⟨C, le_trans hC_hi_nn (le_max_left _ _), fun M Q hQ_deg hQ_dvd j => ?_⟩
  by_cases hM : M ≤ B.natDegree
  · have hQ_eq : Q = Q_canon M := huniq_Q M Q (Q_canon M) hQ_deg (hQ_canon_deg M) hQ_dvd (hQ_canon_dvd M)
    rw [hQ_eq]
    by_cases hj : j ≤ H.natDegree
    · have hsum_ge : |(Q_canon M).coeff j| ≤ ∑ r ∈ Finset.range (H.natDegree + 1), |(Q_canon M).coeff r| :=
        Finset.single_le_sum (f := fun r => |(Q_canon M).coeff r|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.mpr (by omega))
      have hsup : (∑ r ∈ Finset.range (H.natDegree + 1), |(Q_canon M).coeff r|) * η⁻¹ ^ M ≤ C_sm :=
        Finset.le_sup' (f := fun m =>
          (∑ r ∈ Finset.range (H.natDegree + 1), |(Q_canon m).coeff r|) * η⁻¹ ^ m)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hM))
      have hle_C : (∑ r ∈ Finset.range (H.natDegree + 1), |(Q_canon M).coeff r|) * η⁻¹ ^ M ≤ C :=
        le_trans hsup (le_max_right _ _)
      calc |(Q_canon M).coeff j|
          ≤ ∑ r ∈ Finset.range (H.natDegree + 1), |(Q_canon M).coeff r| := hsum_ge
        _ = ((∑ r ∈ Finset.range (H.natDegree + 1), |(Q_canon M).coeff r|) * η⁻¹ ^ M) * η ^ M := by
            rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hη.ne', one_pow, mul_one]
        _ ≤ C * η ^ M := mul_le_mul_of_nonneg_right hle_C (by positivity)
    · have hj_zero : (Q_canon M).coeff j = 0 := by
        rcases hQ_canon_deg M with ⟨_, h0⟩ | hlt
        · rw [h0]; simp
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hj_zero, abs_zero]
      exact mul_nonneg (le_trans hC_hi_nn (le_max_left _ _)) (by positivity)
  · -- Large M > B.natDegree: Q equals the explicit tail_M(F) * H polynomial!
    push Not at hM
    let T_M : Polynomial ℝ := ∑ n ∈ Finset.range M, Polynomial.C (PowerSeries.coeff n F) * Polynomial.X ^ n
    have hT_coeff : ∀ n : ℕ, T_M.coeff n = if n < M then PowerSeries.coeff n F else 0 := by
      intro n
      simp only [T_M, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hn : n < M
      · rw [Finset.sum_eq_single n]
        · simp [hn]
        · intro b _ hbn; simp [Ne.symm hbn]
        · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
      · simp only [hn, ↓reduceIte]
        exact Finset.sum_eq_zero fun b hb => by
          have := Finset.mem_range.mp hb; simp [show n ≠ b by omega]
    let Q_M : Polynomial ℝ :=
      ∑ r ∈ Finset.range H.natDegree, Polynomial.C ((B - T_M * H).coeff (M + r)) * Polynomial.X ^ r
    have hQ_M_coeff : ∀ r : ℕ, Q_M.coeff r = if r < H.natDegree then (B - T_M * H).coeff (M + r) else 0 := by
      intro r
      simp only [Q_M, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hr : r < H.natDegree
      · rw [Finset.sum_eq_single r]
        · simp [hr]
        · intro b _ hbr; simp [Ne.symm hbr]
        · intro hnot; exact absurd (Finset.mem_range.mpr hr) hnot
      · simp only [hr, ↓reduceIte]
        exact Finset.sum_eq_zero fun b hb => by
          have := Finset.mem_range.mp hb; simp [show r ≠ b by omega]
    have hQ_M_deg : (H.natDegree = 0 ∧ Q_M = 0) ∨ Q_M.natDegree < H.natDegree := by
      by_cases hHdeg0 : H.natDegree = 0
      · left; exact ⟨hHdeg0, by simp [Q_M, hHdeg0]⟩
      · right
        have hle : Q_M.natDegree ≤ H.natDegree - 1 := by
          apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
          intro r hr; rw [hQ_M_coeff r]; simp [show ¬ (r < H.natDegree) by omega]
        omega
    have hX_Q_M : Polynomial.X ^ M * Q_M = B - T_M * H := by
      ext k
      rw [Polynomial.coeff_X_pow_mul']
      by_cases hk : M ≤ k
      · simp only [hk, ↓reduceIte, hQ_M_coeff (k - M)]
        by_cases hkr : k - M < H.natDegree
        · simp only [hkr, ↓reduceIte, show M + (k - M) = k by omega]
        · simp only [hkr, ↓reduceIte]
          have hB0 : B.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hTH0 : (T_M * H).coeff k = 0 := by
            rw [Polynomial.coeff_mul]
            exact Finset.sum_eq_zero fun x hx => by
              rw [Finset.mem_antidiagonal] at hx
              by_cases hx1 : x.1 < M
              · have hx2 : H.natDegree < x.2 := by omega
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt hx2, mul_zero]
              · rw [hT_coeff x.1]; simp [hx1]
          rw [Polynomial.coeff_sub, hB0, hTH0, sub_zero]
      · simp only [hk, ↓reduceIte]
        have hTH_eq : (T_M * H).coeff k = B.coeff k := by
          have h2 := congrArg (PowerSeries.coeff k) hFH
          rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at h2
          rw [Polynomial.coeff_mul, ← h2]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mem_antidiagonal] at hx
          rw [hT_coeff x.1, ite_eq_left (by omega), Polynomial.coeff_coe]
        rw [Polynomial.coeff_sub, hTH_eq, sub_self]
    have hQ_M_dvd : H ∣ (Polynomial.X ^ M * Q_M - B) := by
      refine ⟨-T_M, ?_⟩
      rw [hX_Q_M]; ring
    have hQ_eq : Q = Q_M := huniq_Q M Q Q_M hQ_deg hQ_M_deg hQ_dvd hQ_M_dvd
    rw [hQ_eq, hQ_M_coeff j]
    by_cases hj : j < H.natDegree
    · simp only [hj, ↓reduceIte]
      -- Express (B - T_M * H).coeff (M + j) = ∑_{a ≤ j} H.coeff a * coeff (M + j - a) F!
      have hcoeff_tail : (B - T_M * H).coeff (M + j) =
          ∑ a ∈ Finset.range (H.natDegree + 1),
            if a ≤ j then H.coeff a * PowerSeries.coeff (M + j - a) F else 0 := by
        have h2 := congrArg (PowerSeries.coeff (M + j)) hFH
        rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at h2
        rw [Polynomial.coeff_sub, ← h2, Polynomial.coeff_mul, ← Finset.sum_sub_distrib]
        -- For x ∈ antidiagonal (M + j): coeff x.1 F * H.coeff x.2 - T_M.coeff x.1 * H.coeff x.2
        -- vanishes for x.1 < M, and equals coeff x.1 F * H.coeff x.2 for x.1 ≥ M (i.e. x.2 ≤ j)!
        have hstep1 : ∑ x ∈ Finset.antidiagonal (M + j),
              (PowerSeries.coeff x.1 F * PowerSeries.coeff x.2 (H : PowerSeries ℝ) - T_M.coeff x.1 * H.coeff x.2) =
            ∑ x ∈ Finset.antidiagonal (M + j),
              if x.2 ≤ j then H.coeff x.2 * PowerSeries.coeff x.1 F else 0 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mem_antidiagonal] at hx
          rw [Polynomial.coeff_coe, hT_coeff x.1]
          by_cases hx1 : x.1 < M
          · have hnot : ¬ (x.2 ≤ j) := by omega
            simp [hx1, hnot]
          · have hle : x.2 ≤ j := by omega
            simp only [hx1, hle, ↓reduceIte, zero_mul, sub_zero, mul_comm]
        rw [hstep1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x₁ x₂ =>
          if x₂ ≤ j then H.coeff x₂ * PowerSeries.coeff x₁ F else 0)]
        have hsucc : (M + j).succ = M + j + 1 := rfl
        rw [hsucc]
        have hrefl : ∑ a ∈ Finset.range (M + j + 1),
              (if a ≤ j then H.coeff a * PowerSeries.coeff (M + j - a) F else 0) =
            ∑ x ∈ Finset.range (M + j + 1),
              (if M + j - x ≤ j then H.coeff (M + j - x) * PowerSeries.coeff x F else 0) := by
          rw [← Finset.sum_range_reflect (fun a => if a ≤ j then H.coeff a * PowerSeries.coeff (M + j - a) F else 0) (M + j + 1)]
          refine Finset.sum_congr rfl fun a ha => ?_
          have := Finset.mem_range.mp ha
          have h1 : M + j + 1 - 1 - a = M + j - a := by omega
          have h2' : M + j - (M + j - a) = a := by omega
          rw [h1, h2']
        rw [← hrefl]
        have hsub1 : Finset.range (j + 1) ⊆ Finset.range (M + j + 1) := Finset.range_mono (by omega)
        have hsub2 : Finset.range (j + 1) ⊆ Finset.range (H.natDegree + 1) := Finset.range_mono (by omega)
        have heq1 : ∑ a ∈ Finset.range (j + 1), (if a ≤ j then H.coeff a * PowerSeries.coeff (M + j - a) F else 0) =
            ∑ a ∈ Finset.range (M + j + 1), (if a ≤ j then H.coeff a * PowerSeries.coeff (M + j - a) F else 0) := by
          apply Finset.sum_subset hsub1
          intro a _ hnot; rw [Finset.mem_range] at hnot; simp [show ¬ (a ≤ j) by omega]
        have heq2 : ∑ a ∈ Finset.range (j + 1), (if a ≤ j then H.coeff a * PowerSeries.coeff (M + j - a) F else 0) =
            ∑ a ∈ Finset.range (H.natDegree + 1), (if a ≤ j then H.coeff a * PowerSeries.coeff (M + j - a) F else 0) := by
          apply Finset.sum_subset hsub2
          intro a _ hnot; rw [Finset.mem_range] at hnot; simp [show ¬ (a ≤ j) by omega]
        rw [← heq1, heq2]
      rw [hcoeff_tail]
      calc |∑ a ∈ Finset.range (H.natDegree + 1),
              if a ≤ j then H.coeff a * PowerSeries.coeff (M + j - a) F else 0|
          ≤ ∑ a ∈ Finset.range (H.natDegree + 1),
              |if a ≤ j then H.coeff a * PowerSeries.coeff (M + j - a) F else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ Finset.range (H.natDegree + 1), |H.coeff a| * (C₀ * max 1 (η ^ H.natDegree) * η ^ M) := by
            refine Finset.sum_le_sum fun a _ => ?_
            by_cases ha : a ≤ j
            · simp only [ha, ↓reduceIte, abs_mul]
              have hF := hF_bd (M + j - a)
              have hpow : η ^ (M + j - a) ≤ max 1 (η ^ H.natDegree) * η ^ M := by
                have hsplit : η ^ (M + j - a) = η ^ (j - a) * η ^ M := by
                  rw [← pow_add]; congr 1; omega
                rw [hsplit]
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                by_cases hη1 : η ≤ 1
                · exact le_trans (pow_le_one₀ hη.le hη1) (le_max_left _ _)
                · push Not at hη1
                  exact le_trans (pow_le_pow_right₀ hη1.le (by omega : j - a ≤ H.natDegree)) (le_max_right _ _)
              have hbd : |PowerSeries.coeff (M + j - a) F| ≤ C₀ * max 1 (η ^ H.natDegree) * η ^ M := by
                calc |PowerSeries.coeff (M + j - a) F| ≤ C₀ * η ^ (M + j - a) := hF
                  _ ≤ C₀ * (max 1 (η ^ H.natDegree) * η ^ M) := mul_le_mul_of_nonneg_left hpow hC₀
                  _ = C₀ * max 1 (η ^ H.natDegree) * η ^ M := by ring
              exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
            · simp only [ha, ↓reduceIte, abs_zero]
              have hmax_nn : 0 ≤ max 1 (η ^ H.natDegree) := le_trans zero_le_one (le_max_left _ _)
              positivity
        _ = C_hi * η ^ M := by rw [← Finset.sum_mul]; dsimp only [C_hi]; ring
        _ ≤ C * η ^ M := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · simp only [hj, ↓reduceIte, abs_zero]
      exact mul_nonneg (le_trans hC_hi_nn (le_max_left _ _)) (by positivity)

/-- Linearity bound for `modByMonic`: for fixed monic `H` and fixed degree bound `D_max`,
every polynomial `P` with `P.natDegree ≤ D_max` and `∀ j, |P.coeff j| ≤ B` has
`∀ j, |(P %ₘ H).coeff j| ≤ C * B`. -/
lemma poly_modByMonic_linear_bound (H : Polynomial ℝ) (hH : H.Monic) (D_max : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Polynomial ℝ) (B : ℝ), 0 ≤ B →
      P.natDegree ≤ D_max → (∀ j : ℕ, |P.coeff j| ≤ B) →
      ∀ j : ℕ, |(P %ₘ H).coeff j| ≤ C * B := by
  by_cases hH1 : H.natDegree = 0
  · have hHeq1 : H = 1 := by
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hH1
      have hlc : H.coeff 0 = 1 := by
        have h1 : H.leadingCoeff = 1 := hH
        rw [hC, Polynomial.leadingCoeff_C] at h1
        exact h1
      rw [hC, hlc, map_one]
    refine ⟨0, le_rfl, fun P B hB _ _ j => ?_⟩
    rw [hHeq1, Polynomial.modByMonic_one, Polynomial.coeff_zero, abs_zero, zero_mul]
  · have hH_deg_pos : 0 < H.degree := by
      rw [Polynomial.degree_eq_natDegree hH.ne_zero]; exact_mod_cast Nat.pos_of_ne_zero hH1
    let C : ℝ := ∑ k ∈ Finset.range (D_max + 1),
      ∑ r ∈ Finset.range (H.natDegree + 1), |((Polynomial.X ^ k : Polynomial ℝ) %ₘ H).coeff r|
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨C, hC_nn, fun P B hB hdeg hP j => ?_⟩
    have hP_eq : P = ∑ k ∈ Finset.range (D_max + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ k := by
      ext n
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hn : n ≤ D_max
      · rw [Finset.sum_eq_single n]
        · simp
        · intro b _ hbn; simp [Ne.symm hbn]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        symm
        exact Finset.sum_eq_zero fun b hb => by
          have := Finset.mem_range.mp hb; simp [show n ≠ b by omega]
    have hmod_sum : P %ₘ H =
        ∑ k ∈ Finset.range (D_max + 1), Polynomial.C (P.coeff k) * ((Polynomial.X ^ k : Polynomial ℝ) %ₘ H) := by
      have hlin : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℝ),
          (∑ k ∈ s, f k) %ₘ H = ∑ k ∈ s, (f k %ₘ H) := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => simp [Polynomial.zero_modByMonic]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Polynomial.add_modByMonic, ih, Finset.sum_insert ha]
      conv_lhs => rw [hP_eq]
      rw [hlin]
      refine Finset.sum_congr rfl fun k _ => ?_
      -- Show (C c * Q) %ₘ H = C c * (Q %ₘ H)
      have hC_mod : ∀ (c : ℝ) (Q : Polynomial ℝ),
          (Polynomial.C c * Q) %ₘ H = Polynomial.C c * (Q %ₘ H) := by
        intro c Q
        by_cases hc : c = 0
        · simp [hc, Polynomial.zero_modByMonic]
        · have hdiv := Polynomial.modByMonic_add_div Q H
          have hsub : (Polynomial.C c * Q) %ₘ H - Polynomial.C c * (Q %ₘ H) =
              H * (Polynomial.C c * (Q /ₘ H) - (Polynomial.C c * Q) /ₘ H) := by
            have hdiv2 := Polynomial.modByMonic_add_div (Polynomial.C c * Q) H
            linear_combination hdiv2 - Polynomial.C c * hdiv
          have hdeg_lt : ((Polynomial.C c * Q) %ₘ H - Polynomial.C c * (Q %ₘ H)).degree < H.degree := by
            apply lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
            rw [Polynomial.degree_C_mul hc]
            exact max_lt (Polynomial.degree_modByMonic_lt _ hH) (Polynomial.degree_modByMonic_lt _ hH)
          by_contra hne
          have hsub_ne : (Polynomial.C c * Q) %ₘ H - Polynomial.C c * (Q %ₘ H) ≠ 0 := sub_ne_zero.mpr hne
          have hq_ne : Polynomial.C c * (Q /ₘ H) - (Polynomial.C c * Q) /ₘ H ≠ 0 := fun hq0 => by
            rw [hq0, mul_zero] at hsub; exact hsub_ne hsub
          have hdeg_ge : H.degree ≤ ((Polynomial.C c * Q) %ₘ H - Polynomial.C c * (Q %ₘ H)).degree := by
            rw [hsub, Polynomial.degree_mul]
            exact le_add_of_nonneg_right (Polynomial.zero_le_degree_iff.mpr hq_ne)
          exact not_lt_of_ge hdeg_ge hdeg_lt
      exact hC_mod (P.coeff k) (Polynomial.X ^ k)
    by_cases hj : j ≤ H.natDegree
    · rw [hmod_sum, Polynomial.finsetSum_coeff]
      calc |∑ k ∈ Finset.range (D_max + 1), (Polynomial.C (P.coeff k) * ((Polynomial.X ^ k : Polynomial ℝ) %ₘ H)).coeff j|
          ≤ ∑ k ∈ Finset.range (D_max + 1), |P.coeff k * ((Polynomial.X ^ k : Polynomial ℝ) %ₘ H).coeff j| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
            rw [Polynomial.coeff_C_mul]
        _ ≤ ∑ k ∈ Finset.range (D_max + 1),
              (∑ r ∈ Finset.range (H.natDegree + 1), |((Polynomial.X ^ k : Polynomial ℝ) %ₘ H).coeff r|) * B := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, mul_comm]
            have hle_sum : |((Polynomial.X ^ k : Polynomial ℝ) %ₘ H).coeff j| ≤
                ∑ r ∈ Finset.range (H.natDegree + 1), |((Polynomial.X ^ k : Polynomial ℝ) %ₘ H).coeff r| :=
              Finset.single_le_sum (f := fun r => |((Polynomial.X ^ k : Polynomial ℝ) %ₘ H).coeff r|)
                (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
            exact mul_le_mul hle_sum (hP k) (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        _ = C * B := by rw [← Finset.sum_mul]
    · have hj0 : (P %ₘ H).coeff j = 0 := by
        by_cases h0 : P %ₘ H = 0
        · rw [h0, Polynomial.coeff_zero]
        · have hlt := Polynomial.degree_modByMonic_lt P hH
          rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hH.ne_zero] at hlt
          have hnat : (P %ₘ H).natDegree < H.natDegree := by exact_mod_cast hlt
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hj0, abs_zero]
      exact mul_nonneg hC_nn hB

/-- Coefficient norm bound for polynomial multiplication by a fixed polynomial `A`:
`|((A * P).coeff j)| ≤ (∑ k ∈ range (A.natDegree + 1), |A.coeff k|) * B`. -/
lemma poly_mul_const_norm_bound (A P : Polynomial ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hP : ∀ j : ℕ, |P.coeff j| ≤ B) (j : ℕ) :
    |(A * P).coeff j| ≤ (∑ k ∈ Finset.range (A.natDegree + 1), |A.coeff k|) * B := by
  rw [Polynomial.coeff_mul]
  calc |∑ x ∈ Finset.antidiagonal j, A.coeff x.1 * P.coeff x.2|
      ≤ ∑ x ∈ Finset.antidiagonal j, |A.coeff x.1| * |P.coeff x.2| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => by rw [abs_mul])
    _ ≤ ∑ x ∈ Finset.antidiagonal j, (if x.1 ≤ A.natDegree then |A.coeff x.1| * B else 0) := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : x.1 ≤ A.natDegree
        · simp only [hx, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (hP x.2) (abs_nonneg _)
        · simp only [hx, ↓reduceIte]
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), abs_zero, zero_mul]
    _ ≤ ∑ k ∈ Finset.range (A.natDegree + 1), |A.coeff k| * B := by
        rw [← Finset.sum_filter]
        have hsub : ((Finset.antidiagonal j).filter (fun x : ℕ × ℕ => x.1 ≤ A.natDegree)).image Prod.fst ⊆
            Finset.range (A.natDegree + 1) := by
          intro k hk; rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
          rw [Finset.mem_filter] at hx; exact Finset.mem_range.mpr (by omega)
        have hinj : Set.InjOn Prod.fst
            (((Finset.antidiagonal j).filter (fun x : ℕ × ℕ => x.1 ≤ A.natDegree)) : Set (ℕ × ℕ)) := by
          intro x₁ hx₁ x₂ hx₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hx₁ hx₂
          exact Prod.ext heq (by omega)
        rw [← Finset.sum_image (f := fun k => |A.coeff k| * B) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (abs_nonneg _) hB
    _ = (∑ k ∈ Finset.range (A.natDegree + 1), |A.coeff k|) * B := by rw [← Finset.sum_mul]

/-- CRT linear norm bound: if `H₁, H₂ ∈ ℝ[X]` are nonzero coprime polynomials, then there exists
`C ≥ 0` (independent of `Q`) such that if `Q` has `deg Q < deg (H₁ * H₂)` (or `Q = 0`) and
its remainders `R₁, R₂` modulo `H₁, H₂` (with `deg Rᵢ < deg Hᵢ` or `Rᵢ = 0`) satisfy
`∀ j, |R₁.coeff j| ≤ B` and `∀ j, |R₂.coeff j| ≤ B`, then `∀ j, |Q.coeff j| ≤ C * B`. -/
lemma crt_mod_norm_bound (H₁ H₂ : Polynomial ℝ) (hH₁ : H₁ ≠ 0) (hH₂ : H₂ ≠ 0)
    (hcop : IsCoprime H₁ H₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q R₁ R₂ : Polynomial ℝ) (B : ℝ), 0 ≤ B →
      (((H₁ * H₂).natDegree = 0 ∧ Q = 0) ∨ Q.natDegree < (H₁ * H₂).natDegree) →
      H₁ ∣ (Q - R₁) → H₂ ∣ (Q - R₂) →
      ((H₁.natDegree = 0 ∧ R₁ = 0) ∨ R₁.natDegree < H₁.natDegree) →
      ((H₂.natDegree = 0 ∧ R₂ = 0) ∨ R₂.natDegree < H₂.natDegree) →
      (∀ j : ℕ, |R₁.coeff j| ≤ B) → (∀ j : ℕ, |R₂.coeff j| ≤ B) →
      ∀ j : ℕ, |Q.coeff j| ≤ C * B := by
  rcases hcop with ⟨u₁, u₂, hu⟩
  let H : Polynomial ℝ := H₁ * H₂
  have hH_ne : H ≠ 0 := mul_ne_zero hH₁ hH₂
  let H_mon : Polynomial ℝ := Polynomial.C H.leadingCoeff⁻¹ * H
  have hH_mon : H_mon.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hH_ne)]
  have hH_mon_deg : H_mon.natDegree = H.natDegree := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hH_ne))]
  let D_max : ℕ := max ((u₁ * H₁).natDegree + H₂.natDegree) ((u₂ * H₂).natDegree + H₁.natDegree)
  rcases poly_modByMonic_linear_bound H_mon hH_mon D_max with ⟨C_mod, hC_mod_nn, hmod_bd⟩
  let A₁ : ℝ := ∑ k ∈ Finset.range ((u₁ * H₁).natDegree + 1), |(u₁ * H₁).coeff k|
  let A₂ : ℝ := ∑ k ∈ Finset.range ((u₂ * H₂).natDegree + 1), |(u₂ * H₂).coeff k|
  have hA₁_nn : 0 ≤ A₁ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA₂_nn : 0 ≤ A₂ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C_mod * (A₁ + A₂), mul_nonneg hC_mod_nn (add_nonneg hA₁_nn hA₂_nn),
    fun Q R₁ R₂ B hB hQdeg hd1 hd2 hR1deg hR2deg hR1 hR2 j => ?_⟩
  let P : Polynomial ℝ := (u₁ * H₁) * R₂ + (u₂ * H₂) * R₁
  -- Show H ∣ (Q - P), so Q = P %ₘ H_mon!
  have hH1_dvd : H₁ ∣ (Q - P) := by
    have h1 : Q - P = (Q - R₁) + (u₁ * H₁) * (R₁ - R₂) := by linear_combination -R₁ * hu
    rw [h1]; exact dvd_add hd1 (dvd_mul_of_dvd_left (dvd_mul_left H₁ u₁) _)
  have hH2_dvd : H₂ ∣ (Q - P) := by
    have h1 : Q - P = (Q - R₂) + (u₂ * H₂) * (R₂ - R₁) := by linear_combination -R₂ * hu
    rw [h1]; exact dvd_add hd2 (dvd_mul_of_dvd_left (dvd_mul_left H₂ u₂) _)
  have hH_dvd : H ∣ (Q - P) := by
    rcases hH1_dvd with ⟨q₁, hq₁⟩
    rcases hH2_dvd with ⟨q₂, hq₂⟩
    refine ⟨u₂ * q₁ + u₁ * q₂, ?_⟩
    dsimp only [H]
    linear_combination -(Q - P) * hu + u₂ * H₂ * hq₁ + u₁ * H₁ * hq₂
  have hQ_eq : Q = P %ₘ H_mon := by
    have hH_dvd_mon : H_mon ∣ (Q - P %ₘ H_mon) := by
      have hPmod : H_mon ∣ (P - P %ₘ H_mon) := ⟨P /ₘ H_mon, by linear_combination -Polynomial.modByMonic_add_div P H_mon⟩
      have hQP : H_mon ∣ (Q - P) := by
        rcases hH_dvd with ⟨q, hq⟩
        refine ⟨Polynomial.C H.leadingCoeff * q, ?_⟩
        dsimp only [H_mon]
        have hlc : Polynomial.C H.leadingCoeff⁻¹ * Polynomial.C H.leadingCoeff = (1 : Polynomial ℝ) := by
          rw [← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hH_ne), map_one]
        rw [hq]; linear_combination -H * q * hlc
      have hadd : Q - P %ₘ H_mon = (Q - P) + (P - P %ₘ H_mon) := by ring
      rw [hadd]; exact dvd_add hQP hPmod
    rcases hQdeg with ⟨hH0, rfl⟩ | hQlt
    · have hH_mon1 : H_mon = 1 := by
        have hC := Polynomial.eq_C_of_natDegree_eq_zero (by rw [hH_mon_deg]; exact hH0)
        have hlc : H_mon.coeff 0 = 1 := by
          have h1 : H_mon.leadingCoeff = 1 := hH_mon
          rw [hC, Polynomial.leadingCoeff_C] at h1; exact h1
        rw [hC, hlc, map_one]
      rw [hH_mon1, Polynomial.modByMonic_one]
    · by_contra hne
      have hsub_ne : Q - P %ₘ H_mon ≠ 0 := sub_ne_zero.mpr hne
      have hle := Polynomial.natDegree_le_of_dvd hH_dvd_mon hsub_ne
      have hmod_lt : (P %ₘ H_mon).natDegree < H.natDegree := by
        by_cases h0 : P %ₘ H_mon = 0
        · rw [h0, Polynomial.natDegree_zero]
          exact Nat.lt_of_le_of_lt (Nat.zero_le _) hQlt
        · have hlt := Polynomial.degree_modByMonic_lt P hH_mon
          rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hH_mon.ne_zero, hH_mon_deg] at hlt
          exact_mod_cast hlt
      have hlt : (Q - P %ₘ H_mon).natDegree < H_mon.natDegree := by
        rw [hH_mon_deg]
        exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hQlt hmod_lt)
      omega
  have hP_deg : P.natDegree ≤ D_max := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_mul_le) (le_trans (Nat.add_le_add_left ?_ _) (le_max_left _ _))
      rcases hR2deg with ⟨_, rfl⟩ | hlt
      · simp
      · omega
    · refine le_trans (Polynomial.natDegree_mul_le) (le_trans (Nat.add_le_add_left ?_ _) (le_max_right _ _))
      rcases hR1deg with ⟨_, rfl⟩ | hlt
      · simp
      · omega
  have hP_bd : ∀ k : ℕ, |P.coeff k| ≤ (A₁ + A₂) * B := fun k => by
    dsimp only [P]
    rw [Polynomial.coeff_add]
    have h1 := poly_mul_const_norm_bound (u₁ * H₁) R₂ B hB hR2 k
    have h2 := poly_mul_const_norm_bound (u₂ * H₂) R₁ B hB hR1 k
    calc |((u₁ * H₁) * R₂).coeff k + ((u₂ * H₂) * R₁).coeff k|
        ≤ |((u₁ * H₁) * R₂).coeff k| + |((u₂ * H₂) * R₁).coeff k| := abs_add_le _ _
      _ ≤ A₁ * B + A₂ * B := add_le_add h1 h2
      _ = (A₁ + A₂) * B := by ring
  rw [hQ_eq]
  have hres := hmod_bd P ((A₁ + A₂) * B) (mul_nonneg (add_nonneg hA₁_nn hA₂_nn) hB) hP_deg hP_bd j
  linarith only [hres]

/-- Bézout strictly proper remainder decomposition over any field `F`:
for coprime `V, H ∈ F[X]` with `1 ≤ V.natDegree` and `H ≠ 0`, any `P ∈ F[X]` with
`(H.natDegree = 0 ∧ P = 0) ∨ P.natDegree < H.natDegree` admits UNIQUE `W, Q ∈ F[X]` with
`W = 0 ∨ W.natDegree < V.natDegree`, `(H.natDegree = 0 ∧ Q = 0) ∨ Q.natDegree < H.natDegree`,
and `P = W * H + V * Q`. -/
lemma bezout_div_exists_unique {F : Type*} [Field F] (V H : Polynomial F)
    (hV : 1 ≤ V.natDegree) (hH : H ≠ 0) (hcop : IsCoprime V H)
    (P : Polynomial F) (hP : (H.natDegree = 0 ∧ P = 0) ∨ P.natDegree < H.natDegree) :
    ∃! WQ : Polynomial F × Polynomial F,
      (WQ.1 = 0 ∨ WQ.1.natDegree < V.natDegree) ∧
      ((H.natDegree = 0 ∧ WQ.2 = 0) ∨ WQ.2.natDegree < H.natDegree) ∧
      P = WQ.1 * H + V * WQ.2 := by
  have hV_ne : V ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hV; omega
  let V_mon : Polynomial F := Polynomial.C V.leadingCoeff⁻¹ * V
  have hV_mon : V_mon.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hV_ne)]
  have hV_mon_deg : V_mon.natDegree = V.natDegree := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hV_ne))]
  rcases hcop with ⟨u, v, huv⟩
  -- v * H ≡ 1 (mod V), so W := (v * P) %ₘ V_mon satisfies V ∣ (P - W * H)!
  let W₀ : Polynomial F := (v * P) %ₘ V_mon
  have hW₀_deg : W₀ = 0 ∨ W₀.natDegree < V.natDegree := by
    by_cases h0 : W₀ = 0
    · exact Or.inl h0
    · right
      have hlt := Polynomial.degree_modByMonic_lt (v * P) hV_mon
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hV_mon.ne_zero, hV_mon_deg] at hlt
      exact_mod_cast hlt
  have hVdvd : V ∣ (P - W₀ * H) := by
    have hVmon_dvd : V_mon ∣ (v * P - W₀) :=
      ⟨(v * P) /ₘ V_mon, by dsimp only [W₀]; linear_combination -Polynomial.modByMonic_add_div (v * P) V_mon⟩
    have hV_dvd1 : V ∣ (v * P - W₀) := by
      rcases hVmon_dvd with ⟨q, hq⟩
      exact ⟨Polynomial.C V.leadingCoeff⁻¹ * q, by dsimp only [V_mon] at hq; linear_combination hq⟩
    have h1 : P - W₀ * H = (v * P - W₀) * H + u * P * V := by linear_combination -P * huv
    rw [h1]; exact dvd_add (dvd_mul_of_dvd_left hV_dvd1 H) (dvd_mul_left V _)
  rcases hVdvd with ⟨Q₀, hQ₀_eq⟩
  have hP_eq : P = W₀ * H + V * Q₀ := by linear_combination hQ₀_eq
  have hQ₀_deg : (H.natDegree = 0 ∧ Q₀ = 0) ∨ Q₀.natDegree < H.natDegree := by
    by_cases hH0 : H.natDegree = 0
    · left; refine ⟨hH0, ?_⟩
      rcases hP with ⟨_, rfl⟩ | hlt
      · -- P = 0 ⇒ W₀ = 0 ⇒ V * Q₀ = 0 ⇒ Q₀ = 0
        have hW0 : W₀ = 0 := by simp [W₀, Polynomial.zero_modByMonic]
        rw [hW0, zero_mul, zero_add] at hP_eq
        exact (mul_eq_zero.mp hP_eq.symm).resolve_left hV_ne
      · omega
    · right
      by_cases hQ0 : Q₀ = 0
      · rw [hQ0, Polynomial.natDegree_zero]; omega
      · have hVQ : (V * Q₀).natDegree = V.natDegree + Q₀.natDegree := Polynomial.natDegree_mul hV_ne hQ0
        have hlt_lhs : (P - W₀ * H).natDegree < V.natDegree + H.natDegree := by
          apply lt_of_le_of_lt (Polynomial.natDegree_sub_le P (W₀ * H))
          apply max_lt
          · rcases hP with ⟨hH0', _⟩ | hPlt
            · exact absurd hH0' hH0
            · omega
          · by_cases hW0 : W₀ = 0
            · rw [hW0, zero_mul, Polynomial.natDegree_zero]; omega
            · rw [Polynomial.natDegree_mul hW0 hH]
              rcases hW₀_deg with h0 | hWlt
              · exact absurd h0 hW0
              · omega
        rw [hQ₀_eq, hVQ] at hlt_lhs
        omega
  refine ⟨⟨W₀, Q₀⟩, ⟨hW₀_deg, hQ₀_deg, hP_eq⟩, ?_⟩
  rintro ⟨W₁, Q₁⟩ ⟨hW1, hQ1, hP1⟩
  have hdiff : (W₁ - W₀) * H = V * (Q₀ - Q₁) := by linear_combination hP_eq - hP1
  have hVdvdW : V ∣ (W₁ - W₀) := ⟨u * (W₁ - W₀) + v * (Q₀ - Q₁), by
    linear_combination -(W₁ - W₀) * huv + v * hdiff⟩
  have hW_eq : W₁ = W₀ := by
    by_contra hne
    have hsub_ne : W₁ - W₀ ≠ 0 := sub_ne_zero.mpr hne
    have hle := Polynomial.natDegree_le_of_dvd hVdvdW hsub_ne
    have hlt : (W₁ - W₀).natDegree < V.natDegree := by
      apply lt_of_le_of_lt (Polynomial.natDegree_sub_le W₁ W₀)
      apply max_lt
      · rcases hW1 with rfl | h; · rw [Polynomial.natDegree_zero]; omega
        · exact h
      · rcases hW₀_deg with h0 | h; · rw [h0, Polynomial.natDegree_zero]; omega
        · exact h
    omega
  subst hW_eq
  have hVQ0 : V * (Q₀ - Q₁) = 0 := by linear_combination -hdiff
  have hQ_eq : Q₁ = Q₀ := (sub_eq_zero.mp ((mul_eq_zero.mp hVQ0).resolve_left hV_ne)).symm
  exact Prod.ext rfl hQ_eq

/-- Real Bézout linear norm bound: for fixed coprime `V, H ∈ ℝ[X]` with `1 ≤ V.natDegree` and
`H ≠ 0`, there exists `C ≥ 0` such that the unique `(W, Q)` solving `P = W * H + V * Q`
(`deg W < deg V`, `deg Q < deg H`) satisfies `|W.coeff j|, |Q.coeff j| ≤ C * B` whenever
`∀ j, |P.coeff j| ≤ B`. -/
lemma bezout_div_norm_bound (V H : Polynomial ℝ) (hV : 1 ≤ V.natDegree) (hH : H ≠ 0)
    (hcop : IsCoprime V H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P W Q : Polynomial ℝ) (B : ℝ), 0 ≤ B →
      ((H.natDegree = 0 ∧ P = 0) ∨ P.natDegree < H.natDegree) →
      (W = 0 ∨ W.natDegree < V.natDegree) →
      ((H.natDegree = 0 ∧ Q = 0) ∨ Q.natDegree < H.natDegree) →
      P = W * H + V * Q →
      (∀ j : ℕ, |P.coeff j| ≤ B) →
      (∀ j : ℕ, |W.coeff j| ≤ C * B) ∧ (∀ j : ℕ, |Q.coeff j| ≤ C * B) := by
  have hV_ne : V ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hV; omega
  rcases hcop with ⟨u, v, huv⟩
  let V_mon : Polynomial ℝ := Polynomial.C V.leadingCoeff⁻¹ * V
  have hV_mon : V_mon.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hV_ne)]
  have hV_mon_deg : V_mon.natDegree = V.natDegree := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hV_ne))]
  let H_mon : Polynomial ℝ := Polynomial.C H.leadingCoeff⁻¹ * H
  have hH_mon : H_mon.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hH)]
  have hH_mon_deg : H_mon.natDegree = H.natDegree := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hH))]
  rcases poly_modByMonic_linear_bound V_mon hV_mon (v.natDegree + H.natDegree) with ⟨C_V, hC_V_nn, hV_bd⟩
  rcases poly_modByMonic_linear_bound H_mon hH_mon (u.natDegree + H.natDegree) with ⟨C_H, hC_H_nn, hH_bd⟩
  let Av : ℝ := ∑ k ∈ Finset.range (v.natDegree + 1), |v.coeff k|
  let Au : ℝ := ∑ k ∈ Finset.range (u.natDegree + 1), |u.coeff k|
  have hAv_nn : 0 ≤ Av := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hAu_nn : 0 ≤ Au := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let C : ℝ := max (C_V * Av) (C_H * Au)
  refine ⟨C, le_trans (mul_nonneg hC_V_nn hAv_nn) (le_max_left _ _),
    fun P W Q B hB hPdeg hWdeg hQdeg hPWQ hP => ?_⟩
  -- Since P = W * H + V * Q and u * V + v * H = 1:
  -- W = (v * P) %ₘ V_mon and Q = (u * P) %ₘ H_mon!
  have hW_eq : W = (v * P) %ₘ V_mon := by
    have hVmon_dvd : V_mon ∣ (W - (v * P) %ₘ V_mon) := by
      have h1 : W - v * P = (u * W - v * Q) * V := by linear_combination -W * huv - v * hPWQ
      have hV_dvd1 : V_mon ∣ (W - v * P) := by
        refine ⟨Polynomial.C V.leadingCoeff * (u * W - v * Q), ?_⟩
        rw [h1]; dsimp only [V_mon]
        have hlc : Polynomial.C V.leadingCoeff⁻¹ * Polynomial.C V.leadingCoeff = (1 : Polynomial ℝ) := by
          rw [← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hV_ne), map_one]
        linear_combination -(u * W - v * Q) * V * hlc
      have h2 : V_mon ∣ (v * P - (v * P) %ₘ V_mon) :=
        ⟨(v * P) /ₘ V_mon, by linear_combination -Polynomial.modByMonic_add_div (v * P) V_mon⟩
      have h3 : W - (v * P) %ₘ V_mon = (W - v * P) + (v * P - (v * P) %ₘ V_mon) := by ring
      rw [h3]; exact dvd_add hV_dvd1 h2
    by_contra hne
    have hsub_ne : W - (v * P) %ₘ V_mon ≠ 0 := sub_ne_zero.mpr hne
    have hle := Polynomial.natDegree_le_of_dvd hVmon_dvd hsub_ne
    have hmod_lt : ((v * P) %ₘ V_mon).natDegree < V.natDegree := by
      by_cases h0 : (v * P) %ₘ V_mon = 0
      · rw [h0, Polynomial.natDegree_zero]; omega
      · have hlt := Polynomial.degree_modByMonic_lt (v * P) hV_mon
        rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hV_mon.ne_zero, hV_mon_deg] at hlt
        exact_mod_cast hlt
    have hWlt : W.natDegree < V.natDegree := by
      rcases hWdeg with rfl | h
      · rw [Polynomial.natDegree_zero]; omega
      · exact h
    have hlt : (W - (v * P) %ₘ V_mon).natDegree < V_mon.natDegree := by
      rw [hV_mon_deg]; exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hWlt hmod_lt)
    omega
  have hQ_eq : Q = (u * P) %ₘ H_mon := by
    rcases hQdeg with ⟨hH0, rfl⟩ | hQlt
    · have hH_mon1 : H_mon = 1 := by
        have hC := Polynomial.eq_C_of_natDegree_eq_zero (by rw [hH_mon_deg]; exact hH0)
        have hlc : H_mon.coeff 0 = 1 := by
          have h1 : H_mon.leadingCoeff = 1 := hH_mon
          rw [hC, Polynomial.leadingCoeff_C] at h1; exact h1
        rw [hC, hlc, map_one]
      rw [hH_mon1, Polynomial.modByMonic_one]
    · have hHmon_dvd : H_mon ∣ (Q - (u * P) %ₘ H_mon) := by
        have h1 : Q - u * P = (v * Q - u * W) * H := by linear_combination -Q * huv - u * hPWQ
        have hH_dvd1 : H_mon ∣ (Q - u * P) := by
          refine ⟨Polynomial.C H.leadingCoeff * (v * Q - u * W), ?_⟩
          rw [h1]; dsimp only [H_mon]
          have hlc : Polynomial.C H.leadingCoeff⁻¹ * Polynomial.C H.leadingCoeff = (1 : Polynomial ℝ) := by
            rw [← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hH), map_one]
          linear_combination -(v * Q - u * W) * H * hlc
        have h2 : H_mon ∣ (u * P - (u * P) %ₘ H_mon) :=
          ⟨(u * P) /ₘ H_mon, by linear_combination -Polynomial.modByMonic_add_div (u * P) H_mon⟩
        have h3 : Q - (u * P) %ₘ H_mon = (Q - u * P) + (u * P - (u * P) %ₘ H_mon) := by ring
        rw [h3]; exact dvd_add hH_dvd1 h2
      by_contra hne
      have hsub_ne : Q - (u * P) %ₘ H_mon ≠ 0 := sub_ne_zero.mpr hne
      have hle := Polynomial.natDegree_le_of_dvd hHmon_dvd hsub_ne
      have hmod_lt : ((u * P) %ₘ H_mon).natDegree < H.natDegree := by
        by_cases h0 : (u * P) %ₘ H_mon = 0
        · rw [h0, Polynomial.natDegree_zero]; omega
        · have hlt := Polynomial.degree_modByMonic_lt (u * P) hH_mon
          rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hH_mon.ne_zero, hH_mon_deg] at hlt
          exact_mod_cast hlt
      have hlt : (Q - (u * P) %ₘ H_mon).natDegree < H_mon.natDegree := by
        rw [hH_mon_deg]; exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hQlt hmod_lt)
      omega
  have hP_deg_le : P.natDegree ≤ H.natDegree := by
    rcases hPdeg with ⟨_, rfl⟩ | hlt
    · simp
    · omega
  constructor
  · intro j
    rw [hW_eq]
    have hvP_deg : (v * P).natDegree ≤ v.natDegree + H.natDegree :=
      le_trans Polynomial.natDegree_mul_le (Nat.add_le_add_left hP_deg_le _)
    have h1 := hV_bd (v * P) (Av * B) (mul_nonneg hAv_nn hB) hvP_deg
      (fun k => poly_mul_const_norm_bound v P B hB hP k) j
    have h2 : C_V * (Av * B) = (C_V * Av) * B := by ring
    exact le_trans h1 (by rw [h2]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
  · intro j
    rw [hQ_eq]
    have huP_deg : (u * P).natDegree ≤ u.natDegree + H.natDegree :=
      le_trans Polynomial.natDegree_mul_le (Nat.add_le_add_left hP_deg_le _)
    have h1 := hH_bd (u * P) (Au * B) (mul_nonneg hAu_nn hB) huP_deg
      (fun k => poly_mul_const_norm_bound u P B hB hP k) j
    have h2 : C_H * (Au * B) = (C_H * Au) * B := by ring
    exact le_trans h1 (by rw [h2]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hB)

/-- Exact Poincaré positive-remainder polynomial `W_pos(t) = (V(1/ρD) - V(t)) / (V(1/ρD)(1 - ρD t))`:
satisfies `(1 - ρD * X) * W_pos + C (V(1/ρD))⁻¹ * V = 1`, `deg W_pos < deg V`, and
every coefficient `W_pos.coeff j` (`0 ≤ j < V.natDegree`) is strictly positive. -/
lemma poincare_pos_remainder (V : Polynomial ℝ) (hV_deg : 1 ≤ V.natDegree)
    (hV_pos : ∀ j : ℕ, j ≤ V.natDegree → 0 < V.coeff j) (ρD : ℝ) (hρD : 0 < ρD) :
    ∃ W_pos : Polynomial ℝ,
      (∀ j : ℕ, j < V.natDegree → 0 < W_pos.coeff j) ∧
      (∀ j : ℕ, V.natDegree ≤ j → W_pos.coeff j = 0) ∧
      0 < V.eval (1 / ρD) ∧
      (1 - Polynomial.C ρD * Polynomial.X) * W_pos + Polynomial.C (V.eval (1 / ρD))⁻¹ * V = 1 := by
  let t₀ : ℝ := 1 / ρD
  have ht₀_pos : 0 < t₀ := one_div_pos.mpr hρD
  have hVt₀_pos : 0 < V.eval t₀ := by
    rw [Polynomial.eval_eq_sum_range]
    have h0 : 0 < V.coeff 0 * t₀ ^ 0 := by simpa using hV_pos 0 (Nat.zero_le _)
    exact lt_of_lt_of_le h0 (Finset.single_le_sum
      (fun j hj => mul_nonneg (hV_pos j (by rw [Finset.mem_range] at hj; omega)).le (by positivity))
      (Finset.mem_range.mpr (Nat.succ_pos _)))
  let W_raw : Polynomial ℝ :=
    ∑ j ∈ Finset.range V.natDegree,
      Polynomial.C (∑ r ∈ Finset.Icc (j + 1) V.natDegree, V.coeff r * t₀ ^ (r - j)) * Polynomial.X ^ j
  let W_pos : Polynomial ℝ := Polynomial.C (V.eval t₀)⁻¹ * W_raw
  have hW_raw_coeff : ∀ j : ℕ, W_raw.coeff j =
      if j < V.natDegree then ∑ r ∈ Finset.Icc (j + 1) V.natDegree, V.coeff r * t₀ ^ (r - j) else 0 := by
    intro j
    simp only [W_raw, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hj : j < V.natDegree
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro b _ hbj; simp [Ne.symm hbj]
      · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
    · simp only [hj, ↓reduceIte]
      exact Finset.sum_eq_zero fun b hb => by
        have := Finset.mem_range.mp hb; simp [show j ≠ b by omega]
  refine ⟨W_pos, ?_, ?_, hVt₀_pos, ?_⟩
  · intro j hj
    dsimp only [W_pos]
    rw [Polynomial.coeff_C_mul, hW_raw_coeff j, ite_eq_left hj]
    apply mul_pos (inv_pos.mpr hVt₀_pos)
    have htop : 0 < V.coeff V.natDegree * t₀ ^ (V.natDegree - j) :=
      mul_pos (hV_pos V.natDegree le_rfl) (pow_pos ht₀_pos _)
    exact lt_of_lt_of_le htop (Finset.single_le_sum (f := fun r => V.coeff r * t₀ ^ (r - j))
      (fun r hr => mul_nonneg (hV_pos r (Finset.mem_Icc.mp hr).2).le (pow_nonneg ht₀_pos.le _))
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
  · intro j hj
    dsimp only [W_pos]
    rw [Polynomial.coeff_C_mul, hW_raw_coeff j, ite_eq_right (by omega), mul_zero]
  · -- Show (1 - C ρD * X) * W_raw + V = C (V.eval t₀), then multiply by C (V.eval t₀)⁻¹
    have hraw_eq : (1 - Polynomial.C ρD * Polynomial.X) * W_raw + V = Polynomial.C (V.eval t₀) := by
      ext k
      rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_C]
      cases k with
      | zero =>
        simp only [Polynomial.coeff_X_mul_zero, mul_zero, sub_zero, ↓reduceIte]
        rw [hW_raw_coeff 0, ite_eq_left (by omega)]
        rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ']
        simp only [pow_zero, mul_one, Nat.sub_zero]
        have hsum_eq : ∑ r ∈ Finset.Icc 1 V.natDegree, V.coeff r * t₀ ^ r =
            ∑ x ∈ Finset.range V.natDegree, V.coeff (x + 1) * t₀ ^ (x + 1) := by
          refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
          · intro r hr; rw [Finset.mem_Icc] at hr; exact Finset.mem_range.mpr (by omega)
          · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Icc] at hr₁ hr₂; omega
          · intro x hx; rw [Finset.mem_range] at hx
            exact ⟨x + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro r hr; rw [Finset.mem_Icc] at hr; rw [show r - 1 + 1 = r by omega]
        rw [hsum_eq]
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Polynomial.coeff_X_mul]
        rw [hW_raw_coeff (m + 1), hW_raw_coeff m]
        by_cases hm : m + 1 < V.natDegree
        · have hm' : m < V.natDegree := by omega
          simp only [hm, hm', ↓reduceIte]
          have hρ_sum : ρD * ∑ r ∈ Finset.Icc (m + 1) V.natDegree, V.coeff r * t₀ ^ (r - m) =
              ∑ r ∈ Finset.Icc (m + 1) V.natDegree, V.coeff r * t₀ ^ (r - (m + 1)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr1 : m + 1 ≤ r := (Finset.mem_Icc.mp hr).1
            have hpow : t₀ ^ (r - m) = t₀ * t₀ ^ (r - (m + 1)) := by
              rw [← pow_succ']; congr 1; omega
            rw [hpow]
            have hρt : ρD * t₀ = 1 := by dsimp only [t₀]; field_simp [hρD.ne']
            linear_combination (V.coeff r * t₀ ^ (r - (m + 1))) * hρt
          rw [hρ_sum]
          have hsplit : Finset.Icc (m + 1) V.natDegree =
              insert (m + 1) (Finset.Icc (m + 2) V.natDegree) := by
            ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          simp only [Nat.sub_self, pow_zero, mul_one]
          ring
        · by_cases hm' : m + 1 = V.natDegree
          · have hm_lt : m < V.natDegree := by omega
            simp only [hm, hm_lt, ↓reduceIte]
            rw [hm', Finset.Icc_self, Finset.sum_singleton]
            have hsub : V.natDegree - m = 1 := by omega
            rw [hsub, pow_one]
            have hρt : ρD * t₀ = 1 := by dsimp only [t₀]; field_simp [hρD.ne']
            linear_combination -(V.coeff V.natDegree) * hρt
          · have hm_ge : ¬ (m < V.natDegree) := by omega
            simp only [hm, hm_ge, ↓reduceIte, mul_zero, sub_self, zero_add]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hinv : Polynomial.C (V.eval t₀)⁻¹ * Polynomial.C (V.eval t₀) = (1 : Polynomial ℝ) := by
      rw [← map_mul, inv_mul_cancel₀ hVt₀_pos.ne', map_one]
    calc (1 - Polynomial.C ρD * Polynomial.X) * W_pos + Polynomial.C (V.eval t₀)⁻¹ * V
        = Polynomial.C (V.eval t₀)⁻¹ * ((1 - Polynomial.C ρD * Polynomial.X) * W_raw + V) := by
            dsimp only [W_pos]; ring
      _ = Polynomial.C (V.eval t₀)⁻¹ * Polynomial.C (V.eval t₀) := by rw [hraw_eq]
      _ = 1 := hinv

/-- Fixed linear bound for shifting a strictly proper rational power series by `t^{-\ell}`:
given `H ∈ ℝ[X]` with `H.coeff 0 ≠ 0` and fixed `ℓ : ℕ`, there exists `C ≥ 0` such that
for any `Q ∈ ℝ[X]` (`(H.natDegree = 0 ∧ Q = 0) ∨ Q.natDegree < H.natDegree`) with
`∀ j, |Q.coeff j| ≤ B`, the polynomial `P_E` satisfying `X^ℓ * P_E = Q - trunc_{< ℓ}(Q * H⁻¹) * H`
obeys `(H.natDegree = 0 ∧ P_E = 0) ∨ P_E.natDegree < H.natDegree`, `H ∣ (X^ℓ * P_E - Q)`,
and `∀ j, |P_E.coeff j| ≤ C * B`. -/
lemma trunc_tail_rem_bound (H : Polynomial ℝ) (hH0 : H.coeff 0 ≠ 0) (ℓ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Polynomial ℝ) (B : ℝ), 0 ≤ B →
      ((H.natDegree = 0 ∧ Q = 0) ∨ Q.natDegree < H.natDegree) →
      (∀ j : ℕ, |Q.coeff j| ≤ B) →
      let F_Q : PowerSeries ℝ := (Q : PowerSeries ℝ) * (H : PowerSeries ℝ)⁻¹
      let T_Q : Polynomial ℝ := ∑ n ∈ Finset.range ℓ, Polynomial.C (PowerSeries.coeff n F_Q) * Polynomial.X ^ n
      ∃ P_E : Polynomial ℝ,
        ((H.natDegree = 0 ∧ P_E = 0) ∨ P_E.natDegree < H.natDegree) ∧
        Polynomial.X ^ ℓ * P_E = Q - T_Q * H ∧
        H ∣ (Polynomial.X ^ ℓ * P_E - Q) ∧
        (∀ j : ℕ, |P_E.coeff j| ≤ C * B) := by
  have hH_cc : PowerSeries.constantCoeff (H : PowerSeries ℝ) ≠ 0 := by rwa [Polynomial.constantCoeff_coe]
  let H_inv : PowerSeries ℝ := (H : PowerSeries ℝ)⁻¹
  let M_inv : ℝ := ∑ n ∈ Finset.range (ℓ + 1), |PowerSeries.coeff n H_inv|
  let M_H : ℝ := ∑ k ∈ Finset.range (H.natDegree + 1), |H.coeff k|
  have hMinv_nn : 0 ≤ M_inv := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hMH_nn : 0 ≤ M_H := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let C : ℝ := 1 + M_H * M_inv
  refine ⟨C, by positivity, fun Q B hB hQdeg hQ => ?_⟩
  dsimp only
  let F_Q : PowerSeries ℝ := (Q : PowerSeries ℝ) * H_inv
  let T_Q : Polynomial ℝ := ∑ n ∈ Finset.range ℓ, Polynomial.C (PowerSeries.coeff n F_Q) * Polynomial.X ^ n
  have hFH : F_Q * (H : PowerSeries ℝ) = (Q : PowerSeries ℝ) := by
    dsimp only [F_Q, H_inv]; rw [mul_assoc, PowerSeries.inv_mul_cancel _ hH_cc, mul_one]
  have hT_coeff : ∀ n : ℕ, T_Q.coeff n = if n < ℓ then PowerSeries.coeff n F_Q else 0 := by
    intro n
    simp only [T_Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hn : n < ℓ
    · rw [Finset.sum_eq_single n]
      · simp [hn]
      · intro b _ hbn; simp [Ne.symm hbn]
      · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
    · simp only [hn, ↓reduceIte]
      exact Finset.sum_eq_zero fun b hb => by
        have := Finset.mem_range.mp hb; simp [show n ≠ b by omega]
  let P_E : Polynomial ℝ :=
    ∑ r ∈ Finset.range H.natDegree, Polynomial.C ((Q - T_Q * H).coeff (ℓ + r)) * Polynomial.X ^ r
  have hPE_coeff : ∀ r : ℕ, P_E.coeff r = if r < H.natDegree then (Q - T_Q * H).coeff (ℓ + r) else 0 := by
    intro r
    simp only [P_E, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hr : r < H.natDegree
    · rw [Finset.sum_eq_single r]
      · simp [hr]
      · intro b _ hbr; simp [Ne.symm hbr]
      · intro hnot; exact absurd (Finset.mem_range.mpr hr) hnot
    · simp only [hr, ↓reduceIte]
      exact Finset.sum_eq_zero fun b hb => by
        have := Finset.mem_range.mp hb; simp [show r ≠ b by omega]
  have hPE_deg : (H.natDegree = 0 ∧ P_E = 0) ∨ P_E.natDegree < H.natDegree := by
    by_cases hHdeg0 : H.natDegree = 0
    · exact Or.inl ⟨hHdeg0, by simp [P_E, hHdeg0]⟩
    · right
      have hle : P_E.natDegree ≤ H.natDegree - 1 := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro r hr; rw [hPE_coeff r]; simp [show ¬ (r < H.natDegree) by omega]
      omega
  have hXPE : Polynomial.X ^ ℓ * P_E = Q - T_Q * H := by
    ext k
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hk : ℓ ≤ k
    · simp only [hk, ↓reduceIte, hPE_coeff (k - ℓ)]
      by_cases hkr : k - ℓ < H.natDegree
      · simp only [hkr, ↓reduceIte, show ℓ + (k - ℓ) = k by omega]
      · simp only [hkr, ↓reduceIte]
        have hQ0 : Q.coeff k = 0 := by
          rcases hQdeg with ⟨_, rfl⟩ | hlt
          · simp
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hTH0 : (T_Q * H).coeff k = 0 := by
          rw [Polynomial.coeff_mul]
          exact Finset.sum_eq_zero fun x hx => by
            rw [Finset.mem_antidiagonal] at hx
            by_cases hx1 : x.1 < ℓ
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < x.2), mul_zero]
            · rw [hT_coeff x.1]; simp [hx1]
        rw [Polynomial.coeff_sub, hQ0, hTH0, sub_zero]
    · simp only [hk, ↓reduceIte]
      have hTH_eq : (T_Q * H).coeff k = Q.coeff k := by
        have h2 := congrArg (PowerSeries.coeff k) hFH
        rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at h2
        rw [Polynomial.coeff_mul, ← h2]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_antidiagonal] at hx
        rw [hT_coeff x.1, ite_eq_left (by omega), Polynomial.coeff_coe]
      rw [Polynomial.coeff_sub, hTH_eq, sub_self]
  have hT_bd : ∀ n : ℕ, |T_Q.coeff n| ≤ M_inv * B := fun n => by
    rw [hT_coeff n]
    by_cases hn : n < ℓ
    · simp only [hn, ↓reduceIte]
      dsimp only [F_Q]
      rw [PowerSeries.coeff_mul]
      calc |∑ x ∈ Finset.antidiagonal n, PowerSeries.coeff x.1 (Q : PowerSeries ℝ) * PowerSeries.coeff x.2 H_inv|
          ≤ ∑ x ∈ Finset.antidiagonal n, |Q.coeff x.1| * |PowerSeries.coeff x.2 H_inv| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
            rw [abs_mul, Polynomial.coeff_coe]
        _ ≤ ∑ x ∈ Finset.antidiagonal n, B * |PowerSeries.coeff x.2 H_inv| :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hQ x.1) (abs_nonneg _)
        _ ≤ ∑ m ∈ Finset.range (ℓ + 1), B * |PowerSeries.coeff m H_inv| := by
            have hsub : (Finset.antidiagonal n).image Prod.snd ⊆ Finset.range (ℓ + 1) := by
              intro m hm; rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
              rw [Finset.mem_antidiagonal] at hx; exact Finset.mem_range.mpr (by omega)
            have hinj : Set.InjOn Prod.snd ((Finset.antidiagonal n) : Set (ℕ × ℕ)) := by
              intro x₁ hx₁ x₂ hx₂ heq
              simp only [Finset.mem_coe, Finset.mem_antidiagonal] at hx₁ hx₂
              exact Prod.ext (by omega) heq
            rw [← Finset.sum_image (f := fun m => B * |PowerSeries.coeff m H_inv|) hinj]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg hB (abs_nonneg _)
        _ = M_inv * B := by rw [← Finset.mul_sum, mul_comm]
    · simp only [hn, ↓reduceIte, abs_zero]
      exact mul_nonneg hMinv_nn hB
  refine ⟨P_E, hPE_deg, hXPE, ⟨-T_Q, by rw [hXPE]; ring⟩, fun j => ?_⟩
  rw [hPE_coeff j]
  by_cases hj : j < H.natDegree
  · simp only [hj, ↓reduceIte, Polynomial.coeff_sub]
    have hTH := poly_mul_const_norm_bound H T_Q (M_inv * B) (mul_nonneg hMinv_nn hB) hT_bd (ℓ + j)
    rw [mul_comm H T_Q] at hTH
    calc |Q.coeff (ℓ + j) - (T_Q * H).coeff (ℓ + j)|
        ≤ |Q.coeff (ℓ + j)| + |(T_Q * H).coeff (ℓ + j)| := abs_sub _ _
      _ ≤ B + M_H * (M_inv * B) := add_le_add (hQ (ℓ + j)) hTH
      _ = C * B := by dsimp only [C]; ring
  · simp only [hj, ↓reduceIte, abs_zero]
    exact mul_nonneg (by positivity) hB

/-- Positivity of `(1 - D(t)) / (1 - ρD * t)`: if `D ∈ ℝ[X]` has `D.coeff 0 = 0`,
`∀ j, 0 ≤ D.coeff j`, `0 < D.coeff D.natDegree`, `1 ≤ D.natDegree`, and `D.eval (1 / ρD) = 1`
(`0 < ρD`), then `1 - D = (1 - C ρD * X) * P_D` where `P_D.natDegree = D.natDegree - 1` and
`∀ j < D.natDegree, 0 < P_D.coeff j`! -/
lemma one_sub_D_div_linear_pos (D : Polynomial ℝ) (hD_deg : 1 ≤ D.natDegree)
    (hD0 : D.coeff 0 = 0) (hD_nn : ∀ j : ℕ, 0 ≤ D.coeff j)
    (hD_top : 0 < D.coeff D.natDegree) (ρD : ℝ) (hρD : 0 < ρD)
    (hD_root : D.eval (1 / ρD) = 1) :
    ∃ P_D : Polynomial ℝ,
      1 - D = (1 - Polynomial.C ρD * Polynomial.X) * P_D ∧
      P_D.natDegree = D.natDegree - 1 ∧
      (∀ j : ℕ, j < D.natDegree → 0 < P_D.coeff j) ∧
      (∀ j : ℕ, D.natDegree ≤ j → P_D.coeff j = 0) := by
  let t₀ : ℝ := 1 / ρD
  have ht₀_pos : 0 < t₀ := one_div_pos.mpr hρD
  let P_D : Polynomial ℝ :=
    ∑ j ∈ Finset.range D.natDegree,
      Polynomial.C (∑ r ∈ Finset.Icc (j + 1) D.natDegree, D.coeff r * t₀ ^ (r - j)) * Polynomial.X ^ j
  have hPD_coeff : ∀ j : ℕ, P_D.coeff j =
      if j < D.natDegree then ∑ r ∈ Finset.Icc (j + 1) D.natDegree, D.coeff r * t₀ ^ (r - j) else 0 := by
    intro j
    simp only [P_D, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hj : j < D.natDegree
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro b _ hbj; simp [Ne.symm hbj]
      · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
    · simp only [hj, ↓reduceIte]
      exact Finset.sum_eq_zero fun b hb => by
        have := Finset.mem_range.mp hb; simp [show j ≠ b by omega]
  have hPD_pos : ∀ j : ℕ, j < D.natDegree → 0 < P_D.coeff j := by
    intro j hj
    rw [hPD_coeff j, ite_eq_left hj]
    have htop : 0 < D.coeff D.natDegree * t₀ ^ (D.natDegree - j) :=
      mul_pos hD_top (pow_pos ht₀_pos _)
    exact lt_of_lt_of_le htop (Finset.single_le_sum (f := fun r => D.coeff r * t₀ ^ (r - j))
      (fun r _ => mul_nonneg (hD_nn r) (pow_nonneg ht₀_pos.le _))
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
  have hPD_zero : ∀ j : ℕ, D.natDegree ≤ j → P_D.coeff j = 0 := fun j hj => by
    rw [hPD_coeff j, ite_eq_right (by omega)]
  have hPD_deg : P_D.natDegree = D.natDegree - 1 := by
    apply le_antisymm
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj; exact hPD_zero j (by omega)
    · apply Polynomial.le_natDegree_of_ne_zero
      exact (hPD_pos (D.natDegree - 1) (by omega)).ne'
  refine ⟨P_D, ?_, hPD_deg, hPD_pos, hPD_zero⟩
  -- Identical telescoping check as poincare_pos_remainder: (1 - C ρD * X) * P_D + D = 1!
  suffices h : (1 - Polynomial.C ρD * Polynomial.X) * P_D + D = 1 by linear_combination -h
  ext k
  rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, Polynomial.coeff_one]
  cases k with
  | zero =>
    simp only [Polynomial.coeff_X_mul_zero, mul_zero, sub_zero, ↓reduceIte, hD0, add_zero]
    rw [hPD_coeff 0, ite_eq_left (by omega)]
    have heval := hD_root
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ'] at heval
    simp only [hD0, zero_mul, add_zero] at heval
    have hsum_eq : ∑ r ∈ Finset.Icc 1 D.natDegree, D.coeff r * t₀ ^ (r - 0) =
        ∑ x ∈ Finset.range D.natDegree, D.coeff (x + 1) * t₀ ^ (x + 1) := by
      refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr; exact Finset.mem_range.mpr (by omega)
      · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Icc] at hr₁ hr₂; omega
      · intro x hx; rw [Finset.mem_range] at hx
        exact ⟨x + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; rw [Finset.mem_Icc] at hr; rw [Nat.sub_zero, show r - 1 + 1 = r by omega]
    rw [hsum_eq, heval]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Polynomial.coeff_X_mul]
    rw [hPD_coeff (m + 1), hPD_coeff m]
    by_cases hm : m + 1 < D.natDegree
    · have hm' : m < D.natDegree := by omega
      simp only [hm, hm', ↓reduceIte]
      have hρ_sum : ρD * ∑ r ∈ Finset.Icc (m + 1) D.natDegree, D.coeff r * t₀ ^ (r - m) =
          ∑ r ∈ Finset.Icc (m + 1) D.natDegree, D.coeff r * t₀ ^ (r - (m + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr1 : m + 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hpow : t₀ ^ (r - m) = t₀ * t₀ ^ (r - (m + 1)) := by rw [← pow_succ']; congr 1; omega
        rw [hpow]
        have hρt : ρD * t₀ = 1 := by dsimp only [t₀]; field_simp [hρD.ne']
        linear_combination (D.coeff r * t₀ ^ (r - (m + 1))) * hρt
      rw [hρ_sum]
      have hsplit : Finset.Icc (m + 1) D.natDegree = insert (m + 1) (Finset.Icc (m + 2) D.natDegree) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [Nat.sub_self, pow_zero, mul_one]; ring
    · by_cases hm' : m + 1 = D.natDegree
      · have hm_lt : m < D.natDegree := by omega
        simp only [hm, hm_lt, ↓reduceIte]
        rw [hm', Finset.Icc_self, Finset.sum_singleton]
        have hsub : D.natDegree - m = 1 := by omega
        rw [hsub, pow_one]
        have hρt : ρD * t₀ = 1 := by dsimp only [t₀]; field_simp [hρD.ne']
        linear_combination -(D.coeff D.natDegree) * hρt
      · have hm_ge : ¬ (m < D.natDegree) := by omega
        simp only [hm, hm_ge, ↓reduceIte, mul_zero, sub_self, zero_add]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end BoyleHandelmanGSC.Proofs


