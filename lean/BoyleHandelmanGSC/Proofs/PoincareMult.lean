/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
public import BoyleHandelmanGSC.Defs.Construction
public import BoyleHandelmanGSC.Companion.DenseRing
public import BoyleHandelmanGSC.Companion.Positivity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace BoyleHandelmanGSC.Proofs

open BoyleHandelmanGSC
open BoyleHandelmanGSC.Companion

/-! ### Part 1: Lemma 3.1 (Elementary Poincar\'e Positivity Lemma over any subfield `K \subseteq \mathbb{R}`) -/

/-- Strictly positive coefficients on `[0, deg]` are preserved under polynomial multiplication. -/
lemma poly_pos_coeffs_mul {f g : Polynomial ℝ}
    (hf : ∀ j : ℕ, j ≤ f.natDegree → 0 < f.coeff j)
    (hg : ∀ j : ℕ, j ≤ g.natDegree → 0 < g.coeff j) :
    (f * g).natDegree = f.natDegree + g.natDegree ∧
    ∀ j : ℕ, j ≤ (f * g).natDegree → 0 < (f * g).coeff j := by
  have hf_ne : f ≠ 0 := by
    intro h0; have := hf 0 (Nat.zero_le _); rw [h0] at this; simp at this
  have hg_ne : g ≠ 0 := by
    intro h0; have := hg 0 (Nat.zero_le _); rw [h0] at this; simp at this
  have hdeg : (f * g).natDegree = f.natDegree + g.natDegree := Polynomial.natDegree_mul hf_ne hg_ne
  refine ⟨hdeg, fun j hj => ?_⟩
  rw [hdeg] at hj
  rw [Polynomial.coeff_mul]
  have hf_nn : ∀ i : ℕ, 0 ≤ f.coeff i := fun i => by
    by_cases hi : i ≤ f.natDegree
    · exact (hf i hi).le
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hg_nn : ∀ i : ℕ, 0 ≤ g.coeff i := fun i => by
    by_cases hi : i ≤ g.natDegree
    · exact (hg i hi).le
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  let i₀ : ℕ := min j f.natDegree
  have hi₀_le : i₀ ≤ f.natDegree := min_le_right _ _
  have hj_sub : j - i₀ ≤ g.natDegree := by simp only [i₀]; omega
  have hmem : (i₀, j - i₀) ∈ Finset.antidiagonal j := by
    rw [Finset.mem_antidiagonal]; simp only [i₀]; omega
  have hterm_pos : 0 < f.coeff i₀ * g.coeff (j - i₀) :=
    mul_pos (hf i₀ hi₀_le) (hg (j - i₀) hj_sub)
  exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun p _ => mul_nonneg (hf_nn p.1) (hg_nn p.2)) hmem)

/-- `(1 + a t)^M` has strictly positive coefficients on `[0, M]` for any `a > 0`. -/
lemma one_add_mul_X_pow_pos_coeffs {a : ℝ} (ha : 0 < a) (M : ℕ) :
    ((1 + Polynomial.C a * Polynomial.X) ^ M).natDegree = M ∧
    ∀ j : ℕ, j ≤ M → 0 < ((1 + Polynomial.C a * Polynomial.X) ^ M).coeff j := by
  induction M with
  | zero =>
    refine ⟨by simp, fun j hj => ?_⟩
    have : j = 0 := by omega
    subst this; simp
  | succ M ih =>
    have h1_deg : (1 + Polynomial.C a * Polynomial.X).natDegree = 1 := by
      have hne : Polynomial.C a ≠ (0 : Polynomial ℝ) := by simp [ha.ne']
      rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp [Polynomial.natDegree_C_mul ha.ne']
      · simp [Polynomial.natDegree_C_mul ha.ne']
    have h1_pos : ∀ j : ℕ, j ≤ (1 + Polynomial.C a * Polynomial.X).natDegree →
        0 < (1 + Polynomial.C a * Polynomial.X).coeff j := by
      intro j hj; rw [h1_deg] at hj
      interval_cases j
      · simp
      · simp [Polynomial.coeff_one, ha]
    rw [pow_succ]
    have hmul := poly_pos_coeffs_mul (fun j hj => ih.2 j (by rwa [ih.1] at hj)) h1_pos
    rw [ih.1, h1_deg] at hmul
    exact ⟨hmul.1, fun j hj => hmul.2 j (by rwa [hmul.1])⟩

/-- Coefficient formula for `(1 + a t)^M`: `[t^j](1 + a t)^M = (M.choose j) * a^j`. -/
private lemma coeff_one_add_C_mul_X_pow (a : ℝ) (M j : ℕ) :
    ((1 + Polynomial.C a * Polynomial.X) ^ M).coeff j = (M.choose j : ℝ) * a ^ j := by
  rw [add_comm, add_pow]
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ m ∈ Finset.range (M + 1),
      ((Polynomial.C a * Polynomial.X) ^ m * (1 : Polynomial ℝ) ^ (M - m) *
        (M.choose m : Polynomial ℝ)).coeff j =
        if m = j then (M.choose j : ℝ) * a ^ j else 0 := by
    intro m _
    rw [one_pow, mul_one, mul_pow, ← map_pow, mul_comm _ (M.choose m : Polynomial ℝ)]
    have hC : (M.choose m : Polynomial ℝ) * (Polynomial.C (a ^ m) * Polynomial.X ^ m) =
        Polynomial.C ((M.choose m : ℝ) * a ^ m) * Polynomial.X ^ m := by
      rw [← mul_assoc, map_mul, Polynomial.C_eq_natCast]
    rw [hC, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hmj : m = j
    · subst hmj; simp
    · simp [hmj, Ne.symm hmj]
  rw [Finset.sum_congr rfl hterm]
  by_cases hj : j ≤ M
  · rw [Finset.sum_ite_eq']
    simp [Finset.mem_range, Nat.lt_succ_of_le hj]
  · have h0 : Nat.choose M j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0, Nat.cast_zero, zero_mul]
    apply Finset.sum_eq_zero; intro m hm
    rw [Finset.mem_range] at hm
    simp [show m ≠ j by omega]

/-- Single irreducible quadratic step in Lemma 3.1:
for `Q(t) = 1 - 2 r c t + r^2 t^2` with `r > 0`, `c < 1`, and `a > 0`, `(1 + a t)^M Q(t)` has
strictly positive coefficients on `[0, M + 2]` for all sufficiently large `M`. -/
private lemma poincare_quadratic {a r c : ℝ} (ha : 0 < a) (hr : 0 < r) (hc : c < 1) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ j : ℕ, j ≤ M + 2 →
      0 < (((1 + Polynomial.C a * Polynomial.X) ^ M *
        (1 - Polynomial.C (2 * r * c) * Polynomial.X + Polynomial.C (r ^ 2) * Polynomial.X ^ 2)).coeff j) := by
  let Q : Polynomial ℝ :=
    1 - Polynomial.C (2 * r * c) * Polynomial.X + Polynomial.C (r ^ 2) * Polynomial.X ^ 2
  -- Choose M₀ large enough for j = 1, j = M + 1, and 2 ≤ j ≤ M
  have hM_ex : ∃ M₀ : ℕ, 2 ≤ M₀ ∧
      2 * r * |c| < (M₀ : ℝ) * a ∧
      2 * a * |c| < (M₀ : ℝ) * r ∧
      (0 < c → 4 * max a r < (1 - c ^ 2) * min a r * ((M₀ : ℝ) + 2)) := by
    have h1 : ∃ N₁ : ℕ, 2 * r * |c| / a < (N₁ : ℝ) := exists_nat_gt _
    have h2 : ∃ N₂ : ℕ, 2 * a * |c| / r < (N₂ : ℝ) := exists_nat_gt _
    have h3 : ∃ N₃ : ℕ, (0 < c → 4 * max a r / ((1 - c ^ 2) * min a r) < (N₃ : ℝ)) := by
      by_cases hc0 : 0 < c
      · obtain ⟨N₃, hN₃⟩ := exists_nat_gt (4 * max a r / ((1 - c ^ 2) * min a r))
        exact ⟨N₃, fun _ => hN₃⟩
      · exact ⟨0, fun h => absurd h hc0⟩
    rcases h1 with ⟨N₁, hN₁⟩
    rcases h2 with ⟨N₂, hN₂⟩
    rcases h3 with ⟨N₃, hN₃⟩
    refine ⟨max 2 (max N₁ (max N₂ N₃)), le_max_left _ _, ?_, ?_, ?_⟩
    · have hN₁' : (N₁ : ℝ) ≤ (max 2 (max N₁ (max N₂ N₃)) : ℕ) := by
        exact_mod_cast le_trans (le_max_left N₁ _) (le_max_right 2 _)
      have := (div_lt_iff₀ ha).mp (lt_of_lt_of_le hN₁ hN₁')
      linarith
    · have hN₂' : (N₂ : ℝ) ≤ (max 2 (max N₁ (max N₂ N₃)) : ℕ) := by
        exact_mod_cast le_trans (le_trans (le_max_left N₂ N₃) (le_max_right N₁ _)) (le_max_right 2 _)
      have := (div_lt_iff₀ hr).mp (lt_of_lt_of_le hN₂ hN₂')
      linarith
    · intro hc0
      have h1mc2 : 0 < 1 - c ^ 2 := by nlinarith
      have hmin : 0 < min a r := lt_min ha hr
      have hden : 0 < (1 - c ^ 2) * min a r := mul_pos h1mc2 hmin
      have hN₃' : (N₃ : ℝ) ≤ (max 2 (max N₁ (max N₂ N₃)) : ℕ) := by
        exact_mod_cast le_trans (le_trans (le_max_right N₂ N₃) (le_max_right N₁ _)) (le_max_right 2 _)
      have hlt : 4 * max a r / ((1 - c ^ 2) * min a r) < ((max 2 (max N₁ (max N₂ N₃)) : ℕ) : ℝ) + 2 := by
        linarith [hN₃ hc0]
      have hmul := (div_lt_iff₀ hden).mp hlt
      linarith
  rcases hM_ex with ⟨M₀, hM₀2, hM₀1, hM₀r, hM₀c⟩
  refine ⟨M₀, fun M hM j hj => ?_⟩
  have hM_cast : (M₀ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
  have hQ_exp : ((1 + Polynomial.C a * Polynomial.X) ^ M * Q).coeff j =
      ((1 + Polynomial.C a * Polynomial.X) ^ M).coeff j -
      2 * r * c * (if 1 ≤ j then ((1 + Polynomial.C a * Polynomial.X) ^ M).coeff (j - 1) else 0) +
      r ^ 2 * (if 2 ≤ j then ((1 + Polynomial.C a * Polynomial.X) ^ M).coeff (j - 2) else 0) := by
    simp only [Q, mul_add, mul_sub, mul_one, Polynomial.coeff_add, Polynomial.coeff_sub]
    have hX1 : ((1 + Polynomial.C a * Polynomial.X) ^ M * (Polynomial.C (2 * r * c) * Polynomial.X)).coeff j =
        2 * r * c * (if 1 ≤ j then ((1 + Polynomial.C a * Polynomial.X) ^ M).coeff (j - 1) else 0) := by
      rw [← mul_assoc, mul_comm ((1 + Polynomial.C a * Polynomial.X) ^ M) (Polynomial.C _),
        mul_assoc, Polynomial.coeff_C_mul]
      cases j with
      | zero => simp
      | succ j' => simp [Polynomial.coeff_mul_X]
    have hX2 : ((1 + Polynomial.C a * Polynomial.X) ^ M * (Polynomial.C (r ^ 2) * Polynomial.X ^ 2)).coeff j =
        r ^ 2 * (if 2 ≤ j then ((1 + Polynomial.C a * Polynomial.X) ^ M).coeff (j - 2) else 0) := by
      rw [← mul_assoc, mul_comm ((1 + Polynomial.C a * Polynomial.X) ^ M) (Polynomial.C _),
        mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
    rw [hX1, hX2]
  rw [hQ_exp]
  by_cases hj0 : j = 0
  · subst hj0; simp [coeff_one_add_C_mul_X_pow]
  by_cases hj1 : j = 1
  · subst hj1
    simp only [le_refl, ite_true, show ¬ (2 ≤ 1) by omega, ite_false, mul_zero, add_zero,
      Nat.sub_self, coeff_one_add_C_mul_X_pow, Nat.choose_one_right, Nat.choose_zero_right,
      pow_one, pow_zero, Nat.cast_one, mul_one]
    have hca : c ≤ |c| := le_abs_self c
    nlinarith
  by_cases hjM2 : j = M + 2
  · subst hjM2
    have h1 : M < M + 2 := by omega
    have h2 : M < M + 1 := by omega
    have h3 : 2 ≤ M + 2 := by omega
    simp only [show 1 ≤ M + 2 by omega, h3, ite_true, Nat.add_sub_cancel,
      show M + 2 - 1 = M + 1 by omega, coeff_one_add_C_mul_X_pow,
      Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2, Nat.choose_self,
      Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, sub_zero, zero_add, one_mul]
    positivity
  by_cases hjM1 : j = M + 1
  · subst hjM1
    have h1 : M < M + 1 := by omega
    have h2 : 2 ≤ M + 1 := by omega
    have hsub2 : M + 1 - 2 = M - 1 := by omega
    have hch : Nat.choose M (M - 1) = M := by
      have : M - (M - 1) = 1 := by omega
      rw [← Nat.choose_symm (by omega : M - 1 ≤ M), this, Nat.choose_one_right]
    simp only [show 1 ≤ M + 1 by omega, h2, ite_true, Nat.add_sub_cancel, hsub2,
      coeff_one_add_C_mul_X_pow, Nat.choose_eq_zero_of_lt h1, Nat.choose_self, hch,
      Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_sub]
    have ha_pow : a ^ M = a * a ^ (M - 1) := by
      have : M = (M - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [ha_pow]
    have hfact : -(2 * r * c * (a * a ^ (M - 1))) + r ^ 2 * ((M : ℝ) * a ^ (M - 1)) =
        a ^ (M - 1) * r * ((M : ℝ) * r - 2 * a * c) := by ring
    rw [hfact]
    have hca : c ≤ |c| := le_abs_self c
    have hpos1 : 0 < a ^ (M - 1) * r := by positivity
    have hpos2 : 0 < (M : ℝ) * r - 2 * a * c := by nlinarith
    exact mul_pos hpos1 hpos2
  -- Main interior case: 2 ≤ j ≤ M
  have hj2 : 2 ≤ j := by omega
  have hjM : j ≤ M := by omega
  simp only [show 1 ≤ j by omega, hj2, ite_true, coeff_one_add_C_mul_X_pow]
  -- Multiply by j * (M - j + 2) > 0 and factor out a^(j-2) * choose M (j-1) > 0
  have hden_pos : 0 < (j : ℝ) * ((M - j + 2 : ℕ) : ℝ) := by positivity
  suffices hscaled : 0 < ((j : ℝ) * ((M - j + 2 : ℕ) : ℝ)) *
      ((M.choose j : ℝ) * a ^ j - 2 * r * c * ((M.choose (j - 1) : ℝ) * a ^ (j - 1)) +
        r ^ 2 * ((M.choose (j - 2) : ℝ) * a ^ (j - 2))) by
    nlinarith
  have hch1_nat : j * M.choose j = (M - j + 1) * M.choose (j - 1) := by
    have h1 := Nat.choose_succ_right_eq M (j - 1)
    have hj_eq : (j - 1) + 1 = j := by omega
    have hMj : M - (j - 1) = M - j + 1 := by omega
    rw [hj_eq, hMj] at h1
    linarith
  have hch2_nat : (M - j + 2) * M.choose (j - 2) = (j - 1) * M.choose (j - 1) := by
    have h1 := Nat.choose_succ_right_eq M (j - 2)
    have hj1 : (j - 2) + 1 = j - 1 := by omega
    have hMj2 : M - (j - 2) = M - j + 2 := by omega
    rw [hj1, hMj2] at h1
    linarith
  have hch1 : (j : ℝ) * (M.choose j : ℝ) = ((M - j + 1 : ℕ) : ℝ) * (M.choose (j - 1) : ℝ) := by
    exact_mod_cast hch1_nat
  have hch2 : ((M - j + 2 : ℕ) : ℝ) * (M.choose (j - 2) : ℝ) = ((j - 1 : ℕ) : ℝ) * (M.choose (j - 1) : ℝ) := by
    exact_mod_cast hch2_nat
  have ha1 : a ^ (j - 1) = a * a ^ (j - 2) := by
    have : j - 1 = (j - 2) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have ha2 : a ^ j = a ^ 2 * a ^ (j - 2) := by
    have : j = (j - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hfact : ((j : ℝ) * ((M - j + 2 : ℕ) : ℝ)) *
      ((M.choose j : ℝ) * a ^ j - 2 * r * c * ((M.choose (j - 1) : ℝ) * a ^ (j - 1)) +
        r ^ 2 * ((M.choose (j - 2) : ℝ) * a ^ (j - 2))) =
      a ^ (j - 2) * (M.choose (j - 1) : ℝ) *
        (a ^ 2 * ((M - j + 1 : ℕ) : ℝ) * ((M - j + 2 : ℕ) : ℝ) -
         2 * a * r * c * (j : ℝ) * ((M - j + 2 : ℕ) : ℝ) +
         r ^ 2 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) := by
    rw [ha1, ha2]
    linear_combination
      (a ^ 2 * a ^ (j - 2) * ((M - j + 2 : ℕ) : ℝ)) * hch1 +
      (r ^ 2 * a ^ (j - 2) * (j : ℝ)) * hch2
  rw [hfact]
  have hpre_pos : 0 < a ^ (j - 2) * (M.choose (j - 1) : ℝ) := by
    apply mul_pos (by positivity)
    exact_mod_cast Nat.choose_pos (by omega)
  apply mul_pos hpre_pos
  have hMj1 : ((M - j + 1 : ℕ) : ℝ) = ((M - j + 2 : ℕ) : ℝ) - 1 := by
    have hnat : M - j + 2 = (M - j + 1) + 1 := by omega
    have hcast : ((M - j + 2 : ℕ) : ℝ) = ((M - j + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hj_sub1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    have hnat : j = (j - 1) + 1 := by omega
    have hcast : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  rw [hMj1, hj_sub1]
  set u : ℝ := a * ((M - j + 2 : ℕ) : ℝ)
  set v : ℝ := r * (j : ℝ)
  have hu_pos : 0 < u := by positivity
  have hv_pos : 0 < v := by positivity
  by_cases hc0 : c ≤ 0
  · have h1 : 1 ≤ ((M - j + 2 : ℕ) : ℝ) - 1 := by
      have : 2 ≤ M - j + 2 := by omega
      have : (2 : ℝ) ≤ ((M - j + 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have h2 : 1 ≤ (j : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      linarith
    have hterm1 : 0 < a ^ 2 * (((M - j + 2 : ℕ) : ℝ) - 1) * ((M - j + 2 : ℕ) : ℝ) := by positivity
    have hterm2 : 0 ≤ -(2 * a * r * c * (j : ℝ) * ((M - j + 2 : ℕ) : ℝ)) := by
      have hpos_rest : 0 ≤ 2 * a * r * (j : ℝ) * ((M - j + 2 : ℕ) : ℝ) := by positivity
      have hneg_c : 0 ≤ -c := neg_nonneg.mpr hc0
      nlinarith
    have hterm3 : 0 < r ^ 2 * (j : ℝ) * ((j : ℝ) - 1) := by positivity
    linarith
  · push Not at hc0
    have hbracket : a ^ 2 * (((M - j + 2 : ℕ) : ℝ) - 1) * ((M - j + 2 : ℕ) : ℝ) -
        2 * a * r * c * (j : ℝ) * ((M - j + 2 : ℕ) : ℝ) +
        r ^ 2 * (j : ℝ) * ((j : ℝ) - 1) =
        (u ^ 2 - 2 * c * u * v + v ^ 2) - (a * u + r * v) := by
      dsimp only [u, v]; ring
    rw [hbracket]
    have hsq1 : (1 - c ^ 2) * v ^ 2 ≤ u ^ 2 - 2 * c * u * v + v ^ 2 := by
      have hid : u ^ 2 - 2 * c * u * v + v ^ 2 - (1 - c ^ 2) * v ^ 2 = (u - c * v) ^ 2 := by ring
      linarith [sq_nonneg (u - c * v)]
    have hsq2 : (1 - c ^ 2) * u ^ 2 ≤ u ^ 2 - 2 * c * u * v + v ^ 2 := by
      have hid : u ^ 2 - 2 * c * u * v + v ^ 2 - (1 - c ^ 2) * u ^ 2 = (v - c * u) ^ 2 := by ring
      linarith [sq_nonneg (v - c * u)]
    have havg : (1 - c ^ 2) * (u + v) ^ 2 / 4 ≤ u ^ 2 - 2 * c * u * v + v ^ 2 := by
      have h1mc2 : 0 < 1 - c ^ 2 := by
        have hfac : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
        rw [hfac]
        exact mul_pos (sub_pos.mpr hc) (by linarith only [hc0])
      have huv2 : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
        have hid : 2 * (u ^ 2 + v ^ 2) - (u + v) ^ 2 = (u - v) ^ 2 := by ring
        linarith only [hid, sq_nonneg (u - v)]
      have hmul : (1 - c ^ 2) * (u + v) ^ 2 ≤ (1 - c ^ 2) * (2 * (u ^ 2 + v ^ 2)) :=
        mul_le_mul_of_nonneg_left huv2 h1mc2.le
      linarith only [hsq1, hsq2, hmul]
    have hsum_ge : min a r * ((M : ℝ) + 2) ≤ u + v := by
      have hMj_add : ((M - j + 2 : ℕ) : ℝ) + (j : ℝ) = (M : ℝ) + 2 := by
        have : M - j + 2 + j = M + 2 := by omega
        exact_mod_cast this
      have ha_ge : min a r ≤ a := min_le_left _ _
      have hr_ge : min a r ≤ r := min_le_right _ _
      have h1 : min a r * ((M - j + 2 : ℕ) : ℝ) ≤ u :=
        mul_le_mul_of_nonneg_right ha_ge (Nat.cast_nonneg _)
      have h2 : min a r * (j : ℝ) ≤ v :=
        mul_le_mul_of_nonneg_right hr_ge (Nat.cast_nonneg _)
      have h3 : min a r * ((M : ℝ) + 2) = min a r * ((M - j + 2 : ℕ) : ℝ) + min a r * (j : ℝ) := by
        rw [← mul_add, hMj_add]
      linarith only [h1, h2, h3]
    have hlin_le : a * u + r * v ≤ max a r * (u + v) := by
      have h1 : a * u ≤ max a r * u := mul_le_mul_of_nonneg_right (le_max_left _ _) hu_pos.le
      have h2 : r * v ≤ max a r * v := mul_le_mul_of_nonneg_right (le_max_right _ _) hv_pos.le
      linarith only [h1, h2]
    have h1mc2 : 0 < 1 - c ^ 2 := by
      have hfac : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
      rw [hfac]
      exact mul_pos (sub_pos.mpr hc) (by linarith only [hc0])
    have hmin : 0 < min a r := lt_min ha hr
    have hM_ineq : 4 * max a r < (1 - c ^ 2) * min a r * ((M : ℝ) + 2) := by
      have hbase := hM₀c hc0
      have hM_le_real : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hstep : (1 - c ^ 2) * min a r * ((M₀ : ℝ) + 2) ≤ (1 - c ^ 2) * min a r * ((M : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hM_le_real]) (mul_pos h1mc2 hmin).le
      linarith only [hbase, hstep]
    have huv_pos : 0 < u + v := add_pos hu_pos hv_pos
    have hstep1 : 4 * max a r < (1 - c ^ 2) * (u + v) :=
      lt_of_lt_of_le hM_ineq (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hsum_ge h1mc2.le)
    have hstep2 : max a r * (u + v) < (1 - c ^ 2) * (u + v) ^ 2 / 4 := by
      have hmul := mul_lt_mul_of_pos_right hstep1 huv_pos
      have hrew : (1 - c ^ 2) * (u + v) * (u + v) = (1 - c ^ 2) * (u + v) ^ 2 := by ring
      linarith only [hmul, hrew]
    linarith only [havg, hlin_le, hstep2]

/-- Real version of Lemma 3.1 by strong induction on `q.natDegree`. -/
private lemma poincare_real (a : ℝ) (ha : 0 < a) :
    ∀ (d : ℕ) (q : Polynomial ℝ), q.natDegree ≤ d → q.coeff 0 = 1 →
      (∀ r : ℝ, 0 < r → q.eval r ≠ 0) →
      ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ j : ℕ, j ≤ M + q.natDegree →
        0 < ((1 + Polynomial.C a * Polynomial.X) ^ M * q).coeff j := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro q hdeg hq0 hno_pos
    by_cases hqdeg0 : q.natDegree = 0
    · have hq1 : q = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg0, hq0, map_one]
      subst hq1
      refine ⟨0, fun M _ j hj => ?_⟩
      rw [mul_one]
      exact (one_add_mul_X_pow_pos_coeffs ha M).2 j (by simpa using hj)
    · have hq_pos_deg : 0 < q.natDegree := Nat.pos_of_ne_zero hqdeg0
      have hqC_deg : 0 < (q.map Complex.ofRealHom).degree := by
        rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective, Polynomial.degree_eq_natDegree (by
          intro h0; rw [h0] at hq0; simp at hq0)]
        exact_mod_cast hq_pos_deg
      obtain ⟨z, hz⟩ := Complex.exists_root hqC_deg
      have hz_ne0 : z ≠ 0 := by
        intro h0; subst h0
        have h1 : (q.map Complex.ofRealHom).eval 0 = 0 := hz
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hq0] at h1
        simp at h1
      by_cases hzim : z.im = 0
      · -- Negative real root x = z.re < 0: factor out (1 + b t) with b = -1/x > 0
        let x : ℝ := z.re
        have hz_eq : z = (x : ℂ) := Complex.ext rfl (by simp [hzim])
        have hx_root : q.eval x = 0 := by
          apply Complex.ofReal_injective
          have h1 : (q.map Complex.ofRealHom).eval (Complex.ofRealHom x) = 0 := by
            simpa [Complex.ofRealHom_eq_coe] using (hz_eq ▸ hz)
          rw [Polynomial.eval_map_apply] at h1
          simpa using h1
        have hx_ne0 : x ≠ 0 := fun h0 => hz_ne0 (by rw [hz_eq, h0]; simp)
        have hx_neg : x < 0 := by
          rcases lt_or_gt_of_ne hx_ne0 with hlt | hgt
          · exact hlt
          · exact absurd hx_root (hno_pos x hgt)
        let b : ℝ := -(x⁻¹)
        have hb_pos : 0 < b := neg_pos.mpr (inv_lt_zero.mpr hx_neg)
        have hlin_eq : (1 + Polynomial.C b * Polynomial.X) = Polynomial.C b * (Polynomial.X - Polynomial.C x) := by
          have hbx : b * x = -1 := by dsimp only [b]; rw [neg_mul, inv_mul_cancel₀ hx_ne0]
          calc 1 + Polynomial.C b * Polynomial.X
              = Polynomial.C b * Polynomial.X - Polynomial.C (-1 : ℝ) := by
                simp only [map_neg, map_one]; ring
            _ = Polynomial.C b * Polynomial.X - Polynomial.C (b * x) := by rw [hbx]
            _ = Polynomial.C b * (Polynomial.X - Polynomial.C x) := by rw [map_mul]; ring
        have hdvd : (1 + Polynomial.C b * Polynomial.X) ∣ q := by
          rw [hlin_eq]
          have hd1 : (Polynomial.X - Polynomial.C x) ∣ q := Polynomial.dvd_iff_isRoot.mpr hx_root
          rcases hd1 with ⟨q', hq'⟩
          refine ⟨Polynomial.C b⁻¹ * q', ?_⟩
          have hC : Polynomial.C b * Polynomial.C b⁻¹ = (1 : Polynomial ℝ) := by
            rw [← map_mul, mul_inv_cancel₀ hb_pos.ne', map_one]
          rw [hq']
          linear_combination -((Polynomial.X - Polynomial.C x) * q') * hC
        rcases hdvd with ⟨q', hq'⟩
        have hq'0 : q'.coeff 0 = 1 := by
          have h0 := congrArg (fun p : Polynomial ℝ => p.coeff 0) hq'
          simpa [hq0] using h0.symm
        have hq'_ne0 : q' ≠ 0 := fun h0 => by rw [h0] at hq'0; simp at hq'0
        have hlin_deg : (1 + Polynomial.C b * Polynomial.X).natDegree = 1 :=
          (one_add_mul_X_pow_pos_coeffs hb_pos 1).1 |> fun h => by simpa using h
        have hlin_ne0 : (1 + Polynomial.C b * Polynomial.X) ≠ 0 := fun h0 => by
          rw [h0] at hlin_deg; simp at hlin_deg
        have hq'_deg : q'.natDegree + 1 = q.natDegree := by
          rw [hq', Polynomial.natDegree_mul hlin_ne0 hq'_ne0, hlin_deg]; omega
        have hq'_no_pos : ∀ r : ℝ, 0 < r → q'.eval r ≠ 0 := by
          intro r hr h0
          apply hno_pos r hr
          rw [hq', Polynomial.eval_mul, h0, mul_zero]
        obtain ⟨M₀, hM₀⟩ := ih q'.natDegree (by omega) q' le_rfl hq'0 hq'_no_pos
        refine ⟨M₀, fun M hM j hj => ?_⟩
        have hmul_eq : (1 + Polynomial.C a * Polynomial.X) ^ M * q =
            ((1 + Polynomial.C a * Polynomial.X) ^ M * q') * (1 + Polynomial.C b * Polynomial.X) := by
          rw [hq']; ring
        rw [hmul_eq]
        have hdeg1 : ((1 + Polynomial.C a * Polynomial.X) ^ M * q').natDegree = M + q'.natDegree := by
          rw [Polynomial.natDegree_mul (pow_ne_zero M (by
            intro h0; have := (one_add_mul_X_pow_pos_coeffs ha 1).1; rw [pow_one, h0] at this; simp at this)) hq'_ne0,
            (one_add_mul_X_pow_pos_coeffs ha M).1]
        have hpos1 : ∀ i ≤ ((1 + Polynomial.C a * Polynomial.X) ^ M * q').natDegree,
            0 < ((1 + Polynomial.C a * Polynomial.X) ^ M * q').coeff i := by
          intro i hi; rw [hdeg1] at hi; exact hM₀ M hM i hi
        have hpos2 : ∀ i ≤ (1 + Polynomial.C b * Polynomial.X).natDegree,
            0 < (1 + Polynomial.C b * Polynomial.X).coeff i := by
          intro i hi; rw [hlin_deg] at hi
          interval_cases i
          · simp
          · simp [Polynomial.coeff_one, hb_pos]
        have hres := poly_pos_coeffs_mul hpos1 hpos2
        exact hres.2 j (by rw [hres.1, hdeg1, hlin_deg]; omega)
      · -- Non-real conjugate pair z, conj z: factor out irreducible quadratic Q(t) = 1 - 2 r c t + r^2 t^2
        have hnorm_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz_ne0
        let s : ℝ := (Complex.normSq z)⁻¹
        have hs_pos : 0 < s := inv_pos.mpr hnorm_pos
        let r : ℝ := Real.sqrt s
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
        have hr_sq : r ^ 2 = s := Real.sq_sqrt hs_pos.le
        let c : ℝ := z.re / Real.sqrt (Complex.normSq z)
        have hc_lt1 : c < 1 := by
          have hsq : z.re ^ 2 < Complex.normSq z := by
            rw [Complex.normSq_apply]
            have him_pos : 0 < z.im * z.im := mul_self_pos.mpr hzim
            nlinarith
          have hrt : 0 < Real.sqrt (Complex.normSq z) := Real.sqrt_pos.mpr hnorm_pos
          rw [div_lt_one hrt]
          have hle : z.re ≤ |z.re| := le_abs_self _
          have habs : |z.re| < Real.sqrt (Complex.normSq z) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
          linarith
        let Q : Polynomial ℝ :=
          1 - Polynomial.C (2 * r * c) * Polynomial.X + Polynomial.C (r ^ 2) * Polynomial.X ^ 2
        have h2rc : 2 * r * c = 2 * z.re * s := by
          dsimp only [r, c, s]
          rw [Real.sqrt_inv]
          have hrt : Real.sqrt (Complex.normSq z) ≠ 0 := (Real.sqrt_pos.mpr hnorm_pos).ne'
          have hsq : Real.sqrt (Complex.normSq z) * Real.sqrt (Complex.normSq z) = Complex.normSq z :=
            Real.mul_self_sqrt hnorm_pos.le
          calc 2 * (Real.sqrt (Complex.normSq z))⁻¹ * (z.re / Real.sqrt (Complex.normSq z))
              = 2 * z.re * ((Real.sqrt (Complex.normSq z) * Real.sqrt (Complex.normSq z))⁻¹) := by
                rw [mul_inv]; ring
            _ = 2 * z.re * (Complex.normSq z)⁻¹ := by rw [hsq]
        have hQ_complex : Q.map Complex.ofRealHom =
            Polynomial.C (s : ℂ) * ((Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z))) := by
          have h1 : (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) =
              Polynomial.X ^ 2 - Polynomial.C ((2 * z.re : ℝ) : ℂ) * Polynomial.X +
              Polynomial.C ((Complex.normSq z : ℝ) : ℂ) := by
            have hadd : z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) := by
              rw [Complex.add_conj]
            have hmul : z * starRingEnd ℂ z = ((Complex.normSq z : ℝ) : ℂ) := Complex.mul_conj z
            calc (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z))
                = Polynomial.X ^ 2 - Polynomial.C (z + starRingEnd ℂ z) * Polynomial.X +
                  Polynomial.C (z * starRingEnd ℂ z) := by simp only [map_add, map_mul]; ring
              _ = _ := by rw [hadd, hmul]
          rw [h1]
          simp only [Q, h2rc, hr_sq, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
            Polynomial.map_one, Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow,
            Complex.ofRealHom_eq_coe]
          have hs_cancel : (s : ℂ) * ((Complex.normSq z : ℝ) : ℂ) = 1 := by
            norm_cast; exact inv_mul_cancel₀ hnorm_pos.ne'
          have hC1 : Polynomial.C (s : ℂ) * Polynomial.C ((Complex.normSq z : ℝ) : ℂ) = 1 := by
            rw [← map_mul, hs_cancel, map_one]
          have hC2 : Polynomial.C ((2 * z.re * s : ℝ) : ℂ) =
              Polynomial.C (s : ℂ) * Polynomial.C ((2 * z.re : ℝ) : ℂ) := by
            rw [← map_mul]; congr 1; push_cast; ring
          rw [hC2]
          linear_combination -hC1
        -- Show Q ∣ q over ℝ via Polynomial.dvd_iff_isRoot over ℂ and polynomial division over ℝ
        have hQ_dvd_C : Q.map Complex.ofRealHom ∣ q.map Complex.ofRealHom := by
          rw [hQ_complex]
          have hd1 : (Polynomial.X - Polynomial.C z) ∣ q.map Complex.ofRealHom :=
            Polynomial.dvd_iff_isRoot.mpr hz
          have hconj_root : (q.map Complex.ofRealHom).IsRoot (starRingEnd ℂ z) := by
            change (q.map Complex.ofRealHom).eval (starRingEnd ℂ z) = 0
            have h1 := congrArg (starRingEnd ℂ) (show (q.map Complex.ofRealHom).eval z = 0 from hz)
            rw [Polynomial.eval_map, map_zero] at h1
            rw [Polynomial.eval_map]
            have h2 : starRingEnd ℂ (Polynomial.eval₂ Complex.ofRealHom z q) =
                Polynomial.eval₂ Complex.ofRealHom (starRingEnd ℂ z) q := by
              rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval₂_eq_sum_range]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [map_mul, map_pow, Complex.ofRealHom_eq_coe]
            rwa [← h2]
          have hd2 : (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) ∣ q.map Complex.ofRealHom :=
            Polynomial.dvd_iff_isRoot.mpr hconj_root
          have hne_conj : z ≠ starRingEnd ℂ z := by
            intro heq
            have h1 := congrArg Complex.im heq
            simp only [Complex.conj_im] at h1
            exact hzim (by linarith)
          have hcop : IsCoprime (Polynomial.X - Polynomial.C z) (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) := by
            refine ⟨-Polynomial.C ((z - starRingEnd ℂ z)⁻¹), Polynomial.C ((z - starRingEnd ℂ z)⁻¹), ?_⟩
            have hsub : z - starRingEnd ℂ z ≠ 0 := sub_ne_zero.mpr hne_conj
            calc -Polynomial.C ((z - starRingEnd ℂ z)⁻¹) * (Polynomial.X - Polynomial.C z) +
                Polynomial.C ((z - starRingEnd ℂ z)⁻¹) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z))
                = Polynomial.C ((z - starRingEnd ℂ z)⁻¹ * (z - starRingEnd ℂ z)) := by
                  simp only [map_mul, map_sub]; ring
              _ = Polynomial.C 1 := by congr 1; exact inv_mul_cancel₀ hsub
              _ = 1 := map_one _
          have hd_prod : (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) ∣
              q.map Complex.ofRealHom := hcop.mul_dvd hd1 hd2
          rcases hd_prod with ⟨pC, hpC⟩
          refine ⟨Polynomial.C ((s⁻¹ : ℝ) : ℂ) * pC, ?_⟩
          have hs_inv : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by norm_cast; exact mul_inv_cancel₀ hs_pos.ne'
          calc q.map Complex.ofRealHom
              = (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) * pC := hpC
            _ = Polynomial.C (s : ℂ) * ((Polynomial.X - Polynomial.C z) *
                  (Polynomial.X - Polynomial.C (starRingEnd ℂ z))) * (Polynomial.C ((s⁻¹ : ℝ) : ℂ) * pC) := by
                have hC : Polynomial.C (s : ℂ) * Polynomial.C ((s⁻¹ : ℝ) : ℂ) = 1 := by
                  rw [← map_mul, hs_inv, map_one]
                linear_combination -((Polynomial.X - Polynomial.C z) *
                  (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) * pC) * hC
        -- Descend divisibility Q ∣ q from ℂ[t] to ℝ[t] via Euclidean remainder
        have hQ_deg : Q.natDegree = 2 := by
          have h2 : (Polynomial.C (r ^ 2) * Polynomial.X ^ 2 : Polynomial ℝ).natDegree = 2 := by
            rw [Polynomial.natDegree_C_mul (sq_pos_of_pos hr_pos).ne', Polynomial.natDegree_X_pow]
          have h1 : (1 - Polynomial.C (2 * r * c) * Polynomial.X : Polynomial ℝ).natDegree < 2 := by
            have hle1 : (1 : Polynomial ℝ).natDegree ≤ 1 := by simp
            have hle2 : (Polynomial.C (2 * r * c) * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
              le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
            exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt (by omega) (by omega))
          dsimp only [Q]
          rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), h2]
        have hQ_ne0 : Q ≠ 0 := fun h0 => by rw [h0] at hQ_deg; simp at hQ_deg
        have hQ_dvd_R : Q ∣ q := by
          have hrem_deg : (q % Q).degree < Q.degree := Polynomial.degree_mod_lt q hQ_ne0
          have hrem_dvd_C : Q.map Complex.ofRealHom ∣ (q % Q).map Complex.ofRealHom := by
            have hdiv : q = Q * (q / Q) + q % Q := (EuclideanDomain.div_add_mod q Q).symm
            have hsub : (q % Q).map Complex.ofRealHom =
                q.map Complex.ofRealHom - Q.map Complex.ofRealHom * (q / Q).map Complex.ofRealHom := by
              have h1 := congrArg (Polynomial.map Complex.ofRealHom) hdiv
              simp only [Polynomial.map_add, Polynomial.map_mul] at h1
              linear_combination -h1
            rw [hsub]
            exact dvd_sub hQ_dvd_C (dvd_mul_right _ _)
          have hrem_C0 : (q % Q).map Complex.ofRealHom = 0 := by
            by_contra hnz
            have hle := Polynomial.degree_le_of_dvd hrem_dvd_C hnz
            rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective,
              Polynomial.degree_map_eq_of_injective Complex.ofReal_injective] at hle
            exact not_lt_of_ge hle hrem_deg
          have hrem0 : q % Q = 0 := by
            apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
            rw [hrem_C0, Polynomial.map_zero]
          exact EuclideanDomain.mod_eq_zero.mp hrem0
        rcases hQ_dvd_R with ⟨q', hq'⟩
        have hQ0 : Q.coeff 0 = 1 := by simp [Q]
        have hq'0 : q'.coeff 0 = 1 := by
          have h0 := congrArg (fun p : Polynomial ℝ => p.coeff 0) hq'
          simpa [hq0, hQ0] using h0.symm
        have hq'_ne0 : q' ≠ 0 := fun h0 => by rw [h0] at hq'0; simp at hq'0
        have hq'_deg : q'.natDegree + 2 = q.natDegree := by
          rw [hq', Polynomial.natDegree_mul hQ_ne0 hq'_ne0, hQ_deg]; omega
        have hq'_no_pos : ∀ r' : ℝ, 0 < r' → q'.eval r' ≠ 0 := by
          intro r' hr' h0
          apply hno_pos r' hr'
          rw [hq', Polynomial.eval_mul, h0, mul_zero]
        obtain ⟨M_Q, hMQ⟩ := poincare_quadratic ha hr_pos hc_lt1
        obtain ⟨M_q', hMq'⟩ := ih q'.natDegree (by omega) q' le_rfl hq'0 hq'_no_pos
        refine ⟨M_Q + M_q', fun M hM j hj => ?_⟩
        have hsplit : M = (M - M_Q) + M_Q := by omega
        have hmul_eq : (1 + Polynomial.C a * Polynomial.X) ^ M * q =
            ((1 + Polynomial.C a * Polynomial.X) ^ (M - M_Q) * q') *
            ((1 + Polynomial.C a * Polynomial.X) ^ M_Q * Q) := by
          conv_lhs => rw [hsplit, pow_add, hq']
          ring
        rw [hmul_eq]
        have hpow_ne : ∀ m : ℕ, (1 + Polynomial.C a * Polynomial.X) ^ m ≠ 0 := fun m h0 => by
          have := (one_add_mul_X_pow_pos_coeffs ha m).2 0 (Nat.zero_le m)
          rw [h0] at this; simp at this
        have hdeg1 : ((1 + Polynomial.C a * Polynomial.X) ^ (M - M_Q) * q').natDegree =
            (M - M_Q) + q'.natDegree := by
          rw [Polynomial.natDegree_mul (hpow_ne _) hq'_ne0, (one_add_mul_X_pow_pos_coeffs ha _).1]
        have hdeg2 : ((1 + Polynomial.C a * Polynomial.X) ^ M_Q * Q).natDegree = M_Q + 2 := by
          rw [Polynomial.natDegree_mul (hpow_ne _) hQ_ne0, (one_add_mul_X_pow_pos_coeffs ha _).1, hQ_deg]
        have hpos1 : ∀ i ≤ ((1 + Polynomial.C a * Polynomial.X) ^ (M - M_Q) * q').natDegree,
            0 < ((1 + Polynomial.C a * Polynomial.X) ^ (M - M_Q) * q').coeff i := by
          intro i hi; rw [hdeg1] at hi; exact hMq' (M - M_Q) (by omega) i hi
        have hpos2 : ∀ i ≤ ((1 + Polynomial.C a * Polynomial.X) ^ M_Q * Q).natDegree,
            0 < ((1 + Polynomial.C a * Polynomial.X) ^ M_Q * Q).coeff i := by
          intro i hi; rw [hdeg2] at hi; exact hMQ M_Q le_rfl i hi
        have hres := poly_pos_coeffs_mul hpos1 hpos2
        exact hres.2 j (by rw [hres.1, hdeg1, hdeg2]; omega)

/-- **C02 — Lemma 3.1 (Section 3):**
Elementary Poincar\'e positivity lemma over any subfield `K \subseteq \mathbb{R}`. -/
theorem lemma_3_1_poincare_proved (K : Subfield ℝ) (q : Polynomial K) (a : K)
    (hq0 : q.coeff 0 = 1)
    (hno_pos : ∀ r : ℝ, 0 < r → (q.map (algebraMap K ℝ)).eval r ≠ 0)
    (ha : 0 < (a : ℝ)) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ j : ℕ, j ≤ M + q.natDegree →
      0 < ((((1 + Polynomial.C a * Polynomial.X) ^ M * q).coeff j : K) : ℝ) := by
  let qR : Polynomial ℝ := q.map (algebraMap K ℝ)
  have hqR0 : qR.coeff 0 = 1 := by simp [qR, hq0]
  have hqR_deg : qR.natDegree = q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Subtype.val_injective q
  obtain ⟨M₀, hM₀⟩ := poincare_real (a : ℝ) ha qR.natDegree qR le_rfl hqR0 hno_pos
  refine ⟨M₀, fun M hM j hj => ?_⟩
  have hmap : (((1 + Polynomial.C a * Polynomial.X) ^ M * q).coeff j : ℝ) =
      ((1 + Polynomial.C (a : ℝ) * Polynomial.X) ^ M * qR).coeff j := by
    have h1 : (((1 + Polynomial.C a * Polynomial.X) ^ M * q).map (algebraMap K ℝ)) =
        (1 + Polynomial.C (a : ℝ) * Polynomial.X) ^ M * qR := by
      simp only [qR, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
        Polynomial.map_C, Polynomial.map_X]; rfl
    rw [← h1, Polynomial.coeff_map]; rfl
  rw [hmap]
  exact hM₀ M hM j (by omega)

/-! ### Part 2: Lemma 3.2 (Primitive positive polynomial multiple with prescribed Perron root) -/

/-- Elementary coefficient bound for the reciprocal power series `1 / q^*(t)` when every complex
root of `q^*(t)` satisfies `|\zeta| \ge 1 / \rho_*`. -/
private lemma inv_poly_coeff_growth (q : Polynomial ℂ) (hq0 : q.coeff 0 = 1)
    (ρStar : ℝ) (hρStar : 0 < ρStar)
    (hroots : ∀ ζ : ℂ, q.eval ζ = 0 → 1 / ρStar ≤ ‖ζ‖) :
    ∀ n : ℕ, ‖PowerSeries.coeff n (q : PowerSeries ℂ)⁻¹‖ ≤ ((n + 1 : ℝ) ^ q.natDegree) * ρStar ^ n := by
  -- Induct on q.natDegree
  suffices h : ∀ (d : ℕ) (p : Polynomial ℂ), p.natDegree ≤ d → p.coeff 0 = 1 →
      (∀ ζ : ℂ, p.eval ζ = 0 → 1 / ρStar ≤ ‖ζ‖) →
      ∀ n : ℕ, ‖PowerSeries.coeff n (p : PowerSeries ℂ)⁻¹‖ ≤ ((n + 1 : ℝ) ^ p.natDegree) * ρStar ^ n by
    exact h q.natDegree q le_rfl hq0 hroots
  intro d
  induction d with
  | zero =>
    intro p hdeg hp0 _ n
    have hp1 : p = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg), hp0, map_one]
    subst hp1
    simp only [Polynomial.coe_one, inv_one, Polynomial.natDegree_one, pow_zero, one_mul]
    cases n with
    | zero => simp
    | succ n' => simp [PowerSeries.coeff_one]; positivity
  | succ d ih =>
    intro p hdeg hp0 hpr n
    by_cases hpdeg0 : p.natDegree = 0
    · have hp1 : p = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hpdeg0, hp0, map_one]
      subst hp1
      simp only [Polynomial.coe_one, inv_one, Polynomial.natDegree_one, pow_zero, one_mul]
      cases n with
      | zero => simp
      | succ n' => simp; positivity
    · have hp_pos_deg : 0 < p.degree := by
        rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0] at hp0; simp at hp0)]
        exact_mod_cast Nat.pos_of_ne_zero hpdeg0
      obtain ⟨ζ, hζ⟩ := Complex.exists_root hp_pos_deg
      have hζ_ne0 : ζ ≠ 0 := by
        intro h0; subst h0
        have h1 : p.eval 0 = 0 := hζ
        rw [← Polynomial.coeff_zero_eq_eval_zero, hp0] at h1; simp at h1
      let α : ℂ := ζ⁻¹
      have hα_norm : ‖α‖ ≤ ρStar := by
        have h1 : 1 / ρStar ≤ ‖ζ‖ := hpr ζ hζ
        have hζp : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ_ne0
        rw [norm_inv]
        have := (one_div_le hρStar hζp).mp h1
        simpa [one_div] using this
      have hlin_eq : (1 - Polynomial.C α * Polynomial.X) = -Polynomial.C α * (Polynomial.X - Polynomial.C ζ) := by
        have hαζ : α * ζ = 1 := inv_mul_cancel₀ hζ_ne0
        calc 1 - Polynomial.C α * Polynomial.X
            = Polynomial.C (α * ζ) - Polynomial.C α * Polynomial.X := by rw [hαζ, map_one]
          _ = -Polynomial.C α * (Polynomial.X - Polynomial.C ζ) := by rw [map_mul]; ring
      have hdvd : (1 - Polynomial.C α * Polynomial.X) ∣ p := by
        rw [hlin_eq]
        rcases Polynomial.dvd_iff_isRoot.mpr hζ with ⟨p', hp'⟩
        have hα_ne0 : α ≠ 0 := inv_ne_zero hζ_ne0
        refine ⟨-Polynomial.C α⁻¹ * p', ?_⟩
        rw [hp']
        have hC : (-Polynomial.C α) * (-Polynomial.C α⁻¹) = (1 : Polynomial ℂ) := by
          rw [neg_mul_neg, ← map_mul, mul_inv_cancel₀ hα_ne0, map_one]
        linear_combination -((Polynomial.X - Polynomial.C ζ) * p') * hC
      rcases hdvd with ⟨p', hp'⟩
      have hp'0 : p'.coeff 0 = 1 := by
        have h0 := congrArg (fun f : Polynomial ℂ => f.coeff 0) hp'
        simpa [hp0] using h0.symm
      have hp'_ne0 : p' ≠ 0 := fun h0 => by rw [h0] at hp'0; simp at hp'0
      have hlin_deg : (1 - Polynomial.C α * Polynomial.X).natDegree = 1 := by
        have hα_ne0 : α ≠ 0 := inv_ne_zero hζ_ne0
        rw [sub_eq_add_neg, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · rw [Polynomial.natDegree_neg, Polynomial.natDegree_C_mul hα_ne0, Polynomial.natDegree_X]
        · rw [Polynomial.natDegree_neg, Polynomial.natDegree_C_mul hα_ne0, Polynomial.natDegree_X]; simp
      have hlin_ne0 : (1 - Polynomial.C α * Polynomial.X) ≠ 0 := fun h0 => by
        rw [h0] at hlin_deg; simp at hlin_deg
      have hp'_deg : p'.natDegree + 1 = p.natDegree := by
        rw [hp', Polynomial.natDegree_mul hlin_ne0 hp'_ne0, hlin_deg]; omega
      have hp'_roots : ∀ w : ℂ, p'.eval w = 0 → 1 / ρStar ≤ ‖w‖ := by
        intro w hw; apply hpr w; rw [hp', Polynomial.eval_mul, hw, mul_zero]
      -- In PowerSeries ℂ: p⁻¹ = (1 - α X)⁻¹ * (p')⁻¹
      have hgeom : ((1 - Polynomial.C α * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ)⁻¹ =
          PowerSeries.mk (fun k => α ^ k) := by
        have hmul : ((1 - Polynomial.C α * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) *
            PowerSeries.mk (fun k => α ^ k) = 1 := by
          ext k
          simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
            Polynomial.coe_X, sub_mul, one_mul, map_sub, PowerSeries.coeff_mk]
          cases k with
          | zero => simp [PowerSeries.coeff_mul]
          | succ k' =>
            have hX : PowerSeries.coeff (k' + 1)
                (PowerSeries.C α * PowerSeries.X * PowerSeries.mk (fun m => α ^ m)) =
                α * α ^ k' := by
              rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
            rw [hX, pow_succ', sub_self, PowerSeries.coeff_one]
            simp
        have hu : IsUnit ((1 - Polynomial.C α * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) :=
          isUnit_iff_exists_inv.mpr ⟨_, hmul⟩
        exact hu.mul_left_cancel (by rw [PowerSeries.mul_inv_cancel _ (by simp), hmul])
      have hpinv : (p : PowerSeries ℂ)⁻¹ =
          PowerSeries.mk (fun k => α ^ k) * (p' : PowerSeries ℂ)⁻¹ := by
        have hp_coe : (p : PowerSeries ℂ) =
            ((1 - Polynomial.C α * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) * (p' : PowerSeries ℂ) := by
          rw [hp', Polynomial.coe_mul]
        have hmul : (p : PowerSeries ℂ) * (PowerSeries.mk (fun k => α ^ k) * (p' : PowerSeries ℂ)⁻¹) = 1 := by
          rw [hp_coe, ← hgeom]
          calc ((1 - Polynomial.C α * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) * (p' : PowerSeries ℂ) *
              (((1 - Polynomial.C α * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ)⁻¹ * (p' : PowerSeries ℂ)⁻¹)
              = (((1 - Polynomial.C α * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) *
                 ((1 - Polynomial.C α * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ)⁻¹) *
                ((p' : PowerSeries ℂ) * (p' : PowerSeries ℂ)⁻¹) := by ring
            _ = 1 * 1 := by
                rw [PowerSeries.mul_inv_cancel _ (by simp),
                  PowerSeries.mul_inv_cancel _ (by simp [Polynomial.constantCoeff_coe, hp'0])]
            _ = 1 := one_mul 1
        have hu : IsUnit (p : PowerSeries ℂ) := isUnit_iff_exists_inv.mpr ⟨_, hmul⟩
        exact hu.mul_left_cancel (by
          rw [PowerSeries.mul_inv_cancel _ (by simp [Polynomial.constantCoeff_coe, hp0]), hmul])
      rw [hpinv, PowerSeries.coeff_mul]
      calc ‖∑ x ∈ Finset.antidiagonal n,
            PowerSeries.coeff x.1 (PowerSeries.mk fun k => α ^ k) *
            PowerSeries.coeff x.2 (p' : PowerSeries ℂ)⁻¹‖
          ≤ ∑ x ∈ Finset.antidiagonal n,
            ‖PowerSeries.coeff x.1 (PowerSeries.mk fun k => α ^ k) *
             PowerSeries.coeff x.2 (p' : PowerSeries ℂ)⁻¹‖ := norm_sum_le _ _
        _ ≤ ∑ x ∈ Finset.antidiagonal n, ((n + 1 : ℝ) ^ p'.natDegree) * ρStar ^ n := by
            refine Finset.sum_le_sum fun x hx => ?_
            rw [Finset.mem_antidiagonal] at hx
            rw [norm_mul, PowerSeries.coeff_mk, norm_pow]
            have h1 : ‖α‖ ^ x.1 ≤ ρStar ^ x.1 := pow_le_pow_left₀ (norm_nonneg _) hα_norm x.1
            have h2 := ih p' (by omega) hp'0 hp'_roots x.2
            have h3 : (x.2 + 1 : ℝ) ^ p'.natDegree ≤ (n + 1 : ℝ) ^ p'.natDegree := by
              gcongr; exact_mod_cast (by omega : x.2 ≤ n)
            calc ‖α‖ ^ x.1 * ‖PowerSeries.coeff x.2 (p' : PowerSeries ℂ)⁻¹‖
                ≤ ρStar ^ x.1 * (((x.2 + 1 : ℝ) ^ p'.natDegree) * ρStar ^ x.2) :=
                  mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
              _ ≤ ρStar ^ x.1 * (((n + 1 : ℝ) ^ p'.natDegree) * ρStar ^ x.2) := by
                  gcongr
              _ = ((n + 1 : ℝ) ^ p'.natDegree) * ρStar ^ (x.1 + x.2) := by rw [pow_add]; ring
              _ = ((n + 1 : ℝ) ^ p'.natDegree) * ρStar ^ n := by rw [hx]
        _ = ((n + 1 : ℝ) ^ p.natDegree) * ρStar ^ n := by
            rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, ← hp'_deg, pow_succ']
            push_cast; ring

/-- Any open interval `(L, U) \subset \mathbb{R}` contains an element of `K` avoiding any finite set `S`. -/
private lemma exists_subfield_mem_Ioo_avoiding (K : Subfield ℝ) {L U : ℝ} (hLU : L < U)
    (S : Finset ℝ) : ∃ x : K, L < (x : ℝ) ∧ (x : ℝ) < U ∧ (x : ℝ) ∉ S := by
  let N : ℕ := S.card + 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  -- Pick N - 1 distinct rationals inside (L, U) using density of ℚ in ℝ
  have hpts : ∀ t : Fin (S.card + 1), ∃ q : ℚ,
      L + ((t.val : ℝ) / (N : ℝ)) * (U - L) < (q : ℝ) ∧
      (q : ℝ) < L + (((t.val + 1 : ℕ) : ℝ) / (N : ℝ)) * (U - L) := by
    intro t
    have hlt : L + ((t.val : ℝ) / (N : ℝ)) * (U - L) <
        L + (((t.val + 1 : ℕ) : ℝ) / (N : ℝ)) * (U - L) := by
      have h1 : (t.val : ℝ) / (N : ℝ) < ((t.val + 1 : ℕ) : ℝ) / (N : ℝ) := by
        apply div_lt_div_of_pos_right _ hN_pos
        exact_mod_cast Nat.lt_succ_self t.val
      nlinarith
    exact exists_rat_btwn hlt
  choose qf hqf using hpts
  have hinj : Function.Injective (fun t : Fin (S.card + 1) => (qf t : ℝ)) := by
    intro t₁ t₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : (t₁.val + 1 : ℕ) ≤ t₂.val := hlt
      have hstep : (((t₁.val + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ (t₂.val : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hle) hN_pos.le
      have h1 := (hqf t₁).2
      have h2 := (hqf t₂).1
      nlinarith
    · have hle : (t₂.val + 1 : ℕ) ≤ t₁.val := hgt
      have hstep : (((t₂.val + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ (t₁.val : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hle) hN_pos.le
      have h1 := (hqf t₂).2
      have h2 := (hqf t₁).1
      nlinarith
  have hcard : (Finset.univ.image (fun t : Fin (S.card + 1) => (qf t : ℝ))).card = S.card + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hnot_sub : ¬ Finset.univ.image (fun t : Fin (S.card + 1) => (qf t : ℝ)) ⊆ S := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  rw [Finset.not_subset] at hnot_sub
  rcases hnot_sub with ⟨y, hy_img, hy_notS⟩
  rcases Finset.mem_image.mp hy_img with ⟨t, _, rfl⟩
  have hL_lt : L < (qf t : ℝ) := by
    have h0 : (0 : ℝ) ≤ ((t.val : ℝ) / (N : ℝ)) * (U - L) := by positivity
    linarith [(hqf t).1]
  have hU_gt : (qf t : ℝ) < U := by
    have h1 : (((t.val + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ 1 := by
      rw [div_le_one hN_pos]
      exact_mod_cast (show t.val + 1 ≤ N by have := t.isLt; dsimp only [N]; omega)
    nlinarith [(hqf t).2]
  have hq_mem : ((qf t : ℚ) : ℝ) ∈ K := by
    rw [Rat.cast_def]
    exact K.div_mem (intCast_mem K (qf t).num) (natCast_mem K (qf t).den)
  refine ⟨⟨(qf t : ℝ), hq_mem⟩, hL_lt, hU_gt, hy_notS⟩

/-- **C03 — Lemma 3.2 (Section 3):**
Primitive positive polynomial multiple with prescribed Perron root `\rho_D \in (\varrho - \eta, \varrho + \eta)`
and avoiding a finite forbidden set `\mathcal{F} \subset \mathbb{C} \setminus \{0\}`. -/
theorem lemma_3_2_prim_mult_proved (K : Subfield ℝ) (qStar : Polynomial K)
    (hdStar : 1 ≤ qStar.natDegree) (hq0 : qStar.coeff 0 = 1)
    (hq_pos : ∀ j : ℕ, j ≤ qStar.natDegree → 0 < ((qStar.coeff j : K) : ℝ))
    (ρStar ϱ η : ℝ) (hρStar : 0 < ρStar) (hϱ : ρStar < ϱ)
    (hη0 : 0 < η) (hη1 : η < ϱ - ρStar)
    (hroots : ∀ ζ : ℂ, (qStar.map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval ζ = 0 →
      1 / ρStar ≤ ‖ζ‖)
    (F : Finset ℂ) (hF0 : (0 : ℂ) ∉ F) :
    ∃ (m₀ : ℕ) (D_fam Dhat_fam : ℕ → Polynomial K),
      (∀ m : ℕ, m₀ ≤ m →
        let D := D_fam m
        let Dhat := Dhat_fam m
        (∀ j : ℕ, (m + 1 ≤ j ∧ j ≤ m + 1 + 2 * qStar.natDegree) → 0 < ((D.coeff j : K) : ℝ)) ∧
        (∀ j : ℕ, ¬ (m + 1 ≤ j ∧ j ≤ m + 1 + 2 * qStar.natDegree) → D.coeff j = 0) ∧
        1 - D = qStar * Dhat ∧
        Dhat.coeff 0 = 1 ∧
        (∀ ζ ∈ F, (Dhat.map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval ζ ≠ 0) ∧
        (∃ ρD : ℝ, ϱ - η < ρD ∧ ρD < ϱ + η ∧
          (D.map (algebraMap K ℝ)).eval (1 / ρD) = 1 ∧
          (D.map (algebraMap K ℝ)).derivative.eval (1 / ρD) ≠ 0 ∧
          ∀ z : ℂ, (D.map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval z = 1 →
            z ≠ ((1 / ρD : ℝ) : ℂ) → 1 / ρD < ‖z‖)) ∧
      (∀ r₁ : ℝ, ϱ + η < r₁ →
        ∃ C : ℝ, 0 < C ∧ ∀ m' : ℕ, m₀ ≤ m' →
          ∑ j ∈ Finset.Icc (m' + 1) (m' + 1 + 2 * qStar.natDegree),
            (((D_fam m').coeff j : K) : ℝ) * r₁⁻¹ ^ j ≤ C * (ϱ / r₁) ^ m') := by
  let dStar : ℕ := qStar.natDegree
  -- 1. Pick c ∈ K_+ with -1/c ∉ F
  have hc_ex : ∃ c : K, 0 < (c : ℝ) ∧ (∀ ζ ∈ F, 1 + ((c : ℝ) : ℂ) * ζ ≠ 0) := by
    let bad : Finset ℝ := F.image (fun ζ => (-(ζ⁻¹)).re)
    obtain ⟨c, hc_pos, _, hc_notbad⟩ := exists_subfield_mem_Ioo_avoiding K (show (0 : ℝ) < 1 by norm_num) bad
    refine ⟨c, hc_pos, fun ζ hζ heq => ?_⟩
    have hζ_ne0 : ζ ≠ 0 := fun h0 => hF0 (h0 ▸ hζ)
    have hc_eq : ((c : ℝ) : ℂ) = -(ζ⁻¹) := by
      have h1 : ((c : ℝ) : ℂ) * ζ = -1 := eq_neg_of_add_eq_zero_right (by simpa [add_comm] using heq)
      calc ((c : ℝ) : ℂ) = ((c : ℝ) : ℂ) * ζ * ζ⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hζ_ne0, mul_one]
        _ = (-1) * ζ⁻¹ := by rw [h1]
        _ = -(ζ⁻¹) := by ring
    have hre : (c : ℝ) = (-(ζ⁻¹)).re := by
      have := congrArg Complex.re hc_eq
      simpa using this
    exact hc_notbad (Finset.mem_image.mpr ⟨ζ, hζ, hre.symm⟩)
  rcases hc_ex with ⟨c, hc_pos, hc_avoid⟩
  -- 2. Power series 1 / qStar and its truncations
  let qInv : PowerSeries K := (qStar : PowerSeries K)⁻¹
  let truncQ (m : ℕ) : Polynomial K :=
    ∑ n ∈ Finset.range (m + 1), Polynomial.C (PowerSeries.coeff n qInv) * Polynomial.X ^ n
  let qR : Polynomial ℝ := qStar.map (algebraMap K ℝ)
  have hqR_deg : qR.natDegree = dStar := Polynomial.natDegree_map_eq_of_injective Subtype.val_injective qStar
  have hqR_pos : ∀ j ≤ dStar, 0 < qR.coeff j := fun j hj => by
    rw [Polynomial.coeff_map]; exact hq_pos j hj
  -- Product P_c(t) = (1 + c t)^dStar * qStar(t) has strictly positive coeffs on [0, 2*dStar]
  let Pc : Polynomial K := (1 + Polynomial.C c * Polynomial.X) ^ dStar * qStar
  let PcR : Polynomial ℝ := Pc.map (algebraMap K ℝ)
  have hPcR_eq : PcR = (1 + Polynomial.C (c : ℝ) * Polynomial.X) ^ dStar * qR := by
    simp only [PcR, Pc, qR, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
      Polynomial.map_C, Polynomial.map_X]; rfl
  have hPcR_pos_deg : PcR.natDegree = 2 * dStar ∧ ∀ j ≤ 2 * dStar, 0 < PcR.coeff j := by
    rw [hPcR_eq]
    have h1 := one_add_mul_X_pow_pos_coeffs hc_pos dStar
    have hmul := poly_pos_coeffs_mul
      (fun j hj => h1.2 j (by rwa [h1.1] at hj))
      (fun j hj => hqR_pos j (by rwa [hqR_deg] at hj))
    rw [h1.1, hqR_deg] at hmul
    refine ⟨by omega, fun j hj => hmul.2 j (by omega)⟩
  -- Minimum positive coefficient p_min of PcR on [0, 2*dStar]
  let pMin : ℝ := (Finset.range (2 * dStar + 1)).inf' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun j => PcR.coeff j)
  have hpMin_pos : 0 < pMin :=
    (Finset.lt_inf'_iff _).mpr fun j hj =>
      hPcR_pos_deg.2 j (by rw [Finset.mem_range] at hj; omega)
  have hpMin_le : ∀ j ≤ 2 * dStar, pMin ≤ PcR.coeff j := fun j hj =>
    Finset.inf'_le (fun i => PcR.coeff i) (Finset.mem_range.mpr (by omega))
  -- 3. Growth bound on coefficients of qInv: |γ_n| ≤ C' * ρ'^n for ρ' ∈ (ρStar, ϱ - η)
  let ρ' : ℝ := (ρStar + (ϱ - η)) / 2
  have hρ'_gt : ρStar < ρ' := by dsimp only [ρ']; linarith
  have hρ'_lt : ρ' < ϱ - η := by dsimp only [ρ']; linarith
  have hρ'_pos : 0 < ρ' := lt_trans hρStar hρ'_gt
  have hϱ_pos : 0 < ϱ := lt_trans hρStar hϱ
  have hC'_ex : ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, |((PowerSeries.coeff n qInv : K) : ℝ)| ≤ C' * ρ' ^ n := by
    have hqC_deg : (qStar.map (Complex.ofRealHom.comp (algebraMap K ℝ))).natDegree = dStar :=
      Polynomial.natDegree_map_eq_of_injective (Complex.ofReal_injective.comp Subtype.val_injective) qStar
    have hqC0 : (qStar.map (Complex.ofRealHom.comp (algebraMap K ℝ))).coeff 0 = 1 := by simp [hq0]
    have hgrowth := inv_poly_coeff_growth (qStar.map (Complex.ofRealHom.comp (algebraMap K ℝ)))
      hqC0 ρStar hρStar hroots
    have hmap_inv : (PowerSeries.map (Complex.ofRealHom.comp (algebraMap K ℝ)) qInv) =
        ((qStar.map (Complex.ofRealHom.comp (algebraMap K ℝ)) : Polynomial ℂ) : PowerSeries ℂ)⁻¹ := by
      have hmul : ((qStar.map (Complex.ofRealHom.comp (algebraMap K ℝ)) : Polynomial ℂ) : PowerSeries ℂ) *
          PowerSeries.map (Complex.ofRealHom.comp (algebraMap K ℝ)) qInv = 1 := by
        have h1 : (qStar : PowerSeries K) * qInv = 1 :=
          PowerSeries.mul_inv_cancel _ (by simp [Polynomial.constantCoeff_coe, hq0])
        have h2 := congrArg (PowerSeries.map (Complex.ofRealHom.comp (algebraMap K ℝ))) h1
        rw [map_mul, map_one] at h2
        have h3 : PowerSeries.map (Complex.ofRealHom.comp (algebraMap K ℝ)) (qStar : PowerSeries K) =
            ((qStar.map (Complex.ofRealHom.comp (algebraMap K ℝ)) : Polynomial ℂ) : PowerSeries ℂ) := by
          ext n; simp [Polynomial.coeff_coe]
        rwa [h3] at h2
      have hu : IsUnit ((qStar.map (Complex.ofRealHom.comp (algebraMap K ℝ)) : Polynomial ℂ) : PowerSeries ℂ) :=
        isUnit_iff_exists_inv.mpr ⟨_, hmul⟩
      have hcc_nz : PowerSeries.constantCoeff
          ((qStar.map (Complex.ofRealHom.comp (algebraMap K ℝ)) : Polynomial ℂ) : PowerSeries ℂ) ≠ 0 := by
        rw [Polynomial.constantCoeff_coe, hqC0]; exact one_ne_zero
      exact (hu.mul_left_cancel (by
        rw [PowerSeries.mul_inv_cancel _ hcc_nz, hmul])).symm
    -- Bound (n + 1)^dStar * (ρStar / ρ')^n ≤ C' via tendsto_pow_const_mul_const_pow_of_lt_one
    have hratio_lt1 : ρStar / ρ' < 1 := (div_lt_one hρ'_pos).mpr hρ'_gt
    have hratio_nn : 0 ≤ ρStar / ρ' := (div_pos hρStar hρ'_pos).le
    have htend : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℝ) ^ dStar) * (ρStar / ρ') ^ n)
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ dStar * (ρStar / ρ') ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_const_mul_const_pow_of_lt_one dStar hratio_nn hratio_lt1
      have h2 := (Filter.tendsto_add_atTop_iff_nat 1).mpr h1
      have heq : (fun n : ℕ => ((n + 1 : ℝ) ^ dStar) * (ρStar / ρ') ^ n) =
          fun n : ℕ => ((ρStar / ρ')⁻¹) * (((n + 1 : ℕ) : ℝ) ^ dStar * (ρStar / ρ') ^ (n + 1)) := by
        ext n; push_cast; rw [pow_succ']; field_simp [(div_pos hρStar hρ'_pos).ne']
      rw [heq]
      simpa using h2.const_mul (ρStar / ρ')⁻¹
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend 1 zero_lt_one)
    let C' : ℝ := max 1 ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
      (fun n => ((n + 1 : ℝ) ^ dStar) * (ρStar / ρ') ^ n))
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨C', hC'_pos, fun n => ?_⟩
    have hnorm_eq : |((PowerSeries.coeff n qInv : K) : ℝ)| =
        ‖PowerSeries.coeff n ((qStar.map (Complex.ofRealHom.comp (algebraMap K ℝ)) : Polynomial ℂ) : PowerSeries ℂ)⁻¹‖ := by
      rw [← hmap_inv, PowerSeries.coeff_map]
      simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]; rfl
    rw [hnorm_eq]
    have hbound1 : ‖PowerSeries.coeff n ((qStar.map (Complex.ofRealHom.comp (algebraMap K ℝ)) : Polynomial ℂ) : PowerSeries ℂ)⁻¹‖ ≤
        ((n + 1 : ℝ) ^ dStar) * ρStar ^ n := by
      simpa [hqC_deg] using hgrowth n
    have hbound2 : ((n + 1 : ℝ) ^ dStar) * (ρStar / ρ') ^ n ≤ C' := by
      by_cases hn : n ≤ N₀
      · have hn_mem : n ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
        exact le_trans (Finset.le_sup' (f := fun i : ℕ => ((i + 1 : ℝ) ^ dStar) * (ρStar / ρ') ^ i) hn_mem)
          (le_max_right _ _)
      · have hdist := hN₀ n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
        exact le_trans hdist.le (le_max_left _ _)
    have hmul : ((n + 1 : ℝ) ^ dStar) * ρStar ^ n = (((n + 1 : ℝ) ^ dStar) * (ρStar / ρ') ^ n) * ρ' ^ n := by
      rw [div_pow]; field_simp [hρ'_pos.ne']
    rw [hmul] at hbound1
    exact le_trans hbound1 (mul_le_mul_of_nonneg_right hbound2 (by positivity))
  rcases hC'_ex with ⟨C', hC'_pos, hγ_bound⟩
  -- 4. Compute β_j = -(qStar * truncQ m).coeff j and bound |β_j| ≤ C₀ * ρ'^m
  let qSum : ℝ := ∑ i ∈ Finset.range (dStar + 1), qR.coeff i
  have hqSum_pos : 0 < qSum := by
    have h0 : 0 < qR.coeff 0 := hqR_pos 0 (Nat.zero_le _)
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (fun i hi => (hqR_pos i (by rw [Finset.mem_range] at hi; omega)).le)
      (Finset.mem_range.mpr (by omega)))
  let M_rho : ℝ := max 1 ((ρ'⁻¹) ^ dStar)
  have hM_rho_pos : 0 < M_rho := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C₀ : ℝ := qSum * C' * M_rho
  have hC₀_pos : 0 < C₀ := mul_pos (mul_pos hqSum_pos hC'_pos) hM_rho_pos
  have hrem_props : ∀ (m : ℕ),
      (∀ j ≤ m, (qStar * truncQ m).coeff j = (1 : Polynomial K).coeff j) ∧
      (∀ j : ℕ, m + dStar < j → (qStar * truncQ m).coeff j = 0) ∧
      (∀ j : ℕ, m + 1 ≤ j → j ≤ m + dStar →
        |(((qStar * truncQ m).coeff j : K) : ℝ)| ≤ C₀ * ρ' ^ m) := by
    intro m
    have htrunc_coeff : ∀ k : ℕ, (truncQ m).coeff k = if k ≤ m then PowerSeries.coeff k qInv else 0 := by
      intro k
      simp only [truncQ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hk : k ≤ m
      · rw [Finset.sum_eq_single k]
        · simp [hk]
        · intro b _ hbk; simp [Ne.symm hbk]
        · intro hk'; exact absurd (Finset.mem_range.mpr (by omega)) hk'
      · simp only [hk, ite_false]
        apply Finset.sum_eq_zero; intro b hb
        rw [Finset.mem_range] at hb
        simp [show k ≠ b by omega]
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      have h1 : (qStar : PowerSeries K) * qInv = 1 :=
        PowerSeries.mul_inv_cancel _ (by simp [Polynomial.constantCoeff_coe, hq0])
      have h2 := congrArg (PowerSeries.coeff j) h1
      rw [PowerSeries.coeff_mul] at h2
      rw [Polynomial.coeff_mul]
      have hsum_eq : ∑ x ∈ Finset.antidiagonal j, qStar.coeff x.1 * (truncQ m).coeff x.2 =
          ∑ x ∈ Finset.antidiagonal j, PowerSeries.coeff x.1 (qStar : PowerSeries K) * PowerSeries.coeff x.2 qInv := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_antidiagonal] at hx
        rw [htrunc_coeff x.2, ite_eq_left (by omega), Polynomial.coeff_coe]
      rw [hsum_eq, h2]
      cases j with
      | zero => simp
      | succ j' => simp [Polynomial.coeff_one, PowerSeries.coeff_one]
    · intro j hj
      rw [Polynomial.coeff_mul]
      apply Finset.sum_eq_zero; intro x hx
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx1 : dStar < x.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hx1, zero_mul]
      · rw [htrunc_coeff x.2, ite_eq_right (by omega), mul_zero]
    · intro j hj1 hj2
      rw [Polynomial.coeff_mul]
      push_cast
      have hle1 : |∑ x ∈ Finset.antidiagonal j, ((qStar.coeff x.1 : K) : ℝ) * (((truncQ m).coeff x.2 : K) : ℝ)| ≤
          ∑ x ∈ Finset.antidiagonal j, |((qStar.coeff x.1 : K) : ℝ) * (((truncQ m).coeff x.2 : K) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      have hle2 : ∑ x ∈ Finset.antidiagonal j, |((qStar.coeff x.1 : K) : ℝ) * (((truncQ m).coeff x.2 : K) : ℝ)| ≤
          ∑ x ∈ Finset.antidiagonal j,
            if x.1 ≤ dStar ∧ x.2 ≤ m then qR.coeff x.1 * (C' * M_rho * ρ' ^ m) else 0 := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [Finset.mem_antidiagonal] at hx
        by_cases hcond : x.1 ≤ dStar ∧ x.2 ≤ m
        · rw [ite_eq_left hcond, abs_mul, htrunc_coeff x.2, ite_eq_left hcond.2]
          have hq_eq : ((qStar.coeff x.1 : K) : ℝ) = qR.coeff x.1 := by
            dsimp only [qR]; rw [Polynomial.coeff_map]; rfl
          rw [hq_eq, abs_of_pos (hqR_pos x.1 hcond.1)]
          have he_le : m - x.2 ≤ dStar := by omega
          have hpow_eq : ρ' ^ x.2 = (ρ'⁻¹) ^ (m - x.2) * ρ' ^ m := by
            have hadd : x.2 + (m - x.2) = m := Nat.add_sub_cancel' hcond.2
            calc ρ' ^ x.2 = (ρ'⁻¹) ^ (m - x.2) * (ρ' ^ (m - x.2) * ρ' ^ x.2) := by
                  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ'_pos.ne', one_pow, one_mul]
              _ = (ρ'⁻¹) ^ (m - x.2) * ρ' ^ m := by rw [← pow_add, add_comm, hadd]
          have hpow_le : ρ' ^ x.2 ≤ M_rho * ρ' ^ m := by
            rw [hpow_eq]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            by_cases h1 : ρ'⁻¹ ≤ 1
            · exact le_trans (pow_le_one₀ (by positivity) h1) (le_max_left _ _)
            · push Not at h1
              exact le_trans (pow_le_pow_right₀ h1.le he_le) (le_max_right _ _)
          have hgam : |((PowerSeries.coeff x.2 qInv : K) : ℝ)| ≤ C' * M_rho * ρ' ^ m := by
            calc |((PowerSeries.coeff x.2 qInv : K) : ℝ)| ≤ C' * ρ' ^ x.2 := hγ_bound x.2
              _ ≤ C' * (M_rho * ρ' ^ m) := mul_le_mul_of_nonneg_left hpow_le hC'_pos.le
              _ = C' * M_rho * ρ' ^ m := by ring
          exact mul_le_mul_of_nonneg_left hgam (hqR_pos x.1 hcond.1).le
        · rw [ite_eq_right hcond]
          rcases not_and_or.mp hcond with h1 | h2
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : dStar < x.1)]; simp
          · rw [htrunc_coeff x.2, ite_eq_right h2]; simp
      have hle3 : ∑ x ∈ Finset.antidiagonal j,
          (if x.1 ≤ dStar ∧ x.2 ≤ m then qR.coeff x.1 * (C' * M_rho * ρ' ^ m) else 0) ≤
          ∑ i ∈ Finset.range (dStar + 1), qR.coeff i * (C' * M_rho * ρ' ^ m) := by
        calc ∑ x ∈ Finset.antidiagonal j,
              (if x.1 ≤ dStar ∧ x.2 ≤ m then qR.coeff x.1 * (C' * M_rho * ρ' ^ m) else 0)
            ≤ ∑ x ∈ Finset.antidiagonal j,
              if x.1 ≤ dStar then qR.coeff x.1 * (C' * M_rho * ρ' ^ m) else 0 := by
              refine Finset.sum_le_sum fun x _ => ?_
              by_cases h1 : x.1 ≤ dStar
              · by_cases h2 : x.2 ≤ m
                · simp [h1, h2]
                · simp only [h1, h2, and_false, ite_false, ite_true]
                  have := (hqR_pos x.1 h1).le; positivity
              · simp [h1]
          _ ≤ ∑ i ∈ Finset.range (dStar + 1), qR.coeff i * (C' * M_rho * ρ' ^ m) := by
              have hsub : ((Finset.antidiagonal j).filter (fun x : ℕ × ℕ => x.1 ≤ dStar)).image Prod.fst ⊆
                  Finset.range (dStar + 1) := by
                intro i hi
                rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
                rw [Finset.mem_filter] at hx
                exact Finset.mem_range.mpr (by omega)
              have hinj : Set.InjOn Prod.fst ((Finset.antidiagonal j).filter (fun x : ℕ × ℕ => x.1 ≤ dStar) : Set (ℕ × ℕ)) := by
                intro x₁ hx₁ x₂ hx₂ heq
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hx₁ hx₂
                exact Prod.ext heq (by omega)
              rw [← Finset.sum_filter]
              have heq_img := Finset.sum_image (f := fun i => qR.coeff i * (C' * M_rho * ρ' ^ m)) hinj
              rw [← heq_img]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => by
                have := (hqR_pos i (by rw [Finset.mem_range] at hi; omega)).le; positivity
      have hsum_eq : ∑ i ∈ Finset.range (dStar + 1), qR.coeff i * (C' * M_rho * ρ' ^ m) = C₀ * ρ' ^ m := by
        rw [← Finset.sum_mul]; dsimp only [C₀, qSum]; ring
      linarith
  -- 5. Choose κ > 0 and threshold m₀ large enough for positivity & root bracketing
  let κ : ℝ := ϱ⁻¹ * PcR.eval (1 / ϱ)
  have hPcR_eval_pos : ∀ t : ℝ, 0 < t → 0 < PcR.eval t := by
    intro t ht
    rw [Polynomial.eval_eq_sum_range, hPcR_pos_deg.1]
    have h0 : 0 < PcR.coeff 0 * t ^ 0 := by simpa using hPcR_pos_deg.2 0 (Nat.zero_le _)
    exact lt_of_lt_of_le h0 (Finset.single_le_sum
      (fun i hi => mul_nonneg (hPcR_pos_deg.2 i (by rw [Finset.mem_range] at hi; omega)).le (by positivity))
      (Finset.mem_range.mpr (by omega)))
  have hκ_pos : 0 < κ := mul_pos (inv_pos.mpr hϱ_pos) (hPcR_eval_pos (1 / ϱ) (by positivity))
  -- For each m, pick δ_m ∈ K_+ ∩ (κ⁻¹ ϱ^m / 2, 3 κ⁻¹ ϱ^m / 2) avoiding forbidden set F
  have hδ_ex : ∀ m : ℕ, ∃ δ : K,
      (1 / 2) * κ⁻¹ * ϱ ^ m < (δ : ℝ) ∧ (δ : ℝ) < (3 / 2) * κ⁻¹ * ϱ ^ m ∧
      ∀ ζ ∈ F, ((truncQ m - Polynomial.C δ * Polynomial.X ^ (m + 1) * (1 + Polynomial.C c * Polynomial.X) ^ dStar).map
        (Complex.ofRealHom.comp (algebraMap K ℝ))).eval ζ ≠ 0 := by
    intro m
    let bad : Finset ℝ := F.image (fun ζ =>
      (((truncQ m).map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval ζ /
        (ζ ^ (m + 1) * (1 + ((c : ℝ) : ℂ) * ζ) ^ dStar)).re)
    have hLU : (1 / 2) * κ⁻¹ * ϱ ^ m < (3 / 2) * κ⁻¹ * ϱ ^ m := by
      have : 0 < κ⁻¹ * ϱ ^ m := by positivity
      linarith
    obtain ⟨δ, hδL, hδU, hδ_notbad⟩ := exists_subfield_mem_Ioo_avoiding K hLU bad
    refine ⟨δ, hδL, hδU, fun ζ hζ heval0 => ?_⟩
    have hζ_ne0 : ζ ≠ 0 := fun h0 => hF0 (h0 ▸ hζ)
    have hfac_ne0 : ζ ^ (m + 1) * (1 + ((c : ℝ) : ℂ) * ζ) ^ dStar ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hζ_ne0) (pow_ne_zero _ (hc_avoid ζ hζ))
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_one, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, RingHom.comp_apply, Complex.ofRealHom_eq_coe] at heval0
    have hδ_eq : ((δ : ℝ) : ℂ) =
        ((truncQ m).map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval ζ /
          (ζ ^ (m + 1) * (1 + ((c : ℝ) : ℂ) * ζ) ^ dStar) := by
      have hsub : ((δ : ℝ) : ℂ) * (ζ ^ (m + 1) * (1 + ((c : ℝ) : ℂ) * ζ) ^ dStar) =
          ((truncQ m).map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval ζ := by
        have h' : ((truncQ m).map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval ζ -
            ((δ : ℝ) : ℂ) * ζ ^ (m + 1) * (1 + ((c : ℝ) : ℂ) * ζ) ^ dStar = 0 := heval0
        linear_combination -h'
      exact eq_div_of_mul_eq hfac_ne0 hsub
    have hre : (δ : ℝ) = (((truncQ m).map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval ζ /
        (ζ ^ (m + 1) * (1 + ((c : ℝ) : ℂ) * ζ) ^ dStar)).re := by
      have := congrArg Complex.re hδ_eq
      simpa using this
    exact hδ_notbad (Finset.mem_image.mpr ⟨ζ, hζ, hre.symm⟩)
  choose δ_fam hδL hδU hδ_avoid using hδ_ex
  let Dhat_fam : ℕ → Polynomial K := fun m =>
    truncQ m - Polynomial.C (δ_fam m) * Polynomial.X ^ (m + 1) * (1 + Polynomial.C c * Polynomial.X) ^ dStar
  let D_fam : ℕ → Polynomial K := fun m => 1 - qStar * Dhat_fam m
  -- Exact coefficient decomposition: D_fam m = (1 - qStar * truncQ m) + δ_m * X^(m+1) * Pc
  have hD_decomp : ∀ m : ℕ, D_fam m = (1 - qStar * truncQ m) +
      Polynomial.C (δ_fam m) * Polynomial.X ^ (m + 1) * Pc := by
    intro m; dsimp only [D_fam, Dhat_fam, Pc]; ring
  -- Choose m₀ large enough for:
  -- (a) positivity of all coeffs: C₀ * (ρ' / ϱ)^m < (1/2) * κ⁻¹ * pMin
  -- (b) D_m((ϱ + η)⁻¹) < 1
  -- (c) D_m((ϱ - η)⁻¹) > 1
  have hϱ_sub_pos : 0 < ϱ - η := by linarith
  have hϱ_add_pos : 0 < ϱ + η := by linarith
  have hratio_pos_lt1 : ρ' / ϱ < 1 := (div_lt_one hϱ_pos).mpr (lt_trans hρ'_lt (by linarith))
  have hratio_up_lt1 : ϱ / (ϱ + η) < 1 := (div_lt_one hϱ_add_pos).mpr (by linarith)
  have hratio_lo_lt1 : (ϱ - η) / ϱ < 1 := (div_lt_one hϱ_pos).mpr (by linarith)
  have hratio_lo_rho_lt1 : ρ' / (ϱ - η) < 1 := (div_lt_one hϱ_sub_pos).mpr hρ'_lt
  -- Four geometric thresholds via tendsto_pow_atTop_nhds_zero_of_lt_one
  have hm1_ex : ∃ m₁ : ℕ, ∀ m ≥ m₁, C₀ * (ρ' / ϱ) ^ m < (1 / 2) * κ⁻¹ * pMin := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_pos_lt1).const_mul C₀
    rw [mul_zero] at ht
    obtain ⟨m₁, hm₁⟩ := Metric.tendsto_atTop.mp ht ((1 / 2) * κ⁻¹ * pMin) (by positivity)
    refine ⟨m₁, fun m hm => ?_⟩
    have hd := hm₁ m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd
  let B_up : ℝ := (dStar : ℝ) * C₀ * ((ϱ + η)⁻¹) + (3 / 2) * κ⁻¹ * ((ϱ + η)⁻¹) * PcR.eval (1 / (ϱ + η))
  have hB_up_pos : 0 < B_up := by
    have := hPcR_eval_pos (1 / (ϱ + η)) (by positivity)
    positivity
  have hm2_ex : ∃ m₂ : ℕ, ∀ m ≥ m₂,
      (dStar : ℝ) * C₀ * (ρ' / (ϱ + η)) ^ m * (ϱ + η)⁻¹ * max 1 (((ϱ + η)⁻¹) ^ dStar) +
      (3 / 2) * κ⁻¹ * (ϱ / (ϱ + η)) ^ m * (ϱ + η)⁻¹ * PcR.eval (1 / (ϱ + η)) < 1 := by
    have hρ'_up_lt1 : ρ' / (ϱ + η) < 1 := (div_lt_one hϱ_add_pos).mpr (by linarith)
    have ht1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hρ'_up_lt1).const_mul
      ((dStar : ℝ) * C₀ * (ϱ + η)⁻¹ * max 1 (((ϱ + η)⁻¹) ^ dStar))
    have ht2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_up_lt1).const_mul
      ((3 / 2) * κ⁻¹ * (ϱ + η)⁻¹ * PcR.eval (1 / (ϱ + η)))
    have hsum := ht1.add ht2
    rw [mul_zero, mul_zero, add_zero] at hsum
    obtain ⟨m₂, hm₂⟩ := Metric.tendsto_atTop.mp hsum 1 zero_lt_one
    refine ⟨m₂, fun m hm => ?_⟩
    have hd := hm₂ m hm
    have hpc := hPcR_eval_pos (1 / (ϱ + η)) (by positivity)
    have hnn : 0 ≤ (dStar : ℝ) * C₀ * (ϱ + η)⁻¹ * max 1 (((ϱ + η)⁻¹) ^ dStar) * (ρ' / (ϱ + η)) ^ m +
        (3 / 2) * κ⁻¹ * (ϱ + η)⁻¹ * PcR.eval (1 / (ϱ + η)) * (ϱ / (ϱ + η)) ^ m := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
    linarith
  have hm3_ex : ∃ m₃ : ℕ, ∀ m ≥ m₃,
      (dStar : ℝ) * C₀ * (ρ' / (ϱ - η)) ^ m * (ϱ - η)⁻¹ * max 1 (((ϱ - η)⁻¹) ^ dStar) + 1 <
      (1 / 2) * κ⁻¹ * (ϱ / (ϱ - η)) ^ m * (ϱ - η)⁻¹ * PcR.eval (1 / (ϱ - η)) := by
    have hpc := hPcR_eval_pos (1 / (ϱ - η)) (by positivity)
    have hcoeff_pos : 0 < (1 / 2) * κ⁻¹ * (ϱ - η)⁻¹ * PcR.eval (1 / (ϱ - η)) := by positivity
    have hgt1 : 1 < ϱ / (ϱ - η) := (one_lt_div hϱ_sub_pos).mpr (by linarith)
    have ht1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lo_rho_lt1).const_mul
      ((dStar : ℝ) * C₀ * (ϱ - η)⁻¹ * max 1 (((ϱ - η)⁻¹) ^ dStar))
    rw [mul_zero] at ht1
    obtain ⟨m3a, hm3a⟩ := Metric.tendsto_atTop.mp ht1 1 zero_lt_one
    have ht2 : Filter.Tendsto (fun m : ℕ => ((ϱ - η) / ϱ) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lo_lt1
    have htarget_pos : 0 < ((1 / 2) * κ⁻¹ * (ϱ - η)⁻¹ * PcR.eval (1 / (ϱ - η))) / 2 := by positivity
    obtain ⟨m3b, hm3b⟩ := Metric.tendsto_atTop.mp ht2 _ htarget_pos
    refine ⟨max m3a m3b, fun m hm => ?_⟩
    have hd1 := hm3a m (le_trans (le_max_left _ _) hm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd1
    have hd2 := hm3b m (le_trans (le_max_right _ _) hm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd2
    have hinv_pow : ((ϱ - η) / ϱ) ^ m * (ϱ / (ϱ - η)) ^ m = 1 := by
      rw [← mul_pow]; field_simp [hϱ_pos.ne', hϱ_sub_pos.ne']; simp
    have hbig : 2 < (1 / 2) * κ⁻¹ * (ϱ / (ϱ - η)) ^ m * (ϱ - η)⁻¹ * PcR.eval (1 / (ϱ - η)) := by
      have hmul := mul_lt_mul_of_pos_right hd2 (show 0 < (ϱ / (ϱ - η)) ^ m by positivity)
      rw [hinv_pow] at hmul
      have hrew : ((1 / 2) * κ⁻¹ * (ϱ - η)⁻¹ * PcR.eval (1 / (ϱ - η))) / 2 * (ϱ / (ϱ - η)) ^ m =
          ((1 / 2) * κ⁻¹ * (ϱ / (ϱ - η)) ^ m * (ϱ - η)⁻¹ * PcR.eval (1 / (ϱ - η))) / 2 := by ring
      linarith only [hmul, hrew]
    linarith only [hd1, hbig]
  rcases hm1_ex with ⟨m₁, hm₁⟩
  rcases hm2_ex with ⟨m₂, hm₂⟩
  rcases hm3_ex with ⟨m₃, hm₃⟩
  let m₀ : ℕ := max 1 (max m₁ (max m₂ m₃))
  refine ⟨m₀, D_fam, Dhat_fam, ?_, ?_⟩
  · -- Verify all 6 properties for m ≥ m₀
    intro m hm
    have hm_ge1 : 1 ≤ m := le_trans (le_max_left _ _) hm
    have hm_ge_m1 : m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    have hm_ge_m2 : m₂ ≤ m := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hm
    have hm_ge_m3 : m₃ ≤ m := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hm
    have hcoeff_formula : ∀ j : ℕ, (((D_fam m).coeff j : K) : ℝ) =
        (((1 - qStar * truncQ m).coeff j : K) : ℝ) +
        (δ_fam m : ℝ) * (if m + 1 ≤ j then PcR.coeff (j - (m + 1)) else 0) := by
      intro j
      rw [hD_decomp m, Polynomial.coeff_add]
      push_cast
      congr 1
      have hC : ((Polynomial.C (δ_fam m) * Polynomial.X ^ (m + 1) * Pc).coeff j : ℝ) =
          (δ_fam m : ℝ) * (if m + 1 ≤ j then PcR.coeff (j - (m + 1)) else 0) := by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        by_cases hj : m + 1 ≤ j
        · simp only [hj, ↓reduceIte, PcR, Polynomial.coeff_map]; rfl
        · simp [hj]
      exact hC
    have hpos_range : ∀ j : ℕ, (m + 1 ≤ j ∧ j ≤ m + 1 + 2 * dStar) → 0 < (((D_fam m).coeff j : K) : ℝ) := by
      intro j ⟨hj1, hj2⟩
      rw [hcoeff_formula j, ite_eq_left hj1]
      have hPc_ge : pMin ≤ PcR.coeff (j - (m + 1)) := hpMin_le (j - (m + 1)) (by omega)
      have hmain : (1 / 2) * κ⁻¹ * ϱ ^ m * pMin < (δ_fam m : ℝ) * PcR.coeff (j - (m + 1)) := by
        have hδpos : (1 / 2) * κ⁻¹ * ϱ ^ m < (δ_fam m : ℝ) := hδL m
        have hδ_gt0 : 0 < (δ_fam m : ℝ) := lt_trans (by positivity) hδpos
        calc (1 / 2) * κ⁻¹ * ϱ ^ m * pMin
            < (δ_fam m : ℝ) * pMin := mul_lt_mul_of_pos_right hδpos hpMin_pos
          _ ≤ (δ_fam m : ℝ) * PcR.coeff (j - (m + 1)) := mul_le_mul_of_nonneg_left hPc_ge hδ_gt0.le
      have herr : |(((1 - qStar * truncQ m).coeff j : K) : ℝ)| ≤ C₀ * ρ' ^ m := by
        by_cases hj_hi : m + dStar < j
        · have h1 : (1 : Polynomial K).coeff j = 0 := by
            rw [Polynomial.coeff_one]; simp [show j ≠ 0 by omega]
          have h2 := (hrem_props m).2.1 j hj_hi
          rw [Polynomial.coeff_sub, h1, h2, sub_self]; simp; positivity
        · have h1 : (1 : Polynomial K).coeff j = 0 := by
            rw [Polynomial.coeff_one]; simp [show j ≠ 0 by omega]
          rw [Polynomial.coeff_sub, h1, zero_sub]
          push_cast
          rw [abs_neg]
          exact (hrem_props m).2.2 j hj1 (by omega)
      have hdom : C₀ * ρ' ^ m < (1 / 2) * κ⁻¹ * ϱ ^ m * pMin := by
        have h1 := hm₁ m hm_ge_m1
        have hmul := mul_lt_mul_of_pos_right h1 (show 0 < ϱ ^ m by positivity)
        have hpow : (ρ' / ϱ) ^ m * ϱ ^ m = ρ' ^ m := by
          rw [div_pow]; field_simp [hϱ_pos.ne']
        rw [mul_assoc, hpow] at hmul
        linarith only [hmul]
      have hneg := neg_abs_le (((1 - qStar * truncQ m).coeff j : K) : ℝ)
      linarith only [hmain, herr, hdom, hneg]
    have hzero_out : ∀ j : ℕ, ¬ (m + 1 ≤ j ∧ j ≤ m + 1 + 2 * dStar) → (D_fam m).coeff j = 0 := by
      intro j hj
      rw [hD_decomp m, Polynomial.coeff_add]
      by_cases hlo : j ≤ m
      · have h1 : (1 - qStar * truncQ m).coeff j = 0 := by
          rw [Polynomial.coeff_sub, (hrem_props m).1 j hlo, sub_self]
        have h2 : (Polynomial.C (δ_fam m) * Polynomial.X ^ (m + 1) * Pc).coeff j = 0 := by
          rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega), mul_zero]
        rw [h1, h2, add_zero]
      · have hhi : m + 1 + 2 * dStar < j := by omega
        have h1 : (1 - qStar * truncQ m).coeff j = 0 := by
          rw [Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right (by omega),
            (hrem_props m).2.1 j (by omega), sub_self]
        have h2 : (Polynomial.C (δ_fam m) * Polynomial.X ^ (m + 1) * Pc).coeff j = 0 := by
          rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_left (by omega)]
          have hPc0 : Pc.coeff (j - (m + 1)) = 0 := by
            apply Subtype.ext
            have h0 : PcR.coeff (j - (m + 1)) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hPcR_pos_deg.1]; omega)
            simpa [PcR] using h0
          rw [hPc0, mul_zero]
        rw [h1, h2, add_zero]
    have hDhat0 : (Dhat_fam m).coeff 0 = 1 := by
      dsimp only [Dhat_fam]
      rw [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
        ite_eq_right (by omega), mul_zero, sub_zero]
      simp only [truncQ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single 0]
      · simp only [ite_true, mul_one]
        have h1 : (qStar : PowerSeries K) * qInv = 1 :=
          PowerSeries.mul_inv_cancel _ (by simp [Polynomial.constantCoeff_coe, hq0])
        have h2 := congrArg PowerSeries.constantCoeff h1
        rw [map_mul, Polynomial.constantCoeff_coe, hq0, one_mul, map_one] at h2
        simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h2
      · intro b _ hb0; simp [Ne.symm hb0]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    -- Evaluation bounds for D_m at t_up = 1/(ϱ + η) and t_lo = 1/(ϱ - η)
    let DmR : Polynomial ℝ := (D_fam m).map (algebraMap K ℝ)
    have hDmR_eval : ∀ t : ℝ, 0 < t →
        DmR.eval t = (∑ j ∈ Finset.Icc (m + 1) (m + dStar), (((1 - qStar * truncQ m).coeff j : K) : ℝ) * t ^ j) +
          (δ_fam m : ℝ) * t ^ (m + 1) * PcR.eval t := by
      intro t _
      have hmap : DmR = (1 - qStar * truncQ m).map (algebraMap K ℝ) +
          Polynomial.C (δ_fam m : ℝ) * Polynomial.X ^ (m + 1) * PcR := by
        dsimp only [DmR]; rw [hD_decomp m]
        simp only [PcR, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
          Polynomial.map_X]; rfl
      rw [hmap, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      congr 1
      rw [Polynomial.eval_eq_sum_range]
      have hdeg_le : ((1 - qStar * truncQ m).map (algebraMap K ℝ)).natDegree ≤ m + dStar := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro j hj
        rw [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right (by omega),
          (hrem_props m).2.1 j hj, sub_self, map_zero]
      have hsum_ext : ∑ j ∈ Finset.range (((1 - qStar * truncQ m).map (algebraMap K ℝ)).natDegree + 1),
            ((1 - qStar * truncQ m).map (algebraMap K ℝ)).coeff j * t ^ j =
          ∑ j ∈ Finset.range (m + dStar + 1),
            ((1 - qStar * truncQ m).map (algebraMap K ℝ)).coeff j * t ^ j := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j _ hnot
        rw [Finset.mem_range] at hnot
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      rw [hsum_ext]
      simp_rw [Polynomial.coeff_map]
      symm
      apply Finset.sum_subset
      · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
      · intro j hj hnot
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc] at hnot
        have hj_le : j ≤ m := by omega
        rw [Polynomial.coeff_sub, (hrem_props m).1 j hj_le, sub_self]; simp
    have hrem_eval_bound : ∀ t : ℝ, 0 < t →
        |∑ j ∈ Finset.Icc (m + 1) (m + dStar), (((1 - qStar * truncQ m).coeff j : K) : ℝ) * t ^ j| ≤
          (dStar : ℝ) * C₀ * (ρ' * t) ^ m * t * max 1 (t ^ dStar) := by
      intro t ht
      calc |∑ j ∈ Finset.Icc (m + 1) (m + dStar), (((1 - qStar * truncQ m).coeff j : K) : ℝ) * t ^ j|
          ≤ ∑ j ∈ Finset.Icc (m + 1) (m + dStar), |(((1 - qStar * truncQ m).coeff j : K) : ℝ) * t ^ j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.Icc (m + 1) (m + dStar), C₀ * (ρ' * t) ^ m * t * max 1 (t ^ dStar) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.mem_Icc] at hj
            rw [abs_mul, abs_of_pos (pow_pos ht j)]
            have h1 : (1 : Polynomial K).coeff j = 0 := by rw [Polynomial.coeff_one]; simp [show j ≠ 0 by omega]
            have hrem_j : |(((1 - qStar * truncQ m).coeff j : K) : ℝ)| ≤ C₀ * ρ' ^ m := by
              rw [Polynomial.coeff_sub, h1, zero_sub]
              push_cast
              rw [abs_neg]
              exact (hrem_props m).2.2 j hj.1 hj.2
            have ht_pow : t ^ j ≤ t ^ m * t * max 1 (t ^ dStar) := by
              have hsplit : t ^ j = t ^ m * t * t ^ (j - (m + 1)) := by
                have : j = m + 1 + (j - (m + 1)) := by omega
                conv_lhs => rw [this, pow_add, pow_succ]
              rw [hsplit]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              by_cases ht1 : t ≤ 1
              · exact le_trans (pow_le_one₀ ht.le ht1) (le_max_left _ _)
              · push Not at ht1
                exact le_trans (pow_le_pow_right₀ ht1.le (by omega : j - (m + 1) ≤ dStar)) (le_max_right _ _)
            calc |(((1 - qStar * truncQ m).coeff j : K) : ℝ)| * t ^ j
                ≤ (C₀ * ρ' ^ m) * (t ^ m * t * max 1 (t ^ dStar)) :=
                  mul_le_mul hrem_j ht_pow (by positivity) (by positivity)
              _ = C₀ * (ρ' * t) ^ m * t * max 1 (t ^ dStar) := by rw [mul_pow]; ring
        _ = (dStar : ℝ) * C₀ * (ρ' * t) ^ m * t * max 1 (t ^ dStar) := by
            rw [Finset.sum_const, Nat.card_Icc, show m + dStar + 1 - (m + 1) = dStar by omega, nsmul_eq_mul]
            ring
    have hDm_up : DmR.eval (1 / (ϱ + η)) < 1 := by
      rw [hDmR_eval (1 / (ϱ + η)) (by positivity)]
      have hrb := hrem_eval_bound (1 / (ϱ + η)) (by positivity)
      have hrb' := (abs_le.mp hrb).2
      have h2 := hm₂ m hm_ge_m2
      have hδu := hδU m
      have hpc := hPcR_eval_pos (1 / (ϱ + η)) (by positivity)
      have hpow1 : (ρ' * (1 / (ϱ + η))) ^ m = (ρ' / (ϱ + η)) ^ m := by congr 1; ring
      have hpow2 : ϱ ^ m * (1 / (ϱ + η)) ^ (m + 1) = (ϱ / (ϱ + η)) ^ m * (ϱ + η)⁻¹ := by
        rw [pow_succ, one_div, div_pow]; ring
      rw [hpow1] at hrb'
      have hrb'' : ∑ j ∈ Finset.Icc (m + 1) (m + dStar),
            (((1 - qStar * truncQ m).coeff j : K) : ℝ) * (1 / (ϱ + η)) ^ j ≤
          (dStar : ℝ) * C₀ * (ρ' / (ϱ + η)) ^ m * (ϱ + η)⁻¹ * max 1 (((ϱ + η)⁻¹) ^ dStar) := by
        simpa [one_div] using hrb'
      have hmain_le : (δ_fam m : ℝ) * (1 / (ϱ + η)) ^ (m + 1) * PcR.eval (1 / (ϱ + η)) <
          (3 / 2) * κ⁻¹ * (ϱ / (ϱ + η)) ^ m * (ϱ + η)⁻¹ * PcR.eval (1 / (ϱ + η)) := by
        have hstep := mul_lt_mul_of_pos_right hδu (show 0 < (1 / (ϱ + η)) ^ (m + 1) * PcR.eval (1 / (ϱ + η)) by positivity)
        have hrearr : (3 / 2) * κ⁻¹ * ϱ ^ m * ((1 / (ϱ + η)) ^ (m + 1) * PcR.eval (1 / (ϱ + η))) =
            (3 / 2) * κ⁻¹ * (ϱ / (ϱ + η)) ^ m * (ϱ + η)⁻¹ * PcR.eval (1 / (ϱ + η)) := by
          linear_combination ((3 / 2) * κ⁻¹ * PcR.eval (1 / (ϱ + η))) * hpow2
        linarith only [hstep, hrearr]
      linarith only [hrb'', hmain_le, h2]
    have hDm_lo : 1 < DmR.eval (1 / (ϱ - η)) := by
      rw [hDmR_eval (1 / (ϱ - η)) (by positivity)]
      have hrb := hrem_eval_bound (1 / (ϱ - η)) (by positivity)
      have hrb' := (abs_le.mp hrb).1
      have h3 := hm₃ m hm_ge_m3
      have hδl := hδL m
      have hpc := hPcR_eval_pos (1 / (ϱ - η)) (by positivity)
      have hpow1 : (ρ' * (1 / (ϱ - η))) ^ m = (ρ' / (ϱ - η)) ^ m := by congr 1; ring
      have hpow2 : ϱ ^ m * (1 / (ϱ - η)) ^ (m + 1) = (ϱ / (ϱ - η)) ^ m * (ϱ - η)⁻¹ := by
        rw [pow_succ, one_div, div_pow]; ring
      rw [hpow1] at hrb'
      have hrb'' : -((dStar : ℝ) * C₀ * (ρ' / (ϱ - η)) ^ m * (ϱ - η)⁻¹ * max 1 (((ϱ - η)⁻¹) ^ dStar)) ≤
          ∑ j ∈ Finset.Icc (m + 1) (m + dStar),
            (((1 - qStar * truncQ m).coeff j : K) : ℝ) * (1 / (ϱ - η)) ^ j := by
        simpa [one_div] using hrb'
      have hmain_ge : (1 / 2) * κ⁻¹ * (ϱ / (ϱ - η)) ^ m * (ϱ - η)⁻¹ * PcR.eval (1 / (ϱ - η)) <
          (δ_fam m : ℝ) * (1 / (ϱ - η)) ^ (m + 1) * PcR.eval (1 / (ϱ - η)) := by
        have hstep := mul_lt_mul_of_pos_right hδl (show 0 < (1 / (ϱ - η)) ^ (m + 1) * PcR.eval (1 / (ϱ - η)) by positivity)
        have hrearr : (1 / 2) * κ⁻¹ * ϱ ^ m * ((1 / (ϱ - η)) ^ (m + 1) * PcR.eval (1 / (ϱ - η))) =
            (1 / 2) * κ⁻¹ * (ϱ / (ϱ - η)) ^ m * (ϱ - η)⁻¹ * PcR.eval (1 / (ϱ - η)) := by
          linear_combination ((1 / 2) * κ⁻¹ * PcR.eval (1 / (ϱ - η))) * hpow2
        linarith only [hstep, hrearr]
      linarith only [hrb'', hmain_ge, h3]
    -- IVT finds root t₀ ∈ (1/(ϱ + η), 1/(ϱ - η)); set ρD = 1 / t₀ ∈ (ϱ - η, ϱ + η)
    have ht_lt : 1 / (ϱ + η) < 1 / (ϱ - η) := by
      rw [one_div_lt_one_div hϱ_add_pos hϱ_sub_pos]; linarith
    have hIVT : (1 : ℝ) ∈ Set.Icc (DmR.eval (1 / (ϱ + η))) (DmR.eval (1 / (ϱ - η))) :=
      ⟨hDm_up.le, hDm_lo.le⟩
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc ht_lt.le DmR.continuous.continuousOn hIVT
    dsimp only at ht₀_eq
    have ht₀_gt : 1 / (ϱ + η) < t₀ := lt_of_le_of_ne ht₀_mem.1 (fun heq => by rw [← heq] at ht₀_eq; linarith)
    have ht₀_lt : t₀ < 1 / (ϱ - η) := lt_of_le_of_ne ht₀_mem.2 (fun heq => by rw [heq] at ht₀_eq; linarith)
    have ht₀_pos : 0 < t₀ := lt_trans (by positivity) ht₀_gt
    let ρD : ℝ := t₀⁻¹
    have hρD_pos : 0 < ρD := inv_pos.mpr ht₀_pos
    have hρD_gt : ϱ - η < ρD := by
      dsimp only [ρD]
      have h1 : t₀ < (ϱ - η)⁻¹ := by simpa [one_div] using ht₀_lt
      exact (lt_inv_comm₀ ht₀_pos hϱ_sub_pos).mp h1
    have hρD_lt : ρD < ϱ + η := by
      dsimp only [ρD]
      have h1 : (ϱ + η)⁻¹ < t₀ := by simpa [one_div] using ht₀_gt
      exact (inv_lt_comm₀ hϱ_add_pos ht₀_pos).mp h1
    have h1_div_ρD : 1 / ρD = t₀ := by simp [ρD]
    -- Derivative > 0 and unique minimum-modulus root via Companion.Positivity.d0_unique_min_root!
    have hDmR_deg : DmR.natDegree = m + 1 + 2 * dStar := by
      apply le_antisymm
      · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro j hj
        rw [Polynomial.coeff_map, hzero_out j (by omega), map_zero]
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_map]
        exact (hpos_range (m + 1 + 2 * dStar) ⟨by omega, le_rfl⟩).ne'
    have hderiv_pos : 0 < DmR.derivative.eval t₀ := by
      rw [Polynomial.eval_eq_sum_range]
      have hdeg_d : DmR.derivative.natDegree ≤ m + 1 + 2 * dStar := le_trans (Polynomial.natDegree_derivative_le DmR) (by omega)
      have hm_mem : m ∈ Finset.range (DmR.derivative.natDegree + 1) := by
        rw [Finset.mem_range]
        have hnz : DmR.derivative.coeff m ≠ 0 := by
          rw [Polynomial.coeff_derivative, Polynomial.coeff_map]
          have hpos : 0 < algebraMap K ℝ ((D_fam m).coeff (m + 1)) := hpos_range (m + 1) ⟨le_rfl, by omega⟩
          positivity
        have := Polynomial.le_natDegree_of_ne_zero hnz
        omega
      have hterm_pos : 0 < DmR.derivative.coeff m * t₀ ^ m := by
        rw [Polynomial.coeff_derivative, Polynomial.coeff_map]
        have hpos : 0 < algebraMap K ℝ ((D_fam m).coeff (m + 1)) := hpos_range (m + 1) ⟨le_rfl, by omega⟩
        positivity
      exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum (f := fun j => DmR.derivative.coeff j * t₀ ^ j) (fun j _ => by
        rw [Polynomial.coeff_derivative, Polynomial.coeff_map]
        have hnn : 0 ≤ algebraMap K ℝ ((D_fam m).coeff (j + 1)) := by
          by_cases hj : m + 1 ≤ j + 1 ∧ j + 1 ≤ m + 1 + 2 * dStar
          · exact (hpos_range (j + 1) hj).le
          · rw [hzero_out (j + 1) hj, map_zero]
        positivity) hm_mem)
    have huniq : ∀ z : ℂ, ((D_fam m).map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval z = 1 →
        z ≠ ((1 / ρD : ℝ) : ℂ) → 1 / ρD < ‖z‖ := by
      intro z hz hne
      rw [h1_div_ρD] at hne ⊢
      have hDmC_eval : ((D_fam m).map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval z =
          ∑ j ∈ Finset.Icc (m + 1) (m + 1 + 2 * dStar), ((((D_fam m).coeff j : K) : ℝ) : ℂ) * z ^ j := by
        rw [Polynomial.eval_eq_sum_range]
        have hdegC : ((D_fam m).map (Complex.ofRealHom.comp (algebraMap K ℝ))).natDegree = m + 1 + 2 * dStar := by
          rw [← Polynomial.map_map, Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
          exact hDmR_deg
        rw [hdegC]
        simp_rw [Polynomial.coeff_map]
        symm
        apply Finset.sum_subset (fun j hj => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
        intro j hj hnot
        rw [Finset.mem_range] at hj; rw [Finset.mem_Icc] at hnot
        rw [hzero_out j (by omega)]; simp
      have hDmR_sum : ∀ r : ℝ, DmR.eval r =
          ∑ j ∈ Finset.Icc (m + 1) (m + 1 + 2 * dStar), (((D_fam m).coeff j : K) : ℝ) * r ^ j := by
        intro r
        rw [Polynomial.eval_eq_sum_range, hDmR_deg]
        dsimp only [DmR]
        simp_rw [Polynomial.coeff_map]
        symm
        apply Finset.sum_subset (fun j hj => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
        intro j hj hnot
        rw [Finset.mem_range] at hj; rw [Finset.mem_Icc] at hnot
        rw [hzero_out j (by omega)]; simp
      have hle_norm : 1 ≤ DmR.eval ‖z‖ := by
        rw [hDmR_sum ‖z‖]
        have h1 : (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        rw [h1, ← hz, hDmC_eval]
        calc ‖∑ j ∈ Finset.Icc (m + 1) (m + 1 + 2 * dStar), ((((D_fam m).coeff j : K) : ℝ) : ℂ) * z ^ j‖
            ≤ ∑ j ∈ Finset.Icc (m + 1) (m + 1 + 2 * dStar), ‖((((D_fam m).coeff j : K) : ℝ) : ℂ) * z ^ j‖ :=
              norm_sum_le _ _
          _ = ∑ j ∈ Finset.Icc (m + 1) (m + 1 + 2 * dStar), (((D_fam m).coeff j : K) : ℝ) * ‖z‖ ^ j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos_range j (Finset.mem_Icc.mp hj)).le, norm_pow]
      by_contra hnot_lt
      push Not at hnot_lt
      have hstrict_mono : ∀ a b : ℝ, 0 ≤ a → a < b → DmR.eval a < DmR.eval b := by
        intro a b ha hab
        rw [hDmR_sum a, hDmR_sum b]
        apply Finset.sum_lt_sum
        · intro j hj
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab.le j) (hpos_range j (Finset.mem_Icc.mp hj)).le
        · refine ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
          exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab ha (by omega)) (hpos_range (m + 1) ⟨le_rfl, by omega⟩)
      have hnorm_eq : ‖z‖ = t₀ := by
        rcases lt_or_eq_of_le hnot_lt with hlt | heq
        · have := hstrict_mono ‖z‖ t₀ (norm_nonneg z) hlt
          linarith only [this, ht₀_eq, hle_norm]
        · exact heq
      -- Now ‖z‖ = t₀ and |∑ d_j z^j| = ∑ d_j t₀^j = 1 with d_{m+1}, d_{m+2} > 0 forces z = t₀!
      have hre_eq : ∑ j ∈ Finset.Icc (m + 1) (m + 1 + 2 * dStar),
          (((D_fam m).coeff j : K) : ℝ) * (t₀ ^ j - (z ^ j).re) = 0 := by
        have hre1 : (∑ j ∈ Finset.Icc (m + 1) (m + 1 + 2 * dStar),
            ((((D_fam m).coeff j : K) : ℝ) : ℂ) * z ^ j).re = 1 := by
          rw [← hDmC_eval, hz]; simp
        rw [Complex.re_sum] at hre1
        have hre2 : ∑ j ∈ Finset.Icc (m + 1) (m + 1 + 2 * dStar), (((D_fam m).coeff j : K) : ℝ) * (z ^ j).re = 1 := by
          simpa [Complex.mul_re] using hre1
        have ht0_sum : ∑ j ∈ Finset.Icc (m + 1) (m + 1 + 2 * dStar), (((D_fam m).coeff j : K) : ℝ) * t₀ ^ j = 1 := by
          rw [← hDmR_sum t₀, ht₀_eq]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ht0_sum, hre2, sub_self]
      have hterm_nn : ∀ j ∈ Finset.Icc (m + 1) (m + 1 + 2 * dStar),
          0 ≤ (((D_fam m).coeff j : K) : ℝ) * (t₀ ^ j - (z ^ j).re) := by
        intro j hj
        have h1 : (z ^ j).re ≤ ‖z ^ j‖ := Complex.re_le_norm (z ^ j)
        rw [norm_pow, hnorm_eq] at h1
        exact mul_nonneg (hpos_range j (Finset.mem_Icc.mp hj)).le (sub_nonneg.mpr h1)
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hre_eq
      have hpow_re : ∀ j ∈ Finset.Icc (m + 1) (m + 1 + 2 * dStar), z ^ j = ((t₀ ^ j : ℝ) : ℂ) := by
        intro j hj
        have h0 := hall0 j hj
        have hpos := hpos_range j (Finset.mem_Icc.mp hj)
        have hsub0 : t₀ ^ j - (z ^ j).re = 0 := (mul_eq_zero.mp h0).resolve_left hpos.ne'
        have hre_j : (z ^ j).re = t₀ ^ j := (sub_eq_zero.mp hsub0).symm
        have hnorm_j : ‖z ^ j‖ = t₀ ^ j := by rw [norm_pow, hnorm_eq]
        have him_j : (z ^ j).im = 0 := by
          have hnsq : Complex.normSq (z ^ j) = (t₀ ^ j) ^ 2 := by
            rw [Complex.normSq_eq_norm_sq, hnorm_j]
          rw [Complex.normSq_apply, hre_j] at hnsq
          have hsq0 : (z ^ j).im * (z ^ j).im = 0 := by
            have h1 : t₀ ^ j * t₀ ^ j = (t₀ ^ j) ^ 2 := (sq (t₀ ^ j)).symm
            linarith only [hnsq, h1]
          exact mul_self_eq_zero.mp hsq0
        exact Complex.ext (by rw [hre_j, Complex.ofReal_re]) (by rw [him_j, Complex.ofReal_im])
      have hz1 := hpow_re (m + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have hz2 := hpow_re (m + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have ht0_pow_ne : ((t₀ ^ (m + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos ht₀_pos (m + 1)).ne'
      have hz_eq : z = (t₀ : ℂ) := by
        have hmul : z * ((t₀ ^ (m + 1) : ℝ) : ℂ) = (t₀ : ℂ) * ((t₀ ^ (m + 1) : ℝ) : ℂ) := by
          calc z * ((t₀ ^ (m + 1) : ℝ) : ℂ)
              = z * z ^ (m + 1) := by rw [hz1]
            _ = z ^ (m + 2) := (pow_succ' z (m + 1)).symm
            _ = ((t₀ ^ (m + 2) : ℝ) : ℂ) := hz2
            _ = (t₀ : ℂ) * ((t₀ ^ (m + 1) : ℝ) : ℂ) := by push_cast; rw [pow_succ']
        exact mul_right_cancel₀ ht0_pow_ne hmul
      exact hne hz_eq
    refine ⟨hpos_range, hzero_out, ?_, hDhat0, hδ_avoid m,
      ⟨ρD, hρD_gt, hρD_lt, by rwa [h1_div_ρD], by rw [h1_div_ρD]; exact hderiv_pos.ne', huniq⟩⟩
    dsimp only [D_fam]; ring
  · -- Uniform decay bound for r₁ > ϱ + η
    intro r₁ hr₁
    have hr₁_pos : 0 < r₁ := lt_trans hϱ_add_pos hr₁
    have hρ'_le_ϱ : ρ' ≤ ϱ := by linarith
    let C : ℝ := (dStar : ℝ) * C₀ * r₁⁻¹ * max 1 ((r₁⁻¹) ^ dStar) +
      (3 / 2) * κ⁻¹ * r₁⁻¹ * PcR.eval (1 / r₁)
    have hpc := hPcR_eval_pos (1 / r₁) (by positivity)
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, fun m hm => ?_⟩
    -- Note ∑_{j=m+1}^{m+1+2*dStar} d_j r₁⁻¹^j = DmR.eval (1 / r₁)
    let DmR : Polynomial ℝ := (D_fam m).map (algebraMap K ℝ)
    have hsum_eq_eval : ∑ j ∈ Finset.Icc (m + 1) (m + 1 + 2 * dStar),
        (((D_fam m).coeff j : K) : ℝ) * r₁⁻¹ ^ j = DmR.eval (1 / r₁) := by
      have hzero_out : ∀ j : ℕ, ¬ (m + 1 ≤ j ∧ j ≤ m + 1 + 2 * dStar) → (D_fam m).coeff j = 0 := by
        intro j hj
        rw [hD_decomp m, Polynomial.coeff_add]
        by_cases hlo : j ≤ m
        · have h1 : (1 - qStar * truncQ m).coeff j = 0 := by
            rw [Polynomial.coeff_sub, (hrem_props m).1 j hlo, sub_self]
          have h2 : (Polynomial.C (δ_fam m) * Polynomial.X ^ (m + 1) * Pc).coeff j = 0 := by
            rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega), mul_zero]
          rw [h1, h2, add_zero]
        · have h1 : (1 - qStar * truncQ m).coeff j = 0 := by
            rw [Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right (by omega),
              (hrem_props m).2.1 j (by omega), sub_self]
          have h2 : (Polynomial.C (δ_fam m) * Polynomial.X ^ (m + 1) * Pc).coeff j = 0 := by
            rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_left (by omega)]
            have hPc0 : Pc.coeff (j - (m + 1)) = 0 := by
              apply Subtype.ext
              have h0 : PcR.coeff (j - (m + 1)) = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hPcR_pos_deg.1]; omega)
              simpa [PcR] using h0
            rw [hPc0, mul_zero]
          rw [h1, h2, add_zero]
      have hdeg_le : DmR.natDegree ≤ m + 1 + 2 * dStar := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro j hj; rw [Polynomial.coeff_map, hzero_out j (by omega), map_zero]
      rw [Polynomial.eval_eq_sum_range, one_div]
      have h1 : ∑ j ∈ Finset.range (DmR.natDegree + 1), DmR.coeff j * r₁⁻¹ ^ j =
          ∑ j ∈ Finset.range (m + 1 + 2 * dStar + 1), DmR.coeff j * r₁⁻¹ ^ j := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j _ hnot; rw [Finset.mem_range] at hnot
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      rw [h1]
      dsimp only [DmR]
      simp_rw [Polynomial.coeff_map]
      apply Finset.sum_subset (fun j hj => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
      intro j hj hnot
      rw [Finset.mem_range] at hj; rw [Finset.mem_Icc] at hnot
      rw [hzero_out j (by omega)]; simp
    rw [hsum_eq_eval]
    have hmap : DmR = (1 - qStar * truncQ m).map (algebraMap K ℝ) +
        Polynomial.C (δ_fam m : ℝ) * Polynomial.X ^ (m + 1) * PcR := by
      dsimp only [DmR]; rw [hD_decomp m]
      simp only [PcR, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X]; rfl
    rw [hmap, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hrem_le : ((1 - qStar * truncQ m).map (algebraMap K ℝ)).eval (1 / r₁) ≤
        (dStar : ℝ) * C₀ * (ϱ / r₁) ^ m * r₁⁻¹ * max 1 ((r₁⁻¹) ^ dStar) := by
      rw [Polynomial.eval_eq_sum_range]
      have hdeg_le : ((1 - qStar * truncQ m).map (algebraMap K ℝ)).natDegree ≤ m + dStar := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro j hj; rw [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right (by omega),
          (hrem_props m).2.1 j hj, sub_self, map_zero]
      have hsum_eq : ∑ j ∈ Finset.range (((1 - qStar * truncQ m).map (algebraMap K ℝ)).natDegree + 1),
            ((1 - qStar * truncQ m).map (algebraMap K ℝ)).coeff j * (1 / r₁) ^ j =
          ∑ j ∈ Finset.Icc (m + 1) (m + dStar),
            (((1 - qStar * truncQ m).coeff j : K) : ℝ) * (1 / r₁) ^ j := by
        have h1 : ∑ j ∈ Finset.range (((1 - qStar * truncQ m).map (algebraMap K ℝ)).natDegree + 1),
              ((1 - qStar * truncQ m).map (algebraMap K ℝ)).coeff j * (1 / r₁) ^ j =
            ∑ j ∈ Finset.range (m + dStar + 1),
              ((1 - qStar * truncQ m).map (algebraMap K ℝ)).coeff j * (1 / r₁) ^ j := by
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro j _ hnot; rw [Finset.mem_range] at hnot
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        rw [h1]
        simp_rw [Polynomial.coeff_map]
        symm
        apply Finset.sum_subset (fun j hj => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
        intro j hj hnot
        rw [Finset.mem_range] at hj; rw [Finset.mem_Icc] at hnot
        rw [Polynomial.coeff_sub, (hrem_props m).1 j (by omega), sub_self]; simp
      rw [hsum_eq]
      calc ∑ j ∈ Finset.Icc (m + 1) (m + dStar), (((1 - qStar * truncQ m).coeff j : K) : ℝ) * (1 / r₁) ^ j
          ≤ ∑ _j ∈ Finset.Icc (m + 1) (m + dStar), C₀ * (ϱ / r₁) ^ m * r₁⁻¹ * max 1 ((r₁⁻¹) ^ dStar) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.mem_Icc] at hj
            have h1 : (1 : Polynomial K).coeff j = 0 := by rw [Polynomial.coeff_one]; simp [show j ≠ 0 by omega]
            have hrem_j : (((1 - qStar * truncQ m).coeff j : K) : ℝ) ≤ C₀ * ρ' ^ m := by
              have hab := (hrem_props m).2.2 j hj.1 hj.2
              rw [Polynomial.coeff_sub, h1, zero_sub]
              push_cast
              have := (abs_le.mp hab).1
              linarith only [this]
            have hρ_pow : ρ' ^ m ≤ ϱ ^ m := pow_le_pow_left₀ hρ'_pos.le hρ'_le_ϱ m
            have ht_pow : (1 / r₁) ^ j ≤ (1 / r₁) ^ m * r₁⁻¹ * max 1 ((r₁⁻¹) ^ dStar) := by
              have hsplit : (1 / r₁) ^ j = (1 / r₁) ^ m * r₁⁻¹ * (r₁⁻¹) ^ (j - (m + 1)) := by
                have hj_eq : j = m + 1 + (j - (m + 1)) := by omega
                conv_lhs => rw [hj_eq, pow_add, pow_succ]
                simp only [one_div]
              rw [hsplit]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              by_cases ht1 : r₁⁻¹ ≤ 1
              · exact le_trans (pow_le_one₀ (by positivity) ht1) (le_max_left _ _)
              · push Not at ht1
                exact le_trans (pow_le_pow_right₀ ht1.le (by omega : j - (m + 1) ≤ dStar)) (le_max_right _ _)
            calc (((1 - qStar * truncQ m).coeff j : K) : ℝ) * (1 / r₁) ^ j
                ≤ (C₀ * ϱ ^ m) * ((1 / r₁) ^ m * r₁⁻¹ * max 1 ((r₁⁻¹) ^ dStar)) := by
                  have hle_c : (((1 - qStar * truncQ m).coeff j : K) : ℝ) ≤ C₀ * ϱ ^ m :=
                    le_trans hrem_j (mul_le_mul_of_nonneg_left hρ_pow hC₀_pos.le)
                  exact mul_le_mul hle_c ht_pow (by positivity) (by positivity)
              _ = C₀ * (ϱ / r₁) ^ m * r₁⁻¹ * max 1 ((r₁⁻¹) ^ dStar) := by
                  simp only [div_pow, one_div, inv_pow]; ring
        _ = (dStar : ℝ) * C₀ * (ϱ / r₁) ^ m * r₁⁻¹ * max 1 ((r₁⁻¹) ^ dStar) := by
            rw [Finset.sum_const, Nat.card_Icc, show m + dStar + 1 - (m + 1) = dStar by omega, nsmul_eq_mul]; ring
    have hmain_le : (δ_fam m : ℝ) * (1 / r₁) ^ (m + 1) * PcR.eval (1 / r₁) ≤
        (3 / 2) * κ⁻¹ * (ϱ / r₁) ^ m * r₁⁻¹ * PcR.eval (1 / r₁) := by
      have hstep := mul_le_mul_of_nonneg_right (hδU m).le (show 0 ≤ (1 / r₁) ^ (m + 1) * PcR.eval (1 / r₁) by positivity)
      have hpow : ϱ ^ m * (1 / r₁) ^ (m + 1) = (ϱ / r₁) ^ m * r₁⁻¹ := by
        rw [pow_succ, one_div, div_pow]; ring
      calc (δ_fam m : ℝ) * (1 / r₁) ^ (m + 1) * PcR.eval (1 / r₁)
          = (δ_fam m : ℝ) * ((1 / r₁) ^ (m + 1) * PcR.eval (1 / r₁)) := by ring
        _ ≤ (3 / 2) * κ⁻¹ * ϱ ^ m * ((1 / r₁) ^ (m + 1) * PcR.eval (1 / r₁)) := hstep
        _ = (3 / 2) * κ⁻¹ * (ϱ / r₁) ^ m * r₁⁻¹ * PcR.eval (1 / r₁) := by
            linear_combination ((3 / 2) * κ⁻¹ * PcR.eval (1 / r₁)) * hpow
    have hC_eq : C * (ϱ / r₁) ^ m =
        (dStar : ℝ) * C₀ * (ϱ / r₁) ^ m * r₁⁻¹ * max 1 ((r₁⁻¹) ^ dStar) +
        (3 / 2) * κ⁻¹ * (ϱ / r₁) ^ m * r₁⁻¹ * PcR.eval (1 / r₁) := by
      dsimp only [C]; ring
    linarith

end BoyleHandelmanGSC.Proofs
