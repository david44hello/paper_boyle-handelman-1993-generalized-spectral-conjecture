/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
import all BoyleHandelmanGSC.Defs.Basic
public import BoyleHandelmanGSC.Defs.Construction
import all BoyleHandelmanGSC.Defs.Construction
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

namespace BoyleHandelmanGSC.Companion

open BoyleHandelmanGSC

/-! ### Part 1: Perron root and secondary spectral radius helpers -/

lemma perronRoot_eq_of_perron {k : ℕ} {Λ : Fin k → ℂ} {i₀ : Fin k} {r : ℝ}
    (hr : 0 < r) (h0 : Λ i₀ = (r : ℂ)) (hdom : ∀ j : Fin k, j ≠ i₀ → ‖Λ j‖ < r) :
    perronRoot Λ = r := by
  unfold perronRoot
  have hi₀ : ‖Λ i₀‖ = r := by rw [h0, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hmem : r ∈ Set.range (fun j : Fin k => ‖Λ j‖) := ⟨i₀, hi₀⟩
  have hle : ∀ x ∈ Set.range (fun j : Fin k => ‖Λ j‖), x ≤ r := by
    rintro x ⟨j, rfl⟩
    dsimp only
    by_cases hj : j = i₀
    · rw [hj, hi₀]
    · exact (hdom j hj).le
  exact le_antisymm (csSup_le ⟨r, hmem⟩ hle) (le_csSup ⟨r, hle⟩ hmem)

lemma secondaryRadius_spec {k : ℕ} {Λ : Fin k → ℂ} (hk : 2 ≤ k)
    (h_nz : ∀ j : Fin k, Λ j ≠ 0) {i₀ : Fin k} {r : ℝ}
    (hr : 0 < r) (h0 : Λ i₀ = (r : ℂ)) (hdom : ∀ j : Fin k, j ≠ i₀ → ‖Λ j‖ < r) :
    0 < secondaryRadius Λ ∧
    secondaryRadius Λ < perronRoot Λ ∧
    (∀ j : Fin k, j ≠ i₀ → ‖Λ j‖ ≤ secondaryRadius Λ) ∧
    (∃ j : Fin k, j ≠ i₀ ∧ ‖Λ j‖ = secondaryRadius Λ) := by
  have hpr : perronRoot Λ = r := perronRoot_eq_of_perron hr h0 hdom
  have hi₀ : ‖Λ i₀‖ = r := by rw [h0, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hne_fin : (Finset.univ.erase i₀).Nonempty := by
    have hcard : 1 ≤ (Finset.univ.erase i₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      omega
    exact Finset.card_pos.mp hcard
  set M : ℝ := (Finset.univ.erase i₀).sup' hne_fin (fun j => ‖Λ j‖)
  obtain ⟨j_max, hj_max_mem, hj_max_eq⟩ := Finset.exists_mem_eq_sup' hne_fin (fun j => ‖Λ j‖)
  have hj_max_ne : j_max ≠ i₀ := Finset.ne_of_mem_erase hj_max_mem
  have hsec_eq : secondaryRadius Λ = M := by
    unfold secondaryRadius
    have hmem : M ∈ { x : ℝ | ∃ j : Fin k, ‖Λ j‖ < perronRoot Λ ∧ x = ‖Λ j‖ } :=
      ⟨j_max, by rw [hpr]; exact hdom j_max hj_max_ne, hj_max_eq⟩
    have hle : ∀ x ∈ { x : ℝ | ∃ j : Fin k, ‖Λ j‖ < perronRoot Λ ∧ x = ‖Λ j‖ }, x ≤ M := by
      rintro x ⟨j, hlt, rfl⟩
      have hjne : j ≠ i₀ := by
        intro heq
        rw [heq, hpr, hi₀] at hlt
        exact lt_irrefl _ hlt
      exact Finset.le_sup' (fun j => ‖Λ j‖) (Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩)
    exact le_antisymm (csSup_le ⟨M, hmem⟩ hle) (le_csSup ⟨M, hle⟩ hmem)
  rw [hsec_eq]
  have hMeq : M = ‖Λ j_max‖ := hj_max_eq
  refine ⟨?_, ?_, ?_, ⟨j_max, hj_max_ne, hMeq.symm⟩⟩
  · rw [hMeq]; exact norm_pos_iff.mpr (h_nz j_max)
  · rw [hMeq, hpr]; exact hdom j_max hj_max_ne
  · intro j hj
    exact Finset.le_sup' (fun j => ‖Λ j‖) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)

/-! ### Part 2: Elementary real analysis & exponential bounds -/

lemma exp_sub_one_le_mul_exp {x c : ℝ} (hx0 : 0 ≤ x) (hxc : x ≤ c) :
    Real.exp x - 1 ≤ Real.exp c * x := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp
  · have hcont : ContinuousOn Real.exp (Set.Icc 0 x) := Real.continuous_exp.continuousOn
    have hderiv : ∀ y ∈ Set.Ioo 0 x, HasDerivAt Real.exp (Real.exp y) y := fun y _ =>
      Real.hasDerivAt_exp y
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp _ hxpos hcont hderiv
    rw [Real.exp_zero, sub_zero] at hslope
    have hEq : Real.exp x - 1 = Real.exp ξ * x := by
      have hxne : x ≠ 0 := hxpos.ne'
      field_simp at hslope
      linarith
    rw [hEq]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_trans hξ.2.le hxc)) hx0

lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hxlog : x ≤ Real.log 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h := exp_sub_one_le_mul_exp hx0 hxlog
  rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h

lemma inv_nat_lt_log_sub {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) / (m : ℝ) < Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have : 1 ≤ m - 1 := by omega
    positivity
  have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hne : ((m - 1 : ℕ) : ℝ) / (m : ℝ) ≠ 1 :=
    ne_of_lt ((div_lt_one hm_pos).mpr (by linarith))
  have hlt := Real.log_lt_sub_one_of_pos (div_pos hm1_pos hm_pos) hne
  rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at hlt
  have hdiff : ((m - 1 : ℕ) : ℝ) / (m : ℝ) - 1 = -((1 : ℝ) / (m : ℝ)) := by
    rw [hsub]; field_simp; ring
  rw [hdiff] at hlt
  linarith

lemma log_succ_sub_lt_inv_nat {m : ℕ} (hm : 1 ≤ m) :
    Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) < (1 : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hne : ((m + 1 : ℕ) : ℝ) / (m : ℝ) ≠ 1 :=
    ne_of_gt ((one_lt_div hm_pos).mpr (by rw [Nat.cast_add, Nat.cast_one]; linarith))
  have hlt := Real.log_lt_sub_one_of_pos (div_pos hm1_pos hm_pos) hne
  rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at hlt
  have hdiff : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = (1 : ℝ) / (m : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]; field_simp; ring
  rw [hdiff] at hlt
  exact hlt

lemma sum_inv_Icc_lt_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ Finset.Icc (a + 1) b, (1 : ℝ) / (m : ℝ) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a = b + 1
    · rw [h]
      have hemp : Finset.Icc (b + 1 + 1) (b + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, sub_self]
    · have hab' : a ≤ b := by omega
      have hsplit : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : b + 1 ∉ Finset.Icc (a + 1) b := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have h1 := ih hab'
      have h2 := inv_nat_lt_log_sub (m := b + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h2
      linarith

lemma log_lt_sum_inv_Icc {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log ((b + 1 : ℕ) : ℝ) - Real.log (a : ℝ) ≤ ∑ m ∈ Finset.Icc a b, (1 : ℝ) / (m : ℝ) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a = b + 1
    · rw [h, Finset.Icc_self, Finset.sum_singleton]
      exact (log_succ_sub_lt_inv_nat (by omega)).le
    · have hab' : a ≤ b := by omega
      have hsplit : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : b + 1 ∉ Finset.Icc a b := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have h1 := ih hab'
      have h2 := log_succ_sub_lt_inv_nat (m := b + 1) (by omega)
      linarith

lemma harmonicNum_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    harmonicNum N ≤ 1 + Real.log (N : ℝ) := by
  unfold harmonicNum
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : 1 ∉ Finset.Icc 2 N := by simp
  rw [hsplit, Finset.sum_insert hnot]
  have h := sum_inv_Icc_lt_log (a := 1) (b := N) le_rfl hN
  simp only [Nat.cast_one, Real.log_one, sub_zero, div_one] at h ⊢
  linarith

/-! ### Part 3: Weighted `\ell^1` norm machinery for power series -/

lemma weightedL1Norm_nonneg (H : PowerSeries ℝ) {θ : ℝ} (hθ : 0 < θ) :
    0 ≤ weightedL1Norm H θ := by
  unfold weightedL1Norm
  exact tsum_nonneg fun s => mul_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hθ.le) s)

lemma weightedL1Norm_mono {H : PowerSeries ℝ} {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hle : θ₁ ≤ θ₂)
    (hs : Summable (fun s : ℕ => |PowerSeries.coeff s H| * θ₁⁻¹ ^ s)) :
    Summable (fun s : ℕ => |PowerSeries.coeff s H| * θ₂⁻¹ ^ s) ∧
    weightedL1Norm H θ₂ ≤ weightedL1Norm H θ₁ := by
  have hθ₂ : 0 < θ₂ := lt_of_lt_of_le hθ₁ hle
  have hinv : θ₂⁻¹ ≤ θ₁⁻¹ := inv_anti₀ hθ₁ hle
  have hterm : ∀ s : ℕ, |PowerSeries.coeff s H| * θ₂⁻¹ ^ s ≤ |PowerSeries.coeff s H| * θ₁⁻¹ ^ s :=
    fun s => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hθ₂.le) hinv s) (abs_nonneg _)
  have hs₂ : Summable (fun s : ℕ => |PowerSeries.coeff s H| * θ₂⁻¹ ^ s) :=
    Summable.of_nonneg_of_le (fun s => mul_nonneg (abs_nonneg _) (by positivity)) hterm hs
  exact ⟨hs₂, hs₂.tsum_le_tsum hterm hs⟩

lemma abs_coeff_mul_inv_pow_le_weightedL1Norm {H : PowerSeries ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hs : Summable (fun s : ℕ => |PowerSeries.coeff s H| * θ⁻¹ ^ s)) (s : ℕ) :
    |PowerSeries.coeff s H| * θ⁻¹ ^ s ≤ weightedL1Norm H θ := by
  unfold weightedL1Norm
  exact hs.le_tsum s (fun k _ => mul_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hθ.le) k))

lemma abs_coeff_le_weightedL1Norm {H : PowerSeries ℝ} {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hs : Summable (fun s : ℕ => |PowerSeries.coeff s H| * θ⁻¹ ^ s)) (s : ℕ) :
    |PowerSeries.coeff s H| ≤ weightedL1Norm H θ := by
  have hinv1 : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ).mpr hθ1
  have hpow : 1 ≤ θ⁻¹ ^ s := one_le_pow₀ hinv1
  calc
    |PowerSeries.coeff s H| = |PowerSeries.coeff s H| * 1 := (mul_one _).symm
    _ ≤ |PowerSeries.coeff s H| * θ⁻¹ ^ s := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ ≤ weightedL1Norm H θ := abs_coeff_mul_inv_pow_le_weightedL1Norm hθ hs s

lemma summable_antidiagonal_of_nonneg {a b : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (hb_nn : ∀ n, 0 ≤ b n)
    (ha : Summable a) (hb : Summable b) :
    Summable (fun n : ℕ => ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) ∧
    (∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) = (∑' n, a n) * (∑' n, b n) := by
  have hnorm_a : Summable (fun n => ‖a n‖) := by simpa [Real.norm_of_nonneg (ha_nn _)] using ha
  have hnorm_b : Summable (fun n => ‖b n‖) := by simpa [Real.norm_of_nonneg (hb_nn _)] using hb
  have hsn : Summable (fun n : ℕ => ‖∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2‖) :=
    summable_norm_sum_mul_antidiagonal_of_summable_norm hnorm_a hnorm_b
  have hs : Summable (fun n : ℕ => ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) :=
    hsn.of_norm
  have heq : (∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) = (∑' n, a n) * (∑' n, b n) :=
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm_a hnorm_b).symm
  exact ⟨hs, heq⟩

lemma weightedL1Norm_mul_le {f g : PowerSeries ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hf : Summable (fun s : ℕ => |PowerSeries.coeff s f| * θ⁻¹ ^ s))
    (hg : Summable (fun s : ℕ => |PowerSeries.coeff s g| * θ⁻¹ ^ s)) :
    Summable (fun s : ℕ => |PowerSeries.coeff s (f * g)| * θ⁻¹ ^ s) ∧
    weightedL1Norm (f * g) θ ≤ weightedL1Norm f θ * weightedL1Norm g θ := by
  set a : ℕ → ℝ := fun n => |PowerSeries.coeff n f| * θ⁻¹ ^ n
  set b : ℕ → ℝ := fun n => |PowerSeries.coeff n g| * θ⁻¹ ^ n
  obtain ⟨hconv_sum, hconv_eq⟩ := summable_antidiagonal_of_nonneg
    (fun n => mul_nonneg (abs_nonneg _) (by positivity))
    (fun n => mul_nonneg (abs_nonneg _) (by positivity)) hf hg
  have hterm : ∀ n : ℕ,
      |PowerSeries.coeff n (f * g)| * θ⁻¹ ^ n ≤ ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2 := by
    intro n
    rw [PowerSeries.coeff_mul]
    calc
      |∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g| * θ⁻¹ ^ n
          ≤ (∑ p ∈ Finset.antidiagonal n,
              |PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g|) * θ⁻¹ ^ n :=
            mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ p ∈ Finset.antidiagonal n,
            |PowerSeries.coeff p.1 f| * |PowerSeries.coeff p.2 g| * θ⁻¹ ^ n := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => by rw [abs_mul]
      _ = ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2 := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.mem_antidiagonal] at hp
            dsimp only [a, b]
            rw [← hp, pow_add]; ring
  have hfg_sum : Summable (fun s : ℕ => |PowerSeries.coeff s (f * g)| * θ⁻¹ ^ s) :=
    Summable.of_nonneg_of_le (fun s => mul_nonneg (abs_nonneg _) (by positivity)) hterm hconv_sum
  refine ⟨hfg_sum, ?_⟩
  unfold weightedL1Norm
  exact le_trans (hfg_sum.tsum_le_tsum hterm hconv_sum) hconv_eq.le

lemma weightedL1Norm_pow_le {A : PowerSeries ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hA : Summable (fun s : ℕ => |PowerSeries.coeff s A| * θ⁻¹ ^ s)) :
    ∀ r : ℕ,
      Summable (fun s : ℕ => |PowerSeries.coeff s (A ^ r)| * θ⁻¹ ^ s) ∧
      weightedL1Norm (A ^ r) θ ≤ (weightedL1Norm A θ) ^ r := by
  intro r
  induction r with
  | zero =>
    have h1 : ∀ s : ℕ, |PowerSeries.coeff s (1 : PowerSeries ℝ)| * θ⁻¹ ^ s = if s = 0 then 1 else 0 := by
      intro s
      rcases s with _ | s <;> simp
    simp only [pow_zero]
    refine ⟨?_, ?_⟩
    · simp_rw [h1]
      exact summable_of_ne_finset_zero (s := {0}) (fun b hb => by
        have hne : b ≠ 0 := by simpa using hb
        simp [hne])
    · unfold weightedL1Norm
      simp_rw [h1]
      rw [tsum_ite_eq]
  | succ r ih =>
    rw [pow_succ, pow_succ]
    obtain ⟨hmul_s, hmul_le⟩ := weightedL1Norm_mul_le hθ ih.1 hA
    exact ⟨hmul_s, le_trans hmul_le (mul_le_mul_of_nonneg_right ih.2 (weightedL1Norm_nonneg A hθ))⟩

lemma coeff_pow_eq_zero_of_le {A : PowerSeries ℝ} {N : ℕ}
    (hA : ∀ s : ℕ, s ≤ N → PowerSeries.coeff s A = 0) :
    ∀ (r s : ℕ), 1 ≤ r → s < r * (N + 1) → PowerSeries.coeff s (A ^ r) = 0 := by
  intro r
  induction r with
  | zero => intro s h; omega
  | succ r ih =>
    intro s _ hs
    rcases r with _ | r
    · rw [zero_add, pow_one]
      exact hA s (by omega)
    · rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases h2 : p.2 ≤ N
      · rw [hA p.2 h2, mul_zero]
      · have h1 : p.1 < (r + 1) * (N + 1) := by
          have : (r + 1 + 1) * (N + 1) = (r + 1) * (N + 1) + (N + 1) := by ring
          omega
        rw [ih p.1 (by omega) h1, zero_mul]

lemma coeff_subst_exp_eq_sum {A : PowerSeries ℝ} (hA0 : PowerSeries.constantCoeff A = 0) (s : ℕ) :
    PowerSeries.coeff s (PowerSeries.subst A (PowerSeries.exp ℝ)) =
      ∑ r ∈ Finset.range (s + 1), (1 / (r.factorial : ℝ)) * PowerSeries.coeff s (A ^ r) := by
  have hsub : PowerSeries.HasSubst A := PowerSeries.HasSubst.of_constantCoeff_zero' hA0
  rw [PowerSeries.coeff_subst' hsub]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (s + 1))]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [PowerSeries.coeff_exp]
    simp [smul_eq_mul]
  · intro r hr
    rw [Function.mem_support] at hr
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hs_lt : s < r * (0 + 1) := by omega
    have hA_zero : ∀ k ≤ 0, PowerSeries.coeff k A = 0 := fun k hk => by
      have hk0 : k = 0 := by omega
      rw [hk0, PowerSeries.coeff_zero_eq_constantCoeff]
      exact hA0
    have hpow0 := coeff_pow_eq_zero_of_le hA_zero r s (by omega) hs_lt
    exact hr (by simp [hpow0])

lemma constantCoeff_subst_exp {A : PowerSeries ℝ} (hA0 : PowerSeries.constantCoeff A = 0) :
    PowerSeries.constantCoeff (PowerSeries.subst A (PowerSeries.exp ℝ) : PowerSeries ℝ) = 1 :=
  (PowerSeries.constantCoeff_subst_of_constantCoeff_zero hA0 (PowerSeries.exp ℝ)).trans
    PowerSeries.constantCoeff_exp

lemma weightedL1Norm_subst_exp_sub_one {A : PowerSeries ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hA0 : PowerSeries.constantCoeff A = 0)
    (hA : Summable (fun s : ℕ => |PowerSeries.coeff s A| * θ⁻¹ ^ s)) :
    let H := PowerSeries.subst A (PowerSeries.exp ℝ) - 1
    Summable (fun s : ℕ => |PowerSeries.coeff s H| * θ⁻¹ ^ s) ∧
    weightedL1Norm H θ ≤ Real.exp (weightedL1Norm A θ) - 1 := by
  dsimp only
  set H : PowerSeries ℝ := PowerSeries.subst A (PowerSeries.exp ℝ) - 1
  set M := weightedL1Norm A θ
  have hM_nn : 0 ≤ M := weightedL1Norm_nonneg A hθ
  have hcoeff_H : ∀ s : ℕ,
      |PowerSeries.coeff s H| * θ⁻¹ ^ s ≤
        ∑ r ∈ Finset.Icc 1 s, (1 / (r.factorial : ℝ)) * (|PowerSeries.coeff s (A ^ r)| * θ⁻¹ ^ s) := by
    intro s
    rcases s with _ | s
    · have h0 : PowerSeries.coeff 0 H = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff]
        dsimp only [H]
        rw [map_sub, constantCoeff_subst_exp hA0, map_one, sub_self]
      simp [h0]
    · have h1 : PowerSeries.coeff (s + 1) H =
          ∑ r ∈ Finset.Icc 1 (s + 1), (1 / (r.factorial : ℝ)) * PowerSeries.coeff (s + 1) (A ^ r) := by
        have hsub : PowerSeries.coeff (s + 1) H =
            PowerSeries.coeff (s + 1) (PowerSeries.subst A (PowerSeries.exp ℝ)) := by
          simp [H]
        rw [hsub, coeff_subst_exp_eq_sum hA0 (s + 1), Finset.sum_range_succ']
        have h0pow : PowerSeries.coeff (s + 1) (A ^ 0) = 0 := by simp
        rw [h0pow, mul_zero, add_zero]
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
        · intro k₁ _ k₂ _ h; omega
        · intro r hr; rw [Finset.mem_Icc] at hr; exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; rfl
      rw [h1]
      calc
        |∑ r ∈ Finset.Icc 1 (s + 1), (1 / (r.factorial : ℝ)) * PowerSeries.coeff (s + 1) (A ^ r)| *
            θ⁻¹ ^ (s + 1)
            ≤ (∑ r ∈ Finset.Icc 1 (s + 1),
                |(1 / (r.factorial : ℝ)) * PowerSeries.coeff (s + 1) (A ^ r)|) * θ⁻¹ ^ (s + 1) :=
              mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = ∑ r ∈ Finset.Icc 1 (s + 1),
              (1 / (r.factorial : ℝ)) * (|PowerSeries.coeff (s + 1) (A ^ r)| * θ⁻¹ ^ (s + 1)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [abs_mul, abs_of_nonneg (by positivity)]; ring
  have hpartial : ∀ K : ℕ,
      ∑ s ∈ Finset.range K, |PowerSeries.coeff s H| * θ⁻¹ ^ s ≤ Real.exp M - 1 := by
    intro K
    have hexp_eq : Real.exp M - 1 = ∑' r : ℕ, if 1 ≤ r then M ^ r / (r.factorial : ℝ) else 0 := by
      have hexp := congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) M
      rw [← Real.exp_eq_exp_ℝ] at hexp
      have hsum_exp : Summable (fun r : ℕ => M ^ r / (r.factorial : ℝ)) :=
        Real.summable_pow_div_factorial M
      rw [hexp, hsum_exp.tsum_eq_zero_add]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_sub_cancel_left]
      have hs' : Summable (fun r : ℕ => if 1 ≤ r then M ^ r / (r.factorial : ℝ) else 0) :=
        Summable.of_nonneg_of_le (fun r => by split_ifs <;> positivity)
          (fun r => by split_ifs; exact le_rfl; positivity) hsum_exp
      rw [hs'.tsum_eq_zero_add]
      simp
    have hsum_exp : Summable (fun r : ℕ => if 1 ≤ r then M ^ r / (r.factorial : ℝ) else 0) :=
      Summable.of_nonneg_of_le (fun r => by split_ifs <;> positivity)
        (fun r => by split_ifs; exact le_rfl; positivity) (Real.summable_pow_div_factorial M)
    calc
      ∑ s ∈ Finset.range K, |PowerSeries.coeff s H| * θ⁻¹ ^ s
          ≤ ∑ s ∈ Finset.range K,
              ∑ r ∈ Finset.Icc 1 s,
                (1 / (r.factorial : ℝ)) * (|PowerSeries.coeff s (A ^ r)| * θ⁻¹ ^ s) :=
            Finset.sum_le_sum fun s _ => hcoeff_H s
      _ ≤ ∑ s ∈ Finset.range K,
              ∑ r ∈ Finset.Icc 1 K,
                (1 / (r.factorial : ℝ)) * (|PowerSeries.coeff s (A ^ r)| * θ⁻¹ ^ s) := by
            refine Finset.sum_le_sum fun s hs => ?_
            rw [Finset.mem_range] at hs
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => by positivity)
            intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
      _ = ∑ r ∈ Finset.Icc 1 K,
            (1 / (r.factorial : ℝ)) *
              ∑ s ∈ Finset.range K, |PowerSeries.coeff s (A ^ r)| * θ⁻¹ ^ s := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
      _ ≤ ∑ r ∈ Finset.Icc 1 K, (1 / (r.factorial : ℝ)) * M ^ r := by
            refine Finset.sum_le_sum fun r _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            obtain ⟨hs_r, hle_r⟩ := weightedL1Norm_pow_le hθ hA r
            exact le_trans
              (hs_r.sum_le_tsum (Finset.range K) (fun s _ => mul_nonneg (abs_nonneg _) (by positivity)))
              hle_r
      _ = ∑ r ∈ Finset.Icc 1 K, if 1 ≤ r then M ^ r / (r.factorial : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [Finset.mem_Icc] at hr
            simp only [hr.1, ↓reduceIte]; ring
      _ ≤ ∑' r : ℕ, if 1 ≤ r then M ^ r / (r.factorial : ℝ) else 0 :=
            hsum_exp.sum_le_tsum (Finset.Icc 1 K) (fun r _ => by split_ifs <;> positivity)
      _ = Real.exp M - 1 := hexp_eq.symm
  have hH_sum : Summable (fun s : ℕ => |PowerSeries.coeff s H| * θ⁻¹ ^ s) :=
    summable_of_sum_range_le (fun s => mul_nonneg (abs_nonneg _) (by positivity)) hpartial
  exact ⟨hH_sum, Real.tsum_le_of_sum_range_le (fun s => mul_nonneg (abs_nonneg _) (by positivity)) hpartial⟩

/-! ### Part 4: Formal Power Series Log-Derivative Uniqueness (Pure Algebra) -/

lemma powerSeries_deriv_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    PowerSeries.derivative (f * g) = PowerSeries.derivative f * g + f * PowerSeries.derivative g := by
  have h := PowerSeries.derivative.leibniz f g
  simp [smul_eq_mul, add_comm, mul_comm] at h ⊢

lemma powerSeries_eq_of_log_deriv_eq {f g : PowerSeries ℂ}
    (hf0 : PowerSeries.constantCoeff f = 1) (hg0 : PowerSeries.constantCoeff g = 1)
    (hD : PowerSeries.derivative f * g = f * PowerSeries.derivative g) :
    f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hf0.trans hg0.symm
    · have hcoeff := congrArg (PowerSeries.coeff n) hD
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hcoeff
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => PowerSeries.coeff i (PowerSeries.derivative f) * PowerSeries.coeff j g),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j (PowerSeries.derivative g))] at hcoeff
      rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hcoeff
      simp only [Nat.sub_self, Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff,
        hf0, hg0, mul_one, one_mul, PowerSeries.coeff_derivative] at hcoeff
      have hlow :
          ∑ k ∈ Finset.range n,
              ((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) f * PowerSeries.coeff (n - k) g =
            ∑ k ∈ Finset.range n,
              PowerSeries.coeff (k + 1) f *
                (((n - (k + 1) + 1 : ℕ) : ℂ) * PowerSeries.coeff (n - (k + 1) + 1) g) := by
        refine Finset.sum_bij (fun k _ => n - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_range] at hk₁ hk₂; omega
        · intro k hk; rw [Finset.mem_range] at hk; exact ⟨n - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk
          rw [Finset.mem_range] at hk
          have h1 : n - (n - 1 - k + 1) + 1 = k + 1 := by omega
          have h2 : n - 1 - k + 1 = n - k := by omega
          rw [h1, h2, ih (k + 1) (by omega), ih (n - k) (by omega)]
          ring
      have hmul : ((n + 1 : ℕ) : ℂ) * PowerSeries.coeff (n + 1) f =
          ((n + 1 : ℕ) : ℂ) * PowerSeries.coeff (n + 1) g := by
        have hlow' :
            ∑ k ∈ Finset.range n,
                PowerSeries.coeff (k + 1) f * ((k : ℂ) + 1) * PowerSeries.coeff (n - k) g =
              ∑ k ∈ Finset.range n,
                PowerSeries.coeff (k + 1) f *
                  (PowerSeries.coeff (n - (k + 1) + 1) g * (((n - (k + 1) : ℕ) : ℂ) + 1)) := by
          have h1 : ∀ k ∈ Finset.range n,
              PowerSeries.coeff (k + 1) f * ((k : ℂ) + 1) * PowerSeries.coeff (n - k) g =
                ((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) f * PowerSeries.coeff (n - k) g := by
            intro k _; push_cast; ring
          have h2 : ∀ k ∈ Finset.range n,
              PowerSeries.coeff (k + 1) f *
                (PowerSeries.coeff (n - (k + 1) + 1) g * (((n - (k + 1) : ℕ) : ℂ) + 1)) =
              PowerSeries.coeff (k + 1) f *
                (((n - (k + 1) + 1 : ℕ) : ℂ) * PowerSeries.coeff (n - (k + 1) + 1) g) := by
            intro k _; push_cast; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
          exact hlow
        have hcast : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; rfl
        rw [hcast]
        linear_combination hcoeff - hlow'
      have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      exact mul_left_cancel₀ hne hmul

lemma X_mul_cancel {f g : PowerSeries ℂ} (h : PowerSeries.X * f = PowerSeries.X * g) :
    f = g := by
  ext n
  have := congrArg (PowerSeries.coeff (n + 1)) h
  simpa [PowerSeries.coeff_succ_X_mul] using this

lemma neg_X_mul_deriv_one_sub_C_X_pow (c : ℂ) (d : ℕ) (hd : 1 ≤ d) :
    -PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C c * PowerSeries.X ^ d) =
      (1 - PowerSeries.C c * PowerSeries.X ^ d) *
        PowerSeries.mk (fun m => if d ∣ m ∧ 1 ≤ m then (d : ℂ) * c ^ (m / d) else 0) := by
  have hLHS :
      -PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C c * PowerSeries.X ^ d) =
        PowerSeries.C ((d : ℂ) * c) * PowerSeries.X ^ d := by
    ext n
    rcases n with _ | n
    · have h0d : 0 ≠ d := by omega
      rw [neg_mul, map_neg, PowerSeries.coeff_zero_X_mul, neg_zero, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow]
      simp [h0d]
    · rw [neg_mul, map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      have hne0 : n + 1 ≠ 0 := Nat.succ_ne_zero n
      simp only [hne0, ↓reduceIte, zero_sub]
      by_cases hEq : n + 1 = d
      · subst hEq; simp; ring
      · simp [hEq]
  rw [hLHS]
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow_mul']
  simp only [PowerSeries.coeff_mk]
  by_cases hnd : d ≤ n
  · simp only [hnd, ↓reduceIte]
    by_cases heq : n = d
    · rw [heq]
      have hdd : d / d = 1 := Nat.div_self (by omega)
      simp [hd, hdd]
    · have hne : n ≠ d := heq
      have hgt : 1 ≤ n - d := by omega
      have hdvd : d ∣ n ↔ d ∣ (n - d) := by
        rw [Nat.dvd_sub_self_right]
        simp [show ¬ n ≤ d by omega]
      by_cases hdiv : d ∣ n
      · have hdiv' : d ∣ (n - d) := hdvd.mp hdiv
        have h1 : 1 ≤ n := by omega
        have hq : n / d = (n - d) / d + 1 := by
          obtain ⟨q, hq⟩ := hdiv
          have hq1 : 1 ≤ q := by nlinarith
          have hq_eq : n - d = d * (q - 1) := by
            rw [hq, Nat.mul_sub_left_distrib, mul_one]
          rw [hq_eq, hq, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
          omega
        simp only [hne, ↓reduceIte, mul_zero, hdiv, h1, and_self, hdiv', hgt, hq, pow_succ']
        ring
      · have hdiv' : ¬ d ∣ (n - d) := fun h => hdiv (hdvd.mpr h)
        simp [hne, hdiv, hdiv']
  · have hne : n ≠ d := by omega
    have hnotdiv : ¬ (d ∣ n ∧ 1 ≤ n) := by
      rintro ⟨hdv, hn1⟩
      have := Nat.le_of_dvd (by omega) hdv
      omega
    simp [hnd, hne, hnotdiv]

lemma neg_X_mul_deriv_prod {ι : Type*} (s : Finset ι)
    (f L : ι → PowerSeries ℂ)
    (h : ∀ i ∈ s, -PowerSeries.X * PowerSeries.derivative (f i) = f i * L i) :
    -PowerSeries.X * PowerSeries.derivative (∏ i ∈ s, f i) =
      (∏ i ∈ s, f i) * ∑ i ∈ s, L i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, powerSeries_deriv_mul]
    have ha_eq := h a (Finset.mem_insert_self a s)
    have hs_eq := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    calc
      -PowerSeries.X *
          (PowerSeries.derivative (f a) * ∏ i ∈ s, f i +
            f a * PowerSeries.derivative (∏ i ∈ s, f i))
          = (-PowerSeries.X * PowerSeries.derivative (f a)) * (∏ i ∈ s, f i) +
            f a * (-PowerSeries.X * PowerSeries.derivative (∏ i ∈ s, f i)) := by ring
      _ = (f a * L a) * (∏ i ∈ s, f i) + f a * ((∏ i ∈ s, f i) * ∑ i ∈ s, L i) := by
            rw [ha_eq, hs_eq]
      _ = f a * (∏ i ∈ s, f i) * (L a + ∑ i ∈ s, L i) := by ring

lemma neg_X_mul_deriv_qPoly {k : ℕ} (Λ : Fin k → ℂ) :
    -PowerSeries.X * PowerSeries.derivative (qPoly Λ : PowerSeries ℂ) =
      (qPoly Λ : PowerSeries ℂ) *
        PowerSeries.mk (fun m => if 1 ≤ m then powerTrace Λ m else 0) := by
  have hcast :
      (qPoly Λ : PowerSeries ℂ) = ∏ j : Fin k, (1 - PowerSeries.C (Λ j) * PowerSeries.X ^ 1) := by
    unfold qPoly
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  rw [hcast]
  have hprod := neg_X_mul_deriv_prod Finset.univ
    (fun j : Fin k => 1 - PowerSeries.C (Λ j) * PowerSeries.X ^ 1)
    (fun j : Fin k => PowerSeries.mk (fun m => if 1 ∣ m ∧ 1 ≤ m then ((1 : ℕ) : ℂ) * (Λ j) ^ (m / 1) else 0))
    (fun j _ => neg_X_mul_deriv_one_sub_C_X_pow (Λ j) 1 le_rfl)
  rw [hprod]
  congr 1
  ext m
  simp only [map_sum, PowerSeries.coeff_mk, one_dvd, true_and, Nat.div_one, Nat.cast_one, one_mul, powerTrace]
  by_cases hm : 1 ≤ m <;> simp [hm]

lemma neg_X_mul_deriv_cyclePoly {r : ℕ} (ks : Fin r → ℕ) (ws : Fin r → ℝ)
    (hks : ∀ j : Fin r, 1 ≤ ks j) :
    -PowerSeries.X *
        PowerSeries.derivative (((cyclePoly ks ws).map Complex.ofRealHom : Polynomial ℂ) : PowerSeries ℂ) =
      (((cyclePoly ks ws).map Complex.ofRealHom : Polynomial ℂ) : PowerSeries ℂ) *
        PowerSeries.mk (fun m => if 1 ≤ m then (cyclePowerTrace ks ws m : ℂ) else 0) := by
  have hcast :
      (((cyclePoly ks ws).map Complex.ofRealHom : Polynomial ℂ) : PowerSeries ℂ) =
        ∏ j : Fin r, (1 - PowerSeries.C (ws j : ℂ) * PowerSeries.X ^ (ks j)) := by
    unfold cyclePoly
    rw [Polynomial.map_prod, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
  rw [hcast]
  have hprod := neg_X_mul_deriv_prod Finset.univ
    (fun j : Fin r => 1 - PowerSeries.C (ws j : ℂ) * PowerSeries.X ^ (ks j))
    (fun j : Fin r => PowerSeries.mk
      (fun m => if ks j ∣ m ∧ 1 ≤ m then (ks j : ℂ) * (ws j : ℂ) ^ (m / ks j) else 0))
    (fun j _ => neg_X_mul_deriv_one_sub_C_X_pow (ws j : ℂ) (ks j) (hks j))
  rw [hprod]
  congr 1
  ext m
  simp only [map_sum, PowerSeries.coeff_mk, cyclePowerTrace, Complex.ofReal_sum]
  by_cases hm : 1 ≤ m
  · simp only [hm, and_true, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · simp [hm]

/-! ### Part 5: Dickman--de Bruijn series properties and general MVT bound -/

private lemma harmonicPoly_const_zero (N : ℕ) :
    PowerSeries.constantCoeff (harmonicPoly N : PowerSeries ℝ) = 0 := by
  unfold harmonicPoly
  rw [Polynomial.constantCoeff_coe, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  rw [Polynomial.coeff_C_mul_X_pow]
  simp [show 0 ≠ m by omega]

lemma dickmanExpSeries_deriv (N : ℕ) :
    PowerSeries.derivative (dickmanExpSeries N) =
      (∑ j ∈ Finset.range N, (PowerSeries.X : PowerSeries ℝ) ^ j) * dickmanExpSeries N := by
  unfold dickmanExpSeries
  have hsub : PowerSeries.HasSubst (harmonicPoly N : PowerSeries ℝ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (harmonicPoly_const_zero N)
  rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp, PowerSeries.derivative_coe, mul_comm]
  congr 1
  have hD : Polynomial.derivative (harmonicPoly N) = ∑ j ∈ Finset.range N, Polynomial.X ^ j := by
    unfold harmonicPoly
    rw [map_sum]
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
    · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
    · intro j hj; rw [Finset.mem_range] at hj; exact ⟨j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Polynomial.derivative_C_mul_X_pow]
      have hne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : (1 : ℝ) / (m : ℝ) * (m : ℝ) = 1 := one_div_mul_cancel hne
      rw [h1, map_one, one_mul]
  rw [hD, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow, Polynomial.coe_X]

lemma dickmanGamma_zero (N : ℕ) : dickmanGamma N 0 = 1 := by
  unfold dickmanGamma dickmanExpSeries
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  exact constantCoeff_subst_exp (harmonicPoly_const_zero N)

lemma dickmanGamma_recurrence (N : ℕ) (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) * dickmanGamma N m = ∑ j ∈ Finset.Icc 1 (min m N), dickmanGamma N (m - j) := by
  have h := congrArg (PowerSeries.coeff (m - 1)) (dickmanExpSeries_deriv N)
  rw [PowerSeries.coeff_derivative] at h
  have hm1 : m - 1 + 1 = m := by omega
  have hcast : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  rw [hm1, hcast, mul_comm] at h
  change (m : ℝ) * dickmanGamma N m = _ at h
  rw [h, Finset.sum_mul, map_sum]
  simp_rw [PowerSeries.coeff_X_pow_mul']
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_Icc]; omega
  · intro k₁ _ k₂ _ heq; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hsub : m - 1 - k = m - (k + 1) := by omega
    rw [hsub]
    rfl

lemma dickmanGamma_eq_one (N : ℕ) (m : ℕ) (hm : m ≤ N) : dickmanGamma N m = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | m
    · exact dickmanGamma_zero N
    · have hrec := dickmanGamma_recurrence N (m + 1) (by omega)
      have hmin : min (m + 1) N = m + 1 := min_eq_left hm
      rw [hmin] at hrec
      have hsum : ∑ j ∈ Finset.Icc 1 (m + 1), dickmanGamma N (m + 1 - j) = ((m + 1 : ℕ) : ℝ) := by
        calc
          ∑ j ∈ Finset.Icc 1 (m + 1), dickmanGamma N (m + 1 - j)
              = ∑ _j ∈ Finset.Icc 1 (m + 1), (1 : ℝ) := by
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [Finset.mem_Icc] at hj
                exact ih (m + 1 - j) (by omega) (by omega)
          _ = ((m + 1 : ℕ) : ℝ) := by simp
      rw [hsum] at hrec
      have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      exact mul_left_cancel₀ hne (by rw [hrec, mul_one])

lemma dickmanGamma_pos (N : ℕ) (hN : 1 ≤ N) : ∀ m : ℕ, 0 < dickmanGamma N m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | m
    · rw [dickmanGamma_zero]; norm_num
    · have hrec := dickmanGamma_recurrence N (m + 1) (by omega)
      have hsum_pos : 0 < ∑ j ∈ Finset.Icc 1 (min (m + 1) N), dickmanGamma N (m + 1 - j) := by
        refine Finset.sum_pos (fun j hj => ?_) ?_
        · rw [Finset.mem_Icc] at hj
          exact ih (m + 1 - j) (by omega)
        · exact Finset.nonempty_Icc.mpr (by omega)
      rw [← hrec] at hsum_pos
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      exact pos_of_mul_pos_right hsum_pos hm_pos.le

lemma dickmanGamma_diff (N : ℕ) (hN : 1 ≤ N) (m : ℕ) (hm : N + 1 ≤ m) :
    (m : ℝ) * (dickmanGamma N m - dickmanGamma N (m - 1)) = -dickmanGamma N (m - 1 - N) := by
  have h1 := dickmanGamma_recurrence N m (by omega)
  have h2 := dickmanGamma_recurrence N (m - 1) (by omega)
  have hmin1 : min m N = N := min_eq_right (by omega)
  have hmin2 : min (m - 1) N = N := min_eq_right (by omega)
  rw [hmin1] at h1
  rw [hmin2] at h2
  have hteles :
      (∑ j ∈ Finset.Icc 1 N, dickmanGamma N (m - j)) -
        (∑ j ∈ Finset.Icc 1 N, dickmanGamma N (m - 1 - j)) =
      dickmanGamma N (m - 1) - dickmanGamma N (m - 1 - N) := by
    have hA : ∑ j ∈ Finset.Icc 1 N, dickmanGamma N (m - j) =
        dickmanGamma N (m - 1) + ∑ j ∈ Finset.Icc 2 N, dickmanGamma N (m - j) := by
      have hmem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    have hB : ∑ j ∈ Finset.Icc 1 N, dickmanGamma N (m - 1 - j) =
        (∑ j ∈ Finset.Icc 1 (N - 1), dickmanGamma N (m - 1 - j)) + dickmanGamma N (m - 1 - N) := by
      have hmem : N ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hN, le_rfl⟩
      rw [← Finset.add_sum_erase _ _ hmem, add_comm]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    have hEq : ∑ j ∈ Finset.Icc 2 N, dickmanGamma N (m - j) =
        ∑ j ∈ Finset.Icc 1 (N - 1), dickmanGamma N (m - 1 - j) := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨k + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have hsub : m - j = m - 1 - (j - 1) := by omega
        rw [hsub]
    rw [hA, hB, hEq]
    ring
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at h2
  linarith

lemma dickmanGamma_le_one (N : ℕ) (hN : 1 ≤ N) : ∀ m : ℕ, dickmanGamma N m ≤ 1 := by
  intro m
  induction m with
  | zero => rw [dickmanGamma_zero]
  | succ m ih =>
    by_cases hm : m + 1 ≤ N
    · rw [dickmanGamma_eq_one N (m + 1) hm]
    · have hdiff := dickmanGamma_diff N hN (m + 1) (by omega)
      have hpos := dickmanGamma_pos N hN (m - N)
      have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      simp only [Nat.add_sub_cancel] at hdiff
      have hlt : dickmanGamma N (m + 1) < dickmanGamma N m := by nlinarith
      linarith

lemma dickmanPhi_coeff_zero (N : ℕ) : PowerSeries.coeff 0 (dickmanPhi N) = 1 := by
  unfold dickmanPhi
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero]
  exact dickmanGamma_zero N

lemma dickmanPhi_coeff_succ (N : ℕ) (m : ℕ) :
    PowerSeries.coeff (m + 1) (dickmanPhi N) = dickmanGamma N (m + 1) - dickmanGamma N m := by
  unfold dickmanPhi dickmanGamma
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]

lemma dickmanB_eq_gamma_div (N : ℕ) (hN : 1 ≤ N) (m : ℕ) (hm : N + 1 ≤ m) :
    dickmanB N m = dickmanGamma N (m - 1 - N) / (m : ℝ) := by
  unfold dickmanB
  simp only [hm, ↓reduceIte]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [dickmanPhi_coeff_succ]
  have hdiff := dickmanGamma_diff N hN (k + 1) hm
  simp only [Nat.add_sub_cancel] at hdiff
  have hsub : k.succ - 1 - N = k - N := by omega
  have hsucc : (k.succ : ℝ) = ((k + 1 : ℕ) : ℝ) := rfl
  rw [hsub, hsucc]
  have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

/-- General MVT evaluation and upper bound for `1 + ∑_{m ≥ N+1} b̃_m ω^m` at any `ω ∈ (1, e^{c/N})`. -/
lemma dickmanB_sum_eq_and_bound (N : ℕ) (hN : 1 ≤ N) {c ω : ℝ}
    (hc : 0 < c) (hω1 : 1 < ω) (hω2 : ω < Real.exp (c / (N : ℝ))) :
    Summable (fun m : ℕ => dickmanB N m * ω ^ m) ∧
    1 + ∑' m : ℕ, dickmanB N m * ω ^ m = 2 + (ω - 1) * Real.exp ((harmonicPoly N).eval ω) ∧
    2 + (ω - 1) * Real.exp ((harmonicPoly N).eval ω) ≤
      2 + c * Real.exp (1 + c + c * Real.exp c) := by
  have hω0 : 0 < ω := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hH0 := harmonicPoly_const_zero N
  have hH_nn : ∀ n : ℕ, 0 ≤ (harmonicPoly N).coeff n := by
    intro n
    unfold harmonicPoly
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_nonneg fun m _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> positivity
  have hHpow_nn : ∀ r n : ℕ, 0 ≤ ((harmonicPoly N) ^ r).coeff n := by
    intro r
    induction r with
    | zero => intro n; rcases n with _ | n <;> simp [Polynomial.coeff_one]
    | succ r ih =>
      intro n
      rw [pow_succ, Polynomial.coeff_mul]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (ih p.1) (hH_nn p.2)
  have hH_eval_eq : ∀ r : ℕ,
      ∑' m : ℕ, PowerSeries.coeff m ((harmonicPoly N : PowerSeries ℝ) ^ r) * ω ^ m =
        ((harmonicPoly N).eval ω) ^ r := by
    intro r
    rw [← Polynomial.coe_pow]
    simp_rw [Polynomial.coeff_coe]
    have hfin : ∑' m : ℕ, ((harmonicPoly N) ^ r).coeff m * ω ^ m =
        ∑ m ∈ Finset.range (((harmonicPoly N) ^ r).natDegree + 1),
          ((harmonicPoly N) ^ r).coeff m * ω ^ m := by
      refine tsum_eq_sum fun m hm => ?_
      rw [Finset.mem_range, not_lt] at hm
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    rw [hfin, ← Polynomial.eval_eq_sum_range, Polynomial.eval_pow]
  have hH_eval_nn : 0 ≤ (harmonicPoly N).eval ω := by
    rw [Polynomial.eval_eq_sum_range]
    exact Finset.sum_nonneg fun m _ => mul_nonneg (hH_nn m) (pow_nonneg hω0.le m)
  have hγ_partial_le : ∀ K : ℕ,
      ∑ m ∈ Finset.range K, dickmanGamma N m * ω ^ m ≤ Real.exp ((harmonicPoly N).eval ω) := by
    intro K
    have hexp := congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) ((harmonicPoly N).eval ω)
    rw [← Real.exp_eq_exp_ℝ] at hexp
    have hsum_exp := Real.summable_pow_div_factorial ((harmonicPoly N).eval ω)
    calc
      ∑ m ∈ Finset.range K, dickmanGamma N m * ω ^ m
          = ∑ m ∈ Finset.range K,
              (∑ r ∈ Finset.range (m + 1),
                (1 / (r.factorial : ℝ)) *
                  PowerSeries.coeff m ((harmonicPoly N : PowerSeries ℝ) ^ r)) * ω ^ m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            unfold dickmanGamma dickmanExpSeries
            rw [coeff_subst_exp_eq_sum hH0 m]
      _ ≤ ∑ m ∈ Finset.range K,
              ∑ r ∈ Finset.range K,
                (1 / (r.factorial : ℝ)) *
                  (PowerSeries.coeff m ((harmonicPoly N : PowerSeries ℝ) ^ r) * ω ^ m) := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [Finset.mem_range] at hm
            rw [Finset.sum_mul]
            have hsub : Finset.range (m + 1) ⊆ Finset.range K := Finset.range_mono (by omega)
            calc
              ∑ r ∈ Finset.range (m + 1),
                  (1 / (r.factorial : ℝ)) *
                    PowerSeries.coeff m ((harmonicPoly N : PowerSeries ℝ) ^ r) * ω ^ m
                  = ∑ r ∈ Finset.range (m + 1),
                      (1 / (r.factorial : ℝ)) *
                        (PowerSeries.coeff m ((harmonicPoly N : PowerSeries ℝ) ^ r) * ω ^ m) := by
                    refine Finset.sum_congr rfl fun r _ => by ring
              _ ≤ ∑ r ∈ Finset.range K,
                      (1 / (r.factorial : ℝ)) *
                        (PowerSeries.coeff m ((harmonicPoly N : PowerSeries ℝ) ^ r) * ω ^ m) := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => ?_
                    rw [← Polynomial.coe_pow, Polynomial.coeff_coe]
                    exact mul_nonneg (by positivity) (mul_nonneg (hHpow_nn r m) (by positivity))
      _ = ∑ r ∈ Finset.range K,
            (1 / (r.factorial : ℝ)) *
              ∑ m ∈ Finset.range K,
                PowerSeries.coeff m ((harmonicPoly N : PowerSeries ℝ) ^ r) * ω ^ m := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
      _ ≤ ∑ r ∈ Finset.range K, ((harmonicPoly N).eval ω) ^ r / (r.factorial : ℝ) := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [show ((harmonicPoly N).eval ω) ^ r / (r.factorial : ℝ) =
              (1 / (r.factorial : ℝ)) * ((harmonicPoly N).eval ω) ^ r by ring]
            have hfac_nn : (0 : ℝ) ≤ 1 / (r.factorial : ℝ) := by positivity
            refine mul_le_mul_of_nonneg_left ?_ hfac_nn
            rw [← hH_eval_eq r]
            have hfin_s : Summable (fun m : ℕ =>
                PowerSeries.coeff m ((harmonicPoly N : PowerSeries ℝ) ^ r) * ω ^ m) := by
              have hcoe : (harmonicPoly N : PowerSeries ℝ) ^ r = (((harmonicPoly N) ^ r : Polynomial ℝ) : PowerSeries ℝ) :=
                (Polynomial.coe_pow r).symm
              rw [hcoe]
              refine summable_of_ne_finset_zero
                (s := Finset.range (((harmonicPoly N) ^ r).natDegree + 1)) fun m hm => ?_
              rw [Finset.mem_range, not_lt] at hm
              rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
            exact hfin_s.sum_le_tsum (Finset.range K) fun m _ => by
              rw [← Polynomial.coe_pow, Polynomial.coeff_coe]
              exact mul_nonneg (hHpow_nn r m) (by positivity)
      _ ≤ ∑' r : ℕ, ((harmonicPoly N).eval ω) ^ r / (r.factorial : ℝ) :=
            hsum_exp.sum_le_tsum (Finset.range K) (fun r _ => by positivity)
      _ = Real.exp ((harmonicPoly N).eval ω) := hexp.symm
  have hγ_sum : Summable (fun m : ℕ => dickmanGamma N m * ω ^ m) :=
    summable_of_sum_range_le (fun m => mul_nonneg (dickmanGamma_pos N hN m).le (by positivity))
      hγ_partial_le
  have hγ_tsum_le : ∑' m : ℕ, dickmanGamma N m * ω ^ m ≤ Real.exp ((harmonicPoly N).eval ω) :=
    Real.tsum_le_of_sum_range_le
      (fun m => mul_nonneg (dickmanGamma_pos N hN m).le (by positivity)) hγ_partial_le
  have hexp_partial_le : ∀ R : ℕ,
      ∑ r ∈ Finset.range R, ((harmonicPoly N).eval ω) ^ r / (r.factorial : ℝ) ≤
        ∑' m : ℕ, dickmanGamma N m * ω ^ m := by
    intro R
    set D : ℕ := R * N + 1
    have hdeg : ∀ r ∈ Finset.range R, ((harmonicPoly N) ^ r).natDegree < D := by
      intro r hr
      rw [Finset.mem_range] at hr
      have hHdeg : (harmonicPoly N).natDegree ≤ N := by
        unfold harmonicPoly
        refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun m hm => ?_⟩
        rw [Finset.mem_Icc] at hm
        exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) hm.2
      have hpow_deg := Polynomial.natDegree_pow_le (p := harmonicPoly N) (n := r)
      have h1 : r * (harmonicPoly N).natDegree ≤ r * N := Nat.mul_le_mul_left r hHdeg
      have h2 : r * N ≤ R * N := Nat.mul_le_mul_right N hr.le
      dsimp only [D]; omega
    calc
      ∑ r ∈ Finset.range R, ((harmonicPoly N).eval ω) ^ r / (r.factorial : ℝ)
          = ∑ r ∈ Finset.range R, (1 / (r.factorial : ℝ)) *
              ∑ m ∈ Finset.range D,
                PowerSeries.coeff m ((harmonicPoly N : PowerSeries ℝ) ^ r) * ω ^ m := by
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [div_eq_inv_mul, ← one_div]
            congr 1
            rw [← hH_eval_eq r, ← Polynomial.coe_pow]
            exact tsum_eq_sum fun m hm => by
              rw [Finset.mem_range, not_lt] at hm
              rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hdeg r hr) hm),
                zero_mul]
      _ = ∑ m ∈ Finset.range D,
            ∑ r ∈ Finset.range R,
              (1 / (r.factorial : ℝ)) *
                (PowerSeries.coeff m ((harmonicPoly N : PowerSeries ℝ) ^ r) * ω ^ m) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ m ∈ Finset.range D, dickmanGamma N m * ω ^ m := by
            refine Finset.sum_le_sum fun m _ => ?_
            unfold dickmanGamma dickmanExpSeries
            rw [coeff_subst_exp_eq_sum hH0 m, Finset.sum_mul]
            have hterm_eq : ∀ r : ℕ,
                (1 / (r.factorial : ℝ)) *
                  (PowerSeries.coeff m ((harmonicPoly N : PowerSeries ℝ) ^ r) * ω ^ m) =
                (1 / (r.factorial : ℝ)) *
                  PowerSeries.coeff m ((harmonicPoly N : PowerSeries ℝ) ^ r) * ω ^ m :=
              fun r => by ring
            simp_rw [hterm_eq]
            have hA_zero : ∀ k ≤ 0, PowerSeries.coeff k (harmonicPoly N : PowerSeries ℝ) = 0 :=
              fun k hk => by
                have hk0 : k = 0 := by omega
                rw [hk0, PowerSeries.coeff_zero_eq_constantCoeff]; exact hH0
            have hsub_sum :
                ∑ r ∈ Finset.range R,
                    (1 / (r.factorial : ℝ)) *
                      PowerSeries.coeff m ((harmonicPoly N : PowerSeries ℝ) ^ r) * ω ^ m ≤
                  ∑ r ∈ Finset.range (max R (m + 1)),
                    (1 / (r.factorial : ℝ)) *
                      PowerSeries.coeff m ((harmonicPoly N : PowerSeries ℝ) ^ r) * ω ^ m := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
                fun r _ _ => ?_
              rw [← Polynomial.coe_pow, Polynomial.coeff_coe]
              exact mul_nonneg (mul_nonneg (by positivity) (hHpow_nn r m)) (by positivity)
            refine le_trans hsub_sum (le_of_eq ?_)
            refine (Finset.sum_subset (Finset.range_mono (le_max_right R (m + 1))) fun r _ hr => ?_).symm
            rw [Finset.mem_range, not_lt] at hr
            have h0 := coeff_pow_eq_zero_of_le hA_zero r m (by omega) (by omega)
            simp [h0]
      _ ≤ ∑' m : ℕ, dickmanGamma N m * ω ^ m :=
            hγ_sum.sum_le_tsum (Finset.range D)
              (fun m _ => mul_nonneg (dickmanGamma_pos N hN m).le (by positivity))
  have hγ_tsum_eq : ∑' m : ℕ, dickmanGamma N m * ω ^ m = Real.exp ((harmonicPoly N).eval ω) := by
    refine le_antisymm hγ_tsum_le ?_
    have hexp := congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) ((harmonicPoly N).eval ω)
    rw [← Real.exp_eq_exp_ℝ] at hexp
    rw [hexp]
    exact Real.tsum_le_of_sum_range_le (fun r => by positivity) hexp_partial_le
  -- Step 2: Summable and exact sum for dickmanB N m * ω^m
  have hb_eq : ∀ m : ℕ,
      dickmanB N (m + 1) * ω ^ (m + 1) =
        dickmanGamma N m * ω ^ (m + 1) - dickmanGamma N (m + 1) * ω ^ (m + 1) := by
    intro m
    unfold dickmanB
    by_cases hm : N + 1 ≤ m + 1
    · simp only [hm, ↓reduceIte, dickmanPhi_coeff_succ]; ring
    · simp only [hm, ↓reduceIte, zero_mul]
      rw [dickmanGamma_eq_one N m (by omega), dickmanGamma_eq_one N (m + 1) (by omega), sub_self]
  have hγ_shift : Summable (fun m : ℕ => dickmanGamma N m * ω ^ (m + 1)) := by
    have h1 : (fun m : ℕ => dickmanGamma N m * ω ^ (m + 1)) =
        fun m => (dickmanGamma N m * ω ^ m) * ω := by ext m; rw [pow_succ]; ring
    rw [h1]; exact hγ_sum.mul_right ω
  have hγ_succ : Summable (fun m : ℕ => dickmanGamma N (m + 1) * ω ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr hγ_sum
  have hb_succ_sum : Summable (fun m : ℕ => dickmanB N (m + 1) * ω ^ (m + 1)) := by
    simp_rw [hb_eq]; exact hγ_shift.sub hγ_succ
  have hb_sum : Summable (fun m : ℕ => dickmanB N m * ω ^ m) :=
    (summable_nat_add_iff 1).mp hb_succ_sum
  have hb_tsum : 1 + ∑' m : ℕ, dickmanB N m * ω ^ m =
      2 + (ω - 1) * Real.exp ((harmonicPoly N).eval ω) := by
    rw [hb_sum.tsum_eq_zero_add]
    have hb0 : dickmanB N 0 = 0 := by unfold dickmanB; simp [show ¬ N + 1 ≤ 0 by omega]
    rw [hb0, zero_mul, zero_add]
    simp_rw [hb_eq]
    rw [hγ_shift.tsum_sub hγ_succ]
    have hts1 : ∑' m : ℕ, dickmanGamma N m * ω ^ (m + 1) =
        ω * ∑' m : ℕ, dickmanGamma N m * ω ^ m := by
      have : (fun m : ℕ => dickmanGamma N m * ω ^ (m + 1)) =
          fun m => ω * (dickmanGamma N m * ω ^ m) := by ext m; rw [pow_succ]; ring
      rw [this, tsum_mul_left]
    have hts2 : ∑' m : ℕ, dickmanGamma N (m + 1) * ω ^ (m + 1) =
        (∑' m : ℕ, dickmanGamma N m * ω ^ m) - 1 := by
      have := hγ_sum.tsum_eq_zero_add
      rw [dickmanGamma_zero, pow_zero, mul_one] at this
      linarith
    rw [hts1, hts2, hγ_tsum_eq]; ring
  -- Step 3: MVT bound on (0, c]
  have hω_sub : ω - 1 ≤ (c * Real.exp c) / (N : ℝ) := by
    have h1 := exp_sub_one_le_mul_exp (x := c / (N : ℝ)) (c := c) (by positivity)
      (div_le_self hc.le (by exact_mod_cast hN))
    have h2 : Real.exp c * (c / (N : ℝ)) = (c * Real.exp c) / (N : ℝ) := by ring
    linarith
  have hH_eval_ub : (harmonicPoly N).eval ω ≤ 1 + Real.log (N : ℝ) + c * Real.exp c := by
    have hsplit : (harmonicPoly N).eval ω =
        harmonicNum N + ∑ m ∈ Finset.Icc 1 N, (ω ^ m - 1) / (m : ℝ) := by
      unfold harmonicPoly harmonicNum
      rw [Polynomial.eval_finsetSum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
    rw [hsplit]
    have hsum_le : ∑ m ∈ Finset.Icc 1 N, (ω ^ m - 1) / (m : ℝ) ≤ c * Real.exp c := by
      calc
        ∑ m ∈ Finset.Icc 1 N, (ω ^ m - 1) / (m : ℝ)
            ≤ ∑ _m ∈ Finset.Icc 1 N, (c * Real.exp c) / (N : ℝ) := by
              refine Finset.sum_le_sum fun m hm => ?_
              rw [Finset.mem_Icc] at hm
              have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
              have hωm : ω ^ m ≤ Real.exp ((m : ℝ) * c / (N : ℝ)) := by
                calc
                  ω ^ m ≤ (Real.exp (c / (N : ℝ))) ^ m := pow_le_pow_left₀ hω0.le hω2.le m
                  _ = Real.exp ((m : ℝ) * (c / (N : ℝ))) := (Real.exp_nat_mul _ m).symm
                  _ = Real.exp ((m : ℝ) * c / (N : ℝ)) := by ring_nf
              have hmc_le : (m : ℝ) * c / (N : ℝ) ≤ c := by
                rw [div_le_iff₀ hNpos]
                have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm.2
                nlinarith
              have hmvt := exp_sub_one_le_mul_exp (x := (m : ℝ) * c / (N : ℝ)) (c := c)
                (by positivity) hmc_le
              have hsub : ω ^ m - 1 ≤ Real.exp c * ((m : ℝ) * c / (N : ℝ)) := by linarith
              rw [div_le_div_iff₀ hmpos hNpos]
              have hmul := mul_le_mul_of_nonneg_right hsub hNpos.le
              have hsimp : Real.exp c * ((m : ℝ) * c / (N : ℝ)) * (N : ℝ) =
                  c * Real.exp c * (m : ℝ) := by field_simp
              linarith
        _ = (N : ℝ) * ((c * Real.exp c) / (N : ℝ)) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
              simp only [Nat.add_sub_cancel]
        _ = c * Real.exp c := by field_simp
    linarith [harmonicNum_le_one_add_log N hN]
  have hub : 2 + (ω - 1) * Real.exp ((harmonicPoly N).eval ω) ≤
      2 + c * Real.exp (1 + c + c * Real.exp c) := by
    have hexp_ub : Real.exp ((harmonicPoly N).eval ω) ≤
        (N : ℝ) * Real.exp (1 + c * Real.exp c) := by
      calc
        Real.exp ((harmonicPoly N).eval ω)
            ≤ Real.exp (1 + Real.log (N : ℝ) + c * Real.exp c) := Real.exp_le_exp.mpr hH_eval_ub
        _ = Real.exp (Real.log (N : ℝ)) * Real.exp (1 + c * Real.exp c) := by
              rw [← Real.exp_add]; ring_nf
        _ = (N : ℝ) * Real.exp (1 + c * Real.exp c) := by rw [Real.exp_log hNpos]
    have hprod_le : (ω - 1) * Real.exp ((harmonicPoly N).eval ω) ≤
        ((c * Real.exp c) / (N : ℝ)) * ((N : ℝ) * Real.exp (1 + c * Real.exp c)) :=
      mul_le_mul hω_sub hexp_ub (Real.exp_pos _).le (by positivity)
    have hsimp : ((c * Real.exp c) / (N : ℝ)) * ((N : ℝ) * Real.exp (1 + c * Real.exp c)) =
        c * Real.exp (1 + c + c * Real.exp c) := by
      have h1 : Real.exp c * Real.exp (1 + c * Real.exp c) =
          Real.exp (1 + c + c * Real.exp c) := by
        rw [← Real.exp_add]; ring_nf
      calc
        c * Real.exp c / (N : ℝ) * ((N : ℝ) * Real.exp (1 + c * Real.exp c))
            = c * (Real.exp c * Real.exp (1 + c * Real.exp c)) * ((N : ℝ) / (N : ℝ)) := by ring
        _ = c * Real.exp (1 + c + c * Real.exp c) := by rw [h1, div_self hNpos.ne', mul_one]
    linarith
  exact ⟨hb_sum, hb_tsum, hub⟩

/-! ### Part 6: Proof of Lemma 2.3 (`lemma_2_3_dickman_proved`) -/

private lemma lemma_2_3_part1 (N : ℕ) (hN : 1 ≤ N) :
    (∀ m : ℕ, m ≤ N → dickmanGamma N m = 1) ∧
    (∀ m : ℕ, N ≤ m → dickmanGamma N (m + 1) < dickmanGamma N m) ∧
    PowerSeries.coeff 0 (dickmanPhi N) = 1 ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ N → PowerSeries.coeff m (dickmanPhi N) = 0) ∧
    (∀ m : ℕ, N + 1 ≤ m →
      dickmanB N m = dickmanGamma N (m - 1 - N) / (m : ℝ) ∧ 0 < dickmanB N m) ∧
    (∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N + 1 → dickmanB N m = 1 / (m : ℝ)) ∧
    1 - Real.log 2 < dickmanGamma N (2 * N - 1) ∧
    (0.3068 : ℝ) < 1 - Real.log 2 := by
  refine ⟨dickmanGamma_eq_one N, ?_, dickmanPhi_coeff_zero N, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    have hdiff := dickmanGamma_diff N hN (m + 1) (by omega)
    have hpos := dickmanGamma_pos N hN (m - N)
    have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    simp only [Nat.add_sub_cancel] at hdiff
    nlinarith
  · intro m hm1 hmN
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [dickmanPhi_coeff_succ, dickmanGamma_eq_one N (j + 1) hmN,
      dickmanGamma_eq_one N j (by omega), sub_self]
  · intro m hm
    refine ⟨dickmanB_eq_gamma_div N hN m hm, ?_⟩
    rw [dickmanB_eq_gamma_div N hN m hm]
    exact div_pos (dickmanGamma_pos N hN _) (by exact_mod_cast (by omega : 0 < m))
  · intro m hm1 hm2
    rw [dickmanB_eq_gamma_div N hN m hm1, dickmanGamma_eq_one N (m - 1 - N) (by omega)]
  · have hteles : dickmanGamma N (2 * N - 1) =
        1 - ∑ m ∈ Finset.Icc (N + 1) (2 * N - 1), (1 : ℝ) / (m : ℝ) := by
      have hstep : ∀ t : ℕ, t ≤ N - 1 →
          dickmanGamma N (N + t) =
            1 - ∑ m ∈ Finset.Icc (N + 1) (N + t), (1 : ℝ) / (m : ℝ) := by
        intro t
        induction t with
        | zero =>
          intro _
          simp [dickmanGamma_eq_one N N le_rfl]
        | succ t ih =>
          intro ht
          have hprev := ih (by omega)
          have hdiff := dickmanGamma_diff N hN (N + t + 1) (by omega)
          have hsub1 : N + t + 1 - 1 = N + t := by omega
          have hsub2 : N + t - N = t := by omega
          rw [hsub1, hsub2, dickmanGamma_eq_one N t (by omega)] at hdiff
          have hsplit : Finset.Icc (N + 1) (N + (t + 1)) =
              insert (N + t + 1) (Finset.Icc (N + 1) (N + t)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : N + t + 1 ∉ Finset.Icc (N + 1) (N + t) := by simp
          rw [hsplit, Finset.sum_insert hnot]
          have hne : ((N + t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hnext : dickmanGamma N (N + t + 1) =
              dickmanGamma N (N + t) - (1 : ℝ) / ((N + t + 1 : ℕ) : ℝ) := by
            have h1 : dickmanGamma N (N + t + 1) - dickmanGamma N (N + t) =
                -((1 : ℝ) / ((N + t + 1 : ℕ) : ℝ)) := by
              rw [eq_neg_iff_add_eq_zero]
              have := congrArg (fun x => x / ((N + t + 1 : ℕ) : ℝ)) hdiff
              field_simp at this ⊢; linarith
            linarith
          rw [show N + (t + 1) = N + t + 1 by omega, hnext, hprev]
          ring
      have heq : 2 * N - 1 = N + (N - 1) := by omega
      rw [heq]
      exact hstep (N - 1) le_rfl
    rw [hteles]
    have hsum_lt : ∑ m ∈ Finset.Icc (N + 1) (2 * N - 1), (1 : ℝ) / (m : ℝ) < Real.log 2 := by
      have hle := sum_inv_Icc_lt_log (a := N) (b := 2 * N - 1) hN (by omega)
      have hlog_lt : Real.log ((2 * N - 1 : ℕ) : ℝ) < Real.log ((2 * N : ℕ) : ℝ) := by
        refine Real.log_lt_log (by exact_mod_cast (by omega : 0 < 2 * N - 1)) ?_
        exact_mod_cast (by omega : 2 * N - 1 < 2 * N)
      have hlog2 : Real.log ((2 * N : ℕ) : ℝ) - Real.log (N : ℝ) = Real.log 2 := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)]
        ring
      linarith
    linarith
  · linarith [Real.log_two_lt_d9]

private lemma lemma_2_3_part2 (N : ℕ) (hN : 1 ≤ N)
    (R : Subring ℝ) {k : ℕ} (Λ : Fin k → ℂ)
    (hk : 2 ≤ k) (hBH : SatisfiesBH R Λ)
    (qR : Polynomial ℝ) (hq : qR.map Complex.ofRealHom = qPoly Λ)
    (r : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ) (F₀ : PowerSeries ℝ)
    (hks : ∀ j : Fin r, 1 ≤ ks j ∧ ks j ≤ N ∧ 0 < (powerTrace Λ (ks j)).re)
    (_hws : ∀ j : Fin r, RPos R (ws j) ∧ ws j ≤ (secondaryRadius Λ / 2) ^ (ks j))
    (hF₀_mul : F₀ * (cyclePoly ks ws : PowerSeries ℝ) = (qR : PowerSeries ℝ))
    (hF₀_0 : PowerSeries.coeff 0 F₀ = 1)
    (hF₀_van : ∀ n : ℕ, 1 ≤ n → n ≤ N → PowerSeries.coeff n F₀ = 0)
    (h_tr : ∀ m : ℕ, N + 1 ≤ m →
      0 ≤ cyclePowerTrace ks ws m ∧
      cyclePowerTrace ks ws m ≤ (secondaryRadius Λ) ^ m / 4) :
    let lam₁ := perronRoot Λ
    let σ := Real.sqrt (secondaryRadius Λ / lam₁)
    let δN := (k : ℝ) * σ ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - σ))
    ∃ H : PowerSeries ℝ,
      (∀ s : ℕ, s ≤ N → PowerSeries.coeff s H = 0) ∧
      scaleSeries lam₁⁻¹ F₀ = dickmanPhi N * (1 + H) ∧
      (δN ≤ Real.log 2 →
        Summable (fun s : ℕ => |PowerSeries.coeff s H| * σ⁻¹ ^ s) ∧
        weightedL1Norm H σ ≤ 2 * δN) := by
  dsimp only
  obtain ⟨h_nz, ⟨i₀, lam₁, hlam₁_pos, hΛi₀, hdom⟩, _, hTr⟩ := hBH
  have hpr : perronRoot Λ = lam₁ := perronRoot_eq_of_perron hlam₁_pos hΛi₀ hdom
  obtain ⟨hρ_pos, hρ_lt, hρ_le, _⟩ := secondaryRadius_spec hk h_nz hlam₁_pos hΛi₀ hdom
  set ρ := secondaryRadius Λ
  set τ := ρ / lam₁
  set σ := Real.sqrt (ρ / lam₁)
  have hτ_pos : 0 < τ := div_pos hρ_pos hlam₁_pos
  have hτ_lt1 : τ < 1 := (div_lt_one hlam₁_pos).mpr (hpr ▸ hρ_lt)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hτ_pos
  have hσ_lt1 : σ < 1 := by
    have : σ ^ 2 < 1 ^ 2 := by rw [Real.sq_sqrt hτ_pos.le, one_pow]; exact hτ_lt1
    nlinarith
  have hσ_sq : σ ^ 2 = τ := Real.sq_sqrt hτ_pos.le
  let eTilde : ℕ → ℝ := fun m =>
    lam₁⁻¹ ^ m * ((∑ j ∈ Finset.univ.erase i₀, (Λ j) ^ m).re - cyclePowerTrace ks ws m)
  let A_err : PowerSeries ℝ :=
    PowerSeries.mk fun m => if N + 1 ≤ m then -eTilde m / (m : ℝ) else 0
  have hA_van : ∀ s : ℕ, s ≤ N → PowerSeries.coeff s A_err = 0 := by
    intro s hs
    simp only [A_err, PowerSeries.coeff_mk]
    simp [show ¬ N + 1 ≤ s by omega]
  have hA0 : PowerSeries.constantCoeff A_err = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact hA_van 0 (Nat.zero_le N)
  let E_err : PowerSeries ℝ := PowerSeries.subst A_err (PowerSeries.exp ℝ)
  let H : PowerSeries ℝ := E_err - 1
  refine ⟨H, ?_, ?_, ?_⟩
  · intro s hs
    rcases s with _ | s
    · rw [PowerSeries.coeff_zero_eq_constantCoeff]
      change PowerSeries.constantCoeff (E_err - 1) = 0
      rw [map_sub, constantCoeff_subst_exp hA0, map_one, sub_self]
    · have hsub : PowerSeries.coeff (s + 1) H = PowerSeries.coeff (s + 1) E_err := by simp [H]
      rw [hsub, coeff_subst_exp_eq_sum hA0 (s + 1)]
      refine Finset.sum_eq_zero fun m _ => ?_
      rcases m with _ | m
      · simp
      · rw [coeff_pow_eq_zero_of_le hA_van (m + 1) (s + 1) (by omega) (by nlinarith), mul_zero]
  · rw [hpr]
    suffices hC :
        (scaleSeries lam₁⁻¹ F₀).map Complex.ofRealHom =
          (dickmanPhi N * (1 + H)).map Complex.ofRealHom by
      ext n
      have hn := congrArg (PowerSeries.coeff n) hC
      simp only [PowerSeries.coeff_map, Complex.ofRealHom_eq_coe] at hn
      exact Complex.ofReal_injective hn
    have hLHS_const : PowerSeries.constantCoeff ((scaleSeries lam₁⁻¹ F₀).map Complex.ofRealHom) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, scaleSeries,
        PowerSeries.coeff_mk, hF₀_0, pow_zero, mul_one, map_one]
    have hRHS_const : PowerSeries.constantCoeff ((dickmanPhi N * (1 + H)).map Complex.ofRealHom) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
        dickmanPhi_coeff_zero, one_mul]
      have hH0' : PowerSeries.constantCoeff (1 + H) = 1 := by
        change PowerSeries.constantCoeff (1 + (E_err - 1)) = 1
        rw [add_sub_cancel]
        exact constantCoeff_subst_exp hA0
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hH0', map_one]
    set F₀C : PowerSeries ℂ := F₀.map Complex.ofRealHom
    set PC : PowerSeries ℂ := (((cyclePoly ks ws).map Complex.ofRealHom : Polynomial ℂ) : PowerSeries ℂ)
    have hF₀P : F₀C * PC = (qPoly Λ : PowerSeries ℂ) := by
      have h1 := congrArg (PowerSeries.map Complex.ofRealHom) hF₀_mul
      rw [map_mul] at h1
      have hPcoe : (cyclePoly ks ws : PowerSeries ℝ).map Complex.ofRealHom = PC := by
        ext n; simp [PC]
      have hqcoe : (qR : PowerSeries ℝ).map Complex.ofRealHom = (qPoly Λ : PowerSeries ℂ) := by
        rw [← hq]; ext n; simp
      rwa [hPcoe, hqcoe] at h1
    have hPC_unit : IsUnit PC := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      have hP0 : (cyclePoly ks ws).coeff 0 = 1 := by
        unfold cyclePoly
        rw [← Polynomial.constantCoeff_apply, map_prod]
        refine Finset.prod_eq_one fun j _ => ?_
        rw [Polynomial.constantCoeff_apply, Polynomial.coeff_sub, Polynomial.coeff_one_zero,
          Polynomial.coeff_C_mul_X_pow]
        simp [show 0 ≠ ks j by have := (hks j).1; omega]
      have : PowerSeries.constantCoeff PC = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]
        simp [PC, hP0]
      rw [this]; exact isUnit_one
    set diffTrace : PowerSeries ℂ :=
      PowerSeries.mk fun m => if 1 ≤ m then powerTrace Λ m - (cyclePowerTrace ks ws m : ℂ) else 0
    have hF₀C_logd : -PowerSeries.X * PowerSeries.derivative F₀C = F₀C * diffTrace := by
      have hqD := neg_X_mul_deriv_qPoly Λ
      have hPD := neg_X_mul_deriv_cyclePoly ks ws (fun j => (hks j).1)
      rw [← hF₀P, powerSeries_deriv_mul] at hqD
      have hcomb :
          (-PowerSeries.X * PowerSeries.derivative F₀C) * PC = (F₀C * diffTrace) * PC := by
        have hsum_diff :
            PowerSeries.mk (fun m => if 1 ≤ m then powerTrace Λ m else 0) -
              PowerSeries.mk (fun m => if 1 ≤ m then (cyclePowerTrace ks ws m : ℂ) else 0) =
            diffTrace := by
          ext m; simp only [map_sub, PowerSeries.coeff_mk, diffTrace]; split_ifs <;> ring
        calc
          (-PowerSeries.X * PowerSeries.derivative F₀C) * PC
              = -PowerSeries.X * (PowerSeries.derivative F₀C * PC + F₀C * PowerSeries.derivative PC) -
                F₀C * (-PowerSeries.X * PowerSeries.derivative PC) := by ring
          _ = F₀C * PC * PowerSeries.mk (fun m => if 1 ≤ m then powerTrace Λ m else 0) -
              F₀C * (PC * PowerSeries.mk (fun m => if 1 ≤ m then (cyclePowerTrace ks ws m : ℂ) else 0)) := by
                rw [hqD, hPD]
          _ = (F₀C * (PowerSeries.mk (fun m => if 1 ≤ m then powerTrace Λ m else 0) -
                PowerSeries.mk (fun m => if 1 ≤ m then (cyclePowerTrace ks ws m : ℂ) else 0))) * PC := by ring
          _ = (F₀C * diffTrace) * PC := by rw [hsum_diff]
      exact hPC_unit.mul_right_cancel hcomb
    have hdiff_van : ∀ m : ℕ, m ≤ N → PowerSeries.coeff m diffTrace = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro hm
        rcases m with _ | m
        · simp [diffTrace]
        · have hLHS0 : PowerSeries.coeff (m + 1) (-PowerSeries.X * PowerSeries.derivative F₀C) = 0 := by
            rw [neg_mul, map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
            have hF0m : PowerSeries.coeff (m + 1) F₀C = 0 := by
              simp [F₀C, hF₀_van (m + 1) (by omega) hm]
            simp [hF0m]
          have hRHS := congrArg (PowerSeries.coeff (m + 1)) hF₀C_logd
          rw [hLHS0, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => PowerSeries.coeff i F₀C * PowerSeries.coeff j diffTrace),
            Finset.sum_range_succ'] at hRHS
          have hrest : ∑ k ∈ Finset.range (m + 1),
              PowerSeries.coeff (k + 1) F₀C * PowerSeries.coeff (m + 1 - (k + 1)) diffTrace = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [Finset.mem_range] at hk
            rw [ih (m + 1 - (k + 1)) (by omega) (by omega), mul_zero]
          have hF₀C0 : PowerSeries.coeff 0 F₀C = 1 := by simp [F₀C, hF₀_0]
          rw [hrest, zero_add, Nat.sub_zero, hF₀C0, one_mul] at hRHS
          exact hRHS.symm
    have hdiff_eq_eTilde : ∀ m : ℕ, 1 ≤ m →
        PowerSeries.coeff m diffTrace * (lam₁⁻¹ : ℂ) ^ m = 1 + (eTilde m : ℂ) := by
      intro m hm
      simp only [diffTrace, PowerSeries.coeff_mk, hm, ↓reduceIte]
      have hsplit : powerTrace Λ m = (lam₁ : ℂ) ^ m + ∑ j ∈ Finset.univ.erase i₀, (Λ j) ^ m := by
        unfold powerTrace
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hΛi₀]
      obtain ⟨s, _, hs⟩ := hTr.1 m hm
      have him : (∑ j ∈ Finset.univ.erase i₀, (Λ j) ^ m).im = 0 := by
        have := congrArg Complex.im (hsplit.symm.trans hs)
        simp only [Complex.add_im, Complex.ofReal_im] at this
        have hpow_im : ((lam₁ : ℂ) ^ m).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
        linarith
      have hreal : ∑ j ∈ Finset.univ.erase i₀, (Λ j) ^ m =
          (((∑ j ∈ Finset.univ.erase i₀, (Λ j) ^ m).re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · rw [Complex.ofReal_im]; exact him
      rw [hsplit, hreal]
      simp only [eTilde, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_sub]
      have hlam_ne : (lam₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam₁_pos.ne'
      have hpow_cancel : (lam₁ : ℂ) ^ m * (lam₁ : ℂ)⁻¹ ^ m = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hlam_ne, one_pow]
      calc
        ((lam₁ : ℂ) ^ m + ↑(∑ j ∈ Finset.univ.erase i₀, Λ j ^ m).re - ↑(cyclePowerTrace ks ws m)) *
            (lam₁ : ℂ)⁻¹ ^ m
            = (lam₁ : ℂ) ^ m * (lam₁ : ℂ)⁻¹ ^ m +
              (lam₁ : ℂ)⁻¹ ^ m * (↑(∑ j ∈ Finset.univ.erase i₀, Λ j ^ m).re - ↑(cyclePowerTrace ks ws m)) := by ring
        _ = 1 + (lam₁ : ℂ)⁻¹ ^ m * (↑(∑ j ∈ Finset.univ.erase i₀, Λ j ^ m).re - ↑(cyclePowerTrace ks ws m)) := by
              rw [hpow_cancel]
    set L_target : PowerSeries ℂ :=
      PowerSeries.mk fun m => if N + 1 ≤ m then 1 + (eTilde m : ℂ) else 0
    have hLHS_logd :
        -PowerSeries.X * PowerSeries.derivative ((scaleSeries lam₁⁻¹ F₀).map Complex.ofRealHom) =
          ((scaleSeries lam₁⁻¹ F₀).map Complex.ofRealHom) * L_target := by
      ext n
      have hn := congrArg (fun p => PowerSeries.coeff n p * (lam₁⁻¹ : ℂ) ^ n) hF₀C_logd
      rcases n with _ | n
      · simp [PowerSeries.coeff_mul, L_target]
      · have hLHS_n :
            PowerSeries.coeff (n + 1)
                (-PowerSeries.X * PowerSeries.derivative ((scaleSeries lam₁⁻¹ F₀).map Complex.ofRealHom)) =
              PowerSeries.coeff (n + 1) (-PowerSeries.X * PowerSeries.derivative F₀C) *
                (lam₁⁻¹ : ℂ) ^ (n + 1) := by
          simp only [neg_mul, map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
            PowerSeries.coeff_map, scaleSeries, PowerSeries.coeff_mk, F₀C,
            Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
          ring
        have hRHS_n :
            PowerSeries.coeff (n + 1) (((scaleSeries lam₁⁻¹ F₀).map Complex.ofRealHom) * L_target) =
              PowerSeries.coeff (n + 1) (F₀C * diffTrace) * (lam₁⁻¹ : ℂ) ^ (n + 1) := by
          rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mem_antidiagonal] at hp
          have hpow : (lam₁⁻¹ : ℂ) ^ (n + 1) = (lam₁⁻¹ : ℂ) ^ p.1 * (lam₁⁻¹ : ℂ) ^ p.2 := by
            rw [← hp, pow_add]
          rw [hpow]
          have hL_p2 : PowerSeries.coeff p.2 L_target =
              PowerSeries.coeff p.2 diffTrace * (lam₁⁻¹ : ℂ) ^ p.2 := by
            by_cases hp2 : N + 1 ≤ p.2
            · simp only [L_target, PowerSeries.coeff_mk, hp2, ↓reduceIte]
              exact (hdiff_eq_eTilde p.2 (by omega)).symm
            · simp only [L_target, PowerSeries.coeff_mk, hp2, ↓reduceIte]
              rw [hdiff_van p.2 (by omega), zero_mul]
          rw [hL_p2]
          simp only [PowerSeries.coeff_map, scaleSeries, PowerSeries.coeff_mk, F₀C,
            Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
          ring
        rw [hLHS_n, hRHS_n, hn]
    have hRHS_logd :
        -PowerSeries.X * PowerSeries.derivative ((dickmanPhi N * (1 + H)).map Complex.ofRealHom) =
          ((dickmanPhi N * (1 + H)).map Complex.ofRealHom) * L_target := by
      have h1H : 1 + H = E_err := by simp [H]
      rw [h1H]
      have hPhi_map :
          (dickmanPhi N * E_err).map Complex.ofRealHom =
            (1 - PowerSeries.X) *
              ((dickmanExpSeries N).map Complex.ofRealHom *
                E_err.map Complex.ofRealHom) := by
        unfold dickmanPhi
        rw [map_mul, map_mul, map_sub, map_one, PowerSeries.map_X, mul_assoc]
      rw [hPhi_map]
      have hD1 : -PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.X : PowerSeries ℂ) =
          (1 - PowerSeries.X) * PowerSeries.mk (fun m => if 1 ≤ m then (1 : ℂ) else 0) := by
        have h := neg_X_mul_deriv_one_sub_C_X_pow (1 : ℂ) 1 le_rfl
        simpa using h
      have hD2 : -PowerSeries.X * PowerSeries.derivative ((dickmanExpSeries N).map Complex.ofRealHom) =
          (dickmanExpSeries N).map Complex.ofRealHom *
            PowerSeries.mk (fun m => if 1 ≤ m ∧ m ≤ N then (-1 : ℂ) else 0) := by
        have hderiv_map :
            PowerSeries.derivative ((dickmanExpSeries N).map Complex.ofRealHom) =
              (PowerSeries.derivative (dickmanExpSeries N)).map Complex.ofRealHom := by
          ext n; simp [PowerSeries.coeff_derivative]
        rw [hderiv_map, dickmanExpSeries_deriv N, map_mul]
        have hsum_map :
            -PowerSeries.X * (∑ j ∈ Finset.range N, (PowerSeries.X : PowerSeries ℝ) ^ j).map Complex.ofRealHom =
              PowerSeries.mk (fun m => if 1 ≤ m ∧ m ≤ N then (-1 : ℂ) else 0) := by
          ext m
          rcases m with _ | m
          · simp
          · rw [neg_mul, map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map, map_sum]
            simp only [PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
            by_cases hm : m < N
            · rw [Finset.sum_eq_single m]
              · simp [show 1 ≤ m + 1 ∧ m + 1 ≤ N by omega]
              · intro b _ hb; simp [hb.symm]
              · intro hnot; exact (hnot (Finset.mem_range.mpr hm)).elim
            · have hzero : ∑ x ∈ Finset.range N, (if m = x then (1 : ℝ) else 0) = 0 := by
                refine Finset.sum_eq_zero fun x hx => ?_
                rw [Finset.mem_range] at hx; simp [show m ≠ x by omega]
              have hnot : ¬ (1 ≤ m + 1 ∧ m + 1 ≤ N) := by omega
              simp only [hnot, ↓reduceIte, hzero, map_zero, neg_zero]
        calc
          -PowerSeries.X * ((∑ j ∈ Finset.range N, (PowerSeries.X : PowerSeries ℝ) ^ j).map Complex.ofRealHom *
              (dickmanExpSeries N).map Complex.ofRealHom)
              = (dickmanExpSeries N).map Complex.ofRealHom *
                  (-PowerSeries.X * (∑ j ∈ Finset.range N, (PowerSeries.X : PowerSeries ℝ) ^ j).map Complex.ofRealHom) := by ring
          _ = (dickmanExpSeries N).map Complex.ofRealHom *
                PowerSeries.mk (fun m => if 1 ≤ m ∧ m ≤ N then (-1 : ℂ) else 0) := by rw [hsum_map]
      have hD3 :
          -PowerSeries.X * PowerSeries.derivative (E_err.map Complex.ofRealHom) =
            E_err.map Complex.ofRealHom *
              PowerSeries.mk (fun m => if N + 1 ≤ m then (eTilde m : ℂ) else 0) := by
        have hsub : PowerSeries.HasSubst A_err := PowerSeries.HasSubst.of_constantCoeff_zero' hA0
        have hderiv_map :
            PowerSeries.derivative (E_err.map Complex.ofRealHom) =
              (PowerSeries.derivative E_err).map Complex.ofRealHom := by
          ext n; simp [PowerSeries.coeff_derivative]
        rw [hderiv_map]
        have hDE : PowerSeries.derivative E_err = E_err * PowerSeries.derivative A_err := by
          dsimp only [E_err]
          rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp]
        rw [hDE, map_mul]
        have hA_d :
            -PowerSeries.X * (PowerSeries.derivative A_err).map Complex.ofRealHom =
              PowerSeries.mk (fun m => if N + 1 ≤ m then (eTilde m : ℂ) else 0) := by
          ext m
          rcases m with _ | m
          · simp
          · rw [neg_mul, map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map,
              PowerSeries.coeff_derivative]
            simp only [A_err, PowerSeries.coeff_mk, Complex.ofRealHom_eq_coe]
            by_cases hm : N + 1 ≤ m + 1
            · simp only [hm, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_neg,
                Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_one]
              have hne : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
              push_cast
              field_simp
            · simp [hm]
        calc
          -PowerSeries.X * (E_err.map Complex.ofRealHom *
              (PowerSeries.derivative A_err).map Complex.ofRealHom)
              = E_err.map Complex.ofRealHom *
                  (-PowerSeries.X * (PowerSeries.derivative A_err).map Complex.ofRealHom) := by ring
          _ = E_err.map Complex.ofRealHom *
                PowerSeries.mk (fun m => if N + 1 ≤ m then (eTilde m : ℂ) else 0) := by rw [hA_d]
      have hsumL :
          PowerSeries.mk (fun m => if 1 ≤ m then (1 : ℂ) else 0) +
            PowerSeries.mk (fun m => if 1 ≤ m ∧ m ≤ N then (-1 : ℂ) else 0) +
            PowerSeries.mk (fun m => if N + 1 ≤ m then (eTilde m : ℂ) else 0) = L_target := by
        ext m
        simp only [map_add, PowerSeries.coeff_mk, L_target]
        by_cases hm0 : m = 0
        · subst hm0; simp [show ¬ N + 1 ≤ 0 by omega]
        · by_cases hmN : m ≤ N
          · have h1 : 1 ≤ m := by omega
            have hnot : ¬ N + 1 ≤ m := by omega
            simp [h1, hmN, hnot]
          · have h1 : 1 ≤ m := by omega
            have hge : N + 1 ≤ m := by omega
            simp [h1, hmN, hge]
      rw [powerSeries_deriv_mul, powerSeries_deriv_mul]
      set E1 : PowerSeries ℂ := 1 - PowerSeries.X
      set E2 : PowerSeries ℂ := (dickmanExpSeries N).map Complex.ofRealHom
      set E3 : PowerSeries ℂ := E_err.map Complex.ofRealHom
      calc
        -PowerSeries.X * (PowerSeries.derivative E1 * (E2 * E3) +
            E1 * (PowerSeries.derivative E2 * E3 + E2 * PowerSeries.derivative E3))
            = (-PowerSeries.X * PowerSeries.derivative E1) * (E2 * E3) +
              E1 * ((-PowerSeries.X * PowerSeries.derivative E2) * E3 +
                E2 * (-PowerSeries.X * PowerSeries.derivative E3)) := by ring
        _ = (E1 * PowerSeries.mk (fun m => if 1 ≤ m then (1 : ℂ) else 0)) * (E2 * E3) +
            E1 * ((E2 * PowerSeries.mk (fun m => if 1 ≤ m ∧ m ≤ N then (-1 : ℂ) else 0)) * E3 +
              E2 * (E3 * PowerSeries.mk (fun m => if N + 1 ≤ m then (eTilde m : ℂ) else 0))) := by
              rw [hD1, hD2, hD3]
        _ = E1 * (E2 * E3) *
              (PowerSeries.mk (fun m => if 1 ≤ m then (1 : ℂ) else 0) +
               PowerSeries.mk (fun m => if 1 ≤ m ∧ m ≤ N then (-1 : ℂ) else 0) +
               PowerSeries.mk (fun m => if N + 1 ≤ m then (eTilde m : ℂ) else 0)) := by ring
        _ = E1 * (E2 * E3) * L_target := by rw [hsumL]
    refine powerSeries_eq_of_log_deriv_eq hLHS_const hRHS_const ?_
    refine X_mul_cancel ?_
    have h1 : PowerSeries.X *
        (PowerSeries.derivative ((scaleSeries lam₁⁻¹ F₀).map Complex.ofRealHom) *
          (dickmanPhi N * (1 + H)).map Complex.ofRealHom) =
        -((-PowerSeries.X * PowerSeries.derivative ((scaleSeries lam₁⁻¹ F₀).map Complex.ofRealHom)) *
          (dickmanPhi N * (1 + H)).map Complex.ofRealHom) := by ring
    have h2 : PowerSeries.X *
        ((scaleSeries lam₁⁻¹ F₀).map Complex.ofRealHom *
          PowerSeries.derivative ((dickmanPhi N * (1 + H)).map Complex.ofRealHom)) =
        -((scaleSeries lam₁⁻¹ F₀).map Complex.ofRealHom *
          (-PowerSeries.X * PowerSeries.derivative ((dickmanPhi N * (1 + H)).map Complex.ofRealHom))) := by ring
    rw [h1, h2, hLHS_logd, hRHS_logd]; ring
  · intro hδ_le
    rw [hpr] at hδ_le ⊢
    have heTilde_le : ∀ m : ℕ, N + 1 ≤ m → |eTilde m| ≤ (k : ℝ) * τ ^ m := by
      intro m hm
      dsimp only [eTilde]
      rw [abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hlam₁_pos.le) m)]
      have hsum_le : |(∑ j ∈ Finset.univ.erase i₀, (Λ j) ^ m).re| ≤ ((k - 1 : ℕ) : ℝ) * ρ ^ m := by
        calc
          |(∑ j ∈ Finset.univ.erase i₀, (Λ j) ^ m).re|
              ≤ ‖∑ j ∈ Finset.univ.erase i₀, (Λ j) ^ m‖ := Complex.abs_re_le_norm _
          _ ≤ ∑ j ∈ Finset.univ.erase i₀, ‖(Λ j) ^ m‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ Finset.univ.erase i₀, ρ ^ m := by
                refine Finset.sum_le_sum fun j hj => ?_
                rw [norm_pow]
                exact pow_le_pow_left₀ (norm_nonneg _) (hρ_le j (Finset.ne_of_mem_erase hj)) m
          _ = ((k - 1 : ℕ) : ℝ) * ρ ^ m := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have htr := h_tr m hm
      have habs_tr : |cyclePowerTrace ks ws m| ≤ ρ ^ m / 4 := by
        rw [abs_of_nonneg htr.1]; exact htr.2
      have hdiff_le : |(∑ j ∈ Finset.univ.erase i₀, (Λ j) ^ m).re - cyclePowerTrace ks ws m| ≤
          (k : ℝ) * ρ ^ m := by
        have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have h1 := abs_sub (∑ j ∈ Finset.univ.erase i₀, (Λ j) ^ m).re (cyclePowerTrace ks ws m)
        have hρm_nn : 0 ≤ ρ ^ m := pow_nonneg hρ_pos.le m
        rw [hk1] at hsum_le
        linarith
      calc
        lam₁⁻¹ ^ m * |(∑ j ∈ Finset.univ.erase i₀, (Λ j) ^ m).re - cyclePowerTrace ks ws m|
            ≤ lam₁⁻¹ ^ m * ((k : ℝ) * ρ ^ m) :=
              mul_le_mul_of_nonneg_left hdiff_le (pow_nonneg (inv_nonneg.mpr hlam₁_pos.le) m)
        _ = (k : ℝ) * (ρ / lam₁) ^ m := by rw [div_pow, div_eq_mul_inv]; ring
    have hA_term : ∀ m : ℕ,
        |PowerSeries.coeff m A_err| * σ⁻¹ ^ m ≤
          if N + 1 ≤ m then ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) * σ ^ m else 0 := by
      intro m
      simp only [A_err, PowerSeries.coeff_mk]
      by_cases hm : N + 1 ≤ m
      · have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        simp only [hm, ↓reduceIte, abs_div, abs_neg, abs_of_pos hmpos]
        have hmge : ((N + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hinv_le : (1 : ℝ) / (m : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le (by positivity) hmge
        have hτ_σ : τ ^ m * σ⁻¹ ^ m = σ ^ m := by
          rw [← hσ_sq, ← mul_pow, sq, mul_assoc, mul_inv_cancel₀ hσ_pos.ne', mul_one]
        calc
          |eTilde m| / (m : ℝ) * σ⁻¹ ^ m
              ≤ ((k : ℝ) * τ ^ m) / (m : ℝ) * σ⁻¹ ^ m := by
                gcongr; exact heTilde_le m hm
          _ = (k : ℝ) * ((1 : ℝ) / (m : ℝ)) * (τ ^ m * σ⁻¹ ^ m) := by ring
          _ ≤ (k : ℝ) * (1 / ((N + 1 : ℕ) : ℝ)) * σ ^ m := by rw [hτ_σ]; gcongr
          _ = (k : ℝ) / ((N + 1 : ℕ) : ℝ) * σ ^ m := by ring
      · simp [hm]
    have hgeom_sum :
        Summable (fun m : ℕ => if N + 1 ≤ m then ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) * σ ^ m else 0) :=
      Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
        (fun m => by split_ifs; exact le_rfl; positivity)
        ((summable_geometric_of_lt_one hσ_pos.le hσ_lt1).mul_left _)
    have hgeom_val :
        ∑' m : ℕ, (if N + 1 ≤ m then ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) * σ ^ m else 0) =
          (k : ℝ) * σ ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - σ)) := by
      have h1 : (fun m : ℕ => if N + 1 ≤ m then ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) * σ ^ m else 0) =
          fun m => ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) * (if N + 1 ≤ m then σ ^ m else 0) := by
        ext m; split_ifs <;> ring
      rw [h1, tsum_mul_left]
      have htail : ∑' m : ℕ, (if N + 1 ≤ m then σ ^ m else 0) = σ ^ (N + 1) / (1 - σ) := by
        have hs : Summable (fun m : ℕ => if N + 1 ≤ m then σ ^ m else 0) :=
          Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
            (fun m => by split_ifs; exact le_rfl; positivity)
            (summable_geometric_of_lt_one hσ_pos.le hσ_lt1)
        rw [← hs.sum_add_tsum_nat_add (N + 1)]
        have hhead : ∑ i ∈ Finset.range (N + 1), (if N + 1 ≤ i then σ ^ i else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_range] at hi; simp [show ¬ N + 1 ≤ i by omega]
        rw [hhead, zero_add]
        have hshift : (fun i : ℕ => if N + 1 ≤ i + (N + 1) then σ ^ (i + (N + 1)) else 0) =
            fun i => σ ^ (N + 1) * σ ^ i := by
          ext i; simp only [Nat.le_add_left, ↓reduceIte, pow_add]; ring
        rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hσ_pos.le hσ_lt1]; ring
      rw [htail]; field_simp
    have hA_sum : Summable (fun m : ℕ => |PowerSeries.coeff m A_err| * σ⁻¹ ^ m) :=
      Summable.of_nonneg_of_le (fun m => mul_nonneg (abs_nonneg _) (by positivity)) hA_term hgeom_sum
    have hA_norm_le : weightedL1Norm A_err σ ≤
        (k : ℝ) * σ ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - σ)) := by
      unfold weightedL1Norm
      exact le_trans (hA_sum.tsum_le_tsum hA_term hgeom_sum) hgeom_val.le
    obtain ⟨hH_sum, hH_exp⟩ := weightedL1Norm_subst_exp_sub_one hσ_pos hA0 hA_sum
    refine ⟨hH_sum, ?_⟩
    have h2 := exp_sub_one_le_two_mul (weightedL1Norm_nonneg A_err hσ_pos) (le_trans hA_norm_le hδ_le)
    linarith

theorem lemma_2_3_dickman_proved (N : ℕ) (hN : 1 ≤ N) :
    ((∀ m : ℕ, m ≤ N → dickmanGamma N m = 1) ∧
     (∀ m : ℕ, N ≤ m → dickmanGamma N (m + 1) < dickmanGamma N m) ∧
     PowerSeries.coeff 0 (dickmanPhi N) = 1 ∧
     (∀ m : ℕ, 1 ≤ m → m ≤ N → PowerSeries.coeff m (dickmanPhi N) = 0) ∧
     (∀ m : ℕ, N + 1 ≤ m →
       dickmanB N m = dickmanGamma N (m - 1 - N) / (m : ℝ) ∧ 0 < dickmanB N m) ∧
     (∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N + 1 → dickmanB N m = 1 / (m : ℝ)) ∧
     1 - Real.log 2 < dickmanGamma N (2 * N - 1) ∧
     (0.3068 : ℝ) < 1 - Real.log 2) ∧
    (∀ (R : Subring ℝ) {k : ℕ} (Λ : Fin k → ℂ),
      2 ≤ k → SatisfiesBH R Λ →
      ∀ (qR : Polynomial ℝ), qR.map Complex.ofRealHom = qPoly Λ →
      ∀ (r : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ) (F₀ : PowerSeries ℝ),
      (∀ j : Fin r, 1 ≤ ks j ∧ ks j ≤ N ∧ 0 < (powerTrace Λ (ks j)).re) →
      (∀ j : Fin r, RPos R (ws j) ∧ ws j ≤ (secondaryRadius Λ / 2) ^ (ks j)) →
      F₀ * (cyclePoly ks ws : PowerSeries ℝ) = (qR : PowerSeries ℝ) →
      PowerSeries.coeff 0 F₀ = 1 →
      (∀ n : ℕ, 1 ≤ n → n ≤ N → PowerSeries.coeff n F₀ = 0) →
      (∀ m : ℕ, N + 1 ≤ m →
        0 ≤ cyclePowerTrace ks ws m ∧
        cyclePowerTrace ks ws m ≤ (secondaryRadius Λ) ^ m / 4) →
      let lam₁ := perronRoot Λ
      let σ := Real.sqrt (secondaryRadius Λ / lam₁)
      let δN := (k : ℝ) * σ ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - σ))
      ∃ H : PowerSeries ℝ,
        (∀ s : ℕ, s ≤ N → PowerSeries.coeff s H = 0) ∧
        scaleSeries lam₁⁻¹ F₀ = dickmanPhi N * (1 + H) ∧
        (δN ≤ Real.log 2 →
          Summable (fun s : ℕ => |PowerSeries.coeff s H| * σ⁻¹ ^ s) ∧
          weightedL1Norm H σ ≤ 2 * δN)) ∧
    (∀ ω : ℝ, 1 < ω → ω < Real.exp (2 / (N : ℝ)) →
      Summable (fun m : ℕ => dickmanB N m * ω ^ m) ∧
      1 + ∑' m : ℕ, dickmanB N m * ω ^ m =
        2 + (ω - 1) * Real.exp ((harmonicPoly N).eval ω) ∧
      2 + (ω - 1) * Real.exp ((harmonicPoly N).eval ω) ≤ dickmanC1) := by
  refine ⟨lemma_2_3_part1 N hN, lemma_2_3_part2 N hN, ?_⟩
  intro ω hω1 hω2
  have h := dickmanB_sum_eq_and_bound N hN (c := 2) (by norm_num) hω1 hω2
  refine ⟨h.1, h.2.1, ?_⟩
  unfold dickmanC1
  have hle := h.2.2
  have heq : (1 : ℝ) + 2 + 2 * Real.exp 2 = 3 + 2 * Real.exp 2 := by ring
  rwa [heq] at hle

end BoyleHandelmanGSC.Companion
