/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Companion.Dickman
import all BoyleHandelmanGSC.Defs.Basic
import all BoyleHandelmanGSC.Defs.Construction
public import Mathlib.Topology.Order.IntermediateValue

public section

namespace BoyleHandelmanGSC.Companion

open BoyleHandelmanGSC

/-! ### Helper scaling lemmas for `scaleSeries` -/

lemma scaleSeries_mul (c : ℝ) (f g : PowerSeries ℝ) :
    scaleSeries c (f * g) = scaleSeries c f * scaleSeries c g := by
  ext n
  simp only [scaleSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [← hp, pow_add]; ring

lemma scaleSeries_inv_cancel {c : ℝ} (hc : c ≠ 0) (f : PowerSeries ℝ) :
    scaleSeries c (scaleSeries c⁻¹ f) = f := by
  ext n
  simp only [scaleSeries, PowerSeries.coeff_mk]
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hc, one_pow, mul_one]

lemma scaleSeries_poly_Icc (c : ℝ) (a b : ℕ) (f : ℕ → ℝ) :
    scaleSeries c (((∑ m ∈ Finset.Icc a b, Polynomial.C (f m) * Polynomial.X ^ m : Polynomial ℝ) : PowerSeries ℝ)) =
      ((∑ m ∈ Finset.Icc a b, Polynomial.C (f m * c ^ m) * Polynomial.X ^ m : Polynomial ℝ) : PowerSeries ℝ) := by
  ext n
  simp only [scaleSeries, PowerSeries.coeff_mk, Polynomial.coeff_coe, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h
  · subst h; rfl
  · simp

lemma scaleSeries_one (c : ℝ) : scaleSeries c (1 : PowerSeries ℝ) = 1 := by
  ext n
  rcases n with _ | n <;> simp [scaleSeries]

lemma scaleSeries_sub (c : ℝ) (f g : PowerSeries ℝ) :
    scaleSeries c (f - g) = scaleSeries c f - scaleSeries c g := by
  ext n
  simp only [scaleSeries, PowerSeries.coeff_mk, map_sub]
  ring

/-! ### Helper lemmas for unique minimum-modulus root of `1 - d₀` and `qR(1/μ) < 0` -/

lemma d0_unique_min_root (N : ℕ) (hN : 2 ≤ N) (d0c : ℕ → ℝ)
    (hd_pos : ∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N → 0 < d0c m)
    {μ : ℝ} (hμ_pos : 0 < μ)
    (hd0_eval1 : (∑ m ∈ Finset.Icc (N + 1) (2 * N), Polynomial.C (d0c m) * Polynomial.X ^ m).eval μ⁻¹ = 1) :
    let d0 : Polynomial ℝ := ∑ m ∈ Finset.Icc (N + 1) (2 * N), Polynomial.C (d0c m) * Polynomial.X ^ m
    (Polynomial.derivative d0).eval μ⁻¹ ≠ 0 ∧
    ∀ z : ℂ, (1 - d0.map Complex.ofRealHom).eval z = 0 → z ≠ (μ⁻¹ : ℂ) → μ⁻¹ < ‖z‖ := by
  dsimp only
  set d0 : Polynomial ℝ := ∑ m ∈ Finset.Icc (N + 1) (2 * N), Polynomial.C (d0c m) * Polynomial.X ^ m
  have hd0_deriv_pos : 0 < (Polynomial.derivative d0).eval μ⁻¹ := by
    simp only [d0, map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_pos (fun m hm => ?_) (Finset.nonempty_Icc.mpr (by omega))
    rw [Finset.mem_Icc] at hm
    rw [Polynomial.derivative_C_mul_X_pow]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    exact mul_pos (mul_pos (hd_pos m hm.1 hm.2) hmpos) (pow_pos (inv_pos.mpr hμ_pos) _)
  refine ⟨hd0_deriv_pos.ne', ?_⟩
  intro z hz hne
  have hdz : (d0.map Complex.ofRealHom).eval z = 1 := by
    rw [Polynomial.eval_sub, Polynomial.eval_one] at hz
    exact (sub_eq_zero.mp hz).symm
  have hdz_sum : ∑ m ∈ Finset.Icc (N + 1) (2 * N), (d0c m : ℂ) * z ^ m = 1 := by
    simpa [d0, Polynomial.eval_finsetSum, Polynomial.map_sum] using hdz
  by_contra hle
  push Not at hle
  have hre1 : ∑ m ∈ Finset.Icc (N + 1) (2 * N), d0c m * (z ^ m).re = 1 := by
    have := congrArg Complex.re hdz_sum
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.one_re] at this
    exact this
  have hterm_le : ∀ m ∈ Finset.Icc (N + 1) (2 * N), d0c m * (z ^ m).re ≤ d0c m * (μ⁻¹) ^ m := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hcpos := hd_pos m hm.1 hm.2
    calc
      d0c m * (z ^ m).re ≤ d0c m * ‖z ^ m‖ :=
        mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hcpos.le
      _ = d0c m * ‖z‖ ^ m := by rw [norm_pow]
      _ ≤ d0c m * (μ⁻¹) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hle m) hcpos.le
  have hsum_eq : ∑ m ∈ Finset.Icc (N + 1) (2 * N), d0c m * (μ⁻¹) ^ m = 1 := by
    simpa [d0, Polynomial.eval_finsetSum] using hd0_eval1
  have hevery : ∀ m ∈ Finset.Icc (N + 1) (2 * N), d0c m * (z ^ m).re = d0c m * (μ⁻¹) ^ m := by
    have hdiff0 : ∑ m ∈ Finset.Icc (N + 1) (2 * N), (d0c m * (μ⁻¹) ^ m - d0c m * (z ^ m).re) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, hre1, sub_self]
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun m hm => sub_nonneg.mpr (hterm_le m hm))).mp hdiff0
    intro m hm
    linarith [hall0 m hm]
  have hpow_eq : ∀ m ∈ Finset.Icc (N + 1) (2 * N), z ^ m = ((μ⁻¹ ^ m : ℝ) : ℂ) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hcpos := hd_pos m hm.1 hm.2
    have hre_eq : (z ^ m).re = (μ⁻¹) ^ m := mul_left_cancel₀ hcpos.ne' (hevery m (Finset.mem_Icc.mpr hm))
    have hnorm_le : ‖z ^ m‖ ≤ (μ⁻¹) ^ m := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) hle m
    have hnorm_sq : (z ^ m).re ^ 2 + (z ^ m).im ^ 2 = ‖z ^ m‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have him0 : (z ^ m).im = 0 := by
      have hsq_le : ‖z ^ m‖ ^ 2 ≤ ((μ⁻¹) ^ m) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      rw [hre_eq] at hnorm_sq
      nlinarith
    apply Complex.ext
    · rw [Complex.ofReal_re]; exact hre_eq
    · rw [Complex.ofReal_im]; exact him0
  have h1 := hpow_eq (N + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have h2 := hpow_eq (N + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hmul : z * z ^ (N + 1) = z ^ (N + 2) := by
    rw [show N + 2 = (N + 1) + 1 by omega]; ring
  rw [h1, h2] at hmul
  have hne0 : ((μ⁻¹ ^ (N + 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_pos (inv_pos.mpr hμ_pos) _).ne'
  have hzeq : z = (μ⁻¹ : ℂ) := by
    refine mul_right_cancel₀ hne0 ?_
    rw [hmul, show N + 2 = (N + 1) + 1 by omega, pow_succ', Complex.ofReal_mul, Complex.ofReal_inv]
  exact hne hzeq

lemma qR_eval_neg_of_between {k : ℕ} {Λ : Fin k → ℂ} {i₀ : Fin k} {lam₁ ρ μ : ℝ}
    (hlam₁_pos : 0 < lam₁) (hΛi₀ : Λ i₀ = (lam₁ : ℂ))
    (hρ_pos : 0 < ρ) (hρ_le : ∀ j : Fin k, j ≠ i₀ → ‖Λ j‖ ≤ ρ)
    (hρ_lt_μ : ρ < μ) (hμ_lt_lam : μ < lam₁)
    (qR : Polynomial ℝ) (hq : qR.map Complex.ofRealHom = qPoly Λ) :
    qR.eval μ⁻¹ < 0 := by
  have hμ_pos : 0 < μ := lt_trans hρ_pos hρ_lt_μ
  let gC : ℝ → ℂ := fun t => ∏ j ∈ Finset.univ.erase i₀, (1 - Λ j * (t : ℂ))
  have hg_cont : Continuous (fun t : ℝ => (gC t).re) :=
    Complex.continuous_re.comp <| continuous_finsetProd _ fun j _ =>
      continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
  have hg_eq : ∀ t : ℝ, ((qR.eval t : ℝ) : ℂ) = (1 - (lam₁ : ℂ) * (t : ℂ)) * gC t := by
    intro t
    have h1 : ((qR.eval t : ℝ) : ℂ) = (qPoly Λ).eval (t : ℂ) := by
      rw [← hq]
      exact (Polynomial.eval_map_apply (f := Complex.ofRealHom) (p := qR) (x := t)).symm
    rw [h1]
    unfold qPoly
    rw [Polynomial.eval_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, hΛi₀, gC]
  have hg_nz : ∀ t ∈ Set.Icc (0 : ℝ) μ⁻¹, gC t ≠ 0 := by
    intro t ht
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hnorm : ‖Λ j * (t : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have hjle := hρ_le j (Finset.ne_of_mem_erase hj)
      calc
        ‖Λ j‖ * t ≤ ρ * μ⁻¹ := mul_le_mul hjle ht.2 ht.1 hρ_pos.le
        _ < μ * μ⁻¹ := mul_lt_mul_of_pos_right hρ_lt_μ (inv_pos.mpr hμ_pos)
        _ = 1 := mul_inv_cancel₀ hμ_pos.ne'
    intro hzero
    have heq : Λ j * (t : ℂ) = 1 := (sub_eq_zero.mp hzero).symm
    rw [heq, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have hg_real : ∀ t : ℝ, (gC t).im = 0 := by
    have hne : ∀ t : ℝ, t ≠ lam₁⁻¹ → (gC t).im = 0 := by
      intro t ht
      have h1 := congrArg Complex.im (hg_eq t)
      simp only [Complex.ofReal_im, Complex.mul_im, Complex.sub_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, mul_zero, sub_zero, Complex.sub_im,
        Complex.one_im, zero_mul, add_zero] at h1
      have hfac : 1 - lam₁ * t ≠ 0 := by
        intro h0; exact ht (by field_simp [hlam₁_pos.ne'] at h0 ⊢; linarith)
      exact (mul_eq_zero.mp h1.symm).resolve_left hfac
    intro t
    by_cases ht : t = lam₁⁻¹
    · subst ht
      have him_cont : Continuous (fun s : ℝ => (gC s).im) :=
        Complex.continuous_im.comp <| continuous_finsetProd _ fun j _ =>
          continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
      have htend : Filter.Tendsto (fun n : ℕ => lam₁⁻¹ + (1 : ℝ) / ((n : ℝ) + 1))
          Filter.atTop (nhds lam₁⁻¹) := by
        have h := (tendsto_const_nhds (x := lam₁⁻¹)).add tendsto_one_div_add_atTop_nhds_zero_nat
        simpa only [add_zero] using h
      have hlim : Filter.Tendsto (fun n : ℕ => (gC (lam₁⁻¹ + 1 / ((n : ℝ) + 1))).im)
          Filter.atTop (nhds (gC lam₁⁻¹).im) :=
        (him_cont.tendsto lam₁⁻¹).comp htend
      have hzero_seq : (fun n : ℕ => (gC (lam₁⁻¹ + 1 / ((n : ℝ) + 1))).im) = fun _ => 0 := by
        ext n
        exact hne _ (ne_of_gt (lt_add_of_pos_right _ (by positivity)))
      rw [hzero_seq] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    · exact hne t ht
  have hg_re_pos : 0 < (gC μ⁻¹).re := by
    have hg0 : (gC 0).re = 1 := by simp [gC]
    by_contra hle
    push Not at hle
    have h0_mem : (0 : ℝ) ∈ Set.Icc ((gC μ⁻¹).re) ((gC 0).re) := ⟨hle, by linarith⟩
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (inv_pos.mpr hμ_pos).le hg_cont.continuousOn h0_mem
    have hgt0 : gC t = 0 := by apply Complex.ext <;> simp [ht0, hg_real t]
    exact hg_nz t ht hgt0
  have hq_eq_re := congrArg Complex.re (hg_eq μ⁻¹)
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_im, Complex.one_im] at hq_eq_re
  rw [hq_eq_re, hg_real μ⁻¹, mul_zero, sub_zero]
  have hfac_neg : 1 - lam₁ * μ⁻¹ < 0 := by
    have : 1 < lam₁ * μ⁻¹ := by rw [← div_eq_mul_inv]; exact (one_lt_div hμ_pos).mpr hμ_lt_lam
    linarith
  exact mul_neg_of_neg_of_pos hfac_neg hg_re_pos

/-! ### Reusable convex-combination positivity core (Prop 2.4 & Section 4) -/

theorem convex_positivity_core (N : ℕ) (hN : 10 ≤ N)
    (θ ω C_bound : ℝ) (hθ_pos : 0 < θ) (hθ_lt1 : θ < 1)
    (hω_gt1 : 1 < ω) (hω_lt_inv : ω < θ⁻¹)
    (hC_pos : 0 < C_bound)
    (hDick_sum : Summable (fun m : ℕ => dickmanB N m * ω ^ m))
    (hDick_ub : 1 + ∑' m : ℕ, dickmanB N m * ω ^ m ≤ C_bound)
    (H : PowerSeries ℝ)
    (hH_van : ∀ s : ℕ, s ≤ N → PowerSeries.coeff s H = 0)
    (hH_sum : Summable (fun s : ℕ => |PowerSeries.coeff s H| * θ⁻¹ ^ s))
    (hH_small1 : weightedL1Norm H θ ≤ 1 / (200 * (N : ℝ)))
    (hH_small2 : C_bound * weightedL1Norm H θ < 1 / (24 * (N : ℝ)))
    (dTilde : ℕ → ℝ)
    (hd_supp : ∀ m : ℕ, m < N + 1 ∨ 2 * N < m → dTilde m = 0)
    (hd_pos : ∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N → 0 < dTilde m)
    (hd_lt_half : ∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N →
      dTilde m < (1 / 2 : ℝ) * (-PowerSeries.coeff m (dickmanPhi N * (1 + H))))
    (hd_sum_one : ∑ m ∈ Finset.Icc (N + 1) (2 * N), dTilde m * ω ^ m = 1) :
    let dPoly : Polynomial ℝ := ∑ m ∈ Finset.Icc (N + 1) (2 * N),
      Polynomial.C (dTilde m) * Polynomial.X ^ m
    ∃ Gtilde : PowerSeries ℝ,
      Gtilde * ((1 - dPoly : Polynomial ℝ) : PowerSeries ℝ) = dickmanPhi N * (1 + H) ∧
      PowerSeries.coeff 0 Gtilde = 1 ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ N → PowerSeries.coeff n Gtilde = 0) ∧
      (∀ n : ℕ, N + 1 ≤ n → 1 / (24 * (N : ℝ)) < (-PowerSeries.coeff n Gtilde) * ω ^ n) := by
  dsimp only
  set dPoly : Polynomial ℝ := ∑ m ∈ Finset.Icc (N + 1) (2 * N),
    Polynomial.C (dTilde m) * Polynomial.X ^ m
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hω_pos : 0 < ω := by linarith
  have hd_const : PowerSeries.constantCoeff ((1 - dPoly : Polynomial ℝ) : PowerSeries ℝ) = 1 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_sub, Polynomial.coeff_one_zero]
    have hd0 : dPoly.coeff 0 = 0 := by
      simp only [dPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_Icc] at hm; simp [show 0 ≠ m by omega]
    rw [hd0, sub_zero]
  have hd_unit : IsUnit ((1 - dPoly : Polynomial ℝ) : PowerSeries ℝ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hd_const]; exact isUnit_one
  obtain ⟨uInv, huInv⟩ := hd_unit
  set Gtilde : PowerSeries ℝ := (dickmanPhi N * (1 + H)) * (uInv⁻¹ : (PowerSeries ℝ)ˣ)
  have hGmul : Gtilde * ((1 - dPoly : Polynomial ℝ) : PowerSeries ℝ) = dickmanPhi N * (1 + H) := by
    dsimp only [Gtilde]
    rw [mul_assoc, ← huInv, Units.inv_mul, mul_one]
  have hdPoly_coeff : ∀ m : ℕ, dPoly.coeff m = dTilde m := by
    intro m
    simp only [dPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m ∈ Finset.Icc (N + 1) (2 * N)
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hnot; exact (hnot hm).elim
    · rw [Finset.mem_Icc] at hm
      rw [hd_supp m (by omega)]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_Icc] at hb; simp [show m ≠ b by omega]
  let bFull : ℕ → ℝ := fun n => -PowerSeries.coeff n (dickmanPhi N * (1 + H))
  let αTilde : ℕ → ℝ := fun n => -PowerSeries.coeff n Gtilde
  have hPhi_c0 : PowerSeries.coeff 0 (dickmanPhi N) = 1 := dickmanPhi_coeff_zero N
  have hPhi_van : ∀ m : ℕ, 1 ≤ m → m ≤ N → PowerSeries.coeff m (dickmanPhi N) = 0 := by
    intro m hm1 hmN
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [dickmanPhi_coeff_succ, dickmanGamma_eq_one N (j + 1) hmN,
      dickmanGamma_eq_one N j (by omega), sub_self]
  have hPhi_ge : ∀ m : ℕ, N + 1 ≤ m → PowerSeries.coeff m (dickmanPhi N) = -dickmanB N m := by
    intro m hm; unfold dickmanB; simp [hm]
  have hF0_coeff0 : PowerSeries.coeff 0 (dickmanPhi N * (1 + H)) = 1 := by
    rw [mul_add, mul_one, map_add, hPhi_c0, PowerSeries.coeff_mul]
    simp [hH_van 0 (Nat.zero_le N)]
  have hF0_van : ∀ n : ℕ, 1 ≤ n → n ≤ N → PowerSeries.coeff n (dickmanPhi N * (1 + H)) = 0 := by
    intro n hn1 hnN
    rw [mul_add, mul_one, map_add, hPhi_van n hn1 hnN, zero_add, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [hH_van p.2 (by omega), mul_zero]
  have hbFull_eq : ∀ n : ℕ, N + 1 ≤ n →
      bFull n = dickmanB N n - PowerSeries.coeff n H +
        ∑ p ∈ Finset.antidiagonal n, dickmanB N p.1 * PowerSeries.coeff p.2 H := by
    intro n hn
    dsimp only [bFull]
    rw [mul_add, mul_one, map_add, hPhi_ge n hn, PowerSeries.coeff_mul]
    have hsplit :
        ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 (dickmanPhi N) * PowerSeries.coeff p.2 H =
          PowerSeries.coeff n H -
            ∑ p ∈ Finset.antidiagonal n, dickmanB N p.1 * PowerSeries.coeff p.2 H := by
      have h0mem : (0, n) ∈ Finset.antidiagonal n := by simp
      rw [← Finset.add_sum_erase _ _ h0mem, hPhi_c0, one_mul]
      have hrest :
          ∑ p ∈ (Finset.antidiagonal n).erase (0, n),
              PowerSeries.coeff p.1 (dickmanPhi N) * PowerSeries.coeff p.2 H =
            -(∑ p ∈ Finset.antidiagonal n, dickmanB N p.1 * PowerSeries.coeff p.2 H) := by
        rw [← Finset.sum_neg_distrib]
        have hb0 : dickmanB N 0 = 0 := by unfold dickmanB; simp [show ¬ N + 1 ≤ 0 by omega]
        rw [← Finset.add_sum_erase _ _ h0mem, hb0, zero_mul, neg_zero, zero_add]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_erase, Finset.mem_antidiagonal] at hp
        by_cases hp1 : N + 1 ≤ p.1
        · rw [hPhi_ge p.1 hp1]; ring
        · have hp1_pos : 1 ≤ p.1 := by
            by_contra hc; exact hp.1 (Prod.ext (by omega) (by omega))
          rw [hPhi_van p.1 hp1_pos (by omega)]
          have hb_zero : dickmanB N p.1 = 0 := by unfold dickmanB; simp [hp1]
          rw [hb_zero]; ring
      rw [hrest]; ring
    rw [hsplit]; ring
  have hG_c0 : PowerSeries.coeff 0 Gtilde = 1 := by
    have h0 := congrArg (PowerSeries.coeff 0) hGmul
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hd_const, mul_one,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hF0_coeff0] at h0
    exact h0
  have hG_mul_d : ∀ n : ℕ,
      PowerSeries.coeff n (Gtilde * (dPoly : PowerSeries ℝ)) =
        ∑ j ∈ Finset.Icc (N + 1) (min n (2 * N)), PowerSeries.coeff (n - j) Gtilde * dTilde j := by
    intro n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i Gtilde * PowerSeries.coeff j (dPoly : PowerSeries ℝ))]
    simp_rw [Polynomial.coeff_coe, hdPoly_coeff]
    have hflip :
        ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff (n - j) Gtilde * dTilde j =
          ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i Gtilde * dTilde (n - i) := by
      refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
      · intro i hi; rw [Finset.mem_range] at hi; exact ⟨n - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj; rw [Finset.mem_range] at hj; rw [Nat.sub_sub_self (by omega)]
    rw [← hflip]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j hj hnot
      rw [Finset.mem_range] at hj; rw [Finset.mem_Icc] at hnot
      rw [hd_supp j (by omega), mul_zero]
  have hG_rec_raw : ∀ n : ℕ,
      PowerSeries.coeff n Gtilde -
        ∑ j ∈ Finset.Icc (N + 1) (min n (2 * N)), PowerSeries.coeff (n - j) Gtilde * dTilde j =
      -bFull n := by
    intro n
    have hcoeff := congrArg (PowerSeries.coeff n) hGmul
    rw [Polynomial.coe_sub, Polynomial.coe_one, mul_sub, mul_one, map_sub, hG_mul_d n] at hcoeff
    dsimp only [bFull]; rw [neg_neg]; exact hcoeff
  have hG_van : ∀ n : ℕ, 1 ≤ n → n ≤ N → PowerSeries.coeff n Gtilde = 0 := by
    intro n hn1 hnN
    have h := hG_rec_raw n
    have hemp : Finset.Icc (N + 1) (min n (2 * N)) = ∅ := Finset.Icc_eq_empty (by omega)
    have hb0 : bFull n = 0 := by dsimp only [bFull]; rw [hF0_van n hn1 hnN, neg_zero]
    rw [hemp, Finset.sum_empty, sub_zero, hb0, neg_zero] at h
    exact h
  have hα_mid : ∀ n : ℕ, N + 1 ≤ n → n ≤ 2 * N → αTilde n = bFull n - dTilde n := by
    intro n hn1 hn2
    have h := hG_rec_raw n
    have hmin : min n (2 * N) = n := min_eq_left hn2
    rw [hmin] at h
    have hmem : n ∈ Finset.Icc (N + 1) n := Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hmem, Nat.sub_self, hG_c0, one_mul] at h
    have hrest : ∑ j ∈ (Finset.Icc (N + 1) n).erase n, PowerSeries.coeff (n - j) Gtilde * dTilde j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_erase, Finset.mem_Icc] at hj
      rw [hG_van (n - j) (by omega) (by omega), zero_mul]
    rw [hrest, add_zero] at h
    dsimp only [αTilde]; linarith
  have hα_hi : ∀ n : ℕ, 2 * N + 1 ≤ n →
      αTilde n = (∑ j ∈ Finset.Icc (N + 1) (2 * N), dTilde j * αTilde (n - j)) + bFull n := by
    intro n hn
    have h := hG_rec_raw n
    have hmin : min n (2 * N) = 2 * N := min_eq_right (by omega)
    rw [hmin] at h
    have hsum :
        ∑ j ∈ Finset.Icc (N + 1) (2 * N), PowerSeries.coeff (n - j) Gtilde * dTilde j =
          -(∑ j ∈ Finset.Icc (N + 1) (2 * N), dTilde j * αTilde (n - j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [αTilde]; ring
    rw [hsum] at h
    dsimp only [αTilde]; linarith
  have hH_coeff_le : ∀ s : ℕ, |PowerSeries.coeff s H| ≤ weightedL1Norm H θ :=
    abs_coeff_le_weightedL1Norm hθ_pos hθ_lt1.le hH_sum
  have hbFull_mid : ∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N → (0.99 : ℝ) / (m : ℝ) ≤ bFull m := by
    intro m hm1 hm2
    rw [hbFull_eq m hm1]
    have hconv0 : ∑ p ∈ Finset.antidiagonal m, dickmanB N p.1 * PowerSeries.coeff p.2 H = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases hp2 : p.2 ≤ N
      · rw [hH_van p.2 hp2, mul_zero]
      · have hp1 : ¬ N + 1 ≤ p.1 := by omega
        have hb0 : dickmanB N p.1 = 0 := by unfold dickmanB; simp [hp1]
        rw [hb0, zero_mul]
    rw [hconv0, add_zero, dickmanB_eq_gamma_div N (by omega) m hm1,
      dickmanGamma_eq_one N (m - 1 - N) (by omega)]
    have hm_le : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hH_m : |PowerSeries.coeff m H| ≤ 1 / (100 * (m : ℝ)) := by
      calc
        |PowerSeries.coeff m H| ≤ weightedL1Norm H θ := hH_coeff_le m
        _ ≤ 1 / (200 * (N : ℝ)) := hH_small1
        _ ≤ 1 / (100 * (m : ℝ)) := by
              rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
    have hle := (abs_le.mp hH_m).2
    have h1 : (0.99 : ℝ) / (m : ℝ) = 1 / (m : ℝ) - 1 / (100 * (m : ℝ)) := by field_simp; norm_num
    linarith
  have hα_base1 : ∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N → 1 / (12 * (N : ℝ)) < αTilde m := by
    intro m hm1 hm2
    rw [hα_mid m hm1 hm2]
    have hlt := hd_lt_half m hm1 hm2
    have hb := hbFull_mid m hm1 hm2
    have hm_le : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hhalf_ge : 1 / (12 * (N : ℝ)) < (1 / 2 : ℝ) * ((0.99 : ℝ) / (m : ℝ)) := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : (1 / 2 : ℝ) * (0.99 / (m : ℝ)) * (12 * (N : ℝ)) = 5.94 * (N : ℝ) / (m : ℝ) := by ring
      rw [h1, lt_div_iff₀ hm_pos]; linarith
    have hbf_eq : -PowerSeries.coeff m (dickmanPhi N * (1 + H)) = bFull m := rfl
    rw [hbf_eq] at hlt
    linarith
  have hα_nn_upto_2N : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * N → 0 ≤ αTilde k := by
    intro k hk1 hk2
    by_cases hkN : k ≤ N
    · dsimp only [αTilde]; rw [hG_van k hk1 hkN, neg_zero]
    · exact le_trans (by positivity) (hα_base1 k (by omega) hk2).le
  have hα_base2 : ∀ m : ℕ, 2 * N + 1 ≤ m → m ≤ 3 * N → 1 / (12 * (N : ℝ)) < αTilde m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm1 hm2
      rw [hα_hi m hm1]
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc (N + 1) (2 * N), dTilde j * αTilde (m - j) := by
        refine Finset.sum_nonneg fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        refine mul_nonneg (hd_pos j hj.1 hj.2).le ?_
        by_cases hmj : m - j ≤ 2 * N
        · exact hα_nn_upto_2N (m - j) (by omega) hmj
        · exact le_trans (by positivity) (ih (m - j) (by omega) (by omega) (by omega)).le
      have hb_lb : 1 / (12 * (N : ℝ)) < bFull m := by
        rw [hbFull_eq m (by omega)]
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hdick_lb : (0.3068 : ℝ) / (3 * (N : ℝ)) < dickmanB N m := by
          rw [dickmanB_eq_gamma_div N (by omega) m (by omega)]
          have hgam_ge : dickmanGamma N (2 * N - 1) ≤ dickmanGamma N (m - 1 - N) := by
            have hdec : ∀ a b : ℕ, N ≤ a → a ≤ b → dickmanGamma N b ≤ dickmanGamma N a := by
              intro a b ha hab
              induction b with
              | zero => omega
              | succ b ihb =>
                by_cases hEq : a = b + 1
                · subst hEq; exact le_rfl
                · have hstep := (lemma_2_3_dickman_proved N (by omega)).1.2.1 b (by omega)
                  exact le_trans hstep.le (ihb (by omega))
            exact hdec (m - 1 - N) (2 * N - 1) (by omega) (by omega)
          have hgam_gt : (0.3068 : ℝ) < dickmanGamma N (2 * N - 1) := by
            have h23 := (lemma_2_3_dickman_proved N (by omega)).1
            linarith [h23.2.2.2.2.2.2.1, h23.2.2.2.2.2.2.2]
          have hm_le : (m : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hm2
          calc
            (0.3068 : ℝ) / (3 * (N : ℝ))
                < dickmanGamma N (2 * N - 1) / (3 * (N : ℝ)) := by gcongr
            _ ≤ dickmanGamma N (m - 1 - N) / (3 * (N : ℝ)) := by gcongr
            _ ≤ dickmanGamma N (m - 1 - N) / (m : ℝ) :=
                  div_le_div_of_nonneg_left (dickmanGamma_pos N (by omega) _).le hm_pos hm_le
        have hconv_abs :
            |∑ p ∈ Finset.antidiagonal m, dickmanB N p.1 * PowerSeries.coeff p.2 H| ≤
              weightedL1Norm H θ := by
          calc
            |∑ p ∈ Finset.antidiagonal m, dickmanB N p.1 * PowerSeries.coeff p.2 H|
                ≤ ∑ p ∈ Finset.antidiagonal m, |dickmanB N p.1 * PowerSeries.coeff p.2 H| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ p ∈ Finset.antidiagonal m, |PowerSeries.coeff p.2 H| * θ⁻¹ ^ p.2 := by
                  refine Finset.sum_le_sum fun p _ => ?_
                  rw [abs_mul]
                  have hb_le1 : |dickmanB N p.1| ≤ 1 := by
                    by_cases hp1 : N + 1 ≤ p.1
                    · have hp1pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (by omega : 0 < p.1)
                      rw [dickmanB_eq_gamma_div N (by omega) p.1 hp1,
                        abs_of_nonneg (div_nonneg (dickmanGamma_pos N (by omega) _).le hp1pos.le)]
                      exact (div_le_one hp1pos).mpr
                        (le_trans (dickmanGamma_le_one N (by omega) _) (by exact_mod_cast (by omega : 1 ≤ p.1)))
                    · unfold dickmanB; simp [hp1]
                  have hinv1 : 1 ≤ θ⁻¹ ^ p.2 := one_le_pow₀ ((one_le_inv₀ hθ_pos).mpr hθ_lt1.le)
                  calc
                    |dickmanB N p.1| * |PowerSeries.coeff p.2 H|
                        ≤ 1 * |PowerSeries.coeff p.2 H| := mul_le_mul_of_nonneg_right hb_le1 (abs_nonneg _)
                    _ = |PowerSeries.coeff p.2 H| * 1 := by ring
                    _ ≤ |PowerSeries.coeff p.2 H| * θ⁻¹ ^ p.2 :=
                          mul_le_mul_of_nonneg_left hinv1 (abs_nonneg _)
            _ = ∑ s ∈ Finset.range (m + 1), |PowerSeries.coeff s H| * θ⁻¹ ^ s := by
                  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                    (fun _ s => |PowerSeries.coeff s H| * θ⁻¹ ^ s)]
                  refine Finset.sum_bij (fun i _ => m - i) ?_ ?_ ?_ ?_
                  · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
                  · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
                  · intro s hs; rw [Finset.mem_range] at hs; exact ⟨m - s, Finset.mem_range.mpr (by omega), by omega⟩
                  · intro i _; rfl
            _ ≤ weightedL1Norm H θ :=
                  hH_sum.sum_le_tsum (Finset.range (m + 1)) (fun s _ => mul_nonneg (abs_nonneg _) (by positivity))
        have h1 := (abs_le.mp (hH_coeff_le m)).2
        have h2 := (abs_le.mp hconv_abs).1
        have hnum : (1 : ℝ) / (12 * (N : ℝ)) + 2 * (1 / (200 * (N : ℝ))) < 0.3068 / (3 * (N : ℝ)) := by
          have hconst : (1 : ℝ) / 12 + 2 / 200 < 0.3068 / 3 := by norm_num
          have hmul := mul_lt_mul_of_pos_right hconst (inv_pos.mpr hNpos)
          have hL : (1 / 12 + 2 / 200) * (N : ℝ)⁻¹ = 1 / (12 * (N : ℝ)) + 2 * (1 / (200 * (N : ℝ))) := by
            field_simp
          have hR : 0.3068 / 3 * (N : ℝ)⁻¹ = 0.3068 / (3 * (N : ℝ)) := by field_simp
          linarith
        linarith
      linarith
  let y : ℕ → ℝ := fun n => αTilde n * ω ^ n
  let T : ℕ → ℝ := fun n => ∑ s ∈ Finset.Icc (3 * N + 1) n, max 0 (-bFull s) * ω ^ s
  have hT_bound : ∀ n : ℕ, T n < 1 / (24 * (N : ℝ)) := by
    intro n
    have hH_ω_sum : Summable (fun s : ℕ => |PowerSeries.coeff s H| * ω ^ s) := by
      have hle : ∀ s : ℕ, |PowerSeries.coeff s H| * ω ^ s ≤ |PowerSeries.coeff s H| * θ⁻¹ ^ s :=
        fun s => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hω_pos.le hω_lt_inv.le s) (abs_nonneg _)
      exact Summable.of_nonneg_of_le (fun s => mul_nonneg (abs_nonneg _) (by positivity)) hle hH_sum
    have hH_ω_le : ∑' s : ℕ, |PowerSeries.coeff s H| * ω ^ s ≤ weightedL1Norm H θ := by
      unfold weightedL1Norm
      exact hH_ω_sum.tsum_le_tsum
        (fun s => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hω_pos.le hω_lt_inv.le s) (abs_nonneg _))
        hH_sum
    have hDick_nn : ∀ r : ℕ, 0 ≤ dickmanB N r * ω ^ r := by
      intro r
      by_cases hr : N + 1 ≤ r
      · have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        rw [dickmanB_eq_gamma_div N (by omega) r hr]
        exact mul_nonneg (div_nonneg (dickmanGamma_pos N (by omega) _).le hrpos.le) (by positivity)
      · unfold dickmanB; simp [hr]
    obtain ⟨hconv_s, hconv_eq⟩ := summable_antidiagonal_of_nonneg hDick_nn
      (fun s => mul_nonneg (abs_nonneg _) (by positivity)) hDick_sum hH_ω_sum
    have hterm_le : ∀ s : ℕ, 3 * N + 1 ≤ s →
        max 0 (-bFull s) * ω ^ s ≤
          |PowerSeries.coeff s H| * ω ^ s +
            ∑ p ∈ Finset.antidiagonal s, (dickmanB N p.1 * ω ^ p.1) * (|PowerSeries.coeff p.2 H| * ω ^ p.2) := by
      intro s hs
      have hneg_le : -bFull s ≤
          |PowerSeries.coeff s H| + ∑ p ∈ Finset.antidiagonal s, dickmanB N p.1 * |PowerSeries.coeff p.2 H| := by
        rw [hbFull_eq s (by omega)]
        have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hdb_pos : 0 < dickmanB N s := by
          rw [dickmanB_eq_gamma_div N (by omega) s (by omega)]
          exact div_pos (dickmanGamma_pos N (by omega) _) hspos
        have h1 : PowerSeries.coeff s H ≤ |PowerSeries.coeff s H| := le_abs_self _
        have h2 : -(∑ p ∈ Finset.antidiagonal s, dickmanB N p.1 * PowerSeries.coeff p.2 H) ≤
            ∑ p ∈ Finset.antidiagonal s, dickmanB N p.1 * |PowerSeries.coeff p.2 H| := by
          calc
            -(∑ p ∈ Finset.antidiagonal s, dickmanB N p.1 * PowerSeries.coeff p.2 H)
                ≤ |∑ p ∈ Finset.antidiagonal s, dickmanB N p.1 * PowerSeries.coeff p.2 H| := neg_le_abs _
            _ ≤ ∑ p ∈ Finset.antidiagonal s, |dickmanB N p.1 * PowerSeries.coeff p.2 H| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ = ∑ p ∈ Finset.antidiagonal s, dickmanB N p.1 * |PowerSeries.coeff p.2 H| := by
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [abs_mul, abs_of_nonneg ?_]
                  by_cases hp1 : N + 1 ≤ p.1
                  · have hp1pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (by omega : 0 < p.1)
                    rw [dickmanB_eq_gamma_div N (by omega) p.1 hp1]
                    exact div_nonneg (dickmanGamma_pos N (by omega) _).le hp1pos.le
                  · unfold dickmanB; simp [hp1]
        linarith
      have hmax_le : max 0 (-bFull s) ≤
          |PowerSeries.coeff s H| + ∑ p ∈ Finset.antidiagonal s, dickmanB N p.1 * |PowerSeries.coeff p.2 H| :=
        max_le (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun p _ => by
          refine mul_nonneg ?_ (abs_nonneg _)
          by_cases hp1 : N + 1 ≤ p.1
          · have hp1pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (by omega : 0 < p.1)
            rw [dickmanB_eq_gamma_div N (by omega) p.1 hp1]
            exact div_nonneg (dickmanGamma_pos N (by omega) _).le hp1pos.le
          · unfold dickmanB; simp [hp1])) hneg_le
      calc
        max 0 (-bFull s) * ω ^ s
            ≤ (|PowerSeries.coeff s H| +
                ∑ p ∈ Finset.antidiagonal s, dickmanB N p.1 * |PowerSeries.coeff p.2 H|) * ω ^ s :=
              mul_le_mul_of_nonneg_right hmax_le (by positivity)
        _ = |PowerSeries.coeff s H| * ω ^ s +
              ∑ p ∈ Finset.antidiagonal s, (dickmanB N p.1 * ω ^ p.1) * (|PowerSeries.coeff p.2 H| * ω ^ p.2) := by
              rw [add_mul, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [Finset.mem_antidiagonal] at hp
              rw [← hp, pow_add]; ring
    calc
      T n ≤ ∑ s ∈ Finset.Icc (3 * N + 1) n,
              (|PowerSeries.coeff s H| * ω ^ s +
                ∑ p ∈ Finset.antidiagonal s, (dickmanB N p.1 * ω ^ p.1) * (|PowerSeries.coeff p.2 H| * ω ^ p.2)) :=
            Finset.sum_le_sum fun s hs => hterm_le s (Finset.mem_Icc.mp hs).1
      _ = (∑ s ∈ Finset.Icc (3 * N + 1) n, |PowerSeries.coeff s H| * ω ^ s) +
          (∑ s ∈ Finset.Icc (3 * N + 1) n,
            ∑ p ∈ Finset.antidiagonal s, (dickmanB N p.1 * ω ^ p.1) * (|PowerSeries.coeff p.2 H| * ω ^ p.2)) :=
            Finset.sum_add_distrib
      _ ≤ (∑' s : ℕ, |PowerSeries.coeff s H| * ω ^ s) +
          (∑' s : ℕ, ∑ p ∈ Finset.antidiagonal s, (dickmanB N p.1 * ω ^ p.1) * (|PowerSeries.coeff p.2 H| * ω ^ p.2)) :=
            add_le_add
              (hH_ω_sum.sum_le_tsum _ (fun s _ => mul_nonneg (abs_nonneg _) (by positivity)))
              (hconv_s.sum_le_tsum _ (fun s _ => Finset.sum_nonneg fun p _ =>
                mul_nonneg (hDick_nn p.1) (mul_nonneg (abs_nonneg _) (by positivity))))
      _ = (1 + ∑' r : ℕ, dickmanB N r * ω ^ r) * (∑' s : ℕ, |PowerSeries.coeff s H| * ω ^ s) := by
            rw [hconv_eq]; ring
      _ ≤ C_bound * weightedL1Norm H θ :=
            mul_le_mul hDick_ub hH_ω_le
              (tsum_nonneg fun s => mul_nonneg (abs_nonneg _) (by positivity)) hC_pos.le
      _ < 1 / (24 * (N : ℝ)) := hH_small2
  have hy_ind : ∀ n : ℕ, N + 1 ≤ n → 1 / (12 * (N : ℝ)) - T n < y n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h3N : n ≤ 3 * N
      · have hT0 : T n = 0 := by
          dsimp only [T]
          rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        rw [hT0, sub_zero]
        have hα_gt : 1 / (12 * (N : ℝ)) < αTilde n := by
          by_cases h2N : n ≤ 2 * N
          · exact hα_base1 n hn h2N
          · exact hα_base2 n (by omega) h3N
        have hωn : 1 ≤ ω ^ n := one_le_pow₀ hω_gt1.le
        have hmul : αTilde n * 1 ≤ αTilde n * ω ^ n :=
          mul_le_mul_of_nonneg_left hωn (le_trans (by positivity) hα_gt.le)
        dsimp only [y]; linarith
      · have hrec := hα_hi n (by omega)
        have hy_eq : y n =
            (∑ j ∈ Finset.Icc (N + 1) (2 * N), (dTilde j * ω ^ j) * y (n - j)) + bFull n * ω ^ n := by
          dsimp only [y]
          rw [hrec, add_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          have hpow : ω ^ n = ω ^ j * ω ^ (n - j) := by
            rw [← pow_add, show j + (n - j) = n by omega]
          rw [hpow]; ring
        have hT_mono : ∀ a b : ℕ, a ≤ b → T a ≤ T b := by
          intro a b hab
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ => mul_nonneg (le_max_left _ _) (by positivity))
          intro s hs; rw [Finset.mem_Icc] at hs ⊢; omega
        have hT_step : T n = T (n - 1) + max 0 (-bFull n) * ω ^ n := by
          dsimp only [T]
          have hmem : n ∈ Finset.Icc (3 * N + 1) n := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
          rw [← Finset.add_sum_erase _ _ hmem, add_comm]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext s; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
        have hsum_gt : 1 / (12 * (N : ℝ)) - T (n - 1) <
            ∑ j ∈ Finset.Icc (N + 1) (2 * N), (dTilde j * ω ^ j) * y (n - j) := by
          calc
            1 / (12 * (N : ℝ)) - T (n - 1)
                = (∑ j ∈ Finset.Icc (N + 1) (2 * N), dTilde j * ω ^ j) *
                    (1 / (12 * (N : ℝ)) - T (n - 1)) := by rw [hd_sum_one, one_mul]
            _ = ∑ j ∈ Finset.Icc (N + 1) (2 * N),
                  (dTilde j * ω ^ j) * (1 / (12 * (N : ℝ)) - T (n - 1)) := by rw [Finset.sum_mul]
            _ < ∑ j ∈ Finset.Icc (N + 1) (2 * N), (dTilde j * ω ^ j) * y (n - j) := by
                  refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr (by omega)) fun j hj => ?_
                  rw [Finset.mem_Icc] at hj
                  refine mul_lt_mul_of_pos_left ?_ (mul_pos (hd_pos j hj.1 hj.2) (pow_pos hω_pos j))
                  have hih := ih (n - j) (by omega) (by omega)
                  have hTm := hT_mono (n - j) (n - 1) (by omega)
                  linarith
        have hneg_ge : -max 0 (-bFull n) * ω ^ n ≤ bFull n * ω ^ n := by
          have : -max 0 (-bFull n) ≤ bFull n := by linarith [le_max_right (0 : ℝ) (-bFull n)]
          exact mul_le_mul_of_nonneg_right this (by positivity)
        rw [hy_eq, hT_step]
        linarith
  refine ⟨Gtilde, hGmul, hG_c0, hG_van, ?_⟩
  intro n hn
  have h1 := hy_ind n hn
  have h2 := hT_bound n
  have h3 : (1 : ℝ) / (24 * (N : ℝ)) = 1 / (12 * (N : ℝ)) - 1 / (24 * (N : ℝ)) := by field_simp; ring
  dsimp only [y, αTilde] at h1
  linarith

/-! ### Proof of Proposition 2.4 (`proposition_2_4_positivity_proved`) -/

lemma pin_omega_prop24 (N : ℕ) (hN : 10 ≤ N) (dTilde : ℕ → ℝ)
    (hd_bounds : ∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N →
      (0.39 : ℝ) / (m : ℝ) < dTilde m ∧ dTilde m < (0.51 : ℝ) / (m : ℝ)) :
    ∃ ω : ℝ, 1 < ω ∧ ω < Real.exp (2 / (N : ℝ)) ∧
      ∑ m ∈ Finset.Icc (N + 1) (2 * N), dTilde m * ω ^ m = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set f : ℝ → ℝ := fun u => ∑ m ∈ Finset.Icc (N + 1) (2 * N), dTilde m * u ^ m
  have hf_cont : Continuous f :=
    continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_pow m)
  have hf_1 : f 1 < 1 := by
    calc
      f 1 = ∑ m ∈ Finset.Icc (N + 1) (2 * N), dTilde m := by simp [f]
      _ ≤ ∑ m ∈ Finset.Icc (N + 1) (2 * N), (0.51 : ℝ) / (m : ℝ) :=
            Finset.sum_le_sum fun m hm => (hd_bounds m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2).2.le
      _ = (0.51 : ℝ) * ∑ m ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / (m : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ (0.51 : ℝ) * (Real.log ((2 * N : ℕ) : ℝ) - Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_Icc_lt_log (by omega) (by omega)) (by norm_num)
      _ = (0.51 : ℝ) * Real.log 2 := by
            congr 1
            rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hNpos.ne']
            ring
      _ < 1 := by linarith [Real.log_two_lt_d9]
  have hf_top : 1 < f (Real.exp (2 / (N : ℝ))) := by
    set E := Real.exp (2 / (N : ℝ))
    have hE_pow : ∀ m : ℕ, N + 1 ≤ m → Real.exp 2 ≤ E ^ m := by
      intro m hm
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : N ≤ m)
      have : (m : ℝ) * (2 / (N : ℝ)) = 2 * ((m : ℝ) / (N : ℝ)) := by ring
      rw [this]
      have hdiv : 1 ≤ (m : ℝ) / (N : ℝ) := (one_le_div hNpos).mpr hmN
      linarith
    have hlog_ge : (10 : ℝ) / 21 ≤ Real.log ((2 * N + 1 : ℕ) : ℝ) - Real.log ((N + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have hrat : (21 : ℝ) / 11 ≤ ((2 * N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hN10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        push_cast; linarith
      have hlog_21_11 : (10 : ℝ) / 21 ≤ Real.log ((21 : ℝ) / 11) := by
        have hinv := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 11 / 21 by norm_num) (by norm_num)
        have hneg : Real.log ((11 : ℝ) / 21) = -Real.log ((21 : ℝ) / 11) := by
          rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
        linarith
      exact le_trans hlog_21_11 (Real.log_le_log (by norm_num) hrat)
    have hexp2_gt : (7.29 : ℝ) < Real.exp 2 := by
      have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hsq : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
      have he2 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    calc
      (1 : ℝ) < 0.39 * 7.29 * (10 / 21) := by norm_num
      _ ≤ 0.39 * Real.exp 2 * (Real.log ((2 * N + 1 : ℕ) : ℝ) - Real.log ((N + 1 : ℕ) : ℝ)) := by
            exact mul_le_mul (by linarith) hlog_ge (by norm_num) (by positivity)
      _ ≤ 0.39 * Real.exp 2 * ∑ m ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / (m : ℝ) :=
            mul_le_mul_of_nonneg_left (log_lt_sum_inv_Icc (by omega) (by omega)) (by positivity)
      _ = ∑ m ∈ Finset.Icc (N + 1) (2 * N), ((0.39 : ℝ) / (m : ℝ)) * Real.exp 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ ∑ m ∈ Finset.Icc (N + 1) (2 * N), dTilde m * E ^ m := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [Finset.mem_Icc] at hm
            have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            exact mul_le_mul (hd_bounds m hm.1 hm.2).1.le (hE_pow m hm.1) (Real.exp_pos _).le
              (le_trans (by positivity) (hd_bounds m hm.1 hm.2).1.le)
  have h1_lt_E : (1 : ℝ) < Real.exp (2 / (N : ℝ)) := Real.one_lt_exp_iff.mpr (by positivity)
  obtain ⟨ω, ⟨hω1, hω2⟩, hfω⟩ :=
    intermediate_value_Ioo h1_lt_E.le hf_cont.continuousOn ⟨hf_1, hf_top⟩
  exact ⟨ω, hω1, hω2, hfω⟩

lemma Gser_coeff_mem_subring (R : Subring ℝ) (N : ℕ)
    (d0c : ℕ → ℝ) (hd0c_R : ∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N → d0c m ∈ R)
    (F₀ Gser : PowerSeries ℝ) (hF₀_R : ∀ n : ℕ, PowerSeries.coeff n F₀ ∈ R)
    (hGser_F0 : Gser * ((1 - ∑ m ∈ Finset.Icc (N + 1) (2 * N),
      Polynomial.C (d0c m) * Polynomial.X ^ m : Polynomial ℝ) : PowerSeries ℝ) = F₀) :
    ∀ n : ℕ, PowerSeries.coeff n Gser ∈ R := by
  set d0 : Polynomial ℝ := ∑ m ∈ Finset.Icc (N + 1) (2 * N), Polynomial.C (d0c m) * Polynomial.X ^ m
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hcoeff := congrArg (PowerSeries.coeff n) hGser_F0
    rw [Polynomial.coe_sub, Polynomial.coe_one, mul_sub, mul_one, map_sub, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i Gser * PowerSeries.coeff j (d0 : PowerSeries ℝ))] at hcoeff
    have hsum_R : ∑ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i Gser * PowerSeries.coeff (n - i) (d0 : PowerSeries ℝ) ∈ R := by
      rw [Finset.sum_range_succ]
      have hd0_zero : PowerSeries.coeff 0 (d0 : PowerSeries ℝ) = 0 := by
        rw [Polynomial.coeff_coe]
        simp only [d0, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [Finset.mem_Icc] at hm; simp [show 0 ≠ m by omega]
      rw [Nat.sub_self, hd0_zero, mul_zero, add_zero]
      refine R.sum_mem fun i hi => ?_
      rw [Finset.mem_range] at hi
      refine R.mul_mem (ih i hi) ?_
      rw [Polynomial.coeff_coe]
      simp only [d0, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      refine R.sum_mem fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      split_ifs
      · exact hd0c_R m hm.1 hm.2
      · exact R.zero_mem
    have heq : PowerSeries.coeff n Gser =
        PowerSeries.coeff n F₀ +
          ∑ i ∈ Finset.range (n + 1),
            PowerSeries.coeff i Gser * PowerSeries.coeff (n - i) (d0 : PowerSeries ℝ) := by
      linarith
    rw [heq]
    exact R.add_mem (hF₀_R n) hsum_R

theorem proposition_2_4_positivity_proved (R : Subring ℝ)
    {k : ℕ} (Λ : Fin k → ℂ) (hk : 2 ≤ k) (hBH : SatisfiesBH R Λ)
    (qR : Polynomial ℝ) (hq : qR.map Complex.ofRealHom = qPoly Λ)
    (N : ℕ) (hN : 10 ≤ N)
    (h_cond1 : Real.sqrt (secondaryRadius Λ / perronRoot Λ) < Real.exp (-(2 : ℝ) / (N : ℝ)))
    (h_cond2 : (k : ℝ) * (Real.sqrt (secondaryRadius Λ / perronRoot Λ)) ^ (N + 1) /
        (((N + 1 : ℕ) : ℝ) * (1 - Real.sqrt (secondaryRadius Λ / perronRoot Λ))) ≤
        min (Real.log 2) (1 / (400 * (N : ℝ))))
    (h_cond3 : 2 * dickmanC1 *
        ((k : ℝ) * (Real.sqrt (secondaryRadius Λ / perronRoot Λ)) ^ (N + 1) /
          (((N + 1 : ℕ) : ℝ) * (1 - Real.sqrt (secondaryRadius Λ / perronRoot Λ)))) <
        1 / (24 * (N : ℝ)))
    (r : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ) (F₀ : PowerSeries ℝ)
    (hks : ∀ j : Fin r, 1 ≤ ks j ∧ ks j ≤ N ∧ 0 < (powerTrace Λ (ks j)).re)
    (hws : ∀ j : Fin r, RPos R (ws j) ∧ ws j ≤ (secondaryRadius Λ / 2) ^ (ks j))
    (hF₀_mul : F₀ * (cyclePoly ks ws : PowerSeries ℝ) = (qR : PowerSeries ℝ))
    (hF₀_0 : PowerSeries.coeff 0 F₀ = 1)
    (hF₀_van : ∀ n : ℕ, 1 ≤ n → n ≤ N → PowerSeries.coeff n F₀ = 0)
    (hF₀_R : ∀ n : ℕ, PowerSeries.coeff n F₀ ∈ R)
    (h_tr : ∀ m : ℕ, N + 1 ≤ m →
      0 ≤ cyclePowerTrace ks ws m ∧
      cyclePowerTrace ks ws m ≤ (secondaryRadius Λ) ^ m / 4) :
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
        (∀ n : ℕ, N + 1 ≤ n → RPos R (-PowerSeries.coeff n Gser)))) := by
  have hBH_orig := hBH
  obtain ⟨h_nz, ⟨i₀, lam₁, hlam₁_pos, hΛi₀, hdom⟩, _, _⟩ := hBH
  have hpr : perronRoot Λ = lam₁ := perronRoot_eq_of_perron hlam₁_pos hΛi₀ hdom
  obtain ⟨hρ_pos, hρ_lt, hρ_le, _⟩ := secondaryRadius_spec hk h_nz hlam₁_pos hΛi₀ hdom
  set ρ := secondaryRadius Λ
  set σ := Real.sqrt (ρ / lam₁)
  set δN := (k : ℝ) * σ ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - σ))
  have hτ_pos : 0 < ρ / lam₁ := div_pos hρ_pos hlam₁_pos
  have hτ_lt1 : ρ / lam₁ < 1 := (div_lt_one hlam₁_pos).mpr (hpr ▸ hρ_lt)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hτ_pos
  have hσ_lt1 : σ < 1 := by
    have : σ ^ 2 < 1 ^ 2 := by rw [Real.sq_sqrt hτ_pos.le, one_pow]; exact hτ_lt1
    nlinarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have h23 := lemma_2_3_dickman_proved N (by omega)
  obtain ⟨H, hH_van, hF0_eq, hH_bound⟩ :=
    h23.2.1 R Λ hk hBH_orig qR hq r ks ws F₀ hks hws hF₀_mul hF₀_0 hF₀_van h_tr
  rw [hpr] at hF0_eq hH_bound h_cond1 h_cond2 h_cond3
  obtain ⟨hH_sum, hH_norm_le⟩ := hH_bound (le_trans h_cond2 (min_le_left _ _))
  have hH_small1 : weightedL1Norm H σ ≤ 1 / (200 * (N : ℝ)) := by
    have h := le_trans h_cond2 (min_le_right _ _)
    linarith [show 2 * (1 / (400 * (N : ℝ))) = 1 / (200 * (N : ℝ)) by ring]
  have hC1_pos : 0 < dickmanC1 := by unfold dickmanC1; positivity
  have hH_small2 : dickmanC1 * weightedL1Norm H σ < 1 / (24 * (N : ℝ)) := by
    calc
      dickmanC1 * weightedL1Norm H σ ≤ dickmanC1 * (2 * δN) :=
        mul_le_mul_of_nonneg_left hH_norm_le hC1_pos.le
      _ = 2 * dickmanC1 * δN := by ring
      _ < 1 / (24 * (N : ℝ)) := h_cond3
  have hb_tilde_mid : ∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N →
      (0.99 : ℝ) / (m : ℝ) ≤ (-PowerSeries.coeff m F₀) * lam₁⁻¹ ^ m ∧
      (-PowerSeries.coeff m F₀) * lam₁⁻¹ ^ m ≤ (1.01 : ℝ) / (m : ℝ) := by
    intro m hm1 hm2
    have hcoeff := congrArg (PowerSeries.coeff m) hF0_eq
    simp only [scaleSeries, PowerSeries.coeff_mk] at hcoeff
    have hconv0 : ∑ p ∈ Finset.antidiagonal m,
        PowerSeries.coeff p.1 (dickmanPhi N) * PowerSeries.coeff p.2 H = PowerSeries.coeff m H := by
      have h0mem : (0, m) ∈ Finset.antidiagonal m := by simp
      rw [← Finset.add_sum_erase _ _ h0mem, dickmanPhi_coeff_zero, one_mul]
      have hrest : ∑ p ∈ (Finset.antidiagonal m).erase (0, m),
          PowerSeries.coeff p.1 (dickmanPhi N) * PowerSeries.coeff p.2 H = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.mem_erase, Finset.mem_antidiagonal] at hp
        by_cases hp2 : p.2 ≤ N
        · rw [hH_van p.2 hp2, mul_zero]
        · have hp1_pos : 1 ≤ p.1 := by by_contra hc; exact hp.1 (Prod.ext (by omega) (by omega))
          rw [h23.1.2.2.2.1 p.1 hp1_pos (by omega), zero_mul]
      rw [hrest, add_zero]
    rw [mul_add, mul_one, map_add, PowerSeries.coeff_mul, hconv0] at hcoeff
    have hPhi_m : PowerSeries.coeff m (dickmanPhi N) = -(1 / (m : ℝ)) := by
      have hB := h23.1.2.2.2.2.2.1 m hm1 (by omega)
      unfold dickmanB at hB; simp only [hm1, ↓reduceIte] at hB; linarith
    have hneg_eq : (-PowerSeries.coeff m F₀) * lam₁⁻¹ ^ m = 1 / (m : ℝ) - PowerSeries.coeff m H := by
      rw [hPhi_m] at hcoeff; linarith
    rw [hneg_eq]
    have hm_le : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hH_m : |PowerSeries.coeff m H| ≤ 1 / (100 * (m : ℝ)) := by
      calc
        |PowerSeries.coeff m H| ≤ weightedL1Norm H σ :=
          abs_coeff_le_weightedL1Norm hσ_pos hσ_lt1.le hH_sum m
        _ ≤ 1 / (200 * (N : ℝ)) := hH_small1
        _ ≤ 1 / (100 * (m : ℝ)) := by rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
    have habs := abs_le.mp hH_m
    have hlo : (0.99 : ℝ) / (m : ℝ) = 1 / (m : ℝ) - 1 / (100 * (m : ℝ)) := by field_simp; norm_num
    have hhi : (1.01 : ℝ) / (m : ℝ) = 1 / (m : ℝ) + 1 / (100 * (m : ℝ)) := by field_simp; norm_num
    constructor <;> linarith
  have hb_RPos : ∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N → RPos R (-PowerSeries.coeff m F₀) := by
    intro m hm1 hm2
    refine ⟨R.neg_mem (hF₀_R m), ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hpos : 0 < (-PowerSeries.coeff m F₀) * lam₁⁻¹ ^ m :=
      lt_of_lt_of_le (by positivity) (hb_tilde_mid m hm1 hm2).1
    exact pos_of_mul_pos_left hpos (pow_nonneg (inv_nonneg.mpr hlam₁_pos.le) m)
  refine ⟨hb_RPos, ?_⟩
  intro d0c hd0c_supp hd0c_in
  dsimp only
  set d0 : Polynomial ℝ := ∑ m ∈ Finset.Icc (N + 1) (2 * N), Polynomial.C (d0c m) * Polynomial.X ^ m
  set dTilde : ℕ → ℝ := fun m => d0c m * lam₁⁻¹ ^ m
  have hdTilde_bounds : ∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N →
      (0.39 : ℝ) / (m : ℝ) < dTilde m ∧ dTilde m < (0.51 : ℝ) / (m : ℝ) := by
    intro m hm1 hm2
    obtain ⟨_, hgt, hlt⟩ := hd0c_in m hm1 hm2
    obtain ⟨hlo, hhi⟩ := hb_tilde_mid m hm1 hm2
    have hpow_pos : 0 < lam₁⁻¹ ^ m := pow_pos (inv_pos.mpr hlam₁_pos) m
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    dsimp only [dTilde]
    have h1 : (2 / 5 : ℝ) * ((-PowerSeries.coeff m F₀) * lam₁⁻¹ ^ m) < d0c m * lam₁⁻¹ ^ m := by
      have := mul_lt_mul_of_pos_right hgt hpow_pos; linarith
    have h2 : d0c m * lam₁⁻¹ ^ m < (1 / 2 : ℝ) * ((-PowerSeries.coeff m F₀) * lam₁⁻¹ ^ m) := by
      have := mul_lt_mul_of_pos_right hlt hpow_pos; linarith
    have h3 : (0.39 : ℝ) / (m : ℝ) < (2 / 5 : ℝ) * ((0.99 : ℝ) / (m : ℝ)) := by
      rw [div_lt_iff₀ hm_pos]
      have : (2 / 5 : ℝ) * (0.99 / (m : ℝ)) * (m : ℝ) = 0.396 := by field_simp; norm_num
      linarith
    have h4 : (1 / 2 : ℝ) * ((1.01 : ℝ) / (m : ℝ)) < (0.51 : ℝ) / (m : ℝ) := by
      rw [lt_div_iff₀ hm_pos]
      have : (1 / 2 : ℝ) * (1.01 / (m : ℝ)) * (m : ℝ) = 0.505 := by field_simp; norm_num
      linarith
    constructor <;> linarith
  have hgcd : Nat.gcd (N + 1) (N + 2) = 1 := by
    rw [show N + 2 = (N + 1) + 1 by omega, Nat.gcd_self_add_right, Nat.gcd_one_right]
  obtain ⟨ω, hω_gt1, hω_ltE, hfω⟩ := pin_omega_prop24 N hN dTilde hdTilde_bounds
  have hω_pos : 0 < ω := by linarith
  set μ : ℝ := lam₁ / ω
  have hμ_pos : 0 < μ := div_pos hlam₁_pos hω_pos
  have hμ_inv : μ⁻¹ = ω / lam₁ := by simp [μ, inv_div]
  have hρ_lt_σlam : ρ < σ * lam₁ := by
    have hτ_lt_σ : ρ / lam₁ < σ := by
      have : (ρ / lam₁) ^ 2 < σ ^ 2 := by rw [Real.sq_sqrt hτ_pos.le]; nlinarith
      nlinarith
    exact (div_lt_iff₀ hlam₁_pos).mp hτ_lt_σ
  have hσlam_lt_exp : σ * lam₁ < Real.exp (-(2 : ℝ) / (N : ℝ)) * lam₁ :=
    mul_lt_mul_of_pos_right h_cond1 hlam₁_pos
  have hexp_lt_μ : Real.exp (-(2 : ℝ) / (N : ℝ)) * lam₁ < μ := by
    have hinv : Real.exp (-(2 : ℝ) / (N : ℝ)) < ω⁻¹ := by
      rw [neg_div, Real.exp_neg]; exact inv_strictAnti₀ hω_pos hω_ltE
    calc
      Real.exp (-(2 : ℝ) / (N : ℝ)) * lam₁ < ω⁻¹ * lam₁ := mul_lt_mul_of_pos_right hinv hlam₁_pos
      _ = μ := by simp [μ, div_eq_inv_mul]
  have hμ_lt_lam : μ < lam₁ := (div_lt_iff₀ hω_pos).mpr (by nlinarith)
  have hd0_eval1 : d0.eval μ⁻¹ = 1 := by
    rw [hμ_inv]
    have hEq : d0.eval (ω / lam₁) = ∑ m ∈ Finset.Icc (N + 1) (2 * N), dTilde m * ω ^ m := by
      simp only [d0, dTilde, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun m _ => by rw [div_pow, div_eq_mul_inv]; ring
    rw [hEq, hfω]
  obtain ⟨hd0_deriv_ne, hd0_uniq⟩ :=
    d0_unique_min_root N (by omega) d0c (fun m h1 h2 => (hd0c_in m h1 h2).1.2) hμ_pos hd0_eval1
  have hqR_neg : qR.eval μ⁻¹ < 0 :=
    qR_eval_neg_of_between hlam₁_pos hΛi₀ hρ_pos hρ_le (by linarith) hμ_lt_lam qR hq
  have hws_lt : ∀ j : Fin r, ws j < μ ^ (ks j) := by
    intro j
    exact lt_of_le_of_lt (hws j).2
      (pow_lt_pow_left₀ (by linarith : ρ / 2 < μ) (by positivity) (by have := (hks j).1; omega))
  have hω_lt_invσ : ω < σ⁻¹ := by
    have hneg := h_cond1
    rw [neg_div, Real.exp_neg] at hneg
    have h1 := inv_strictAnti₀ hσ_pos hneg
    rw [inv_inv] at h1
    exact lt_trans hω_ltE h1
  have h23_3 := h23.2.2 ω hω_gt1 hω_ltE
  have hdTilde_half : ∀ m : ℕ, N + 1 ≤ m → m ≤ 2 * N →
      dTilde m < (1 / 2 : ℝ) * (-PowerSeries.coeff m (dickmanPhi N * (1 + H))) := by
    intro m hm1 hm2
    have hcoeff := congrArg (PowerSeries.coeff m) hF0_eq
    simp only [scaleSeries, PowerSeries.coeff_mk] at hcoeff
    rw [← hcoeff]
    have hpow := pow_pos (inv_pos.mpr hlam₁_pos) m
    have := mul_lt_mul_of_pos_right (hd0c_in m hm1 hm2).2.2 hpow
    dsimp only [dTilde]; linarith
  obtain ⟨Gtilde, hGt_mul, hGt_0, hGt_van, hGt_pos⟩ :=
    convex_positivity_core N hN σ ω dickmanC1 hσ_pos hσ_lt1 hω_gt1 hω_lt_invσ hC1_pos
      h23_3.1 (h23_3.2.1.trans_le h23_3.2.2) H hH_van hH_sum hH_small1 hH_small2
      dTilde (fun m hm => by simp [dTilde, hd0c_supp m hm])
      (fun m h1 h2 => mul_pos (hd0c_in m h1 h2).1.2 (pow_pos (inv_pos.mpr hlam₁_pos) m))
      hdTilde_half hfω
  set Gser : PowerSeries ℝ := scaleSeries lam₁ Gtilde
  have hGser_F0 : Gser * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) = F₀ := by
    have hscale := congrArg (scaleSeries lam₁) hGt_mul
    rw [scaleSeries_mul, ← hF0_eq, scaleSeries_inv_cancel hlam₁_pos.ne'] at hscale
    have hd_scale :
        scaleSeries lam₁ (((1 - ∑ m ∈ Finset.Icc (N + 1) (2 * N),
            Polynomial.C (dTilde m) * Polynomial.X ^ m : Polynomial ℝ) : PowerSeries ℝ)) =
          ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) := by
      rw [Polynomial.coe_sub, Polynomial.coe_one, scaleSeries_sub, scaleSeries_one,
        scaleSeries_poly_Icc, Polynomial.coe_sub, Polynomial.coe_one]
      congr 2
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [dTilde]
      have hc : lam₁⁻¹ ^ m * lam₁ ^ m = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hlam₁_pos.ne', one_pow]
      rw [mul_assoc, hc, mul_one]
    rwa [hd_scale] at hscale
  have hGser_mul : Gser * (cyclePoly ks ws : PowerSeries ℝ) * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ) =
      (qR : PowerSeries ℝ) := by
    calc
      Gser * (cyclePoly ks ws : PowerSeries ℝ) * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ)
          = (Gser * ((1 - d0 : Polynomial ℝ) : PowerSeries ℝ)) * (cyclePoly ks ws : PowerSeries ℝ) := by ring
      _ = F₀ * (cyclePoly ks ws : PowerSeries ℝ) := by rw [hGser_F0]
      _ = (qR : PowerSeries ℝ) := hF₀_mul
  have hGser_in_R : ∀ n : ℕ, PowerSeries.coeff n Gser ∈ R :=
    Gser_coeff_mem_subring R N d0c (fun m h1 h2 => (hd0c_in m h1 h2).1.1) F₀ Gser hF₀_R hGser_F0
  have hGser_RPos : ∀ n : ℕ, N + 1 ≤ n → RPos R (-PowerSeries.coeff n Gser) := by
    intro n hn
    refine ⟨R.neg_mem (hGser_in_R n), ?_⟩
    have hGt_pos_n : 0 < -PowerSeries.coeff n Gtilde :=
      pos_of_mul_pos_left (lt_trans (by positivity) (hGt_pos n hn)) (pow_nonneg hω_pos.le n)
    have heq : -PowerSeries.coeff n Gser = (-PowerSeries.coeff n Gtilde) * lam₁ ^ n := by
      simp only [Gser, scaleSeries, PowerSeries.coeff_mk]; ring
    rw [heq]
    exact mul_pos hGt_pos_n (pow_pos hlam₁_pos n)
  refine ⟨hgcd, ⟨μ, ?_, ?_, ?_, ?_, hd0_eval1, hd0_deriv_ne, hd0_uniq, hqR_neg, hws_lt⟩,
    ⟨Gser, hGser_mul, by simp [Gser, scaleSeries, hGt_0],
      fun n h1 h2 => by simp [Gser, scaleSeries, hGt_van n h1 h2], hGser_RPos⟩⟩ <;>
    rwa [hpr]

end BoyleHandelmanGSC.Companion
