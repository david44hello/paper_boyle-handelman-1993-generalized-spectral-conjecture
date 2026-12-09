/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
public import BoyleHandelmanGSC.Defs.Construction
public import BoyleHandelmanGSC.Companion.DenseRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace BoyleHandelmanGSC.Companion

open BoyleHandelmanGSC

/-! ### Formal logarithmic-derivative trace identities in `PowerSeries` -/

/-- For a single cycle factor `1 - a X^d` (`d \ge 1`), the formal series
`S(a, d) = \sum_{\ell \ge 1} d a^\ell X^{\ell d}` satisfies
`(-X) \cdot \frac{d}{dX}(1 - a X^d) = (1 - a X^d) \cdot S(a, d)`. -/
lemma cycle_factor_logDeriv {K : Type*} [CommRing K] (a : K) (d : ℕ) (hd : 1 ≤ d) :
    let f : PowerSeries K := 1 - PowerSeries.C a * PowerSeries.X ^ d;
    let S : PowerSeries K :=
      PowerSeries.mk fun m => if d ∣ m ∧ m ≠ 0 then (d : K) * a ^ (m / d) else 0;
    (-PowerSeries.X) * PowerSeries.derivative f = f * S := by
  intro f S
  ext m
  have hlhs : PowerSeries.coeff m ((-PowerSeries.X) * PowerSeries.derivative f) =
      if m = d then (d : K) * a else 0 := by
    have hcoeff_f : ∀ n : ℕ, PowerSeries.coeff n f =
        (if n = 0 then (1 : K) else 0) - if n = d then a else 0 := by
      intro n
      dsimp [f]
      rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs <;> ring
    cases m with
    | zero =>
      have hd0 : (0 : ℕ) ≠ d := by omega
      simp [hd0, neg_mul]
    | succ m' =>
      rw [neg_mul, map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, hcoeff_f]
      have hm0 : m' + 1 ≠ 0 := Nat.succ_ne_zero m'
      simp only [hm0, ite_false, zero_sub]
      by_cases hmd : m' + 1 = d
      · subst hmd; simp [mul_comm]
      · simp [hmd]
  have hrhs : PowerSeries.coeff m (f * S) = if m = d then (d : K) * a else 0 := by
    dsimp [f]
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
    by_cases hmd : m < d
    · have h1 : PowerSeries.coeff m S = 0 := by
        dsimp [S]; rw [PowerSeries.coeff_mk]
        split_ifs with h
        · exfalso
          have hle : d ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) h.1
          omega
        · rfl
      have h2 : PowerSeries.coeff m (PowerSeries.X ^ d * S) = 0 := by
        rw [PowerSeries.coeff_X_pow_mul']
        simp [Nat.not_le.mpr hmd]
      have hne : m ≠ d := Nat.ne_of_lt hmd
      rw [h1, h2, mul_zero, sub_zero]
      simp [hne]
    · push Not at hmd
      rw [PowerSeries.coeff_X_pow_mul']
      simp only [hmd, ite_true]
      by_cases hmeq : m = d
      · subst hmeq
        simp only [ite_true, Nat.sub_self]
        dsimp [S]
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        have hm0 : m ≠ 0 := by omega
        simp [hm0, Nat.div_self (Nat.pos_of_ne_zero hm0)]
      · simp only [hmeq, ite_false]
        dsimp [S]
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        have hm0 : m ≠ 0 := by omega
        have hmd0 : m - d ≠ 0 := by omega
        by_cases hdvd : d ∣ m
        · have hdvd' : d ∣ m - d := (Nat.dvd_sub_iff_left hmd dvd_rfl).mpr hdvd
          simp only [hdvd, hm0, hdvd', hmd0, and_self, ite_true, not_false_eq_true]
          have hdiv : m / d = (m - d) / d + 1 := by
            rcases hdvd with ⟨q, rfl⟩
            have hq : 1 ≤ q := by
              rcases Nat.eq_zero_or_pos q with rfl | hq
              · simp at hm0
              · exact hq
            have hsub : d * q - d = d * (q - 1) := by
              cases q with
              | zero => omega
              | succ q' => simp [Nat.mul_succ]
            rw [hsub, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
            omega
          rw [hdiv, pow_succ]
          ring
        · have hndvd' : ¬ d ∣ m - d := by
            intro h
            apply hdvd
            have hadd : m - d + d = m := Nat.sub_add_cancel hmd
            rw [← hadd]
            exact dvd_add h dvd_rfl
          simp [hdvd, hndvd']
  rw [hlhs, hrhs]

/-- Logarithmic-derivative rule for a finite product of power series. -/
lemma prod_logDeriv {ι K : Type*} [CommRing K] (s : Finset ι)
    (f g : ι → PowerSeries K)
    (h : ∀ i ∈ s, (-PowerSeries.X) * PowerSeries.derivative (f i) = f i * g i) :
    (-PowerSeries.X) * PowerSeries.derivative (∏ i ∈ s, f i) =
      (∏ i ∈ s, f i) * (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz]
    have ha_eq := h a (Finset.mem_insert_self a s)
    have hs_eq := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    calc (-PowerSeries.X) * (f a • PowerSeries.derivative (∏ i ∈ s, f i) +
            (∏ i ∈ s, f i) • PowerSeries.derivative (f a))
        = f a * ((-PowerSeries.X) * PowerSeries.derivative (∏ i ∈ s, f i)) +
          (∏ i ∈ s, f i) * ((-PowerSeries.X) * PowerSeries.derivative (f a)) := by
            simp only [smul_eq_mul]; ring
      _ = f a * ((∏ i ∈ s, f i) * ∑ i ∈ s, g i) + (∏ i ∈ s, f i) * (f a * g a) := by
            rw [hs_eq, ha_eq]
      _ = f a * (∏ i ∈ s, f i) * (g a + ∑ i ∈ s, g i) := by ring

/-- Logarithmic derivative of `qPoly \Lambda` in `PowerSeries ℂ`. -/
lemma qPoly_logDeriv {k : ℕ} (Λ : Fin k → ℂ) :
    (-PowerSeries.X) * PowerSeries.derivative (qPoly Λ : PowerSeries ℂ) =
      (qPoly Λ : PowerSeries ℂ) *
        (PowerSeries.mk fun m => if m = 0 then 0 else powerTrace Λ m) := by
  have hcast : (qPoly Λ : PowerSeries ℂ) =
      ∏ j : Fin k, (1 - PowerSeries.C (Λ j) * PowerSeries.X ^ 1) := by
    change Polynomial.coeToPowerSeries.ringHom (qPoly Λ) = _
    unfold qPoly
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Polynomial.coeToPowerSeries.ringHom]
  rw [hcast]
  have hprod := prod_logDeriv (Finset.univ : Finset (Fin k))
    (fun j => 1 - PowerSeries.C (Λ j) * PowerSeries.X ^ 1)
    (fun j => PowerSeries.mk fun m => if 1 ∣ m ∧ m ≠ 0 then ((1 : ℕ) : ℂ) * (Λ j) ^ (m / 1) else 0)
    (fun j _ => cycle_factor_logDeriv (Λ j) 1 le_rfl)
  rw [hprod]
  congr 1
  ext m
  rw [map_sum, PowerSeries.coeff_mk]
  simp only [PowerSeries.coeff_mk, one_dvd, true_and, Nat.cast_one, one_mul, Nat.div_one]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm, powerTrace]

/-- Logarithmic derivative of `cyclePoly ks ws` in `PowerSeries ℝ`. -/
lemma cyclePoly_logDeriv {r : ℕ} (ks : Fin r → ℕ) (ws : Fin r → ℝ)
    (hks : ∀ j : Fin r, 1 ≤ ks j) :
    (-PowerSeries.X) * PowerSeries.derivative (cyclePoly ks ws : PowerSeries ℝ) =
      (cyclePoly ks ws : PowerSeries ℝ) *
        (PowerSeries.mk fun m => if m = 0 then 0 else cyclePowerTrace ks ws m) := by
  have hcast : (cyclePoly ks ws : PowerSeries ℝ) =
      ∏ j : Fin r, (1 - PowerSeries.C (ws j) * PowerSeries.X ^ (ks j)) := by
    change Polynomial.coeToPowerSeries.ringHom (cyclePoly ks ws) = _
    unfold cyclePoly
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Polynomial.coeToPowerSeries.ringHom]
  rw [hcast]
  have hprod := prod_logDeriv (Finset.univ : Finset (Fin r))
    (fun j => 1 - PowerSeries.C (ws j) * PowerSeries.X ^ (ks j))
    (fun j => PowerSeries.mk fun m =>
      if ks j ∣ m ∧ m ≠ 0 then (ks j : ℝ) * (ws j) ^ (m / ks j) else 0)
    (fun j _ => cycle_factor_logDeriv (ws j) (ks j) (hks j))
  rw [hprod]
  congr 1
  ext m
  rw [map_sum, PowerSeries.coeff_mk]
  simp only [PowerSeries.coeff_mk]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm, cyclePowerTrace]

/-- Constant coefficient of `cyclePoly ks ws` is `1` whenever all `k_j \ge 1`. -/
lemma cyclePoly_coeff_zero {r : ℕ} (ks : Fin r → ℕ) (ws : Fin r → ℝ)
    (hks : ∀ j : Fin r, 1 ≤ ks j) :
    (cyclePoly ks ws).coeff 0 = 1 := by
  unfold cyclePoly
  have h : (∏ j : Fin r, (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j))).eval 0 = 1 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    have hj : ks j ≠ 0 := by have := hks j; omega
    simp [hj]
  simpa [Polynomial.coeff_zero_eq_eval_zero] using h

/-- Fundamental leading-coefficient identity of Lemma 2.2:
if `F * P = qR` in `PowerSeries ℝ` with `qR.map ofRealHom = qPoly Λ`, `F.coeff 0 = 1`,
and `F.coeff m = 0` for `1 ≤ m < n` (`n ≥ 1`), then
`-n * F.coeff n = (powerTrace Λ n).re - cyclePowerTrace ks ws n`. -/
lemma peeling_leading_coeff {k r : ℕ} (Λ : Fin k → ℂ) (qR : Polynomial ℝ)
    (hq : qR.map Complex.ofRealHom = qPoly Λ)
    (ks : Fin r → ℕ) (ws : Fin r → ℝ) (hks : ∀ j : Fin r, 1 ≤ ks j)
    (F : PowerSeries ℝ)
    (hF_mul : F * (cyclePoly ks ws : PowerSeries ℝ) = (qR : PowerSeries ℝ))
    (hF_0 : PowerSeries.coeff 0 F = 1)
    (n : ℕ) (hn : 1 ≤ n) (hF_van : ∀ m : ℕ, 1 ≤ m → m < n → PowerSeries.coeff m F = 0)
    (h_tr_real : ∃ s : ℝ, powerTrace Λ n = (s : ℂ)) :
    -((n : ℝ) * PowerSeries.coeff n F) = (powerTrace Λ n).re - cyclePowerTrace ks ws n := by
  let φ : PowerSeries ℝ →+* PowerSeries ℂ := PowerSeries.map Complex.ofRealHom
  have hφ_coeff : ∀ (G : PowerSeries ℝ) (m : ℕ),
      PowerSeries.coeff m (φ G) = ((PowerSeries.coeff m G : ℝ) : ℂ) := fun G m => by
    simp [φ, PowerSeries.coeff_map]
  have hφ_poly : ∀ (P : Polynomial ℝ),
      φ (P : PowerSeries ℝ) = ((P.map Complex.ofRealHom : Polynomial ℂ) : PowerSeries ℂ) := by
    intro P
    ext m
    simp [φ, PowerSeries.coeff_map, Polynomial.coeff_coe]
  have hφ_deriv : ∀ (G : PowerSeries ℝ),
      PowerSeries.derivative (φ G) = φ (PowerSeries.derivative G) := by
    intro G
    ext m
    simp [φ, PowerSeries.coeff_derivative, PowerSeries.coeff_map]
  have hφ_X : φ PowerSeries.X = PowerSeries.X := by
    ext m; simp [φ, PowerSeries.coeff_X]
  set Fc : PowerSeries ℂ := φ F
  set Pc : PowerSeries ℂ := φ (cyclePoly ks ws : PowerSeries ℝ)
  set qc : PowerSeries ℂ := (qPoly Λ : PowerSeries ℂ)
  have hmul_c : Fc * Pc = qc := by
    dsimp [Fc, Pc, qc]
    rw [← map_mul, hF_mul, hφ_poly, hq]
  set TrQ : PowerSeries ℂ := PowerSeries.mk fun m => if m = 0 then 0 else powerTrace Λ m
  set TrP : PowerSeries ℂ := φ (PowerSeries.mk fun m => if m = 0 then 0 else cyclePowerTrace ks ws m)
  have hlogP : (-PowerSeries.X) * PowerSeries.derivative Pc = Pc * TrP := by
    dsimp [Pc, TrP]
    rw [hφ_deriv, ← hφ_X, ← map_neg, ← map_mul, ← map_mul]
    exact congrArg φ (cyclePoly_logDeriv ks ws hks)
  have hlogQ : (-PowerSeries.X) * PowerSeries.derivative qc = qc * TrQ := qPoly_logDeriv Λ
  have hdiff : ((-PowerSeries.X) * PowerSeries.derivative Fc) * Pc =
      (Fc * (TrQ - TrP)) * Pc := by
    have h1 := congrArg (fun G => (-PowerSeries.X) * PowerSeries.derivative G) hmul_c
    rw [Derivation.leibniz, hlogQ] at h1
    have h2 : (-PowerSeries.X) * (Fc • PowerSeries.derivative Pc + Pc • PowerSeries.derivative Fc) =
        Fc * ((-PowerSeries.X) * PowerSeries.derivative Pc) +
        ((-PowerSeries.X) * PowerSeries.derivative Fc) * Pc := by
      simp only [smul_eq_mul]; ring
    rw [h2, hlogP, ← hmul_c] at h1
    linear_combination h1
  have hPc_unit : IsUnit Pc := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h0 : PowerSeries.constantCoeff Pc = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, hφ_coeff, Polynomial.coeff_coe,
        cyclePoly_coeff_zero ks ws hks]
      simp
    rw [h0]
    exact isUnit_one
  rcases hPc_unit with ⟨u, hu⟩
  have hF_log : (-PowerSeries.X) * PowerSeries.derivative Fc = Fc * (TrQ - TrP) := by
    have h3 : (((-PowerSeries.X) * PowerSeries.derivative Fc) * Pc) * (↑u⁻¹ : PowerSeries ℂ) =
        ((Fc * (TrQ - TrP)) * Pc) * (↑u⁻¹ : PowerSeries ℂ) :=
      congrArg (fun G => G * (↑u⁻¹ : PowerSeries ℂ)) hdiff
    simp only [← hu, mul_assoc, Units.mul_inv, mul_one] at h3
    exact h3
  have hcoeff := congrArg (PowerSeries.coeff n) hF_log
  have hlhs_n : PowerSeries.coeff n ((-PowerSeries.X) * PowerSeries.derivative Fc) =
      -((n : ℂ) * PowerSeries.coeff n Fc) := by
    rw [neg_mul, map_neg]
    cases n with
    | zero => omega
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast; ring
  have hrhs_n : PowerSeries.coeff n (Fc * (TrQ - TrP)) =
      PowerSeries.coeff n (TrQ - TrP) := by
    rw [PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (0, n)]
    · have hFc0 : PowerSeries.coeff 0 Fc = 1 := by
        rw [hφ_coeff, hF_0]; simp
      rw [hFc0, one_mul]
    · intro p hp hpne
      rw [Finset.mem_antidiagonal] at hp
      by_cases hp1 : p.1 = 0
      · exfalso; apply hpne; ext
        · exact hp1
        · omega
      · by_cases hp2 : p.1 = n
        · have hp20 : p.2 = 0 := by omega
          rw [hp20, map_sub]
          have h0q : PowerSeries.coeff 0 TrQ = 0 := by simp [TrQ]
          have h0p : PowerSeries.coeff 0 TrP = 0 := by simp [TrP, φ, PowerSeries.coeff_map]
          rw [h0q, h0p, sub_zero, mul_zero]
        · have hFc_p1 : PowerSeries.coeff p.1 Fc = 0 := by
            rw [hφ_coeff, hF_van p.1 (by omega) (by omega)]; simp
          rw [hFc_p1, zero_mul]
    · intro hnot; exfalso; apply hnot
      rw [Finset.mem_antidiagonal]; omega
  rw [hlhs_n, hrhs_n, hφ_coeff] at hcoeff
  have hTr_n : PowerSeries.coeff n (TrQ - TrP) =
      powerTrace Λ n - (cyclePowerTrace ks ws n : ℂ) := by
    rw [map_sub]
    have hn0 : n ≠ 0 := by omega
    have h1 : PowerSeries.coeff n TrQ = powerTrace Λ n := by simp [TrQ, hn0]
    have h2 : PowerSeries.coeff n TrP = (cyclePowerTrace ks ws n : ℂ) := by
      simp [TrP, φ, PowerSeries.coeff_map, hn0]
    rw [h1, h2]
  rw [hTr_n] at hcoeff
  rcases h_tr_real with ⟨s, hs⟩
  have hs_re : (powerTrace Λ n).re = s := by rw [hs]; simp
  rw [hs_re]
  apply Complex.ofReal_injective
  push_cast
  rw [← hs]
  exact hcoeff

/-- Existence of the exact quotient `F \in R[[t]]` for any `qR \in R[t]` and `P = cyclePoly ks ws`
with coefficients in `R` and `k_j \ge 1`. -/
lemma exists_quotient_in_subring (R : Subring ℝ)
    (qR : Polynomial ℝ) (hqR : ∀ n : ℕ, qR.coeff n ∈ R)
    {r : ℕ} (ks : Fin r → ℕ) (ws : Fin r → ℝ)
    (hks : ∀ j : Fin r, 1 ≤ ks j) (hws : ∀ j : Fin r, ws j ∈ R) :
    ∃ F : PowerSeries ℝ,
      F * (cyclePoly ks ws : PowerSeries ℝ) = (qR : PowerSeries ℝ) ∧
      (∀ n : ℕ, PowerSeries.coeff n F ∈ R) := by
  let q_sub : PowerSeries R := PowerSeries.mk fun n => ⟨qR.coeff n, hqR n⟩
  let P_sub : PowerSeries R :=
    ∏ j : Fin r, (1 - PowerSeries.C ⟨ws j, hws j⟩ * PowerSeries.X ^ (ks j))
  have hP0 : PowerSeries.constantCoeff P_sub = 1 := by
    dsimp [P_sub]
    rw [map_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    have hj : ks j ≠ 0 := by have := hks j; omega
    simp [hj]
  have hPunit : IsUnit P_sub := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hP0]
    exact isUnit_one
  rcases hPunit with ⟨u, hu⟩
  let F_sub : PowerSeries R := q_sub * (↑u⁻¹ : PowerSeries R)
  let ι : PowerSeries R →+* PowerSeries ℝ := PowerSeries.map R.subtype
  have hι_q : ι q_sub = (qR : PowerSeries ℝ) := by
    ext n; simp [ι, q_sub, PowerSeries.coeff_map, Polynomial.coeff_coe]
  have hι_P : ι P_sub = (cyclePoly ks ws : PowerSeries ℝ) := by
    change ι (∏ j : Fin r, (1 - PowerSeries.C ⟨ws j, hws j⟩ * PowerSeries.X ^ (ks j))) =
      Polynomial.coeToPowerSeries.ringHom
        (∏ j : Fin r, (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)))
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [ι, Polynomial.coeToPowerSeries.ringHom]
  refine ⟨ι F_sub, ?_, fun n => ?_⟩
  · rw [← hι_P, ← map_mul]
    have hmul : F_sub * P_sub = q_sub := by
      dsimp [F_sub]
      rw [← hu, mul_assoc, Units.inv_mul, mul_one]
    rw [hmul, hι_q]
  · simp [ι, PowerSeries.coeff_map]

/-- Secondary radius `\rho` is strictly positive whenever `k \ge 2`, `SatisfiesPerron \Lambda`,
and every `\lambda_j \ne 0`. -/
lemma secondaryRadius_pos {k : ℕ} (Λ : Fin k → ℂ) (hk : 2 ≤ k)
    (hnz : ∀ j : Fin k, Λ j ≠ 0) (hP : SatisfiesPerron Λ) :
    0 < secondaryRadius Λ := by
  rcases hP with ⟨i₀, lam₁, hlam₁_pos, hi₀, hdom⟩
  have hP_val : perronRoot Λ = lam₁ := dense_perronRoot_eq_of_perron hlam₁_pos hi₀ hdom
  have hex : ∃ j : Fin k, j ≠ i₀ := by
    by_cases h0 : i₀.val = 0
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have hv : (1 : ℕ) = i₀.val := congrArg Fin.val h
      omega
    · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
      have hv : (0 : ℕ) = i₀.val := congrArg Fin.val h
      omega
  rcases hex with ⟨j, hjne⟩
  have hj_lt : ‖Λ j‖ < perronRoot Λ := by rw [hP_val]; exact hdom j hjne
  have hbdd : BddAbove { x : ℝ | ∃ j : Fin k, ‖Λ j‖ < perronRoot Λ ∧ x = ‖Λ j‖ } := by
    refine ⟨perronRoot Λ, ?_⟩
    rintro x ⟨i, hi, rfl⟩
    exact hi.le
  calc (0 : ℝ) < ‖Λ j‖ := norm_pos_iff.mpr (hnz j)
    _ ≤ secondaryRadius Λ := le_csSup hbdd ⟨j, hj_lt, rfl⟩

private lemma cyclePoly_append {r M : ℕ} (ks : Fin r → ℕ) (ws : Fin r → ℝ)
    (d : ℕ) (w_new : Fin M → ℝ) :
    cyclePoly (Fin.append ks (fun _ : Fin M => d)) (Fin.append ws w_new) =
      cyclePoly ks ws * cyclePoly (fun _ : Fin M => d) w_new := by
  unfold cyclePoly
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp [Fin.append_left]
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp [Fin.append_right]

private lemma cyclePowerTrace_append {r M : ℕ} (ks : Fin r → ℕ) (ws : Fin r → ℝ)
    (d : ℕ) (w_new : Fin M → ℝ) (m : ℕ) :
    cyclePowerTrace (Fin.append ks (fun _ : Fin M => d)) (Fin.append ws w_new) m =
      cyclePowerTrace ks ws m + cyclePowerTrace (fun _ : Fin M => d) w_new m := by
  unfold cyclePowerTrace
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.append_left]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.append_right]

/-- Coefficients of `Q = \prod_{i=1}^M (1 - w_i t^d)` through degree `d`. -/
private lemma cyclePoly_const_deg_coeffs {M : ℕ} (d : ℕ) (hd : 1 ≤ d) (w : Fin M → ℝ) :
    let Q := cyclePoly (fun _ : Fin M => d) w
    Q.coeff 0 = 1 ∧
    (∀ m : ℕ, 1 ≤ m → m < d → Q.coeff m = 0) ∧
    Q.coeff d = -(∑ i : Fin M, w i) := by
  have hgen : ∀ (s : Finset (Fin M)),
      (∏ i ∈ s, (1 - Polynomial.C (w i) * Polynomial.X ^ d)).coeff 0 = 1 ∧
      (∀ m : ℕ, 1 ≤ m → m < d →
        (∏ i ∈ s, (1 - Polynomial.C (w i) * Polynomial.X ^ d)).coeff m = 0) ∧
      (∏ i ∈ s, (1 - Polynomial.C (w i) * Polynomial.X ^ d)).coeff d =
        -(∑ i ∈ s, w i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simp, fun m hm1 _ => by simp [Polynomial.coeff_one, Nat.ne_of_gt hm1],
        by simp [Polynomial.coeff_one, Nat.ne_of_gt hd]⟩
    | insert a s ha ih =>
      rcases ih with ⟨ih0, ih_mid, ih_d⟩
      set P_s := ∏ i ∈ s, (1 - Polynomial.C (w i) * Polynomial.X ^ d)
      have hmul_c : ∀ m : ℕ, ((1 - Polynomial.C (w a) * Polynomial.X ^ d) * P_s).coeff m =
          P_s.coeff m - w a * (if d ≤ m then P_s.coeff (m - d) else 0) := by
        intro m
        rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow_mul']
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      refine ⟨?_, ?_, ?_⟩
      · rw [hmul_c 0]
        have : ¬ d ≤ 0 := by omega
        simp [this, ih0]
      · intro m hm1 hmd
        rw [hmul_c m]
        have : ¬ d ≤ m := by omega
        simp [this, ih_mid m hm1 hmd]
      · rw [hmul_c d]
        simp only [le_refl, ite_true, Nat.sub_self, ih0, ih_d]
        ring
  simpa [cyclePoly] using hgen Finset.univ

/-- Dividing `F = 1 - ad t^d + O(t^{d+1})` by `Q = 1 - ad t^d + O(t^{2d})` kills degrees `1..d`. -/
private lemma quotient_vanishes_through_d (d : ℕ) (hd : 1 ≤ d) (ad : ℝ)
    (F F' : PowerSeries ℝ) (Q : Polynomial ℝ)
    (hrel : F' * (Q : PowerSeries ℝ) = F)
    (hF0 : PowerSeries.coeff 0 F = 1)
    (hFvan : ∀ m : ℕ, 1 ≤ m → m < d → PowerSeries.coeff m F = 0)
    (hFd : PowerSeries.coeff d F = -ad)
    (hQ0 : Q.coeff 0 = 1)
    (hQvan : ∀ m : ℕ, 1 ≤ m → m < d → Q.coeff m = 0)
    (hQd : Q.coeff d = -ad) :
    PowerSeries.coeff 0 F' = 1 ∧
    ∀ m : ℕ, 1 ≤ m → m ≤ d → PowerSeries.coeff m F' = 0 := by
  have hF'0 : PowerSeries.coeff 0 F' = 1 := by
    have h := congrArg (PowerSeries.coeff 0) hrel
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h
    simp only [Polynomial.coeff_coe, hQ0, mul_one] at h
    rw [h, hF0]
  refine ⟨hF'0, ?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
    intro hm1 hmd
    have h := congrArg (PowerSeries.coeff m) hrel
    rw [PowerSeries.coeff_mul] at h
    have hsum : ∑ p ∈ Finset.antidiagonal m,
        PowerSeries.coeff p.1 F' * PowerSeries.coeff p.2 (Q : PowerSeries ℝ) =
        PowerSeries.coeff m F' + if m = d then -ad else 0 := by
      rw [← Finset.sum_subset (s₁ := {(m, 0), (0, m)})]
      · have hne_pair : (m, 0) ≠ (0, m) := by
          intro heq; have := congrArg Prod.fst heq; omega
        rw [Finset.sum_pair hne_pair]
        simp only [Polynomial.coeff_coe, hQ0, mul_one, hF'0, one_mul]
        by_cases hmeq : m = d
        · subst hmeq; simp [hQd]
        · simp [hmeq, hQvan m hm1 (by omega)]
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> rw [Finset.mem_antidiagonal] <;> omega
      · intro p hp hpnot
        rw [Finset.mem_antidiagonal] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpnot
        have hp1_pos : 1 ≤ p.1 := by
          by_contra h0; push Not at h0
          exact hpnot.2 (Prod.ext (by omega) (by omega))
        have hp1_lt : p.1 < m := by
          by_contra hge; push Not at hge
          exact hpnot.1 (Prod.ext (by omega) (by omega))
        rw [ihm p.1 hp1_lt hp1_pos (by omega), zero_mul]
    rw [hsum] at h
    by_cases hmeq : m = d
    · subst hmeq
      simp only [ite_true] at h
      linarith [h, hFd]
    · simp only [hmeq, ite_false, add_zero] at h
      rw [h, hFvan m hm1 (by omega)]

/-- Trace upper bound for a degree-`d` split `Q = \prod_{i=1}^M (1 - w_i t^d)`. -/
private lemma split_trace_bound {M : ℕ} (d : ℕ) (w : Fin M → ℝ) (ad sd ε : ℝ)
    (hε_nonneg : 0 ≤ ε)
    (hw_pos : ∀ i, 0 < w i) (hw_lt : ∀ i, w i ≤ ε) (hw_sum : ∑ i, w i = ad)
    (hdad : (d : ℝ) * ad ≤ sd) (m : ℕ) (hdvd : d ∣ m) (hℓ2 : 2 ≤ m / d) :
    cyclePowerTrace (fun _ : Fin M => d) w m ≤ sd * ε ^ (m / d - 1) := by
  unfold cyclePowerTrace
  simp only [hdvd, ite_true]
  have h1 : ∀ i : Fin M, (d : ℝ) * (w i) ^ (m / d) ≤ (d : ℝ) * w i * ε ^ (m / d - 1) := by
    intro i
    have hpow_eq : (w i) ^ (m / d) = w i * (w i) ^ (m / d - 1) := by
      have hsub : m / d - 1 + 1 = m / d := Nat.sub_add_cancel (by omega)
      conv_lhs => rw [← hsub, pow_succ']
    rw [hpow_eq, ← mul_assoc]
    have hpow_le : (w i) ^ (m / d - 1) ≤ ε ^ (m / d - 1) :=
      pow_le_pow_left₀ (hw_pos i).le (hw_lt i) _
    have hdw : 0 ≤ (d : ℝ) * w i := mul_nonneg (Nat.cast_nonneg d) (hw_pos i).le
    exact mul_le_mul_of_nonneg_left hpow_le hdw
  have hsum_le : ∑ i : Fin M, (d : ℝ) * (w i) ^ (m / d) ≤ (d : ℝ) * ad * ε ^ (m / d - 1) := by
    calc ∑ i : Fin M, (d : ℝ) * (w i) ^ (m / d)
        ≤ ∑ i : Fin M, (d : ℝ) * w i * ε ^ (m / d - 1) := Finset.sum_le_sum fun i _ => h1 i
      _ = (d : ℝ) * (∑ i : Fin M, w i) * ε ^ (m / d - 1) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = (d : ℝ) * ad * ε ^ (m / d - 1) := by rw [hw_sum]
  exact le_trans hsum_le (mul_le_mul_of_nonneg_right hdad (pow_nonneg hε_nonneg _))

/-- Tail bound algebra for step `d = n + 1` at `m \ge N + 1`. -/
private lemma tail_step_bound (N d m : ℕ) (ρ sd ε : ℝ)
    (hN : 1 ≤ N) (hd1 : 1 ≤ d) (hdN : d ≤ N) (hmN : N + 1 ≤ m) (hdvd : d ∣ m)
    (hρ_pos : 0 < ρ) (hsd_pos : 0 < sd) (hε_pos : 0 < ε)
    (hε_rho : ε ≤ (ρ / 2) ^ d) (hε_tail : ε ≤ ρ ^ (2 * d) / (4 * (N : ℝ) * sd + 1)) :
    sd * ε ^ (m / d - 1) ≤ ρ ^ m / (4 * (N : ℝ)) := by
  have hℓ2 : 2 ≤ m / d := by
    rcases hdvd with ⟨q, rfl⟩
    have : 2 ≤ q := by
      by_contra hlt; push Not at hlt
      have : d * q ≤ d := by nlinarith
      omega
    rw [Nat.mul_div_right _ (by omega)]; exact this
  have hsplit : ε ^ (m / d - 1) = ε * ε ^ (m / d - 2) := by
    have : m / d - 2 + 1 = m / d - 1 := by omega
    conv_lhs => rw [← this, pow_succ']
  have hpow2 : ε ^ (m / d - 2) ≤ (ρ / 2) ^ (m - 2 * d) := by
    have hle := pow_le_pow_left₀ hε_pos.le hε_rho (m / d - 2)
    rw [← pow_mul] at hle
    have hexp : d * (m / d - 2) = m - 2 * d := by
      rcases hdvd with ⟨q, rfl⟩
      rw [Nat.mul_div_right _ (by omega), Nat.mul_sub_left_distrib, mul_comm 2 d]
    rwa [hexp] at hle
  have hpow_le_rho : (ρ / 2) ^ (m - 2 * d) ≤ ρ ^ (m - 2 * d) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h2d_le_m : 2 * d ≤ m := by
    rcases hdvd with ⟨q, rfl⟩
    have : 2 ≤ q := by
      by_contra hlt; push Not at hlt
      have : d * q ≤ d := by nlinarith
      omega
    nlinarith
  have hrho_split : ρ ^ (2 * d) * ρ ^ (m - 2 * d) = ρ ^ m := by
    rw [← pow_add, Nat.add_sub_of_le h2d_le_m]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hfrac : sd * (ρ ^ (2 * d) / (4 * (N : ℝ) * sd + 1)) ≤ ρ ^ (2 * d) / (4 * (N : ℝ)) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hpos2d : 0 < ρ ^ (2 * d) := by positivity
    nlinarith
  calc sd * ε ^ (m / d - 1)
      = (sd * ε) * ε ^ (m / d - 2) := by rw [hsplit]; ring
    _ ≤ (sd * (ρ ^ (2 * d) / (4 * (N : ℝ) * sd + 1))) * ρ ^ (m - 2 * d) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hε_tail hsd_pos.le
        · exact le_trans hpow2 hpow_le_rho
        · positivity
        · positivity
    _ ≤ (ρ ^ (2 * d) / (4 * (N : ℝ))) * ρ ^ (m - 2 * d) :=
        mul_le_mul_of_nonneg_right hfrac (by positivity)
    _ = ρ ^ m / (4 * (N : ℝ)) := by
        rw [div_mul_eq_mul_div, hrho_split]

/-- Lemma 2.2 (Exact division-free `R_+`-cycle peeling with exponential tail control). -/
theorem lemma_2_2_cycle_peeling_proved (R : Subring ℝ) (hR : R ≠ ⊥)
    {k : ℕ} (Λ : Fin k → ℂ) (hk : 2 ≤ k) (hBH : SatisfiesBH R Λ)
    (qR : Polynomial ℝ) (hq : qR.map Complex.ofRealHom = qPoly Λ)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ (r : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ) (F₀ : PowerSeries ℝ),
      (∀ j : Fin r, 1 ≤ ks j ∧ ks j ≤ N ∧ 0 < (powerTrace Λ (ks j)).re) ∧
      (∀ j : Fin r, RPos R (ws j) ∧ ws j ≤ (secondaryRadius Λ / 2) ^ (ks j)) ∧
      F₀ * (cyclePoly ks ws : PowerSeries ℝ) = (qR : PowerSeries ℝ) ∧
      PowerSeries.coeff 0 F₀ = 1 ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ N → PowerSeries.coeff n F₀ = 0) ∧
      (∀ n : ℕ, PowerSeries.coeff n F₀ ∈ R) ∧
      (∀ m : ℕ, N + 1 ≤ m →
        0 ≤ cyclePowerTrace ks ws m ∧
        cyclePowerTrace ks ws m ≤ (secondaryRadius Λ) ^ m / 4) := by
  rcases hBH with ⟨hnz, hP, hC, hTr⟩
  set ρ : ℝ := secondaryRadius Λ
  have hρ_pos : 0 < ρ := secondaryRadius_pos Λ hk hnz hP
  have hqR_mem : ∀ n : ℕ, qR.coeff n ∈ R := by
    intro n
    have hq_equiv := (section_1_coeffs_equiv_qPoly_proved R Λ).mp hC
    rcases hq_equiv.2 n with ⟨c, hcR, hc_eq⟩
    have h1 : (qR.coeff n : ℂ) = (c : ℂ) := by
      have := congrArg (fun P => P.coeff n) hq
      simpa [Polynomial.coeff_map, hc_eq] using this
    rw [Complex.ofReal_injective h1]
    exact hcR
  have hqR_0 : qR.coeff 0 = 1 := by
    have hq_equiv := (section_1_coeffs_equiv_qPoly_proved R Λ).mp hC
    have h1 : (qR.coeff 0 : ℂ) = (1 : ℂ) := by
      have := congrArg (fun P => P.coeff 0) hq
      simpa [Polynomial.coeff_map, hq_equiv.1] using this
    exact Complex.ofReal_injective h1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hTr_real : ∀ m : ℕ, 1 ≤ m → ∃ s : ℝ, 0 ≤ s ∧ powerTrace Λ m = (s : ℂ) := hTr.1
  have hTr_nonneg : ∀ m : ℕ, 1 ≤ m → 0 ≤ (powerTrace Λ m).re := by
    intro m hm
    rcases hTr_real m hm with ⟨s, hs0, hseq⟩
    rw [hseq]; simpa using hs0
  have hTr_dvd : ∀ d m : ℕ, 1 ≤ d → d ∣ m → 1 ≤ m →
      0 < (powerTrace Λ d).re → 0 < (powerTrace Λ m).re := by
    intro d m hd hdvd hm hpos
    rcases hdvd with ⟨q, rfl⟩
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp at hm
      · exact hq
    rcases hTr_real d hd with ⟨s, _, hseq⟩
    have hs_pos : 0 < s := by rw [hseq] at hpos; simpa using hpos
    rcases hTr.2 d q hd hq1 ⟨s, hs_pos, hseq⟩ with ⟨s', hs'_pos, hs'_eq⟩
    rw [hs'_eq]; simpa using hs'_pos
  have h_ind : ∀ n : ℕ, n ≤ N →
      ∃ (r : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ) (F : PowerSeries ℝ),
        (∀ j : Fin r, 1 ≤ ks j ∧ ks j ≤ n ∧ 0 < (powerTrace Λ (ks j)).re) ∧
        (∀ j : Fin r, RPos R (ws j) ∧ ws j ≤ (ρ / 2) ^ (ks j)) ∧
        F * (cyclePoly ks ws : PowerSeries ℝ) = (qR : PowerSeries ℝ) ∧
        PowerSeries.coeff 0 F = 1 ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ n → PowerSeries.coeff m F = 0) ∧
        (∀ m : ℕ, PowerSeries.coeff m F ∈ R) ∧
        (∀ m : ℕ, n < m → m ≤ N → 0 < (powerTrace Λ m).re →
          cyclePowerTrace ks ws m ≤ (n : ℝ) * (powerTrace Λ m).re / (2 * (N : ℝ))) ∧
        (∀ m : ℕ, N + 1 ≤ m →
          cyclePowerTrace ks ws m ≤ (n : ℝ) * ρ ^ m / (4 * (N : ℝ))) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨0, Fin.elim0, Fin.elim0, (qR : PowerSeries ℝ),
        fun j => Fin.elim0 j, fun j => Fin.elim0 j,
        by simp [cyclePoly], by simp [Polynomial.coeff_coe, hqR_0],
        fun m hm1 hm0 => by omega,
        fun m => by simp [Polynomial.coeff_coe, hqR_mem],
        fun m _ _ _ => by simp [cyclePowerTrace],
        fun m _ => by simp [cyclePowerTrace]⟩
    | succ n ih =>
      intro hn_le
      rcases ih (by omega) with
        ⟨r, ks, ws, F, hks, hws, hF_mul, hF_0, hF_van, hF_R, h_mid, h_tail⟩
      set d : ℕ := n + 1
      have hd1 : 1 ≤ d := by omega
      have hdN : d ≤ N := hn_le
      have hks_pos : ∀ j : Fin r, 1 ≤ ks j := fun j => (hks j).1
      have htr_d_real : ∃ s : ℝ, powerTrace Λ d = (s : ℂ) := by
        rcases hTr_real d hd1 with ⟨s, _, hs⟩; exact ⟨s, hs⟩
      have hlead := peeling_leading_coeff Λ qR hq ks ws hks_pos F hF_mul hF_0 d hd1
        (fun m hm1 hmlt => hF_van m hm1 (by omega)) htr_d_real
      set sd : ℝ := (powerTrace Λ d).re
      have hsd_nonneg : 0 ≤ sd := hTr_nonneg d hd1
      by_cases hsd0 : sd = 0
      · have htr_P_d : cyclePowerTrace ks ws d = 0 := by
          unfold cyclePowerTrace
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hdvd
          · exfalso
            have hpos := hTr_dvd (ks j) d (hks j).1 hdvd hd1 (hks j).2.2
            linarith
          · rfl
        have hFd0 : PowerSeries.coeff d F = 0 := by
          have hd_ne : (d : ℝ) ≠ 0 := by positivity
          have h1 : (d : ℝ) * PowerSeries.coeff d F = 0 := by linarith [hlead, htr_P_d, hsd0]
          exact (mul_eq_zero.mp h1).resolve_left hd_ne
        refine ⟨r, ks, ws, F,
          fun j => ⟨(hks j).1, by have := (hks j).2.1; omega, (hks j).2.2⟩,
          hws, hF_mul, hF_0, ?_, hF_R, ?_, ?_⟩
        · intro m hm1 hmd
          by_cases hmeq : m = d
          · subst hmeq; exact hFd0
          · exact hF_van m hm1 (by omega)
        · intro m hdm hmN hmpos
          refine le_trans (h_mid m (by omega) hmN hmpos) ?_
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hmpos.le
        · intro m hmN
          refine le_trans (h_tail m hmN) ?_
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) (by positivity)
      · have hsd_pos : 0 < sd := lt_of_le_of_ne hsd_nonneg (Ne.symm hsd0)
        set ad : ℝ := -PowerSeries.coeff d F
        have had_R : ad ∈ R := R.neg_mem (hF_R d)
        have htr_P_d_nonneg : 0 ≤ cyclePowerTrace ks ws d := by
          unfold cyclePowerTrace
          refine Finset.sum_nonneg fun j _ => ?_
          split_ifs
          · have h1 := (hws j).1.2; positivity
          · exact le_rfl
        have htr_P_d_lt : cyclePowerTrace ks ws d < sd / 2 := by
          have hle := h_mid d (by omega) hdN hsd_pos
          have hn_lt_N : (n : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : n < N)
          calc cyclePowerTrace ks ws d
              ≤ (n : ℝ) * sd / (2 * (N : ℝ)) := hle
            _ < (N : ℝ) * sd / (2 * (N : ℝ)) :=
                div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hn_lt_N hsd_pos) (by positivity)
            _ = sd / 2 := by field_simp
        have hdad : (d : ℝ) * ad = sd - cyclePowerTrace ks ws d := by
          dsimp [ad]; linarith [hlead]
        have had_pos : 0 < ad := by
          have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
          have : 0 < (d : ℝ) * ad := by linarith [hdad, htr_P_d_lt, hsd_pos]
          exact (mul_pos_iff_of_pos_left hd_pos).mp this
        have hdad_le_sd : (d : ℝ) * ad ≤ sd := by linarith [hdad, htr_P_d_nonneg]
        let S_mult : Finset ℕ := (Finset.Icc (d + 1) N).filter (fun m => d ∣ m ∧ 0 < (powerTrace Λ m).re)
        have h_exists_η : ∃ η : ℝ, 0 < η ∧ ∀ m ∈ S_mult, η ≤ (powerTrace Λ m).re / (2 * (N : ℝ)) := by
          by_cases hne : S_mult.Nonempty
          · refine ⟨S_mult.inf' hne (fun m => (powerTrace Λ m).re / (2 * (N : ℝ))), ?_, ?_⟩
            · rw [Finset.lt_inf'_iff]
              intro m hm
              have hm_pos : 0 < (powerTrace Λ m).re := (Finset.mem_filter.mp hm).2.2
              positivity
            · intro m hm; exact Finset.inf'_le _ hm
          · refine ⟨1, by norm_num, fun m hm => absurd ⟨m, hm⟩ hne⟩
        rcases h_exists_η with ⟨η, hη_pos, hη_le⟩
        set ε : ℝ := min (min (1 / 2) ((ρ / 2) ^ d))
            (min (ρ ^ (2 * d) / (4 * (N : ℝ) * sd + 1)) (η / sd))
        have hε_pos : 0 < ε := by
          dsimp [ε]
          exact lt_min (lt_min (by norm_num) (by positivity))
            (lt_min (by positivity) (by positivity))
        have hε_half : ε ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hε_rho : ε ≤ (ρ / 2) ^ d := le_trans (min_le_left _ _) (min_le_right _ _)
        have hε_tail : ε ≤ ρ ^ (2 * d) / (4 * (N : ℝ) * sd + 1) :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        have hε_eta : ε ≤ η / sd := le_trans (min_le_right _ _) (min_le_right _ _)
        set M : ℕ := max 2 (Nat.floor (2 * ad / ε) + 1)
        have hM2 : 2 ≤ M := le_max_left _ _
        have hM_bound : 2 * ad / (M : ℝ) < ε := by
          have hM_gt : 2 * ad / ε < (M : ℝ) := by
            have h1 : 2 * ad / ε < ((Nat.floor (2 * ad / ε) + 1 : ℕ) : ℝ) := by
              push_cast; exact Nat.lt_floor_add_one (2 * ad / ε)
            have h2 : ((Nat.floor (2 * ad / ε) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
              exact_mod_cast le_max_right 2 (Nat.floor (2 * ad / ε) + 1)
            exact lt_of_lt_of_le h1 h2
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))]
          have h3 := (div_lt_iff₀ hε_pos).mp hM_gt
          linarith [h3]
        rcases split_in_RPos R hR ad ⟨had_R, had_pos⟩ M hM2 ε hM_bound with
          ⟨w_new, hw_new, hw_sum⟩
        let ks' : Fin (r + M) → ℕ := Fin.append ks (fun _ : Fin M => d)
        let ws' : Fin (r + M) → ℝ := Fin.append ws w_new
        have hks' : ∀ j : Fin (r + M), 1 ≤ ks' j ∧ ks' j ≤ d ∧ 0 < (powerTrace Λ (ks' j)).re := by
          intro j
          refine Fin.addCases (fun i => ?_) (fun i => ?_) j
          · simp only [ks', Fin.append_left]
            exact ⟨(hks i).1, by have := (hks i).2.1; omega, (hks i).2.2⟩
          · simp only [ks', Fin.append_right]
            exact ⟨hd1, le_rfl, hsd_pos⟩
        have hws' : ∀ j : Fin (r + M), RPos R (ws' j) ∧ ws' j ≤ (ρ / 2) ^ (ks' j) := by
          intro j
          refine Fin.addCases (fun i => ?_) (fun i => ?_) j
          · simp only [ks', ws', Fin.append_left]; exact hws i
          · simp only [ks', ws', Fin.append_right]
            exact ⟨(hw_new i).1, le_trans (hw_new i).2.le hε_rho⟩
        rcases exists_quotient_in_subring R qR hqR_mem ks' ws'
            (fun j => (hks' j).1) (fun j => (hws' j).1.1) with
          ⟨F', hF'_mul, hF'_R⟩
        set Q_new : Polynomial ℝ := cyclePoly (fun _ : Fin M => d) w_new
        have hP'_eq : cyclePoly ks' ws' = cyclePoly ks ws * Q_new :=
          cyclePoly_append ks ws d w_new
        have hF'_rel : F' * (Q_new : PowerSeries ℝ) = F := by
          have hP_unit : IsUnit (cyclePoly ks ws : PowerSeries ℝ) := by
            rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
              Polynomial.coeff_coe, cyclePoly_coeff_zero ks ws hks_pos]
            exact isUnit_one
          rcases hP_unit with ⟨u, hu⟩
          have h1 : (F' * (Q_new : PowerSeries ℝ)) * (cyclePoly ks ws : PowerSeries ℝ) =
              F * (cyclePoly ks ws : PowerSeries ℝ) := by
            calc (F' * (Q_new : PowerSeries ℝ)) * (cyclePoly ks ws : PowerSeries ℝ)
                = F' * ((cyclePoly ks ws * Q_new : Polynomial ℝ) : PowerSeries ℝ) := by
                    simp only [Polynomial.coe_mul]; ring
              _ = F' * (cyclePoly ks' ws' : PowerSeries ℝ) := by rw [hP'_eq]
              _ = (qR : PowerSeries ℝ) := hF'_mul
              _ = F * (cyclePoly ks ws : PowerSeries ℝ) := hF_mul.symm
          have h2 : ((F' * (Q_new : PowerSeries ℝ)) * (cyclePoly ks ws : PowerSeries ℝ)) *
              (↑u⁻¹ : PowerSeries ℝ) =
              (F * (cyclePoly ks ws : PowerSeries ℝ)) * (↑u⁻¹ : PowerSeries ℝ) :=
            congrArg (fun G => G * (↑u⁻¹ : PowerSeries ℝ)) h1
          simp only [← hu, mul_assoc, Units.mul_inv, mul_one] at h2
          exact h2
        have hQ_c := cyclePoly_const_deg_coeffs d hd1 w_new
        rw [hw_sum] at hQ_c
        have hF'_van_pair := quotient_vanishes_through_d d hd1 ad F F' Q_new hF'_rel hF_0
          (fun m hm1 hmlt => hF_van m hm1 (by omega)) (by dsimp [ad]; ring)
          hQ_c.1 hQ_c.2.1 hQ_c.2.2
        refine ⟨r + M, ks', ws', F', hks', hws', hF'_mul, hF'_van_pair.1, hF'_van_pair.2, hF'_R, ?_, ?_⟩
        · intro m hdm hmN hmpos
          rw [cyclePowerTrace_append]
          have hold := h_mid m (by omega) hmN hmpos
          have hadd : cyclePowerTrace (fun _ : Fin M => d) w_new m ≤
              (powerTrace Λ m).re / (2 * (N : ℝ)) := by
            by_cases hdvd : d ∣ m
            · have hℓ2 : 2 ≤ m / d := by
                rcases hdvd with ⟨q, rfl⟩
                have : 2 ≤ q := by nlinarith
                rw [Nat.mul_div_right _ (by omega)]; exact this
              have h1 := split_trace_bound d w_new ad sd ε hε_pos.le (fun i => (hw_new i).1.2)
                (fun i => (hw_new i).2.le) hw_sum hdad_le_sd m hdvd hℓ2
              have hε_pow : ε ^ (m / d - 1) ≤ ε := by
                have hε1 : ε ≤ 1 := le_trans hε_half (by norm_num)
                calc ε ^ (m / d - 1) ≤ ε ^ 1 := pow_le_pow_of_le_one hε_pos.le hε1 (by omega)
                  _ = ε := pow_one ε
              have hm_mem : m ∈ S_mult := by
                simp only [S_mult, Finset.mem_filter, Finset.mem_Icc]
                exact ⟨⟨by omega, hmN⟩, hdvd, hmpos⟩
              calc cyclePowerTrace (fun _ : Fin M => d) w_new m
                  ≤ sd * ε ^ (m / d - 1) := h1
                _ ≤ sd * ε := mul_le_mul_of_nonneg_left hε_pow hsd_pos.le
                _ ≤ sd * (η / sd) := mul_le_mul_of_nonneg_left hε_eta hsd_pos.le
                _ = η := by field_simp
                _ ≤ (powerTrace Λ m).re / (2 * (N : ℝ)) := hη_le m hm_mem
            · have hzero : cyclePowerTrace (fun _ : Fin M => d) w_new m = 0 := by
                unfold cyclePowerTrace; simp [hdvd]
              rw [hzero]; positivity
          have hcomb : (n : ℝ) * (powerTrace Λ m).re / (2 * (N : ℝ)) +
              (powerTrace Λ m).re / (2 * (N : ℝ)) =
              ((n + 1 : ℕ) : ℝ) * (powerTrace Λ m).re / (2 * (N : ℝ)) := by
            push_cast; ring
          exact le_trans (add_le_add hold hadd) hcomb.le
        · intro m hmN
          rw [cyclePowerTrace_append]
          have hold := h_tail m hmN
          have hadd : cyclePowerTrace (fun _ : Fin M => d) w_new m ≤ ρ ^ m / (4 * (N : ℝ)) := by
            by_cases hdvd : d ∣ m
            · have hℓ2 : 2 ≤ m / d := by
                rcases hdvd with ⟨q, rfl⟩
                have : 2 ≤ q := by
                  by_contra hlt; push Not at hlt
                  have : d * q ≤ d := by nlinarith
                  omega
                rw [Nat.mul_div_right _ (by omega)]; exact this
              have h1 := split_trace_bound d w_new ad sd ε hε_pos.le (fun i => (hw_new i).1.2)
                (fun i => (hw_new i).2.le) hw_sum hdad_le_sd m hdvd hℓ2
              exact le_trans h1 (tail_step_bound N d m ρ sd ε hN hd1 hdN hmN hdvd
                hρ_pos hsd_pos hε_pos hε_rho hε_tail)
            · have hzero : cyclePowerTrace (fun _ : Fin M => d) w_new m = 0 := by
                unfold cyclePowerTrace; simp [hdvd]
              rw [hzero]; positivity
          have hcomb : (n : ℝ) * ρ ^ m / (4 * (N : ℝ)) + ρ ^ m / (4 * (N : ℝ)) =
              ((n + 1 : ℕ) : ℝ) * ρ ^ m / (4 * (N : ℝ)) := by
            push_cast; ring
          exact le_trans (add_le_add hold hadd) hcomb.le
  rcases h_ind N le_rfl with ⟨r, ks, ws, F₀, hks, hws, hF₀_mul, hF₀_0, hF₀_van, hF₀_R, _, h_tail⟩
  refine ⟨r, ks, ws, F₀, hks, hws, hF₀_mul, hF₀_0, hF₀_van, hF₀_R, fun m hm => ⟨?_, ?_⟩⟩
  · unfold cyclePowerTrace
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · have h1 := (hws j).1.2; positivity
    · exact le_rfl
  · have h1 := h_tail m hm
    have h2 : (N : ℝ) * ρ ^ m / (4 * (N : ℝ)) = ρ ^ m / 4 := by field_simp
    linarith [h1, h2]

end BoyleHandelmanGSC.Companion
