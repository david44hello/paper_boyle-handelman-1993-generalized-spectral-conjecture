/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
public import BoyleHandelmanGSC.Defs.Construction
public import BoyleHandelmanGSC.Proofs.InductivePeeling
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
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
# Main Assembly of Lemma A.1 (`C04` — Inductive Peeling for Theorem 2 Step 3)

Uses the determinant identity `det_derogIB_eq`, pure-algebra uniform `O(η^M)` modular-inverse
remainder bound `poly_mod_inv_X_pow_bound`, CRT norm bound `crt_mod_norm_bound`, Bézout descent
`bezout_div_exists_unique` / `bezout_div_norm_bound`, and Poincaré positive remainder
`poincare_pos_remainder` from `BoyleHandelmanGSC.Proofs.InductivePeeling`.
-/

/-- Helper: positive-coefficient polynomial evaluated at `t > 0` is strictly positive. -/
private lemma eval_pos_of_pos_coeffs (P : Polynomial ℝ)
    (hP : ∀ j : ℕ, j ≤ P.natDegree → 0 < P.coeff j) (t : ℝ) (ht : 0 < t) :
    0 < P.eval t := by
  rw [Polynomial.eval_eq_sum_range]
  have h0 : 0 < P.coeff 0 * t ^ 0 := by simpa using hP 0 (Nat.zero_le _)
  exact lt_of_lt_of_le h0 (Finset.single_le_sum (f := fun j => P.coeff j * t ^ j)
    (fun j hj => mul_nonneg (hP j (by rw [Finset.mem_range] at hj; omega)).le (pow_nonneg ht.le _))
    (Finset.mem_range.mpr (Nat.succ_pos _)))

/-- Helper: product of two polynomials with strictly positive coefficients on `[0, natDegree]`
has `natDegree = deg P + deg Q` and strictly positive coefficients on `[0, deg P + deg Q]`. -/
private lemma mul_pos_coeffs_real {P Q : Polynomial ℝ}
    (hP : ∀ j : ℕ, j ≤ P.natDegree → 0 < P.coeff j)
    (hQ : ∀ j : ℕ, j ≤ Q.natDegree → 0 < Q.coeff j) :
    (P * Q).natDegree = P.natDegree + Q.natDegree ∧
    ∀ j : ℕ, j ≤ P.natDegree + Q.natDegree → 0 < (P * Q).coeff j := by
  have hPne : P ≠ 0 := fun h => by have := hP 0 (Nat.zero_le _); simp [h] at this
  have hQne : Q ≠ 0 := fun h => by have := hQ 0 (Nat.zero_le _); simp [h] at this
  refine ⟨Polynomial.natDegree_mul hPne hQne, fun j hj => ?_⟩
  rw [Polynomial.coeff_mul]
  let a : ℕ := min j P.natDegree
  have ha1 : a ≤ P.natDegree := min_le_right _ _
  have ha2 : j - a ≤ Q.natDegree := by dsimp only [a]; omega
  have hmem : (a, j - a) ∈ Finset.antidiagonal j := Finset.mem_antidiagonal.mpr (by dsimp only [a]; omega)
  have hpos : 0 < P.coeff a * Q.coeff (j - a) := mul_pos (hP a ha1) (hQ (j - a) ha2)
  have hnn : ∀ x ∈ Finset.antidiagonal j, 0 ≤ P.coeff x.1 * Q.coeff x.2 := by
    intro x _
    have h1 : 0 ≤ P.coeff x.1 := by
      by_cases hx : x.1 ≤ P.natDegree
      · exact (hP x.1 hx).le
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have h2 : 0 ≤ Q.coeff x.2 := by
      by_cases hx : x.2 ≤ Q.natDegree
      · exact (hQ x.2 hx).le
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact mul_nonneg h1 h2
  exact lt_of_lt_of_le hpos (Finset.single_le_sum hnn hmem)

/-- Helper: given `H ∈ ℝ[X]` with `H.coeff 0 ≠ 0` and every complex root `ζ` satisfying
`1 / r < ‖ζ‖` (`r > 0`), there exists `η ∈ (0, r)` such that every complex root `ζ` satisfies
`1 / η < ‖ζ‖`. -/
private lemma exists_gap_radius (H : Polynomial ℝ) (r : ℝ) (hr : 0 < r)
    (hH0 : H.coeff 0 ≠ 0)
    (hroots : ∀ ζ : ℂ, (H.map Complex.ofRealHom).eval ζ = 0 → 1 / r < ‖ζ‖) :
    ∃ η : ℝ, 0 < η ∧ η < r ∧ ∀ ζ : ℂ, (H.map Complex.ofRealHom).eval ζ = 0 → 1 / η < ‖ζ‖ := by
  let Hc : Polynomial ℂ := H.map Complex.ofRealHom
  have hHc_ne : Hc ≠ 0 := fun h => hH0 (by
    have h0 := congrArg (fun p : Polynomial ℂ => p.coeff 0) h
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at h0
    exact Complex.ofReal_injective (by simpa using h0))
  let rs : Finset ℂ := Hc.roots.toFinset
  let m_max : ℝ := if hne : rs.Nonempty then rs.sup' hne (fun ζ => ‖ζ‖⁻¹) else 0
  have hm_nn : 0 ≤ m_max := by
    dsimp only [m_max]
    split_ifs with hne
    · rcases hne with ⟨ζ, hζ⟩
      exact le_trans (inv_nonneg.mpr (norm_nonneg ζ)) (Finset.le_sup' (f := fun z : ℂ => ‖z‖⁻¹) hζ)
    · exact le_rfl
  have hm_lt : m_max < r := by
    dsimp only [m_max]
    split_ifs with hne
    · rw [Finset.sup'_lt_iff]
      intro ζ hζ
      have hroot : Hc.eval ζ = 0 := (Polynomial.mem_roots hHc_ne).mp (Multiset.mem_toFinset.mp hζ)
      have hgt : 1 / r < ‖ζ‖ := hroots ζ hroot
      have hζ_pos : 0 < ‖ζ‖ := lt_trans (one_div_pos.mpr hr) hgt
      rw [one_div] at hgt
      exact (inv_lt_comm₀ hr hζ_pos).mp hgt
    · exact hr
  let η : ℝ := (m_max + r) / 2
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  have hη_lt : η < r := by dsimp only [η]; linarith
  refine ⟨η, hη_pos, hη_lt, fun ζ hζ => ?_⟩
  have hmem : ζ ∈ rs := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hHc_ne).mpr hζ)
  have hne : rs.Nonempty := ⟨ζ, hmem⟩
  have hle : ‖ζ‖⁻¹ ≤ m_max := by
    dsimp only [m_max]; rw [dite_eq_left hne]
    exact Finset.le_sup' (f := fun z : ℂ => ‖z‖⁻¹) hmem
  have hζ_pos : 0 < ‖ζ‖ := lt_trans (one_div_pos.mpr hr) (hroots ζ hζ)
  have hlt : ‖ζ‖⁻¹ < η := by dsimp only [η]; linarith
  rw [one_div]
  exact (inv_lt_comm₀ hζ_pos hη_pos).mp hlt

/-- Helper: `IsCoprime` lifts along any ring homomorphism (in particular `algebraMap K ℝ`). -/
private lemma isCoprime_map_K2R {K : Subfield ℝ} {p q : Polynomial K} (h : IsCoprime p q) :
    IsCoprime (p.map (algebraMap K ℝ)) (q.map (algebraMap K ℝ)) := by
  rcases h with ⟨u, v, huv⟩
  refine ⟨u.map (algebraMap K ℝ), v.map (algebraMap K ℝ), ?_⟩
  have hmap := congrArg (Polynomial.map (algebraMap K ℝ)) huv
  simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] using hmap

/-- Helper: a linear factor `1 - C ρ * X` (`ρ > 0`) is coprime to any `P ∈ ℝ[X]` with `P.eval (1/ρ) ≠ 0`. -/
private lemma isCoprime_one_sub_C_X (ρ : ℝ) (hρ : 0 < ρ) (P : Polynomial ℝ)
    (hP : P.eval (1 / ρ) ≠ 0) :
    IsCoprime (1 - Polynomial.C ρ * Polynomial.X) P := by
  have hroot : (P - Polynomial.C (P.eval (1 / ρ))).eval (1 / ρ) = 0 := by simp
  rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨Q, hQ⟩
  have hlin : Polynomial.X - Polynomial.C (1 / ρ) =
      Polynomial.C (-ρ⁻¹) * (1 - Polynomial.C ρ * Polynomial.X) := by
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul, inv_mul_cancel₀ hρ.ne']
    simp only [map_neg, map_one, one_div]; ring
  refine ⟨Polynomial.C (P.eval (1 / ρ))⁻¹ * (Polynomial.C (-ρ⁻¹) * Q) * (-1),
    Polynomial.C (P.eval (1 / ρ))⁻¹, ?_⟩
  have h1 : P - Polynomial.C (P.eval (1 / ρ)) = (1 - Polynomial.C ρ * Polynomial.X) * (Polynomial.C (-ρ⁻¹) * Q) := by
    rw [hQ, hlin]; ring
  have hinv : Polynomial.C (P.eval (1 / ρ))⁻¹ * Polynomial.C (P.eval (1 / ρ)) = (1 : Polynomial ℝ) := by
    rw [← map_mul, inv_mul_cancel₀ hP, map_one]
  linear_combination Polynomial.C (P.eval (1 / ρ))⁻¹ * h1 + hinv

/-- Helper: `Polynomial.X` is coprime to any `P ∈ ℝ[X]` with `P.coeff 0 ≠ 0`. -/
private lemma isCoprime_X_of_coeff_zero_ne_zero {F : Type*} [Field F] (P : Polynomial F)
    (hP0 : P.coeff 0 ≠ 0) :
    IsCoprime (Polynomial.X : Polynomial F) P := by
  have hdiv : P = Polynomial.C (P.coeff 0) + Polynomial.X * P.divX := by
    ext n; cases n with
    | zero => simp
    | succ k => simp [Polynomial.coeff_X_mul]
  refine ⟨-(Polynomial.C (P.coeff 0)⁻¹ * P.divX), Polynomial.C (P.coeff 0)⁻¹, ?_⟩
  have hinv : Polynomial.C (P.coeff 0)⁻¹ * Polynomial.C (P.coeff 0) = (1 : Polynomial F) := by
    rw [← map_mul, inv_mul_cancel₀ hP0, map_one]
  linear_combination Polynomial.C (P.coeff 0)⁻¹ * hdiv + hinv

/-- Helper: if `H ∣ (X^M * U * Q + B)` and `IsCoprime U H`, there is a fixed `B'` (independent of `M, Q`)
with `H ∣ (X^M * Q - B')`. -/
private lemma cancel_unit_mod_H {H U : Polynomial ℝ} (hcop : IsCoprime U H) (B : Polynomial ℝ) :
    ∃ B' : Polynomial ℝ, ∀ (M : ℕ) (Q : Polynomial ℝ),
      H ∣ (Polynomial.X ^ M * U * Q + B) → H ∣ (Polynomial.X ^ M * Q - B') := by
  rcases hcop with ⟨u, v, huv⟩
  refine ⟨-(u * B), fun M Q hdiv => ?_⟩
  have h1 : Polynomial.X ^ M * Q - (-(u * B)) =
      u * (Polynomial.X ^ M * U * Q + B) + (Polynomial.X ^ M * Q * v) * H := by
    linear_combination -(Polynomial.X ^ M * Q) * huv
  rw [h1]
  exact dvd_add (dvd_mul_of_dvd_right hdiv u) (dvd_mul_left H _)

/-- Helper: `coeff` of `PowerSeries` truncation `∑ n ∈ range L, C (coeff n F) * X^n`. -/
private lemma truncSeries_coeff {F : Type*} [Semiring F] (S : PowerSeries F) (L n : ℕ) :
    (∑ m ∈ Finset.range L, Polynomial.C (PowerSeries.coeff m S) * Polynomial.X ^ m).coeff n =
      if n < L then PowerSeries.coeff n S else 0 := by
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hn : n < L
  · rw [Finset.sum_eq_single n]
    · simp [hn]
    · intro b _ hbn; simp [Ne.symm hbn]
    · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
  · simp only [hn, ↓reduceIte]
    exact Finset.sum_eq_zero fun b hb => by
      have := Finset.mem_range.mp hb; simp [show n ≠ b by omega]

/-- Helper: `S - T_L = X^L * tail_L(S)` in `PowerSeries F`. -/
private lemma series_sub_trunc_eq_X_pow_mul_tail {F : Type*} [Ring F] (S : PowerSeries F) (L : ℕ) :
    S - ((∑ m ∈ Finset.range L, Polynomial.C (PowerSeries.coeff m S) * Polynomial.X ^ m : Polynomial F) : PowerSeries F) =
      PowerSeries.X ^ L * PowerSeries.mk (fun n => PowerSeries.coeff (L + n) S) := by
  ext n
  rw [map_sub, Polynomial.coeff_coe, truncSeries_coeff, PowerSeries.coeff_X_pow_mul']
  by_cases hn : L ≤ n
  · have hnot : ¬ (n < L) := by omega
    simp only [hnot, hn, ↓reduceIte, sub_zero, PowerSeries.coeff_mk, show L + (n - L) = n by omega]
  · have hlt : n < L := by omega
    simp only [hlt, hn, ↓reduceIte, sub_self]

/-- Helper: if `S * H = Num` (as power series) for polynomials `H, Num ∈ F[X]` with
`Num.natDegree < L + H.natDegree` (or `Num = 0`), then `tail_L(S) * H = P_tot` where `P_tot` is a
polynomial with `(H.natDegree = 0 ∧ P_tot = 0) ∨ P_tot.natDegree < H.natDegree` and
`X^L * P_tot = Num - T_L * H`. -/
private lemma tail_series_mul_eq_poly {F : Type*} [Field F]
    (H Num : Polynomial F) (S : PowerSeries F) (L : ℕ)
    (hSH : S * (H : PowerSeries F) = (Num : PowerSeries F))
    (hdeg : Num = 0 ∨ Num.natDegree < L + H.natDegree) :
    let T_L : Polynomial F := ∑ m ∈ Finset.range L, Polynomial.C (PowerSeries.coeff m S) * Polynomial.X ^ m
    ∃ P_tot : Polynomial F,
      ((H.natDegree = 0 ∧ P_tot = 0) ∨ P_tot.natDegree < H.natDegree) ∧
      Polynomial.X ^ L * P_tot = Num - T_L * H ∧
      PowerSeries.mk (fun n => PowerSeries.coeff (L + n) S) * (H : PowerSeries F) = (P_tot : PowerSeries F) := by
  dsimp only
  let T_L : Polynomial F := ∑ m ∈ Finset.range L, Polynomial.C (PowerSeries.coeff m S) * Polynomial.X ^ m
  let P_tot : Polynomial F :=
    ∑ r ∈ Finset.range H.natDegree, Polynomial.C ((Num - T_L * H).coeff (L + r)) * Polynomial.X ^ r
  have hP_coeff : ∀ r : ℕ, P_tot.coeff r = if r < H.natDegree then (Num - T_L * H).coeff (L + r) else 0 := by
    intro r
    simp only [P_tot, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hr : r < H.natDegree
    · rw [Finset.sum_eq_single r]
      · simp [hr]
      · intro b _ hbr; simp [Ne.symm hbr]
      · intro hnot; exact absurd (Finset.mem_range.mpr hr) hnot
    · simp only [hr, ↓reduceIte]
      exact Finset.sum_eq_zero fun b hb => by
        have := Finset.mem_range.mp hb; simp [show r ≠ b by omega]
  have hP_deg : (H.natDegree = 0 ∧ P_tot = 0) ∨ P_tot.natDegree < H.natDegree := by
    by_cases hH0 : H.natDegree = 0
    · exact Or.inl ⟨hH0, by simp [P_tot, hH0]⟩
    · right
      have hle : P_tot.natDegree ≤ H.natDegree - 1 := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro r hr; rw [hP_coeff r]; simp [show ¬ (r < H.natDegree) by omega]
      omega
  have hXP : Polynomial.X ^ L * P_tot = Num - T_L * H := by
    ext k
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hk : L ≤ k
    · simp only [hk, ↓reduceIte, hP_coeff (k - L)]
      by_cases hkr : k - L < H.natDegree
      · simp only [hkr, ↓reduceIte, show L + (k - L) = k by omega]
      · simp only [hkr, ↓reduceIte]
        have hNum0 : Num.coeff k = 0 := by
          rcases hdeg with rfl | hlt
          · simp
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hTH0 : (T_L * H).coeff k = 0 := by
          rw [Polynomial.coeff_mul]
          exact Finset.sum_eq_zero fun x hx => by
            rw [Finset.mem_antidiagonal] at hx
            by_cases hx1 : x.1 < L
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < x.2), mul_zero]
            · rw [truncSeries_coeff]; simp [hx1]
        rw [Polynomial.coeff_sub, hNum0, hTH0, sub_zero]
    · simp only [hk, ↓reduceIte]
      have hTH_eq : (T_L * H).coeff k = Num.coeff k := by
        have h2 := congrArg (PowerSeries.coeff k) hSH
        rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at h2
        rw [Polynomial.coeff_mul, ← h2]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_antidiagonal] at hx
        rw [truncSeries_coeff, ite_eq_left (by omega), Polynomial.coeff_coe]
      rw [Polynomial.coeff_sub, hTH_eq, sub_self]
  refine ⟨P_tot, hP_deg, hXP, ?_⟩
  have hsub := series_sub_trunc_eq_X_pow_mul_tail S L
  have hmul : PowerSeries.X ^ L * (PowerSeries.mk (fun n => PowerSeries.coeff (L + n) S) * (H : PowerSeries F)) =
      PowerSeries.X ^ L * (P_tot : PowerSeries F) := by
    calc PowerSeries.X ^ L * (PowerSeries.mk (fun n => PowerSeries.coeff (L + n) S) * (H : PowerSeries F))
        = (PowerSeries.X ^ L * PowerSeries.mk (fun n => PowerSeries.coeff (L + n) S)) * (H : PowerSeries F) := by ring
      _ = (S - (T_L : PowerSeries F)) * (H : PowerSeries F) := by rw [← hsub]
      _ = S * (H : PowerSeries F) - (T_L : PowerSeries F) * (H : PowerSeries F) := sub_mul _ _ _
      _ = ((Num - T_L * H : Polynomial F) : PowerSeries F) := by rw [hSH, Polynomial.coe_sub, Polynomial.coe_mul]
      _ = ((Polynomial.X ^ L * P_tot : Polynomial F) : PowerSeries F) := by rw [hXP]
      _ = PowerSeries.X ^ L * (P_tot : PowerSeries F) := by
            rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
  ext n
  have hkn := congrArg (PowerSeries.coeff (L + n)) hmul
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul'] at hkn
  simpa using hkn

/-! ### Section 1: Bundled setup for Lemma A.1 (`PeelSetup`) and `L`-independent quantities -/

structure PeelSetup (K : Subfield ℝ) where
  r_derog : ℕ
  hr : 1 ≤ r_derog
  qs : Fin (r_derog + 1) → Polynomial K
  hqs0 : ∀ i : Fin (r_derog + 1), (qs i).coeff 0 = 1 ∧ 1 ≤ (qs i).natDegree
  hqs_div : ∀ i : Fin r_derog, qs i.castSucc ∣ qs i.succ
  q : Polynomial K
  hq_prod : q = ∏ i : Fin (r_derog + 1), qs i
  lam₁ : ℝ
  ρ : ℝ
  hρ : 0 < ρ
  hlam₁ : ρ < lam₁
  hU : Fin r_derog → Polynomial K
  hD : Fin r_derog → Polynomial K
  Vbar : Fin r_derog → Polynomial K
  D_polys : Fin r_derog → Polynomial K
  Dhat_polys : Fin r_derog → Polynomial K
  ρD : Fin r_derog → ℝ
  hρD_ord : ∀ i : Fin r_derog, ρ < ρD i ∧ ρD i < lam₁
  hρD_desc : ∀ i : Fin r_derog, ∀ h : i.val + 1 < r_derog, ρD ⟨i.val + 1, h⟩ < ρD i
  hD_fac : ∀ i : Fin r_derog, 1 - D_polys i = qs i.castSucc * hD i * Dhat_polys i
  hD_deg_gt : q.natDegree < (D_polys ⟨0, hr⟩).natDegree
  hD_pos_coeffs : ∀ i : Fin r_derog,
    (D_polys i).coeff 0 = 0 ∧ (∀ j, 0 ≤ (((D_polys i).coeff j : K) : ℝ)) ∧
    0 < (((D_polys i).coeff (D_polys i).natDegree : K) : ℝ)
  hVbar_pos : ∀ i : Fin r_derog,
    1 ≤ (Vbar i).natDegree ∧
    (∀ j : ℕ, j ≤ (Vbar i).natDegree → 0 < (((Vbar i).coeff j : K) : ℝ))
  hVbar_mul : ∀ i : Fin r_derog,
    (if hi : i.val = 0 then (1 : Polynomial K)
     else qs ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.zero_lt_one)
       (Nat.lt_succ_of_lt i.isLt)⟩) * Vbar i = qs i.castSucc * hU i
  hU_pos : ∀ i : Fin r_derog, ∀ j : ℕ, j ≤ (qs i.castSucc * hU i).natDegree →
    0 < (((qs i.castSucc * hU i).coeff j : K) : ℝ)
  hD_qstar_pos : ∀ i : Fin r_derog, ∀ j : ℕ, j ≤ (qs i.castSucc * hD i).natDegree →
    0 < (((qs i.castSucc * hD i).coeff j : K) : ℝ)
  hhD_pos : ∀ i : Fin r_derog, ∀ j : ℕ, j ≤ (hD i).natDegree →
    0 < (((hD i).coeff j : K) : ℝ)
  hD_hD_roots : ∀ i : Fin r_derog, ∀ ζ : ℂ,
    ((hD i).map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval ζ = 0 → 1 / ρ < ‖ζ‖
  hD_roots : ∀ i : Fin r_derog,
    ((D_polys i).map (algebraMap K ℝ)).eval (1 / ρD i) = 1 ∧
    ((D_polys i).map (algebraMap K ℝ)).derivative.eval (1 / ρD i) ≠ 0 ∧
    ∀ z : ℂ, ((D_polys i).map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval z = 1 →
      z ≠ ((1 / ρD i : ℝ) : ℂ) → 1 / ρD i < ‖z‖
  R : ℕ
  ks : Fin R → ℕ
  ws : Fin R → K
  hks_pos : ∀ j : Fin R, 1 ≤ ks j
  hws_pos : ∀ j : Fin R, 0 < ((ws j : K) : ℝ) ∧
    ((ws j : K) : ℝ) < (ρD ⟨r_derog - 1, Nat.sub_lt hr Nat.zero_lt_one⟩) ^ (ks j)
  d0 : Polynomial K
  μ : ℝ
  N : ℕ
  hd0_deg : 1 ≤ d0.natDegree
  hd0_0 : d0.coeff 0 = 0
  hd0_nonneg : ∀ j, 0 ≤ ((d0.coeff j : K) : ℝ)
  hd0_top : 0 < ((d0.coeff d0.natDegree : K) : ℝ)
  hμ_gt : ∀ i : Fin r_derog, ρD i < μ
  hμ_lt : μ < lam₁
  hd0_root : (d0.map (algebraMap K ℝ)).eval (1 / μ) = 1 ∧
    (d0.map (algebraMap K ℝ)).derivative.eval (1 / μ) ≠ 0 ∧
    ∀ z : ℂ, (d0.map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval z = 1 →
      z ≠ ((1 / μ : ℝ) : ℂ) → 1 / μ < ‖z‖
  hq_neg_μ : (q.map (algebraMap K ℝ)).eval (1 / μ) < 0
  hq_neg_D : ∀ i : Fin r_derog, (q.map (algebraMap K ℝ)).eval (1 / ρD i) < 0
  hcop_V : ∀ i : Fin r_derog,
    IsCoprime (Vbar i)
      ((if hi : i.val = 0 then (1 : Polynomial K)
        else hD ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.zero_lt_one) i.isLt⟩) *
       ∏ j ∈ Finset.univ.filter (fun j : Fin r_derog => i.val ≤ j.val),
         hD j * Dhat_polys j)
  hcop_hD_hD : ∀ i j : Fin r_derog, i ≠ j → IsCoprime (hD i) (hD j)
  hcop_hD_Dhat : ∀ i j : Fin r_derog, IsCoprime (hD i) (Dhat_polys j)
  hcop_Dhat_Dhat : ∀ i j : Fin r_derog, i ≠ j → IsCoprime (Dhat_polys i) (Dhat_polys j)
  hcop_q_Dhat : ∀ i : Fin r_derog, IsCoprime q (Dhat_polys i)
  hcop_q_hD : ∀ i : Fin r_derog, IsCoprime q (hD i)
  hcop_hU_Dhat : ∀ i j : Fin r_derog, IsCoprime (hU i) (Dhat_polys j)
  hcop_hU_hD : ∀ i j : Fin r_derog, IsCoprime (hU i) (hD j)
  α : ℕ → K
  hα0 : α 0 = 0
  hα_init : ∀ n : ℕ, 1 ≤ n → n ≤ N → α n = 0
  hα_pos : ∀ n : ℕ, N + 1 ≤ n → 0 < ((α n : K) : ℝ)
  hF_eq :
    ((∏ j : Fin R, (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) : Polynomial K) : PowerSeries K) *
    ((1 - d0 : Polynomial K) : PowerSeries K) *
    ((∏ i : Fin r_derog, (1 - D_polys i) : Polynomial K) : PowerSeries K) *
    (1 - PowerSeries.mk α) = (q : PowerSeries K)

namespace PeelSetup

variable {K : Subfield ℝ} (S : PeelSetup K)

private noncomputable abbrev K2R (_S : PeelSetup K) : K →+* ℝ := algebraMap K ℝ
private noncomputable abbrev K2C (_S : PeelSetup K) : K →+* ℂ := Complex.ofRealHom.comp (algebraMap K ℝ)

private noncomputable def Us : Fin S.r_derog → Polynomial K :=
  fun i => Polynomial.X * S.qs i.castSucc * S.hU i

private noncomputable def qPrev (i : ℕ) : Polynomial K :=
  if h : 1 ≤ i ∧ i ≤ S.r_derog then S.qs ⟨i - 1, by omega⟩ else 1

private noncomputable def hDPrev (i : ℕ) : Polynomial K :=
  if h : 1 ≤ i ∧ i ≤ S.r_derog then S.hD ⟨i - 1, by omega⟩ else 1

private noncomputable def qStarPrev (i : ℕ) : Polynomial K :=
  S.qPrev i * S.hDPrev i

private noncomputable def Δ (i : Fin S.r_derog) : Polynomial K :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin S.r_derog => i.val ≤ j.val), S.hD j * S.Dhat_polys j

private noncomputable def Hpoly (i : Fin S.r_derog) : Polynomial K :=
  S.hDPrev i.val * S.Δ i

private noncomputable def prefU (i : ℕ) : Polynomial K :=
  ∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin S.r_derog => ℓ.val < i), S.Us ℓ

private noncomputable def prefHU (i : ℕ) : Polynomial K :=
  ∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin S.r_derog => ℓ.val < i), S.hU ℓ

private noncomputable def suf1mD (i : ℕ) : Polynomial K :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin S.r_derog => i ≤ j.val), (1 - S.D_polys j)

private noncomputable def P_K : Polynomial K :=
  ∏ j : Fin S.R, (1 - Polynomial.C (S.ws j) * Polynomial.X ^ (S.ks j))

private def S_R : ℕ := ∑ j : Fin S.R, S.ks j

private lemma ρD_pos (i : Fin S.r_derog) : 0 < S.ρD i :=
  lt_trans S.hρ (S.hρD_ord i).1

private lemma μ_pos : 0 < S.μ :=
  lt_trans (S.ρD_pos ⟨0, S.hr⟩) (S.hμ_gt ⟨0, S.hr⟩)

private lemma ρD_strict_anti {i j : Fin S.r_derog} (hij : i.val < j.val) :
    S.ρD j < S.ρD i := by
  suffices h : ∀ d : ℕ, ∀ (a b : Fin S.r_derog), b.val = a.val + d + 1 → S.ρD b < S.ρD a by
    exact h (j.val - i.val - 1) i j (by omega)
  intro d
  induction d with
  | zero =>
    intro a b hab
    have hlt : a.val + 1 < S.r_derog := by omega
    have hb : b = ⟨a.val + 1, hlt⟩ := Fin.ext (by omega)
    rw [hb]; exact S.hρD_desc a hlt
  | succ d ih =>
    intro a b hab
    have hmid_lt : a.val + d + 1 < S.r_derog := by omega
    let mid : Fin S.r_derog := ⟨a.val + d + 1, hmid_lt⟩
    have h1 : S.ρD mid < S.ρD a := ih a mid rfl
    have h2 : S.ρD b < S.ρD mid := by
      have hb : b = ⟨mid.val + 1, by dsimp [mid]; omega⟩ := Fin.ext (by dsimp [mid]; omega)
      rw [hb]; exact S.hρD_desc mid (by dsimp [mid]; omega)
    exact lt_trans h2 h1

private lemma qs_dvd_last (i : Fin S.r_derog) : S.qs i.castSucc ∣ S.qs (Fin.last S.r_derog) := by
  suffices h : ∀ d : ℕ, ∀ (a b : Fin (S.r_derog + 1)), b.val = a.val + d → S.qs a ∣ S.qs b by
    exact h (S.r_derog - i.val) i.castSucc (Fin.last S.r_derog) (by simp only [Fin.val_last, Fin.val_castSucc]; omega)
  intro d
  induction d with
  | zero =>
    intro a b hab; have : a = b := Fin.ext (by omega); rw [this]
  | succ d ih =>
    intro a b hab
    let mid : Fin S.r_derog := ⟨a.val + d, by omega⟩
    have h1 : S.qs a ∣ S.qs mid.castSucc := ih a mid.castSucc rfl
    have h2 : S.qs mid.castSucc ∣ S.qs mid.succ := S.hqs_div mid
    have hb : b = mid.succ := Fin.ext (by dsimp [mid]; omega)
    rw [hb]; exact dvd_trans h1 h2

private lemma qPrev_dvd_last (i : ℕ) : S.qPrev i ∣ S.qs (Fin.last S.r_derog) := by
  unfold qPrev
  split_ifs with h
  · exact S.qs_dvd_last ⟨i - 1, by omega⟩
  · exact one_dvd _

private lemma D_polys_natDegree_pos (i : Fin S.r_derog) : 1 ≤ (S.D_polys i).natDegree := by
  by_contra hlt; push Not at hlt
  have h0 : (S.D_polys i).natDegree = 0 := by omega
  have htop := (S.hD_pos_coeffs i).2.2
  rw [h0, (S.hD_pos_coeffs i).1] at htop
  simp at htop

private lemma hD_coeff0_pos (i : Fin S.r_derog) : 0 < (((S.hD i).coeff 0 : K) : ℝ) :=
  S.hhD_pos i 0 (Nat.zero_le _)

private lemma hD_coeff0_ne_zero (i : Fin S.r_derog) : (S.hD i).coeff 0 ≠ 0 := fun h => by
  have := S.hD_coeff0_pos i; rw [h] at this; simp at this

private lemma Dhat_coeff0_ne_zero (i : Fin S.r_derog) : (S.Dhat_polys i).coeff 0 ≠ 0 := by
  have h0 := congrArg (fun p : Polynomial K => p.coeff 0) (S.hD_fac i)
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_left rfl, (S.hD_pos_coeffs i).1, sub_zero,
    Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, (S.hqs0 i.castSucc).1, one_mul] at h0
  intro hzero; rw [hzero, mul_zero] at h0; exact one_ne_zero h0

private lemma hDPrev_pos_coeffs (i : ℕ) (hi : i ≤ S.r_derog) :
    ∀ j : ℕ, j ≤ (S.hDPrev i).natDegree → 0 < (((S.hDPrev i).coeff j : K) : ℝ) := by
  unfold hDPrev
  split_ifs with h
  · exact S.hhD_pos ⟨i - 1, by omega⟩
  · intro j hj; rw [Polynomial.natDegree_one] at hj
    have : j = 0 := by omega
    subst this; simp

private lemma qStarPrev_pos_coeffs (i : ℕ) (hi : i ≤ S.r_derog) :
    ∀ j : ℕ, j ≤ (S.qStarPrev i).natDegree → 0 < (((S.qStarPrev i).coeff j : K) : ℝ) := by
  unfold qStarPrev qPrev hDPrev
  split_ifs with h
  · exact S.hD_qstar_pos ⟨i - 1, by omega⟩
  · intro j hj; rw [mul_one, Polynomial.natDegree_one] at hj
    have : j = 0 := by omega
    subst this; simp

private lemma hDPrev_coeff0_ne_zero (i : ℕ) (hi : i ≤ S.r_derog) : (S.hDPrev i).coeff 0 ≠ 0 := fun h => by
  have := S.hDPrev_pos_coeffs i hi 0 (Nat.zero_le _); rw [h] at this; simp at this

private lemma Δ_coeff0_ne_zero (i : Fin S.r_derog) : (S.Δ i).coeff 0 ≠ 0 := by
  unfold Δ
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.mul_coeff_zero]
    exact mul_ne_zero (S.hD_coeff0_ne_zero j) (S.Dhat_coeff0_ne_zero j)

private lemma Hpoly_coeff0_ne_zero (i : Fin S.r_derog) : (S.Hpoly i).coeff 0 ≠ 0 := by
  unfold Hpoly; rw [Polynomial.mul_coeff_zero]
  exact mul_ne_zero (S.hDPrev_coeff0_ne_zero i.val (le_of_lt i.isLt)) (S.Δ_coeff0_ne_zero i)

private lemma qs_eval_pos_of_pos (i : Fin S.r_derog) (t : ℝ) (ht : 0 < t) :
    0 < ((S.qs i.castSucc).map S.K2R).eval t := by
  have h1 : 0 < ((S.qs i.castSucc * S.hD i).map S.K2R).eval t := by
    apply eval_pos_of_pos_coeffs _ _ t ht
    intro j hj
    rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective] at hj
    rw [Polynomial.coeff_map]; exact S.hD_qstar_pos i j hj
  have h2 : 0 < ((S.hD i).map S.K2R).eval t := by
    apply eval_pos_of_pos_coeffs _ _ t ht
    intro j hj
    rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective] at hj
    rw [Polynomial.coeff_map]; exact S.hhD_pos i j hj
  rw [Polynomial.map_mul, Polynomial.eval_mul] at h1
  exact pos_of_mul_pos_left h1 h2.le

private lemma hU_eval_pos_of_pos (i : Fin S.r_derog) (t : ℝ) (ht : 0 < t) :
    0 < ((S.hU i).map S.K2R).eval t := by
  have h1 : 0 < ((S.qs i.castSucc * S.hU i).map S.K2R).eval t := by
    apply eval_pos_of_pos_coeffs _ _ t ht
    intro j hj
    rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective] at hj
    rw [Polynomial.coeff_map]; exact S.hU_pos i j hj
  have h2 : 0 < ((S.qs i.castSucc).map S.K2R).eval t := S.qs_eval_pos_of_pos i t ht
  rw [Polynomial.map_mul, Polynomial.eval_mul] at h1
  exact pos_of_mul_pos_right h1 h2.le

private lemma qPrev_eval_pos_of_pos (i : ℕ) (t : ℝ) (ht : 0 < t) :
    0 < ((S.qPrev i).map S.K2R).eval t := by
  unfold qPrev; split_ifs with h
  · exact S.qs_eval_pos_of_pos ⟨i - 1, by omega⟩ t ht
  · simp

private lemma hDPrev_eval_pos_of_pos (i : ℕ) (hi : i ≤ S.r_derog) (t : ℝ) (ht : 0 < t) :
    0 < ((S.hDPrev i).map S.K2R).eval t := by
  apply eval_pos_of_pos_coeffs _ _ t ht
  intro j hj
  rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective] at hj
  rw [Polynomial.coeff_map]; exact S.hDPrev_pos_coeffs i hi j hj

private lemma qStarPrev_X_Vbar_eq (i : Fin S.r_derog) :
    Polynomial.X * S.qStarPrev i.val * S.Vbar i = S.hDPrev i.val * S.Us i := by
  have hmul : S.qPrev i.val * S.Vbar i = S.qs i.castSucc * S.hU i := by
    have h := S.hVbar_mul i
    unfold qPrev
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte] at h
      have hnot : ¬ (1 ≤ 0 ∧ 0 ≤ S.r_derog) := by omega
      simp only [hi0, hnot, ↓reduceDIte]; exact h
    · have hcond : 1 ≤ i.val ∧ i.val ≤ S.r_derog := ⟨by omega, le_of_lt i.isLt⟩
      simp only [hi0, ↓reduceDIte] at h
      simp only [hcond]; exact h
  unfold qStarPrev Us
  calc Polynomial.X * (S.qPrev i.val * S.hDPrev i.val) * S.Vbar i
      = S.hDPrev i.val * (Polynomial.X * (S.qPrev i.val * S.Vbar i)) := by ring
    _ = S.hDPrev i.val * (Polynomial.X * (S.qs i.castSucc * S.hU i)) := by rw [hmul]
    _ = S.hDPrev i.val * (Polynomial.X * S.qs i.castSucc * S.hU i) := by ring

/-- Factor `1 - (D_polys i)_R = (1 - ρD i * X) * P_D i` and `(Dhat_polys i)_R = (1 - ρD i * X) * DhatStar i`. -/
private lemma factor_D_and_Dhat (i : Fin S.r_derog) :
    ∃ (P_D DhatStar : Polynomial ℝ),
      1 - (S.D_polys i).map S.K2R = (1 - Polynomial.C (S.ρD i) * Polynomial.X) * P_D ∧
      P_D.natDegree = (S.D_polys i).natDegree - 1 ∧
      (∀ j : ℕ, j < (S.D_polys i).natDegree → 0 < P_D.coeff j) ∧
      (∀ j : ℕ, (S.D_polys i).natDegree ≤ j → P_D.coeff j = 0) ∧
      (S.Dhat_polys i).map S.K2R = (1 - Polynomial.C (S.ρD i) * Polynomial.X) * DhatStar ∧
      P_D = ((S.qs i.castSucc * S.hD i).map S.K2R) * DhatStar ∧
      DhatStar.coeff 0 ≠ 0 ∧
      (∀ ζ : ℂ, (DhatStar.map Complex.ofRealHom).eval ζ = 0 → 1 / S.ρD i < ‖ζ‖) := by
  have hDR_deg : ((S.D_polys i).map S.K2R).natDegree = (S.D_polys i).natDegree :=
    Polynomial.natDegree_map_eq_of_injective Subtype.val_injective _
  have hDR_0 : ((S.D_polys i).map S.K2R).coeff 0 = 0 := by
    rw [Polynomial.coeff_map, (S.hD_pos_coeffs i).1, map_zero]
  have hDR_nn : ∀ j : ℕ, 0 ≤ ((S.D_polys i).map S.K2R).coeff j := fun j => by
    rw [Polynomial.coeff_map]; exact (S.hD_pos_coeffs i).2.1 j
  have hDR_top : 0 < ((S.D_polys i).map S.K2R).coeff ((S.D_polys i).map S.K2R).natDegree := by
    rw [hDR_deg, Polynomial.coeff_map]; exact (S.hD_pos_coeffs i).2.2
  rcases one_sub_D_div_linear_pos ((S.D_polys i).map S.K2R) (by rw [hDR_deg]; exact S.D_polys_natDegree_pos i)
      hDR_0 hDR_nn hDR_top (S.ρD i) (S.ρD_pos i) (S.hD_roots i).1 with
    ⟨P_D, hPD_fac, hPD_deg, hPD_pos, hPD_zero⟩
  rw [hDR_deg] at hPD_deg hPD_pos hPD_zero
  -- Evaluate 1 - D_i = (qs_i * hD_i) * Dhat_i at 1 / ρD i to see Dhat_i(1 / ρD i) = 0!
  have hfacR : 1 - (S.D_polys i).map S.K2R =
      ((S.qs i.castSucc * S.hD i).map S.K2R) * ((S.Dhat_polys i).map S.K2R) := by
    have hm := congrArg (Polynomial.map S.K2R) (S.hD_fac i)
    simpa [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, mul_assoc] using hm
  have hDhat_root : ((S.Dhat_polys i).map S.K2R).eval (1 / S.ρD i) = 0 := by
    have hev := congrArg (Polynomial.eval (1 / S.ρD i)) hfacR
    rw [Polynomial.eval_sub, Polynomial.eval_one, (S.hD_roots i).1, sub_self, Polynomial.eval_mul] at hev
    have hqstar_pos : 0 < ((S.qs i.castSucc * S.hD i).map S.K2R).eval (1 / S.ρD i) := by
      apply eval_pos_of_pos_coeffs _ _ (1 / S.ρD i) (one_div_pos.mpr (S.ρD_pos i))
      intro j hj
      rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective] at hj
      rw [Polynomial.coeff_map]; exact S.hD_qstar_pos i j hj
    exact (mul_eq_zero.mp hev.symm).resolve_left hqstar_pos.ne'
  rcases Polynomial.dvd_iff_isRoot.mpr hDhat_root with ⟨Q₀, hQ₀⟩
  let DhatStar : Polynomial ℝ := Polynomial.C (-(S.ρD i)⁻¹) * Q₀
  have hDhat_fac : (S.Dhat_polys i).map S.K2R = (1 - Polynomial.C (S.ρD i) * Polynomial.X) * DhatStar := by
    have hlin : Polynomial.X - Polynomial.C (1 / S.ρD i) =
        (1 - Polynomial.C (S.ρD i) * Polynomial.X) * Polynomial.C (-(S.ρD i)⁻¹) := by
      rw [sub_mul, one_mul, mul_assoc, mul_comm Polynomial.X, ← mul_assoc, ← map_mul,
        mul_neg, mul_inv_cancel₀ (S.ρD_pos i).ne']
      simp only [map_neg, map_one, one_div]; ring
    dsimp only [DhatStar]; rw [hQ₀, hlin]; ring
  have hlin_ne : (1 - Polynomial.C (S.ρD i) * Polynomial.X : Polynomial ℝ) ≠ 0 := by
    intro h0; have := congrArg (fun p : Polynomial ℝ => p.coeff 0) h0; simp at this
  have hPD_eq : P_D = ((S.qs i.castSucc * S.hD i).map S.K2R) * DhatStar := by
    apply mul_left_cancel₀ hlin_ne
    rw [← hPD_fac, hfacR, hDhat_fac]; ring
  have hDhatStar0 : DhatStar.coeff 0 ≠ 0 := by
    have h0 := congrArg (fun p : Polynomial ℝ => p.coeff 0) hDhat_fac
    rw [Polynomial.coeff_map, Polynomial.mul_coeff_zero, Polynomial.coeff_sub,
      Polynomial.coeff_one_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero,
      mul_zero, sub_zero, one_mul] at h0
    rw [← h0]; exact (map_ne_zero_iff S.K2R Subtype.val_injective).mpr (S.Dhat_coeff0_ne_zero i)
  have hDhatStar_roots : ∀ ζ : ℂ, (DhatStar.map Complex.ofRealHom).eval ζ = 0 → 1 / S.ρD i < ‖ζ‖ := by
    intro ζ hζ
    have hD_ev1 : ((S.D_polys i).map S.K2C).eval ζ = 1 := by
      have h1 : 1 - (S.D_polys i).map S.K2C =
          ((S.qs i.castSucc * S.hD i).map S.K2C) *
          ((1 - Polynomial.C (S.ρD i) * Polynomial.X).map Complex.ofRealHom) *
          (DhatStar.map Complex.ofRealHom) := by
        have hm := congrArg (Polynomial.map Complex.ofRealHom) hfacR
        rw [hDhat_fac] at hm
        have hcomp : ∀ P : Polynomial K, (P.map S.K2R).map Complex.ofRealHom = P.map S.K2C := fun P => by
          rw [Polynomial.map_map]
        simpa [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, hcomp, mul_assoc] using hm
      have hev := congrArg (Polynomial.eval ζ) h1
      rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, hζ, mul_zero] at hev
      exact (sub_eq_zero.mp hev).symm
    have hne : ζ ≠ ((1 / S.ρD i : ℝ) : ℂ) := by
      intro heq; subst heq
      have h0 : DhatStar.eval (1 / S.ρD i) = 0 := by
        apply Complex.ofReal_injective
        rw [← Complex.ofRealHom_eq_coe, ← Polynomial.eval_map_apply]
        simpa [Complex.ofRealHom_eq_coe] using hζ
      have hPD_ev : P_D.eval (1 / S.ρD i) = 0 := by rw [hPD_eq, Polynomial.eval_mul, h0, mul_zero]
      have hPD_pos_ev : 0 < P_D.eval (1 / S.ρD i) := by
        apply eval_pos_of_pos_coeffs _ _ (1 / S.ρD i) (one_div_pos.mpr (S.ρD_pos i))
        intro j hj; have := S.D_polys_natDegree_pos i; exact hPD_pos j (by omega)
      linarith
    exact (S.hD_roots i).2.2 ζ hD_ev1 hne
  exact ⟨P_D, DhatStar, hPD_fac, hPD_deg, hPD_pos, hPD_zero, hDhat_fac, hPD_eq, hDhatStar0, hDhatStar_roots⟩

private noncomputable def P_D (i : Fin S.r_derog) : Polynomial ℝ :=
  (S.factor_D_and_Dhat i).choose

private noncomputable def DhatStar (i : Fin S.r_derog) : Polynomial ℝ :=
  (S.factor_D_and_Dhat i).choose_spec.choose

private lemma factor_D_spec (i : Fin S.r_derog) :
    1 - (S.D_polys i).map S.K2R = (1 - Polynomial.C (S.ρD i) * Polynomial.X) * S.P_D i ∧
    (S.P_D i).natDegree = (S.D_polys i).natDegree - 1 ∧
    (∀ j : ℕ, j < (S.D_polys i).natDegree → 0 < (S.P_D i).coeff j) ∧
    (∀ j : ℕ, (S.D_polys i).natDegree ≤ j → (S.P_D i).coeff j = 0) ∧
    (S.Dhat_polys i).map S.K2R = (1 - Polynomial.C (S.ρD i) * Polynomial.X) * S.DhatStar i ∧
    S.P_D i = ((S.qs i.castSucc * S.hD i).map S.K2R) * S.DhatStar i ∧
    (S.DhatStar i).coeff 0 ≠ 0 ∧
    (∀ ζ : ℂ, ((S.DhatStar i).map Complex.ofRealHom).eval ζ = 0 → 1 / S.ρD i < ‖ζ‖) :=
  (S.factor_D_and_Dhat i).choose_spec.choose_spec

private noncomputable def ΔStar (i : Fin S.r_derog) : Polynomial ℝ :=
  (S.hD i).map S.K2R * S.DhatStar i *
  ∏ j ∈ Finset.univ.filter (fun j : Fin S.r_derog => i.val < j.val),
    ((S.hD j * S.Dhat_polys j).map S.K2R)

private noncomputable def HStar (i : Fin S.r_derog) : Polynomial ℝ :=
  (S.hDPrev i.val).map S.K2R * S.ΔStar i

private lemma Δ_map_eq (i : Fin S.r_derog) :
    (S.Δ i).map S.K2R = (1 - Polynomial.C (S.ρD i) * Polynomial.X) * S.ΔStar i := by
  unfold Δ ΔStar
  have hsplit : Finset.univ.filter (fun j : Fin S.r_derog => i.val ≤ j.val) =
      insert i (Finset.univ.filter (fun j : Fin S.r_derog => i.val < j.val)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; rcases eq_or_lt_of_le h with heq | hlt
      · left; exact Fin.ext heq.symm
      · right; exact hlt
    · rintro (rfl | hlt); · exact le_rfl
      · exact le_of_lt hlt
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin S.r_derog => i.val < j.val) := by simp
  rw [hsplit, Finset.prod_insert hnotmem, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_prod, (S.factor_D_spec i).2.2.2.2.1]
  ring

private lemma Hpoly_map_eq (i : Fin S.r_derog) :
    (S.Hpoly i).map S.K2R = (1 - Polynomial.C (S.ρD i) * Polynomial.X) * S.HStar i := by
  unfold Hpoly HStar
  rw [Polynomial.map_mul, S.Δ_map_eq i]; ring

private lemma ΔStar_step (i : Fin S.r_derog) (hi : i.val + 1 < S.r_derog) :
    S.ΔStar i = (S.hD i).map S.K2R * S.DhatStar i * (S.Δ ⟨i.val + 1, hi⟩).map S.K2R := by
  unfold ΔStar Δ
  rw [Polynomial.map_prod]
  have hfilt : Finset.univ.filter (fun j : Fin S.r_derog => i.val < j.val) =
      Finset.univ.filter (fun j : Fin S.r_derog => (⟨i.val + 1, hi⟩ : Fin S.r_derog).val ≤ j.val) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hfilt]

private lemma ΔStar_last (i : Fin S.r_derog) (hi : i.val + 1 = S.r_derog) :
    S.ΔStar i = (S.hD i).map S.K2R * S.DhatStar i := by
  unfold ΔStar
  have hempty : Finset.univ.filter (fun j : Fin S.r_derog => i.val < j.val) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [hempty, Finset.prod_empty, mul_one]

private lemma ΔStar_coeff0_ne_zero (i : Fin S.r_derog) : (S.ΔStar i).coeff 0 ≠ 0 := by
  have h := congrArg (fun p : Polynomial ℝ => p.coeff 0) (S.Δ_map_eq i)
  rw [Polynomial.coeff_map, Polynomial.mul_coeff_zero, Polynomial.coeff_sub,
    Polynomial.coeff_one_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, mul_zero,
    sub_zero, one_mul] at h
  rw [← h]; exact (map_ne_zero_iff S.K2R Subtype.val_injective).mpr (S.Δ_coeff0_ne_zero i)

private lemma HStar_coeff0_ne_zero (i : Fin S.r_derog) : (S.HStar i).coeff 0 ≠ 0 := by
  unfold HStar; rw [Polynomial.mul_coeff_zero, Polynomial.coeff_map]
  exact mul_ne_zero ((map_ne_zero_iff S.K2R Subtype.val_injective).mpr
    (S.hDPrev_coeff0_ne_zero i.val (le_of_lt i.isLt))) (S.ΔStar_coeff0_ne_zero i)

private lemma HStar_roots (i : Fin S.r_derog) :
    ∀ ζ : ℂ, ((S.HStar i).map Complex.ofRealHom).eval ζ = 0 → 1 / S.ρD i < ‖ζ‖ := by
  intro ζ hζ
  have hcomp : ∀ P : Polynomial K, (P.map S.K2R).map Complex.ofRealHom = P.map S.K2C := fun P => by
    rw [Polynomial.map_map]
  unfold HStar ΔStar at hζ
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.eval_mul, Polynomial.eval_prod,
    hcomp] at hζ
  have h1ρ : 1 / S.ρD i < 1 / S.ρ := one_div_lt_one_div_of_lt S.hρ (S.hρD_ord i).1
  rcases mul_eq_zero.mp hζ with hprev | hΔ
  · unfold hDPrev at hprev
    split_ifs at hprev with h
    · exact lt_trans h1ρ (S.hD_hD_roots ⟨i.val - 1, by omega⟩ ζ hprev)
    · simp at hprev
  · rcases mul_eq_zero.mp hΔ with hhead | htail
    · rcases mul_eq_zero.mp hhead with hhD | hDhat
      · exact lt_trans h1ρ (S.hD_hD_roots i ζ hhD)
      · exact (S.factor_D_spec i).2.2.2.2.2.2.2 ζ hDhat
    · rw [Finset.prod_eq_zero_iff] at htail
      rcases htail with ⟨j, hj, hj0⟩
      rw [Finset.mem_filter] at hj
      rcases mul_eq_zero.mp hj0 with hhDj | hDhatj
      · exact lt_trans h1ρ (S.hD_hD_roots j ζ hhDj)
      · -- ζ is a root of Dhat_polys j ⇒ root of 1 - D_polys j ⇒ ‖ζ‖ ≥ 1 / ρD j > 1 / ρD i!
        have hDj1 : ((S.D_polys j).map S.K2C).eval ζ = 1 := by
          have hm := congrArg (Polynomial.map S.K2C) (S.hD_fac j)
          have hev := congrArg (Polynomial.eval ζ) hm
          simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
            Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, hDhatj, mul_zero] at hev
          exact (sub_eq_zero.mp hev).symm
        have hρj_lt : S.ρD j < S.ρD i := S.ρD_strict_anti hj.2
        have hinv_lt : 1 / S.ρD i < 1 / S.ρD j := one_div_lt_one_div_of_lt (S.ρD_pos j) hρj_lt
        by_cases hzeq : ζ = ((1 / S.ρD j : ℝ) : ℂ)
        · rw [hzeq, Complex.norm_real, Real.norm_of_nonneg (one_div_pos.mpr (S.ρD_pos j)).le]
          exact hinv_lt
        · exact lt_trans hinv_lt ((S.hD_roots j).2.2 ζ hDj1 hzeq)

private lemma exists_η (i : Fin S.r_derog) :
    ∃ η : ℝ, 0 < η ∧ η < S.ρD i ∧
      ∀ ζ : ℂ, ((S.HStar i).map Complex.ofRealHom).eval ζ = 0 → 1 / η < ‖ζ‖ :=
  exists_gap_radius (S.HStar i) (S.ρD i) (S.ρD_pos i) (S.HStar_coeff0_ne_zero i) (S.HStar_roots i)

private noncomputable def η (i : Fin S.r_derog) : ℝ := (S.exists_η i).choose

private lemma η_spec (i : Fin S.r_derog) :
    0 < S.η i ∧ S.η i < S.ρD i ∧
    ∀ ζ : ℂ, ((S.HStar i).map Complex.ofRealHom).eval ζ = 0 → 1 / S.η i < ‖ζ‖ :=
  (S.exists_η i).choose_spec

private lemma ΔStar_eval_pos (i : Fin S.r_derog) : 0 < (S.ΔStar i).eval (1 / S.ρD i) := by
  unfold ΔStar
  rw [Polynomial.eval_mul, Polynomial.eval_prod]
  have h1 : 0 < ((S.hD i).map S.K2R * S.DhatStar i).eval (1 / S.ρD i) := by
    have hPD_pos : 0 < (S.P_D i).eval (1 / S.ρD i) := by
      apply eval_pos_of_pos_coeffs _ _ (1 / S.ρD i) (one_div_pos.mpr (S.ρD_pos i))
      intro j hj
      have hpos := S.D_polys_natDegree_pos i
      exact (S.factor_D_spec i).2.2.1 j (by rw [(S.factor_D_spec i).2.1] at hj; omega)
    have hPD_eq := (S.factor_D_spec i).2.2.2.2.2.1
    rw [hPD_eq, Polynomial.map_mul, mul_assoc, Polynomial.eval_mul] at hPD_pos
    exact pos_of_mul_pos_right hPD_pos (S.qs_eval_pos_of_pos i (1 / S.ρD i) (one_div_pos.mpr (S.ρD_pos i))).le
  apply mul_pos h1
  apply Finset.prod_pos
  intro j hj
  rw [Finset.mem_filter] at hj
  have hρj_lt : S.ρD j < S.ρD i := S.ρD_strict_anti hj.2
  have ht_lt : 1 / S.ρD i < 1 / S.ρD j := one_div_lt_one_div_of_lt (S.ρD_pos j) hρj_lt
  have hDj_lt1 : ((S.D_polys j).map S.K2R).eval (1 / S.ρD i) < 1 := by
    conv_rhs => rw [← (S.hD_roots j).1]
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    have hdeg_eq : ((S.D_polys j).map S.K2R).natDegree = (S.D_polys j).natDegree :=
      Polynomial.natDegree_map_eq_of_injective Subtype.val_injective _
    apply Finset.sum_lt_sum
    · intro k _
      rw [Polynomial.coeff_map]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (one_div_pos.mpr (S.ρD_pos i)).le ht_lt.le k) ((S.hD_pos_coeffs j).2.1 k)
    · refine ⟨((S.D_polys j).map S.K2R).natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
      rw [Polynomial.coeff_map, hdeg_eq]
      have hposj := S.D_polys_natDegree_pos j
      exact mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ ht_lt (one_div_pos.mpr (S.ρD_pos i)).le (by omega : (S.D_polys j).natDegree ≠ 0))
        (S.hD_pos_coeffs j).2.2
  have h1mD_pos : 0 < (1 - (S.D_polys j).map S.K2R).eval (1 / S.ρD i) := by
    rw [Polynomial.eval_sub, Polynomial.eval_one]; linarith
  have hfac := congrArg (Polynomial.map S.K2R) (S.hD_fac j)
  rw [Polynomial.map_sub, Polynomial.map_one, mul_assoc, Polynomial.map_mul] at hfac
  rw [hfac, Polynomial.eval_mul] at h1mD_pos
  exact pos_of_mul_pos_right h1mD_pos (S.qs_eval_pos_of_pos j (1 / S.ρD i) (one_div_pos.mpr (S.ρD_pos i))).le

private lemma HStar_eval_pos (i : Fin S.r_derog) : 0 < (S.HStar i).eval (1 / S.ρD i) := by
  unfold HStar; rw [Polynomial.eval_mul]
  exact mul_pos (S.hDPrev_eval_pos_of_pos i.val (le_of_lt i.isLt) (1 / S.ρD i) (one_div_pos.mpr (S.ρD_pos i)))
    (S.ΔStar_eval_pos i)

private noncomputable def qRem (i : ℕ) : Polynomial K :=
  (S.qPrev_dvd_last i).choose

private lemma qRem_spec (i : ℕ) : S.qs (Fin.last S.r_derog) = S.qPrev i * S.qRem i :=
  (S.qPrev_dvd_last i).choose_spec

private lemma q_eq_prod_mul_qRem (i : ℕ) :
    S.q = (∏ j : Fin S.r_derog, S.qs j.castSucc) * S.qPrev i * S.qRem i := by
  rw [S.hq_prod, Fin.prod_univ_castSucc, S.qRem_spec i]; ring

private lemma qRem_eval_neg (i : Fin S.r_derog) :
    ((S.qRem i.val).map S.K2R).eval (1 / S.ρD i) < 0 := by
  have hq := S.hq_neg_D i
  have hm := congrArg (Polynomial.map S.K2R) (S.q_eq_prod_mul_qRem i.val)
  simp only [Polynomial.map_mul, Polynomial.map_prod] at hm
  rw [hm, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_prod] at hq
  have hpos1 : 0 < ∏ j : Fin S.r_derog, ((S.qs j.castSucc).map S.K2R).eval (1 / S.ρD i) :=
    Finset.prod_pos fun j _ => S.qs_eval_pos_of_pos j (1 / S.ρD i) (one_div_pos.mpr (S.ρD_pos i))
  have hpos2 : 0 < ((S.qPrev i.val).map S.K2R).eval (1 / S.ρD i) :=
    S.qPrev_eval_pos_of_pos i.val (1 / S.ρD i) (one_div_pos.mpr (S.ρD_pos i))
  have hpos : 0 < (∏ j : Fin S.r_derog, ((S.qs j.castSucc).map S.K2R).eval (1 / S.ρD i)) *
      ((S.qPrev i.val).map S.K2R).eval (1 / S.ρD i) := mul_pos hpos1 hpos2
  nlinarith

private noncomputable def C_hat (i : Fin S.r_derog) : ℝ :=
  -(((S.qRem i.val).map S.K2R).eval (1 / S.ρD i)) /
    ((1 / S.ρD i) ^ i.val * ((S.prefHU i.val).map S.K2R).eval (1 / S.ρD i) * (S.HStar i).eval (1 / S.ρD i))

private lemma prefHU_eval_pos (i : Fin S.r_derog) (t : ℝ) (ht : 0 < t) :
    0 < ((S.prefHU i.val).map S.K2R).eval t := by
  unfold prefHU; rw [Polynomial.map_prod, Polynomial.eval_prod]
  exact Finset.prod_pos fun ℓ _ => S.hU_eval_pos_of_pos ℓ t ht

private lemma C_hat_pos (i : Fin S.r_derog) : 0 < S.C_hat i := by
  unfold C_hat
  have hnum : 0 < -(((S.qRem i.val).map S.K2R).eval (1 / S.ρD i)) := neg_pos.mpr (S.qRem_eval_neg i)
  have h1 : 0 < (1 / S.ρD i) ^ i.val := pow_pos (one_div_pos.mpr (S.ρD_pos i)) _
  have h2 : 0 < ((S.prefHU i.val).map S.K2R).eval (1 / S.ρD i) :=
    S.prefHU_eval_pos i (1 / S.ρD i) (one_div_pos.mpr (S.ρD_pos i))
  have h3 : 0 < (S.HStar i).eval (1 / S.ρD i) := S.HStar_eval_pos i
  exact div_pos hnum (mul_pos (mul_pos h1 h2) h3)

/-- Recursive `L`-independent degree bounds `(P_max, T_deg, ℓ_deg)` from Appendix A. -/
private noncomputable def degBounds (S : PeelSetup K) : ℕ → ℕ × ℕ × ℕ
  | 0 => (S.d0.natDegree - 1, S.d0.natDegree, S.d0.natDegree + 1)
  | k + 1 =>
    if hk : k < S.r_derog then
      let ℓk := (degBounds S k).2.2
      let Tnext := ℓk - 1 + (S.hDPrev k).natDegree + (S.D_polys ⟨k, hk⟩).natDegree
      let Pnext := ℓk - 2 + (S.hDPrev k).natDegree + (S.Dhat_polys ⟨k, hk⟩).natDegree
      let ℓnext := Tnext + (S.qStarPrev (k + 1)).natDegree + 1
      (Pnext, Tnext, ℓnext)
    else (0, 0, 1)

private noncomputable def P_max (k : ℕ) : ℕ := (S.degBounds k).1
private noncomputable def T_deg (k : ℕ) : ℕ := (S.degBounds k).2.1
private noncomputable def ℓ_deg (k : ℕ) : ℕ := (S.degBounds k).2.2

private lemma D_natDegree_eq (k : Fin S.r_derog) :
    (S.D_polys k).natDegree = (S.qStarPrev (k.val + 1)).natDegree + (S.Dhat_polys k).natDegree := by
  have h1mD_deg : (1 - S.D_polys k).natDegree = (S.D_polys k).natDegree := by
    have hpos := S.D_polys_natDegree_pos k
    have hDne : S.D_polys k ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hpos; omega
    rw [sub_eq_add_neg, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_neg _
    · rw [Polynomial.natDegree_neg, Polynomial.natDegree_one]; omega
  have hqstar_eq : S.qStarPrev (k.val + 1) = S.qs k.castSucc * S.hD k := by
    unfold qStarPrev qPrev hDPrev
    have hcond : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ S.r_derog := ⟨by omega, k.isLt⟩
    have h1 : (⟨k.val + 1 - 1, by omega⟩ : Fin (S.r_derog + 1)) = k.castSucc := Fin.ext (by simp)
    have h2 : (⟨k.val + 1 - 1, by omega⟩ : Fin S.r_derog) = k := Fin.ext (by simp)
    simp only [hcond, and_self, ↓reduceDIte, h1, h2]
  have hfac : 1 - S.D_polys k = S.qStarPrev (k.val + 1) * S.Dhat_polys k := by
    rw [hqstar_eq]; exact S.hD_fac k
  have hne1 : S.qStarPrev (k.val + 1) ≠ 0 := fun h => by
    have := S.qStarPrev_pos_coeffs (k.val + 1) k.isLt 0 (Nat.zero_le _); rw [h] at this; simp at this
  have hne2 : S.Dhat_polys k ≠ 0 := fun h => S.Dhat_coeff0_ne_zero k (by simp [h])
  rw [← h1mD_deg, hfac, Polynomial.natDegree_mul hne1 hne2]

private lemma degBounds_props (k : ℕ) (hk : k < S.r_derog) :
    2 ≤ S.ℓ_deg k ∧
    S.T_deg k = S.P_max k + 1 + (S.qStarPrev k).natDegree ∧
    S.ℓ_deg k = S.T_deg k + (S.qStarPrev k).natDegree + 1 := by
  induction k with
  | zero =>
    have hnot : ¬ (1 ≤ 0 ∧ 0 ≤ S.r_derog) := by omega
    simp only [P_max, T_deg, ℓ_deg, degBounds, qStarPrev, qPrev, hDPrev, hnot, ↓reduceDIte,
      mul_one, Polynomial.natDegree_one]
    have := S.hd0_deg
    refine ⟨by omega, by omega, trivial⟩
  | succ m ih =>
    have hm : m < S.r_derog := by omega
    rcases ih hm with ⟨hℓm, _, _⟩
    have hDdeg : (S.D_polys ⟨m, hm⟩).natDegree =
        (S.qStarPrev (m + 1)).natDegree + (S.Dhat_polys ⟨m, hm⟩).natDegree :=
      S.D_natDegree_eq ⟨m, hm⟩
    simp only [P_max, T_deg, ℓ_deg, degBounds, hm, ↓reduceDIte]
    have hℓm' : 2 ≤ (S.degBounds m).2.2 := hℓm
    refine ⟨by omega, by omega, trivial⟩

/-! ### Section 2: Uniform residue + `O(η^M)` engine, `α` asymptotics, and Stage 0 peeling -/

private lemma exists_exp_dominate {c_pos C_err r_lo r_hi : ℝ}
    (hc : 0 < c_pos) (hC : 0 ≤ C_err) (hr_lo : 0 < r_lo) (hlt : r_lo < r_hi) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → C_err * r_lo ^ M < c_pos * r_hi ^ M := by
  have hr_hi : 0 < r_hi := lt_trans hr_lo hlt
  have hratio_nn : 0 ≤ r_lo / r_hi := div_nonneg hr_lo.le hr_hi.le
  have hratio_lt : r_lo / r_hi < 1 := (div_lt_one hr_hi).mpr hlt
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt
  have hε : 0 < c_pos / (C_err + 1) := div_pos hc (by linarith)
  rw [Metric.tendsto_atTop] at htend
  rcases htend (c_pos / (C_err + 1)) hε with ⟨M₀, hM₀⟩
  refine ⟨M₀, fun M hM => ?_⟩
  have h1 := hM₀ M hM
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hratio_nn M), div_pow] at h1
  have hpow_pos : 0 < r_hi ^ M := pow_pos hr_hi M
  have h2 : r_lo ^ M < (c_pos / (C_err + 1)) * r_hi ^ M := (div_lt_iff₀ hpow_pos).mp h1
  have h3 : (C_err + 1) * r_lo ^ M < c_pos * r_hi ^ M := by
    have hmul := mul_lt_mul_of_pos_left h2 (by linarith : (0 : ℝ) < C_err + 1)
    have hsimp : (C_err + 1) * (c_pos / (C_err + 1) * r_hi ^ M) = c_pos * r_hi ^ M := by
      field_simp [show C_err + 1 ≠ 0 by linarith]
    linarith
  have h4 : 0 < r_lo ^ M := pow_pos hr_lo M
  linarith

private noncomputable def sufQs (i : ℕ) : Polynomial K :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin S.r_derog => i ≤ j.val), S.qs j.castSucc

private lemma suf1mD_eq_sufQs_mul_Δ (i : Fin S.r_derog) :
    S.suf1mD i.val = S.sufQs i.val * S.Δ i := by
  unfold suf1mD sufQs Δ
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [S.hD_fac j]; ring

private lemma sufQs_step (i : Fin S.r_derog) :
    S.sufQs i.val = S.qs i.castSucc * S.sufQs (i.val + 1) := by
  unfold sufQs
  have hsplit : Finset.univ.filter (fun j : Fin S.r_derog => i.val ≤ j.val) =
      insert i (Finset.univ.filter (fun j : Fin S.r_derog => i.val + 1 ≤ j.val)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; rcases eq_or_lt_of_le h with heq | hlt
      · left; exact Fin.ext heq.symm
      · right; omega
    · rintro (rfl | hlt); · exact le_rfl
      · omega
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin S.r_derog => i.val + 1 ≤ j.val) := by
    simp
  rw [hsplit, Finset.prod_insert hnotmem]

private lemma sufQs_end : S.sufQs S.r_derog = 1 := by
  unfold sufQs
  have hempty : Finset.univ.filter (fun j : Fin S.r_derog => S.r_derog ≤ j.val) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := j.isLt; omega
  rw [hempty, Finset.prod_empty]

private lemma suf1mD_end : S.suf1mD S.r_derog = 1 := by
  unfold suf1mD
  have hempty : Finset.univ.filter (fun j : Fin S.r_derog => S.r_derog ≤ j.val) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := j.isLt; omega
  rw [hempty, Finset.prod_empty]

private lemma prefU_zero : S.prefU 0 = 1 := by
  unfold prefU
  have hempty : Finset.univ.filter (fun ℓ : Fin S.r_derog => ℓ.val < 0) = ∅ := by
    ext ℓ; simp
  rw [hempty, Finset.prod_empty]

private lemma prefU_step (i : Fin S.r_derog) :
    S.prefU (i.val + 1) = S.prefU i.val * S.Us i := by
  unfold prefU
  have hsplit : Finset.univ.filter (fun ℓ : Fin S.r_derog => ℓ.val < i.val + 1) =
      insert i (Finset.univ.filter (fun ℓ : Fin S.r_derog => ℓ.val < i.val)) := by
    ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
      · right; exact hlt
      · left; exact Fin.ext heq
    · rintro (rfl | hlt); · omega
      · omega
  have hnotmem : i ∉ Finset.univ.filter (fun ℓ : Fin S.r_derog => ℓ.val < i.val) := by simp
  rw [hsplit, Finset.prod_insert hnotmem, mul_comm]

private lemma prefHU_zero : S.prefHU 0 = 1 := by
  unfold prefHU
  have hempty : Finset.univ.filter (fun ℓ : Fin S.r_derog => ℓ.val < 0) = ∅ := by
    ext ℓ; simp
  rw [hempty, Finset.prod_empty]

private lemma prefHU_step (i : Fin S.r_derog) :
    S.prefHU (i.val + 1) = S.prefHU i.val * S.hU i := by
  unfold prefHU
  have hsplit : Finset.univ.filter (fun ℓ : Fin S.r_derog => ℓ.val < i.val + 1) =
      insert i (Finset.univ.filter (fun ℓ : Fin S.r_derog => ℓ.val < i.val)) := by
    ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
      · right; exact hlt
      · left; exact Fin.ext heq
    · rintro (rfl | hlt); · omega
      · omega
  have hnotmem : i ∉ Finset.univ.filter (fun ℓ : Fin S.r_derog => ℓ.val < i.val) := by simp
  rw [hsplit, Finset.prod_insert hnotmem, mul_comm]

private lemma Δ_eq_Dhat_mul_Hpoly_succ (i : Fin S.r_derog) (hi : i.val + 1 < S.r_derog) :
    S.Δ i = S.Dhat_polys i * S.Hpoly ⟨i.val + 1, hi⟩ := by
  unfold Δ Hpoly hDPrev
  have hcond : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ S.r_derog := ⟨by omega, le_of_lt hi⟩
  have hfin : (⟨i.val + 1 - 1, by omega⟩ : Fin S.r_derog) = i := Fin.ext (by simp)
  simp only [hcond, and_self, ↓reduceDIte, hfin]
  have hsplit : Finset.univ.filter (fun j : Fin S.r_derog => i.val ≤ j.val) =
      insert i (Finset.univ.filter (fun j : Fin S.r_derog => i.val + 1 ≤ j.val)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; rcases eq_or_lt_of_le h with heq | hlt
      · left; exact Fin.ext heq.symm
      · right; omega
    · rintro (rfl | hlt); · exact le_rfl
      · omega
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin S.r_derog => i.val + 1 ≤ j.val) := by simp
  rw [hsplit, Finset.prod_insert hnotmem]
  unfold Δ; ring

private lemma Hpoly_zero_eq_Δ : S.Hpoly ⟨0, S.hr⟩ = S.Δ ⟨0, S.hr⟩ := by
  unfold Hpoly hDPrev; simp

private lemma prefHU_isCoprime_Hpoly (i : Fin S.r_derog) :
    IsCoprime (S.prefHU i.val) (S.Hpoly i) := by
  unfold prefHU Hpoly Δ
  apply IsCoprime.prod_left
  intro ℓ _
  apply IsCoprime.mul_right
  · unfold hDPrev; split_ifs with h
    · exact S.hcop_hU_hD ℓ ⟨i.val - 1, by omega⟩
    · exact isCoprime_one_right
  · apply IsCoprime.prod_right
    intro j _
    exact (S.hcop_hU_hD ℓ j).mul_right (S.hcop_hU_Dhat ℓ j)

private lemma qs_isCoprime_Δ (i : Fin S.r_derog) :
    IsCoprime (S.qs i.castSucc) (S.Δ i) := by
  have hqdvd : S.qs i.castSucc ∣ S.q := by
    rw [S.hq_prod]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i.castSucc)
  unfold Δ
  apply IsCoprime.prod_right
  intro j _
  have h1 : IsCoprime (S.qs i.castSucc) (S.hD j) := (S.hcop_q_hD j).of_isCoprime_of_dvd_left hqdvd
  have h2 : IsCoprime (S.qs i.castSucc) (S.Dhat_polys j) := (S.hcop_q_Dhat j).of_isCoprime_of_dvd_left hqdvd
  exact h1.mul_right h2

/-- Core uniform residue + `O(η^M)` remainder engine for every stage `i : Fin r_derog`:
given `Hpoly i ∣ (X^M * X^i * prefHU i * Num + qRem i)`, produces `Poly, Q ∈ ℝ[X]` with
`Num.map K2R = Poly * (Hpoly i)_R + C(C_hat i * ρD i^M) * HStar i + (1 - C(ρD i) * X) * Q`,
`deg Q < deg(HStar i)`, `|Q.coeff j| ≤ C_Q * (η i)^M` (`C_Q` independent of `M, Num`),
and `Num.natDegree ≤ d + (Hpoly i).natDegree → Poly.natDegree ≤ d`. -/
private lemma div_poly_of_Hpoly_dvd (i : Fin S.r_derog) :
    ∃ C_Q : ℝ, 0 ≤ C_Q ∧ ∀ (M : ℕ) (Num : Polynomial K),
      S.Hpoly i ∣ (Polynomial.X ^ M * Polynomial.X ^ i.val * S.prefHU i.val * Num + S.qRem i.val) →
      ∃ Poly Q : Polynomial ℝ,
        Num.map S.K2R =
          Poly * (S.Hpoly i).map S.K2R +
          Polynomial.C (S.C_hat i * (S.ρD i) ^ M) * S.HStar i +
          (1 - Polynomial.C (S.ρD i) * Polynomial.X) * Q ∧
        (((S.HStar i).natDegree = 0 ∧ Q = 0) ∨ Q.natDegree < (S.HStar i).natDegree) ∧
        (∀ j : ℕ, |Q.coeff j| ≤ C_Q * (S.η i) ^ M) ∧
        (∀ d : ℕ, Num.natDegree ≤ d + (S.Hpoly i).natDegree → Poly.natDegree ≤ d) := by
  let H_R : Polynomial ℝ := (S.Hpoly i).map S.K2R
  let lin : Polynomial ℝ := 1 - Polynomial.C (S.ρD i) * Polynomial.X
  have hH_fac : H_R = lin * S.HStar i := S.Hpoly_map_eq i
  have hlin_deg : lin.natDegree = 1 := by
    have hρ : S.ρD i ≠ 0 := (S.ρD_pos i).ne'
    have hC : (Polynomial.C (S.ρD i) * Polynomial.X : Polynomial ℝ).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul hρ, Polynomial.natDegree_X]
    dsimp only [lin]
    rw [sub_eq_add_neg, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_neg, hC]
    · rw [Polynomial.natDegree_neg, hC, Polynomial.natDegree_one]; omega
  have hlin_ne : lin ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hlin_deg; omega
  have hHStar_ne : S.HStar i ≠ 0 := fun h => S.HStar_coeff0_ne_zero i (by simp [h])
  have hHR_ne : H_R ≠ 0 := by rw [hH_fac]; exact mul_ne_zero hlin_ne hHStar_ne
  have hHR_deg : H_R.natDegree = 1 + (S.HStar i).natDegree := by
    rw [hH_fac, Polynomial.natDegree_mul hlin_ne hHStar_ne, hlin_deg]
  have hHR_deg_eq : H_R.natDegree = (S.Hpoly i).natDegree :=
    Polynomial.natDegree_map_eq_of_injective Subtype.val_injective _
  -- Coprimality of U = (X^i * prefHU i)_R * lin with HStar i
  let U : Polynomial ℝ := (Polynomial.X ^ i.val * S.prefHU i.val).map S.K2R * lin
  have hcop_U : IsCoprime U (S.HStar i) := by
    dsimp only [U]
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    have h1 : IsCoprime (Polynomial.X ^ i.val : Polynomial ℝ) (S.HStar i) :=
      (isCoprime_X_of_coeff_zero_ne_zero (S.HStar i) (S.HStar_coeff0_ne_zero i)).pow_left
    have h2 : IsCoprime ((S.prefHU i.val).map S.K2R) (S.HStar i) := by
      have hcop_H := isCoprime_map_K2R (S.prefHU_isCoprime_Hpoly i)
      exact hcop_H.of_isCoprime_of_dvd_right ⟨lin, by change H_R = S.HStar i * lin; rw [hH_fac, mul_comm]⟩
    have h3 : IsCoprime lin (S.HStar i) :=
      isCoprime_one_sub_C_X (S.ρD i) (S.ρD_pos i) (S.HStar i) (S.HStar_eval_pos i).ne'
    exact (h1.mul_left h2).mul_left h3
  rcases cancel_unit_mod_H hcop_U ((S.qRem i.val).map S.K2R) with ⟨B', hB'⟩
  rcases poly_mod_inv_X_pow_bound (S.HStar i) B' (S.η i) (S.η_spec i).1
      (S.HStar_coeff0_ne_zero i) (S.η_spec i).2.2 with ⟨C_Q, hC_Q_nn, hQ_bd⟩
  let H_mon : Polynomial ℝ := Polynomial.C H_R.leadingCoeff⁻¹ * H_R
  have hH_mon : H_mon.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hHR_ne)]
  have hH_mon_deg : H_mon.natDegree = H_R.natDegree :=
    Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hHR_ne))
  refine ⟨C_Q, hC_Q_nn, fun M Num hdvd => ?_⟩
  let Num_R : Polynomial ℝ := Num.map S.K2R
  let R : Polynomial ℝ := Num_R %ₘ H_mon
  let Poly : Polynomial ℝ := Polynomial.C H_R.leadingCoeff⁻¹ * (Num_R /ₘ H_mon)
  have hNum_split : Num_R = Poly * H_R + R := by
    have hdiv := Polynomial.modByMonic_add_div Num_R H_mon
    dsimp only [R, Poly, H_mon] at hdiv ⊢
    linear_combination hdiv.symm
  have hR_deg : R.natDegree < H_R.natDegree := by
    by_cases hR0 : R = 0
    · rw [hR0, Polynomial.natDegree_zero, hHR_deg]; omega
    · have hlt := Polynomial.degree_modByMonic_lt Num_R hH_mon
      rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hH_mon.ne_zero, hH_mon_deg] at hlt
      exact_mod_cast hlt
  -- Map divisibility to ℝ and reduce Num_R to R mod H_R
  have hdvd_R : H_R ∣ (Polynomial.X ^ M * (Polynomial.X ^ i.val * S.prefHU i.val).map S.K2R * R +
      (S.qRem i.val).map S.K2R) := by
    rcases hdvd with ⟨qK, hqK⟩
    have hm := congrArg (Polynomial.map S.K2R) hqK
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] at hm
    have hqR : Polynomial.X ^ M * (Polynomial.X ^ i.val * (S.prefHU i.val).map S.K2R) * Num_R +
        (S.qRem i.val).map S.K2R = H_R * qK.map S.K2R := by
      simpa [H_R, Num_R, mul_assoc] using hm
    refine ⟨qK.map S.K2R - Polynomial.X ^ M * (Polynomial.X ^ i.val * (S.prefHU i.val).map S.K2R) * Poly, ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    linear_combination hqR - Polynomial.X ^ M * (Polynomial.X ^ i.val * (S.prefHU i.val).map S.K2R) * hNum_split
  -- Evaluate at t₀ = 1 / ρD i to pin down R(t₀) = (C_hat i * ρD i ^ M) * HStar i (t₀)!
  let t₀ : ℝ := 1 / S.ρD i
  have hlin_t₀ : lin.eval t₀ = 0 := by
    dsimp only [lin, t₀]; simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    field_simp [(S.ρD_pos i).ne']; ring
  have hHR_t₀ : H_R.eval t₀ = 0 := by rw [hH_fac, Polynomial.eval_mul, hlin_t₀, zero_mul]
  have hR_eval : R.eval t₀ = (S.C_hat i * (S.ρD i) ^ M) * (S.HStar i).eval t₀ := by
    rcases hdvd_R with ⟨q₀, hq₀⟩
    have hev := congrArg (Polynomial.eval t₀) hq₀
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, hHR_t₀, zero_mul] at hev
    have ht₀_pow_ne : t₀ ^ M ≠ 0 := pow_ne_zero _ (one_div_pos.mpr (S.ρD_pos i)).ne'
    have ht₀i_ne : t₀ ^ i.val ≠ 0 := pow_ne_zero _ (one_div_pos.mpr (S.ρD_pos i)).ne'
    have hHU_ne : ((S.prefHU i.val).map S.K2R).eval t₀ ≠ 0 :=
      (S.prefHU_eval_pos i t₀ (one_div_pos.mpr (S.ρD_pos i))).ne'
    have hHS_ne : (S.HStar i).eval t₀ ≠ 0 := (S.HStar_eval_pos i).ne'
    have hprod_t₀ : t₀ ^ M * (S.ρD i) ^ M = 1 := by
      rw [← mul_pow]; dsimp only [t₀]; rw [one_div, inv_mul_cancel₀ (S.ρD_pos i).ne', one_pow]
    unfold C_hat
    change R.eval t₀ =
      (-((S.qRem i.val).map S.K2R).eval t₀ / (t₀ ^ i.val * ((S.prefHU i.val).map S.K2R).eval t₀ * (S.HStar i).eval t₀) *
        (S.ρD i) ^ M) * (S.HStar i).eval t₀
    apply mul_left_cancel₀ (mul_ne_zero ht₀_pow_ne (mul_ne_zero ht₀i_ne hHU_ne))
    have hL : t₀ ^ M * (t₀ ^ i.val * ((S.prefHU i.val).map S.K2R).eval t₀) * R.eval t₀ =
        -((S.qRem i.val).map S.K2R).eval t₀ := by linarith
    have hR_val : R.eval t₀ =
        -((S.qRem i.val).map S.K2R).eval t₀ * (S.ρD i) ^ M /
          (t₀ ^ i.val * ((S.prefHU i.val).map S.K2R).eval t₀) := by
      have h1 : t₀ ^ i.val * ((S.prefHU i.val).map S.K2R).eval t₀ * R.eval t₀ =
          -((S.qRem i.val).map S.K2R).eval t₀ * (S.ρD i) ^ M := by
        calc t₀ ^ i.val * ((S.prefHU i.val).map S.K2R).eval t₀ * R.eval t₀
            = (t₀ ^ M * (S.ρD i) ^ M) * (t₀ ^ i.val * ((S.prefHU i.val).map S.K2R).eval t₀ * R.eval t₀) := by
                rw [hprod_t₀, one_mul]
          _ = (t₀ ^ M * (t₀ ^ i.val * ((S.prefHU i.val).map S.K2R).eval t₀) * R.eval t₀) * (S.ρD i) ^ M := by ring
          _ = -((S.qRem i.val).map S.K2R).eval t₀ * (S.ρD i) ^ M := by rw [hL]
      exact eq_div_of_mul_eq (mul_ne_zero ht₀i_ne hHU_ne) (by linarith)
    rw [hR_val]
    field_simp [ht₀i_ne, hHU_ne, hHS_ne]
  -- Factor lin out of R - C(C_hat i * ρD i ^ M) * HStar i
  let diff : Polynomial ℝ := R - Polynomial.C (S.C_hat i * (S.ρD i) ^ M) * S.HStar i
  have hdiff_t₀ : diff.eval t₀ = 0 := by
    dsimp only [diff]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hR_eval, sub_self]
  rcases Polynomial.dvd_iff_isRoot.mpr hdiff_t₀ with ⟨Q₀, hQ₀⟩
  let Q : Polynomial ℝ := Polynomial.C (-(S.ρD i)⁻¹) * Q₀
  have hR_eq : R = Polynomial.C (S.C_hat i * (S.ρD i) ^ M) * S.HStar i + lin * Q := by
    have hlin_eq : Polynomial.X - Polynomial.C t₀ = lin * Polynomial.C (-(S.ρD i)⁻¹) := by
      dsimp only [lin, t₀]
      rw [sub_mul, one_mul, mul_assoc, mul_comm Polynomial.X, ← mul_assoc, ← map_mul,
        mul_neg, mul_inv_cancel₀ (S.ρD_pos i).ne']
      simp only [map_neg, map_one, one_div]; ring
    have hdiff_eq : diff = lin * Q := by dsimp only [Q]; rw [hQ₀, hlin_eq]; ring
    dsimp only [diff] at hdiff_eq; linear_combination hdiff_eq
  have hQ_deg : ((S.HStar i).natDegree = 0 ∧ Q = 0) ∨ Q.natDegree < (S.HStar i).natDegree := by
    have hdiff_deg : diff.natDegree ≤ (S.HStar i).natDegree := by
      dsimp only [diff]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by omega) ?_)
      exact Polynomial.natDegree_C_mul_le _ _
    by_cases hQ0 : Q = 0
    · by_cases hHS0 : (S.HStar i).natDegree = 0
      · exact Or.inl ⟨hHS0, hQ0⟩
      · exact Or.inr (by rw [hQ0, Polynomial.natDegree_zero]; omega)
    · have hlinQ_deg : (lin * Q).natDegree = 1 + Q.natDegree := by
        rw [Polynomial.natDegree_mul hlin_ne hQ0, hlin_deg]
      have hdiff_eq : diff = lin * Q := by dsimp only [diff]; linear_combination hR_eq
      rw [hdiff_eq, hlinQ_deg] at hdiff_deg
      exact Or.inr (by omega)
  have hQ_dvd_U : S.HStar i ∣ (Polynomial.X ^ M * U * Q + (S.qRem i.val).map S.K2R) := by
    have hHS_dvd_R : S.HStar i ∣ (Polynomial.X ^ M * (Polynomial.X ^ i.val * S.prefHU i.val).map S.K2R * R +
        (S.qRem i.val).map S.K2R) := dvd_trans ⟨lin, by rw [hH_fac]; ring⟩ hdvd_R
    have h1 : Polynomial.X ^ M * U * Q + (S.qRem i.val).map S.K2R =
        (Polynomial.X ^ M * (Polynomial.X ^ i.val * S.prefHU i.val).map S.K2R * R + (S.qRem i.val).map S.K2R) -
        (Polynomial.X ^ M * (Polynomial.X ^ i.val * S.prefHU i.val).map S.K2R *
          Polynomial.C (S.C_hat i * (S.ρD i) ^ M)) * S.HStar i := by
      dsimp only [U]; rw [hR_eq]; ring
    rw [h1]; exact dvd_sub hHS_dvd_R (dvd_mul_left (S.HStar i) _)
  have hQ_dvd_B' : S.HStar i ∣ (Polynomial.X ^ M * Q - B') := hB' M Q hQ_dvd_U
  refine ⟨Poly, Q, ?_, hQ_deg, hQ_bd M Q hQ_deg hQ_dvd_B', fun d hdeg => ?_⟩
  · change Num_R = Poly * H_R + Polynomial.C (S.C_hat i * S.ρD i ^ M) * S.HStar i + lin * Q
    rw [hNum_split, hR_eq, add_assoc]
  · by_cases hPoly0 : Poly = 0
    · rw [hPoly0, Polynomial.natDegree_zero]; exact Nat.zero_le d
    · have hPH_deg : (Poly * H_R).natDegree = Poly.natDegree + H_R.natDegree :=
        Polynomial.natDegree_mul hPoly0 hHR_ne
      have hNum_deg : Num_R.natDegree = Poly.natDegree + H_R.natDegree := by
        rw [hNum_split, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hPH_deg]
      have hNum_map : Num_R.natDegree = Num.natDegree :=
        Polynomial.natDegree_map_eq_of_injective Subtype.val_injective _
      omega

private lemma geomSeries_mul_one_sub (r : ℝ) :
    PowerSeries.mk (fun n => r ^ n) * ((1 - Polynomial.C r * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) = 1 := by
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  cases n with
  | zero =>
    simp
  | succ k =>
    have hlin_c : ∀ m : ℕ, PowerSeries.coeff m ((1 - Polynomial.C r * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) =
        if m = 0 then 1 else if m = 1 then -r else 0 := fun m => by
      rw [Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul]
      cases m with
      | zero => simp
      | succ m' => cases m' with
        | zero => simp
        | succ m'' => simp [Polynomial.coeff_X]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      PowerSeries.coeff a (PowerSeries.mk (fun j => r ^ j)) *
      PowerSeries.coeff b ((1 - Polynomial.C r * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ))]
    simp_rw [PowerSeries.coeff_mk, hlin_c]
    have hsplit : ∑ i ∈ Finset.range (k + 1 + 1),
          r ^ i * (if k + 1 - i = 0 then 1 else if k + 1 - i = 1 then -r else 0) =
        r ^ k * (-r) + r ^ (k + 1) * 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hrest : ∑ i ∈ Finset.range k,
            r ^ i * (if k + 1 - i = 0 then 1 else if k + 1 - i = 1 then -r else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have := Finset.mem_range.mp hi
          have h1 : k + 1 - i ≠ 0 := by omega
          have h2 : k + 1 - i ≠ 1 := by omega
          simp [h1, h2]
      rw [hrest, zero_add]
      have h1 : k + 1 - k = 1 := by omega
      simp [h1]
    rw [hsplit, pow_succ]; ring

private lemma series_decomp_of_Hpoly_eq (i : Fin S.r_derog)
    (Num : Polynomial K) (S_hat : PowerSeries K) (Poly Q : Polynomial ℝ) (c : ℝ)
    (hSH : S_hat * (S.Hpoly i : PowerSeries K) = (Num : PowerSeries K))
    (hdecomp : Num.map S.K2R =
      Poly * (S.Hpoly i).map S.K2R +
      Polynomial.C c * S.HStar i +
      (1 - Polynomial.C (S.ρD i) * Polynomial.X) * Q) :
    PowerSeries.map S.K2R S_hat =
      (Poly : PowerSeries ℝ) +
      PowerSeries.C c * PowerSeries.mk (fun n => (S.ρD i) ^ n) +
      (Q : PowerSeries ℝ) * (S.HStar i : PowerSeries ℝ)⁻¹ := by
  have hH_cc : PowerSeries.constantCoeff (((S.Hpoly i).map S.K2R : Polynomial ℝ) : PowerSeries ℝ) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_map]
    exact (map_ne_zero_iff S.K2R Subtype.val_injective).mpr (S.Hpoly_coeff0_ne_zero i)
  have hHS_cc : PowerSeries.constantCoeff (S.HStar i : PowerSeries ℝ) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe]; exact S.HStar_coeff0_ne_zero i
  have hmap_poly : ∀ P : Polynomial K,
      PowerSeries.map S.K2R (P : PowerSeries K) = ((P.map S.K2R : Polynomial ℝ) : PowerSeries ℝ) := fun P => by
    ext n; simp [PowerSeries.coeff_map, Polynomial.coeff_coe]
  have hLHS_mul : PowerSeries.map S.K2R S_hat * (((S.Hpoly i).map S.K2R : Polynomial ℝ) : PowerSeries ℝ) =
      ((Num.map S.K2R : Polynomial ℝ) : PowerSeries ℝ) := by
    have h1 := congrArg (PowerSeries.map S.K2R) hSH
    rw [map_mul, hmap_poly, hmap_poly] at h1
    exact h1
  have hRHS_mul : ((Poly : PowerSeries ℝ) +
        PowerSeries.C c * PowerSeries.mk (fun n => (S.ρD i) ^ n) +
        (Q : PowerSeries ℝ) * (S.HStar i : PowerSeries ℝ)⁻¹) *
        (((S.Hpoly i).map S.K2R : Polynomial ℝ) : PowerSeries ℝ) =
      ((Num.map S.K2R : Polynomial ℝ) : PowerSeries ℝ) := by
    rw [hdecomp, Polynomial.coe_add, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_mul, Polynomial.coe_C, S.Hpoly_map_eq i, Polynomial.coe_mul]
    have hgeom := geomSeries_mul_one_sub (S.ρD i)
    have hinv := PowerSeries.inv_mul_cancel (S.HStar i : PowerSeries ℝ) hHS_cc
    calc ((Poly : PowerSeries ℝ) + PowerSeries.C c * PowerSeries.mk (fun n => (S.ρD i) ^ n) +
            (Q : PowerSeries ℝ) * (S.HStar i : PowerSeries ℝ)⁻¹) *
            (((1 - Polynomial.C (S.ρD i) * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) * (S.HStar i : PowerSeries ℝ))
        = (Poly : PowerSeries ℝ) *
            (((1 - Polynomial.C (S.ρD i) * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) * (S.HStar i : PowerSeries ℝ)) +
          PowerSeries.C c *
            (PowerSeries.mk (fun n => (S.ρD i) ^ n) * ((1 - Polynomial.C (S.ρD i) * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ)) *
            (S.HStar i : PowerSeries ℝ) +
          ((1 - Polynomial.C (S.ρD i) * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) * (Q : PowerSeries ℝ) *
            ((S.HStar i : PowerSeries ℝ)⁻¹ * (S.HStar i : PowerSeries ℝ)) := by ring
      _ = (Poly : PowerSeries ℝ) *
            (((1 - Polynomial.C (S.ρD i) * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) * (S.HStar i : PowerSeries ℝ)) +
          PowerSeries.C c * (S.HStar i : PowerSeries ℝ) +
          ((1 - Polynomial.C (S.ρD i) * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) * (Q : PowerSeries ℝ) := by
            rw [hgeom, mul_one, hinv, mul_one]
  have heq : (PowerSeries.map S.K2R S_hat -
        ((Poly : PowerSeries ℝ) + PowerSeries.C c * PowerSeries.mk (fun n => (S.ρD i) ^ n) +
          (Q : PowerSeries ℝ) * (S.HStar i : PowerSeries ℝ)⁻¹)) *
      (((S.Hpoly i).map S.K2R : Polynomial ℝ) : PowerSeries ℝ) = 0 := by
    rw [sub_mul, hLHS_mul, hRHS_mul, sub_self]
  have h0 : PowerSeries.map S.K2R S_hat -
        ((Poly : PowerSeries ℝ) + PowerSeries.C c * PowerSeries.mk (fun n => (S.ρD i) ^ n) +
          (Q : PowerSeries ℝ) * (S.HStar i : PowerSeries ℝ)⁻¹) = 0 := by
    have hmul := congrArg (· * (((S.Hpoly i).map S.K2R : Polynomial ℝ) : PowerSeries ℝ)⁻¹) heq
    rw [mul_assoc, PowerSeries.mul_inv_cancel _ hH_cc, mul_one, zero_mul] at hmul
    exact hmul
  exact sub_eq_zero.mp h0

/-- Exponential asymptotics for `α n`: `|(α n : ℝ) - C₀ * μ^n| ≤ B₀ * θ'^n` (`0 < θ' < μ`, `0 < C₀`). -/
private lemma α_asymp :
    ∃ C₀ θ' B₀ : ℝ, 0 < C₀ ∧ 0 < θ' ∧ θ' < S.μ ∧ 0 ≤ B₀ ∧
      ∀ n : ℕ, 1 ≤ n → |((S.α n : K) : ℝ) - C₀ * S.μ ^ n| ≤ B₀ * θ' ^ n := by
  have hd0R_deg : (S.d0.map S.K2R).natDegree = S.d0.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Subtype.val_injective _
  have hd0R_0 : (S.d0.map S.K2R).coeff 0 = 0 := by rw [Polynomial.coeff_map, S.hd0_0, map_zero]
  have hd0R_nn : ∀ j : ℕ, 0 ≤ (S.d0.map S.K2R).coeff j := fun j => by
    rw [Polynomial.coeff_map]; exact S.hd0_nonneg j
  have hd0R_top : 0 < (S.d0.map S.K2R).coeff (S.d0.map S.K2R).natDegree := by
    rw [hd0R_deg, Polynomial.coeff_map]; exact S.hd0_top
  rcases one_sub_D_div_linear_pos (S.d0.map S.K2R) (by rw [hd0R_deg]; exact S.hd0_deg)
      hd0R_0 hd0R_nn hd0R_top S.μ S.μ_pos S.hd0_root.1 with
    ⟨P_d0, hPd0_fac, hPd0_deg, hPd0_pos, _⟩
  rw [hd0R_deg] at hPd0_deg hPd0_pos
  let H_μ : Polynomial ℝ := S.P_K.map S.K2R * P_d0 * (S.suf1mD 0).map S.K2R
  have h1md0_fac : (1 - S.d0).map S.K2R = (1 - Polynomial.C S.μ * Polynomial.X) * P_d0 := by
    rw [Polynomial.map_sub, Polynomial.map_one, hPd0_fac]
  -- Positivity of H_μ at t₀ = 1 / μ
  let t₀ : ℝ := 1 / S.μ
  have ht₀_pos : 0 < t₀ := one_div_pos.mpr S.μ_pos
  have hPK_pos : 0 < (S.P_K.map S.K2R).eval t₀ := by
    unfold P_K
    rw [Polynomial.map_prod, Polynomial.eval_prod]
    apply Finset.prod_pos
    intro j _
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hlt1 : ((S.ws j : K) : ℝ) < S.μ ^ (S.ks j) := by
      have h1 := (S.hws_pos j).2
      have h2 : (S.ρD ⟨S.r_derog - 1, Nat.sub_lt S.hr Nat.zero_lt_one⟩) ^ (S.ks j) < S.μ ^ (S.ks j) :=
        pow_lt_pow_left₀ (S.hμ_gt _) (S.ρD_pos _).le (by have := S.hks_pos j; omega : S.ks j ≠ 0)
      exact lt_trans h1 h2
    have hdiv : ((S.ws j : K) : ℝ) * t₀ ^ (S.ks j) < 1 := by
      dsimp only [t₀]; rw [one_div, inv_pow, ← div_eq_mul_inv]
      exact (div_lt_one (pow_pos S.μ_pos _)).mpr hlt1
    change 0 < 1 - ((S.ws j : K) : ℝ) * t₀ ^ S.ks j
    linarith
  have hPd0_eval_pos : 0 < P_d0.eval t₀ := by
    apply eval_pos_of_pos_coeffs P_d0 _ t₀ ht₀_pos
    intro j hj; have := S.hd0_deg; exact hPd0_pos j (by omega)
  have hsuf_pos : 0 < ((S.suf1mD 0).map S.K2R).eval t₀ := by
    unfold suf1mD
    rw [Polynomial.map_prod, Polynomial.eval_prod]
    apply Finset.prod_pos
    intro i _
    rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.eval_sub, Polynomial.eval_one]
    have ht_lt : t₀ < 1 / S.ρD i := one_div_lt_one_div_of_lt (S.ρD_pos i) (S.hμ_gt i)
    have hDi_lt1 : ((S.D_polys i).map S.K2R).eval t₀ < 1 := by
      conv_rhs => rw [← (S.hD_roots i).1]
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
      have hdeg_eq : ((S.D_polys i).map S.K2R).natDegree = (S.D_polys i).natDegree :=
        Polynomial.natDegree_map_eq_of_injective Subtype.val_injective _
      apply Finset.sum_lt_sum
      · intro r _
        rw [Polynomial.coeff_map]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀_pos.le ht_lt.le r) ((S.hD_pos_coeffs i).2.1 r)
      · refine ⟨((S.D_polys i).map S.K2R).natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
        rw [Polynomial.coeff_map, hdeg_eq]
        have hposi := S.D_polys_natDegree_pos i
        exact mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ ht_lt ht₀_pos.le (by omega : (S.D_polys i).natDegree ≠ 0))
          (S.hD_pos_coeffs i).2.2
    linarith
  have hHμ_eval_pos : 0 < H_μ.eval t₀ := by
    dsimp only [H_μ]; rw [Polynomial.eval_mul, Polynomial.eval_mul]
    exact mul_pos (mul_pos hPK_pos hPd0_eval_pos) hsuf_pos
  have hHμ_0 : H_μ.coeff 0 ≠ 0 := by
    have hPK0 : (S.P_K.map S.K2R).coeff 0 = 1 := by
      unfold P_K
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.map_prod, Polynomial.eval_prod]
      apply Finset.prod_eq_one; intro j _
      have hkj := S.hks_pos j
      simp [zero_pow (by omega : S.ks j ≠ 0)]
    have hPd00 : P_d0.coeff 0 ≠ 0 := (hPd0_pos 0 S.hd0_deg).ne'
    have hsuf0 : ((S.suf1mD 0).map S.K2R).coeff 0 = 1 := by
      unfold suf1mD
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.map_prod, Polynomial.eval_prod]
      apply Finset.prod_eq_one; intro i _
      rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.eval_sub, Polynomial.eval_one,
        ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, (S.hD_pos_coeffs i).1, map_zero, sub_zero]
    dsimp only [H_μ]; rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, hPK0, hsuf0, one_mul, mul_one]
    exact hPd00
  have hHμ_roots : ∀ ζ : ℂ, (H_μ.map Complex.ofRealHom).eval ζ = 0 → 1 / S.μ < ‖ζ‖ := by
    intro ζ hζ
    have hcomp : ∀ P : Polynomial K, (P.map S.K2R).map Complex.ofRealHom = P.map S.K2C := fun P => by
      rw [Polynomial.map_map]
    dsimp only [H_μ] at hζ
    simp only [Polynomial.map_mul, Polynomial.eval_mul, hcomp] at hζ
    rcases mul_eq_zero.mp hζ with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · -- Root of P_K: 1 - w_j * ζ^{k_j} = 0
        unfold P_K at h1
        rw [Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h1
        rcases h1 with ⟨j, _, hj0⟩
        simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hj0
        have heq : (((S.ws j : K) : ℝ) : ℂ) * ζ ^ (S.ks j) = 1 := by
          have h0 := (sub_eq_zero.mp hj0).symm
          exact h0
        have hnorm := congrArg norm heq
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (S.hws_pos j).1.le, norm_one] at hnorm
        have hlt1 : ((S.ws j : K) : ℝ) < S.μ ^ (S.ks j) :=
          lt_trans (S.hws_pos j).2
            (pow_lt_pow_left₀ (S.hμ_gt _) (S.ρD_pos _).le (by have := S.hks_pos j; omega : S.ks j ≠ 0))
        have hpow_gt : (1 / S.μ) ^ (S.ks j) < ‖ζ‖ ^ (S.ks j) := by
          have hw_pos : 0 < ((S.ws j : K) : ℝ) := (S.hws_pos j).1
          have h1 : ‖ζ‖ ^ (S.ks j) = (((S.ws j : K) : ℝ))⁻¹ := eq_inv_of_mul_eq_one_right hnorm
          rw [h1, one_div, inv_pow]
          exact inv_strictAnti₀ hw_pos hlt1
        by_contra hle; push Not at hle
        have hpow_le : ‖ζ‖ ^ (S.ks j) ≤ (1 / S.μ) ^ (S.ks j) :=
          pow_le_pow_left₀ (norm_nonneg _) hle _
        linarith
      · -- Root of P_d0 ⇒ root of 1 - d0 distinct from 1 / μ
        have hd0_ev : (S.d0.map S.K2C).eval ζ = 1 := by
          have hm := congrArg (Polynomial.map Complex.ofRealHom) h1md0_fac
          have hev := congrArg (Polynomial.eval ζ) hm
          simp only [hcomp, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
            Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, h2, mul_zero] at hev
          exact (sub_eq_zero.mp hev).symm
        have hne : ζ ≠ ((1 / S.μ : ℝ) : ℂ) := by
          intro heq; subst heq
          have h0 : P_d0.eval t₀ = 0 := by
            apply Complex.ofReal_injective
            rw [← Complex.ofRealHom_eq_coe, ← Polynomial.eval_map_apply]
            simpa [t₀, Complex.ofRealHom_eq_coe] using h2
          linarith
        exact S.hd0_root.2.2 ζ hd0_ev hne
    · -- Root of suf1mD 0 = ∏ (1 - D_i)
      unfold suf1mD at h3
      rw [Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h3
      rcases h3 with ⟨i, _, hi0⟩
      rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.eval_sub, Polynomial.eval_one] at hi0
      have hDi1 : ((S.D_polys i).map S.K2C).eval ζ = 1 := (sub_eq_zero.mp hi0).symm
      have hinv_lt : 1 / S.μ < 1 / S.ρD i := one_div_lt_one_div_of_lt (S.ρD_pos i) (S.hμ_gt i)
      by_cases hzeq : ζ = ((1 / S.ρD i : ℝ) : ℂ)
      · rw [hzeq, Complex.norm_real, Real.norm_of_nonneg (one_div_pos.mpr (S.ρD_pos i)).le]
        exact hinv_lt
      · exact lt_trans hinv_lt ((S.hD_roots i).2.2 ζ hDi1 hzeq)
  rcases exists_gap_radius H_μ S.μ S.μ_pos hHμ_0 hHμ_roots with ⟨θ', hθ'_pos, hθ'_lt, hθ'_roots⟩
  let C₀ : ℝ := -(S.q.map S.K2R).eval t₀ / H_μ.eval t₀
  have hC₀_pos : 0 < C₀ := div_pos (neg_pos.mpr S.hq_neg_μ) hHμ_eval_pos
  have hroot_sum : (S.q.map S.K2R + Polynomial.C C₀ * H_μ).eval t₀ = 0 := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, C₀]
    field_simp [hHμ_eval_pos.ne']; ring
  rcases Polynomial.dvd_iff_isRoot.mpr hroot_sum with ⟨Q₀, hQ₀⟩
  let B_μ : Polynomial ℝ := Polynomial.C (-S.μ⁻¹) * Q₀
  have hB_fac : S.q.map S.K2R + Polynomial.C C₀ * H_μ = (1 - Polynomial.C S.μ * Polynomial.X) * B_μ := by
    have hlin : Polynomial.X - Polynomial.C t₀ = (1 - Polynomial.C S.μ * Polynomial.X) * Polynomial.C (-S.μ⁻¹) := by
      dsimp only [t₀]
      rw [sub_mul, one_mul, mul_assoc, mul_comm Polynomial.X, ← mul_assoc, ← map_mul,
        mul_neg, mul_inv_cancel₀ S.μ_pos.ne']
      simp only [map_neg, map_one, one_div]; ring
    dsimp only [B_μ]; rw [hQ₀, hlin]; ring
  let E_ser : PowerSeries ℝ :=
    PowerSeries.map S.K2R (1 - PowerSeries.mk S.α) + PowerSeries.C C₀ * PowerSeries.mk (fun n => S.μ ^ n)
  have hE_mul : E_ser * (H_μ : PowerSeries ℝ) = (B_μ : PowerSeries ℝ) := by
    have hmap_poly : ∀ P : Polynomial K,
        PowerSeries.map S.K2R (P : PowerSeries K) = ((P.map S.K2R : Polynomial ℝ) : PowerSeries ℝ) := fun P => by
      ext n; simp [PowerSeries.coeff_map, Polynomial.coeff_coe]
    have hFeqR : (((S.P_K.map S.K2R * (1 - S.d0).map S.K2R * (S.suf1mD 0).map S.K2R : Polynomial ℝ) : PowerSeries ℝ)) *
        PowerSeries.map S.K2R (1 - PowerSeries.mk S.α) = ((S.q.map S.K2R : Polynomial ℝ) : PowerSeries ℝ) := by
      have hm := congrArg (PowerSeries.map S.K2R) S.hF_eq
      have hsuf_eq : (∏ i : Fin S.r_derog, (1 - S.D_polys i)) = S.suf1mD 0 := by
        unfold suf1mD
        have huniv : Finset.univ.filter (fun j : Fin S.r_derog => 0 ≤ j.val) = Finset.univ := by
          ext j; simp
        rw [huniv]
      rw [hsuf_eq] at hm
      simp only [map_mul, hmap_poly, P_K] at hm ⊢
      simpa [Polynomial.coe_mul, mul_assoc] using hm
    have hprod_lin : E_ser * (H_μ : PowerSeries ℝ) *
          ((1 - Polynomial.C S.μ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) =
        (B_μ : PowerSeries ℝ) * ((1 - Polynomial.C S.μ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) := by
      have hgeom := geomSeries_mul_one_sub S.μ
      calc E_ser * (H_μ : PowerSeries ℝ) *
              ((1 - Polynomial.C S.μ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ)
          = PowerSeries.map S.K2R (1 - PowerSeries.mk S.α) *
              (((S.P_K.map S.K2R * ((1 - Polynomial.C S.μ * Polynomial.X) * P_d0) * (S.suf1mD 0).map S.K2R : Polynomial ℝ) : PowerSeries ℝ)) +
            PowerSeries.C C₀ * (PowerSeries.mk (fun n => S.μ ^ n) *
              ((1 - Polynomial.C S.μ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ)) * (H_μ : PowerSeries ℝ) := by
              dsimp only [E_ser, H_μ]; simp only [Polynomial.coe_mul]; ring
        _ = ((S.q.map S.K2R : Polynomial ℝ) : PowerSeries ℝ) +
            PowerSeries.C C₀ * (H_μ : PowerSeries ℝ) := by
              rw [← h1md0_fac, mul_comm (PowerSeries.map S.K2R _), hFeqR, hgeom, mul_one]
        _ = (((S.q.map S.K2R + Polynomial.C C₀ * H_μ : Polynomial ℝ) : PowerSeries ℝ)) := by
              simp [Polynomial.coe_add, Polynomial.coe_mul]
        _ = (B_μ : PowerSeries ℝ) * ((1 - Polynomial.C S.μ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) := by
              rw [hB_fac, Polynomial.coe_mul]; ring
    have hlin_cc : PowerSeries.constantCoeff ((1 - Polynomial.C S.μ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) ≠ 0 := by
      rw [Polynomial.constantCoeff_coe]; simp
    have hdiff0 : (E_ser * (H_μ : PowerSeries ℝ) - (B_μ : PowerSeries ℝ)) *
        ((1 - Polynomial.C S.μ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) = 0 := by
      rw [sub_mul, hprod_lin, sub_self]
    have h0 := congrArg (· * ((1 - Polynomial.C S.μ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ)⁻¹) hdiff0
    rw [mul_assoc, PowerSeries.mul_inv_cancel _ hlin_cc, mul_one, zero_mul] at h0
    exact sub_eq_zero.mp h0
  rcases real_rational_series_bound H_μ B_μ θ' hθ'_pos hHμ_0 hθ'_roots E_ser hE_mul with ⟨B₀, hB₀_nn, hE_bd⟩
  refine ⟨C₀, θ', B₀, hC₀_pos, hθ'_pos, hθ'_lt, hB₀_nn, fun n hn => ?_⟩
  have hcoeff : PowerSeries.coeff n E_ser = -((S.α n : K) : ℝ) + C₀ * S.μ ^ n := by
    dsimp only [E_ser]
    rw [map_add, PowerSeries.coeff_map, map_sub, PowerSeries.coeff_one,
      ite_eq_right (by omega : n ≠ 0), PowerSeries.coeff_mk, zero_sub, map_neg,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    rfl
  have h1 := hE_bd n
  rw [hcoeff] at h1
  have habs : |((S.α n : K) : ℝ) - C₀ * S.μ ^ n| = |-((S.α n : K) : ℝ) + C₀ * S.μ ^ n| := by
    rw [← abs_neg]; congr 1; ring
  rwa [habs]

/-- Prefix product `∏_{s < j} (1 - w_s X^{k_s})` for Stage 0 peeling. -/
private noncomputable def prefP (j : ℕ) : Polynomial K :=
  ∏ s : Fin S.R, if s.val < j then (1 - Polynomial.C (S.ws s) * Polynomial.X ^ (S.ks s)) else 1

/-- Suffix product `∏_{j ≤ s} (1 - w_s X^{k_s})` for Stage 0 peeling. -/
private noncomputable def sufP (j : ℕ) : Polynomial K :=
  ∏ s : Fin S.R, if j ≤ s.val then (1 - Polynomial.C (S.ws s) * Polynomial.X ^ (S.ks s)) else 1

/-- Prefix sum `∑_{s < j} k_s` for Stage 0 peeling. -/
private def prefS (j : ℕ) : ℕ :=
  ∑ s : Fin S.R, if s.val < j then S.ks s else 0

/-- Stage 0 peeling: produces `L₀` such that for all `L ≥ L₀`, explicit `a, vs, Num_0` satisfy
all initial bounds, positivity on `[0, ℓ_deg 0)`, `Hpoly 0 ∣ (X^M * Num_0 + qRem 0)`, and the
exact polynomial identity connecting the Stage 0 determinant term to `Num_0 * sufQs 0`. -/
private lemma stage0_peel :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ (a : Polynomial K) (vs : Fin S.R → Polynomial K) (Num₀ : Polynomial K),
        a.coeff 0 = 0 ∧
        (∀ m : ℕ, L ≤ m → a.coeff m = 0) ∧
        (∀ r : Fin S.R, ∀ m : ℕ, S.ks r ≤ m → (vs r).coeff m = 0) ∧
        (∀ m : ℕ, 0 ≤ ((a.coeff m : K) : ℝ)) ∧
        (∀ r : Fin S.R, ∀ m : ℕ, 0 ≤ (((vs r).coeff m : K) : ℝ)) ∧
        Num₀.natDegree ≤ S.P_max 0 + (S.Hpoly ⟨0, S.hr⟩).natDegree ∧
        S.Hpoly ⟨0, S.hr⟩ ∣
          (Polynomial.X ^ (L + S.S_R) * Polynomial.X ^ 0 * S.prefHU 0 * Num₀ + S.qRem 0) ∧
        (∀ n : ℕ, n < S.ℓ_deg 0 →
          0 ≤ ((PowerSeries.coeff n ((S.qStarPrev 0 : PowerSeries K) *
            ((Num₀ : PowerSeries K) * (S.Hpoly ⟨0, S.hr⟩ : PowerSeries K)⁻¹)) : K) : ℝ)) ∧
        (((1 - a) * S.P_K * (1 - S.d0) -
          ∑ r : Fin S.R,
            Polynomial.X ^ (L + S.prefS r.val) * vs r *
            (∏ s : Fin S.R, if r.val < s.val then (1 - Polynomial.C (S.ws s) * Polynomial.X ^ (S.ks s)) else 1) *
            (1 - S.d0)) * S.suf1mD 0 - S.q =
          Polynomial.X ^ (L + S.S_R) * (Num₀ * S.sufQs 0)) := by
  rcases S.α_asymp with ⟨C₀, θ', B₀, hC₀_pos, hθ'_pos, hθ'_lt, hB₀_nn, hα_bd⟩
  rcases S.div_poly_of_Hpoly_dvd ⟨0, S.hr⟩ with ⟨C_Q0, hC_Q0_nn, hdiv0⟩
  -- Positivity helper for coeff m (prefP j * mk α) for large m (uniform across all j ≤ R)
  have hprefP_eval_pos : ∀ j : ℕ, 0 < ((S.prefP j).map S.K2R).eval (1 / S.μ) := by
    intro j; unfold prefP
    rw [Polynomial.map_prod, Polynomial.eval_prod]
    apply Finset.prod_pos; intro s _
    split_ifs
    · simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hlt : ((S.ws s : K) : ℝ) < S.μ ^ (S.ks s) := lt_trans (S.hws_pos s).2
        (pow_lt_pow_left₀ (S.hμ_gt _) (S.ρD_pos _).le (by have := S.hks_pos s; omega : S.ks s ≠ 0))
      have hdiv : ((S.ws s : K) : ℝ) * (1 / S.μ) ^ (S.ks s) < 1 := by
        rw [one_div, inv_pow, ← div_eq_mul_inv]; exact (div_lt_one (pow_pos S.μ_pos _)).mpr hlt
      change 0 < 1 - ((S.ws s : K) : ℝ) * (1 / S.μ) ^ S.ks s
      linarith
    · simp
  -- Asymptotic formula for coeff m ((prefP j) * mk α): C₀ * (prefP j)(1/μ) * μ^m + O(θ'^m)
  have hprefP_asymp : ∀ j : ℕ, ∃ C_err : ℝ, 0 ≤ C_err ∧ ∀ m : ℕ, (S.prefP j).natDegree + 1 ≤ m →
      |((PowerSeries.coeff m ((S.prefP j : PowerSeries K) * PowerSeries.mk S.α) : K) : ℝ) -
        C₀ * ((S.prefP j).map S.K2R).eval (1 / S.μ) * S.μ ^ m| ≤ C_err * θ' ^ m := by
    intro j
    set P := S.prefP j
    let C_err : ℝ := (∑ d ∈ Finset.range (P.natDegree + 1), |((P.coeff d : K) : ℝ)| * θ'⁻¹ ^ d) * B₀
    have hCerr_nn : 0 ≤ C_err := mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hB₀_nn
    refine ⟨C_err, hCerr_nn, fun m hm => ?_⟩
    have hcoeff_sum : ((PowerSeries.coeff m ((P : PowerSeries K) * PowerSeries.mk S.α) : K) : ℝ) =
        ∑ d ∈ Finset.range (P.natDegree + 1), ((P.coeff d : K) : ℝ) * ((S.α (m - d) : K) : ℝ) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        PowerSeries.coeff a (P : PowerSeries K) * PowerSeries.coeff b (PowerSeries.mk S.α))]
      simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
      push_cast
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega : P.natDegree + 1 ≤ m + 1))
      intro d _ hnot
      rw [Finset.mem_range] at hnot
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < d), ZeroMemClass.coe_zero, zero_mul]
    have hmain_sum : C₀ * (P.map S.K2R).eval (1 / S.μ) * S.μ ^ m =
        ∑ d ∈ Finset.range (P.natDegree + 1), ((P.coeff d : K) : ℝ) * (C₀ * S.μ ^ (m - d)) := by
      have hdeg : (P.map S.K2R).natDegree = P.natDegree :=
        Polynomial.natDegree_map_eq_of_injective Subtype.val_injective _
      rw [Polynomial.eval_eq_sum_range, hdeg, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_range] at hd
      rw [Polynomial.coeff_map, one_div, inv_pow]
      have hpow : S.μ ^ m = S.μ ^ d * S.μ ^ (m - d) := by rw [← pow_add]; congr 1; omega
      change C₀ * (((P.coeff d : K) : ℝ) * (S.μ ^ d)⁻¹) * S.μ ^ m = _
      rw [hpow]; field_simp [pow_ne_zero d S.μ_pos.ne']
    rw [hcoeff_sum, hmain_sum, ← Finset.sum_sub_distrib]
    calc |∑ d ∈ Finset.range (P.natDegree + 1),
            (((P.coeff d : K) : ℝ) * ((S.α (m - d) : K) : ℝ) -
             ((P.coeff d : K) : ℝ) * (C₀ * S.μ ^ (m - d)))|
        ≤ ∑ d ∈ Finset.range (P.natDegree + 1),
            |((P.coeff d : K) : ℝ)| * |((S.α (m - d) : K) : ℝ) - C₀ * S.μ ^ (m - d)| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => ?_)
          rw [← mul_sub, abs_mul]
      _ ≤ ∑ d ∈ Finset.range (P.natDegree + 1),
            |((P.coeff d : K) : ℝ)| * (B₀ * θ' ^ (m - d)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [Finset.mem_range] at hd
          exact mul_le_mul_of_nonneg_left (hα_bd (m - d) (by omega)) (abs_nonneg _)
      _ = C_err * θ' ^ m := by
          dsimp only [C_err]; rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [Finset.mem_range] at hd
          have hpow : θ' ^ m = θ' ^ d * θ' ^ (m - d) := by rw [← pow_add]; congr 1; omega
          rw [hpow, inv_pow]; field_simp [pow_ne_zero d hθ'_pos.ne']
  -- Choose M_vs such that for all r : Fin S.R and all m ≥ M_vs, coeff m (prefP r * mk α) > 0
  have hex_Mvs : ∃ M_vs : ℕ, ∀ r : Fin S.R, ∀ m : ℕ, M_vs ≤ m →
      0 < ((PowerSeries.coeff m ((S.prefP r.val : PowerSeries K) * PowerSeries.mk S.α) : K) : ℝ) := by
    have hper : ∀ r : Fin S.R, ∃ M_r : ℕ, ∀ m : ℕ, M_r ≤ m →
        0 < ((PowerSeries.coeff m ((S.prefP r.val : PowerSeries K) * PowerSeries.mk S.α) : K) : ℝ) := by
      intro r
      rcases hprefP_asymp r.val with ⟨C_err, hCerr_nn, hbd⟩
      rcases exists_exp_dominate (mul_pos hC₀_pos (hprefP_eval_pos r.val)) hCerr_nn hθ'_pos hθ'_lt with ⟨M₁, hM₁⟩
      refine ⟨max M₁ ((S.prefP r.val).natDegree + 1), fun m hm => ?_⟩
      have h1 := hbd m (le_trans (le_max_right _ _) hm)
      have h2 := hM₁ m (le_trans (le_max_left _ _) hm)
      have h3 := (abs_sub_le_iff.mp h1).2
      linarith
    choose M_r hM_r using hper
    refine ⟨Finset.univ.sup M_r, fun r m hm => hM_r r m (le_trans (Finset.le_sup (Finset.mem_univ r)) hm)⟩
  rcases hex_Mvs with ⟨M_vs, hM_vs⟩
  -- Choose M_d0 such that for n < d0.natDegree and M ≥ M_d0, coeff n ((1 - d0) * tail_M(P_K * mk α)) > 0!
  have hex_Md0 : ∃ M_d0 : ℕ, ∀ M : ℕ, M_d0 ≤ M → ∀ n : ℕ, n < S.d0.natDegree →
      0 < ((PowerSeries.coeff n (((1 - S.d0 : Polynomial K) : PowerSeries K) *
        PowerSeries.mk (fun k => PowerSeries.coeff (M + k) ((S.P_K : PowerSeries K) * PowerSeries.mk S.α))) : K) : ℝ) := by
    have hPK_eq : S.prefP S.R = S.P_K := by
      unfold prefP P_K; refine Finset.prod_congr rfl fun s _ => by simp [s.isLt]
    rcases hprefP_asymp S.R with ⟨C_err, hCerr_nn, hbdR⟩
    rw [hPK_eq] at hbdR
    have hPK_pos : 0 < (S.P_K.map S.K2R).eval (1 / S.μ) := by rw [← hPK_eq]; exact hprefP_eval_pos S.R
    let A_d0 : ℝ := 1 + ∑ j ∈ Finset.range (S.d0.natDegree + 1), ((S.d0.coeff j : K) : ℝ)
    have hAd0_nn : 0 ≤ A_d0 := by
      have : 0 ≤ ∑ j ∈ Finset.range (S.d0.natDegree + 1), ((S.d0.coeff j : K) : ℝ) :=
        Finset.sum_nonneg fun j _ => S.hd0_nonneg j
      linarith
    have hper_n : ∀ n : Fin S.d0.natDegree, ∃ M_n : ℕ, ∀ M : ℕ, M_n ≤ M →
        0 < ((PowerSeries.coeff n.val (((1 - S.d0 : Polynomial K) : PowerSeries K) *
          PowerSeries.mk (fun k => PowerSeries.coeff (M + k) ((S.P_K : PowerSeries K) * PowerSeries.mk S.α))) : K) : ℝ) := by
      intro n
      -- Positive leading factor: c_n := C₀ * P_K(1/μ) * μ^n * (1 - ∑_{j ≤ n} d0.coeff j * μ^{-j}) > 0!
      have hrem_pos : 0 < 1 - ∑ j ∈ Finset.range (n.val + 1), ((S.d0.coeff j : K) : ℝ) * (1 / S.μ) ^ j := by
        have h1 : (S.d0.map S.K2R).eval (1 / S.μ) = 1 := S.hd0_root.1
        have hdeg : (S.d0.map S.K2R).natDegree = S.d0.natDegree :=
          Polynomial.natDegree_map_eq_of_injective Subtype.val_injective _
        rw [Polynomial.eval_eq_sum_range, hdeg] at h1
        have hsum_eq : ∑ j ∈ Finset.range (S.d0.natDegree + 1), ((S.d0.coeff j : K) : ℝ) * (1 / S.μ) ^ j = 1 := by
          simp_rw [Polynomial.coeff_map] at h1; exact h1
        have htop_pos : 0 < ((S.d0.coeff S.d0.natDegree : K) : ℝ) * (1 / S.μ) ^ S.d0.natDegree :=
          mul_pos S.hd0_top (pow_pos (one_div_pos.mpr S.μ_pos) _)
        have hsub : Finset.range (n.val + 1) ⊆ (Finset.range (S.d0.natDegree + 1)).erase S.d0.natDegree := by
          intro j hj; rw [Finset.mem_range] at hj
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
        have hle : ∑ j ∈ Finset.range (n.val + 1), ((S.d0.coeff j : K) : ℝ) * (1 / S.μ) ^ j ≤
            ∑ j ∈ (Finset.range (S.d0.natDegree + 1)).erase S.d0.natDegree,
              ((S.d0.coeff j : K) : ℝ) * (1 / S.μ) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
            mul_nonneg (S.hd0_nonneg j) (pow_nonneg (one_div_pos.mpr S.μ_pos).le _)
        have hadd := Finset.add_sum_erase (Finset.range (S.d0.natDegree + 1))
          (fun j => ((S.d0.coeff j : K) : ℝ) * (1 / S.μ) ^ j) (Finset.mem_range.mpr (Nat.lt_succ_self _))
        linarith
      let c_n : ℝ := C₀ * (S.P_K.map S.K2R).eval (1 / S.μ) * S.μ ^ n.val *
        (1 - ∑ j ∈ Finset.range (n.val + 1), ((S.d0.coeff j : K) : ℝ) * (1 / S.μ) ^ j)
      have hc_n_pos : 0 < c_n :=
        mul_pos (mul_pos (mul_pos hC₀_pos hPK_pos) (pow_pos S.μ_pos _)) hrem_pos
      let C_n : ℝ := A_d0 * max 1 (θ' ^ n.val) * C_err
      have hCn_nn : 0 ≤ C_n :=
        mul_nonneg (mul_nonneg hAd0_nn (le_trans zero_le_one (le_max_left _ _))) hCerr_nn
      rcases exists_exp_dominate hc_n_pos hCn_nn hθ'_pos hθ'_lt with ⟨M₁, hM₁⟩
      refine ⟨max M₁ (S.P_K.natDegree + 1), fun M hM => ?_⟩
      let rR : ℕ → ℝ := fun k =>
        ((PowerSeries.coeff (M + k) ((S.P_K : PowerSeries K) * PowerSeries.mk S.α) : K) : ℝ)
      have hcoeff_eq : ((PowerSeries.coeff n.val (((1 - S.d0 : Polynomial K) : PowerSeries K) *
            PowerSeries.mk (fun k => PowerSeries.coeff (M + k) ((S.P_K : PowerSeries K) * PowerSeries.mk S.α))) : K) : ℝ) =
          rR n.val - ∑ j ∈ Finset.range (n.val + 1), ((S.d0.coeff j : K) : ℝ) * rR (n.val - j) := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
          PowerSeries.coeff a ((1 - S.d0 : Polynomial K) : PowerSeries K) *
          PowerSeries.coeff b (PowerSeries.mk (fun k => PowerSeries.coeff (M + k) ((S.P_K : PowerSeries K) * PowerSeries.mk S.α))))]
        simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk, Polynomial.coeff_sub, Polynomial.coeff_one,
          sub_mul, Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single 0]
        · simp [rR]
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
      have hmain_eq : c_n * S.μ ^ M =
          C₀ * (S.P_K.map S.K2R).eval (1 / S.μ) * S.μ ^ (M + n.val) -
          ∑ j ∈ Finset.range (n.val + 1),
            ((S.d0.coeff j : K) : ℝ) * (C₀ * (S.P_K.map S.K2R).eval (1 / S.μ) * S.μ ^ (M + (n.val - j))) := by
        dsimp only [c_n]
        rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_one]
        congr 1
        · rw [pow_add]; ring
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          have hpow_inv : (1 / S.μ) ^ j = (S.μ ^ j)⁻¹ := by rw [one_div, inv_pow]
          rw [hpow_inv]
          have hpow : S.μ ^ (M + n.val) = S.μ ^ j * S.μ ^ (M + (n.val - j)) := by
            rw [← pow_add]; congr 1; omega
          have hpow2 : S.μ ^ n.val * S.μ ^ M = S.μ ^ (M + n.val) := by rw [pow_add, mul_comm]
          have hne : S.μ ^ j ≠ 0 := pow_ne_zero _ S.μ_pos.ne'
          calc C₀ * (S.P_K.map S.K2R).eval (1 / S.μ) * S.μ ^ n.val *
                  (((S.d0.coeff j : K) : ℝ) * (S.μ ^ j)⁻¹) * S.μ ^ M
              = ((S.d0.coeff j : K) : ℝ) * (C₀ * (S.P_K.map S.K2R).eval (1 / S.μ) *
                  (S.μ ^ n.val * S.μ ^ M) * (S.μ ^ j)⁻¹) := by ring
            _ = ((S.d0.coeff j : K) : ℝ) * (C₀ * (S.P_K.map S.K2R).eval (1 / S.μ) *
                  (S.μ ^ j * S.μ ^ (M + (n.val - j))) * (S.μ ^ j)⁻¹) := by rw [hpow2, hpow]
            _ = ((S.d0.coeff j : K) : ℝ) * (C₀ * (S.P_K.map S.K2R).eval (1 / S.μ) *
                  S.μ ^ (M + (n.val - j))) := by field_simp [hne]
      have herr_bd : |(rR n.val - ∑ j ∈ Finset.range (n.val + 1), ((S.d0.coeff j : K) : ℝ) * rR (n.val - j)) -
            c_n * S.μ ^ M| ≤ C_n * θ' ^ M := by
        rw [hmain_eq]
        have hre : (rR n.val - ∑ j ∈ Finset.range (n.val + 1), ((S.d0.coeff j : K) : ℝ) * rR (n.val - j)) -
              (C₀ * (S.P_K.map S.K2R).eval (1 / S.μ) * S.μ ^ (M + n.val) -
               ∑ j ∈ Finset.range (n.val + 1),
                 ((S.d0.coeff j : K) : ℝ) * (C₀ * (S.P_K.map S.K2R).eval (1 / S.μ) * S.μ ^ (M + (n.val - j)))) =
            (rR n.val - C₀ * (S.P_K.map S.K2R).eval (1 / S.μ) * S.μ ^ (M + n.val)) -
            ∑ j ∈ Finset.range (n.val + 1), ((S.d0.coeff j : K) : ℝ) *
              (rR (n.val - j) - C₀ * (S.P_K.map S.K2R).eval (1 / S.μ) * S.μ ^ (M + (n.val - j))) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
        rw [hre]
        have hpow_le : ∀ k : ℕ, k ≤ n.val → θ' ^ (M + k) ≤ max 1 (θ' ^ n.val) * θ' ^ M := fun k hk => by
          rw [pow_add, mul_comm (θ' ^ M)]
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hθ'_pos.le M)
          by_cases hθ1 : θ' ≤ 1
          · exact le_trans (pow_le_one₀ hθ'_pos.le hθ1) (le_max_left _ _)
          · push Not at hθ1
            exact le_trans (pow_le_pow_right₀ hθ1.le hk) (le_max_right _ _)
        have h1 : |rR n.val - C₀ * (S.P_K.map S.K2R).eval (1 / S.μ) * S.μ ^ (M + n.val)| ≤
            C_err * (max 1 (θ' ^ n.val) * θ' ^ M) :=
          le_trans (hbdR (M + n.val) (by have := le_trans (le_max_right _ _) hM; omega))
            (mul_le_mul_of_nonneg_left (hpow_le n.val le_rfl) hCerr_nn)
        have h2 : |∑ j ∈ Finset.range (n.val + 1), ((S.d0.coeff j : K) : ℝ) *
              (rR (n.val - j) - C₀ * (S.P_K.map S.K2R).eval (1 / S.μ) * S.μ ^ (M + (n.val - j)))| ≤
            (∑ j ∈ Finset.range (S.d0.natDegree + 1), ((S.d0.coeff j : K) : ℝ)) *
              (C_err * (max 1 (θ' ^ n.val) * θ' ^ M)) := by
          calc |∑ j ∈ Finset.range (n.val + 1), _|
              ≤ ∑ j ∈ Finset.range (n.val + 1),
                  ((S.d0.coeff j : K) : ℝ) * (C_err * (max 1 (θ' ^ n.val) * θ' ^ M)) := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j hj => ?_)
                rw [abs_mul, abs_of_nonneg (S.hd0_nonneg j)]
                exact mul_le_mul_of_nonneg_left
                  (le_trans (hbdR (M + (n.val - j)) (by have := le_trans (le_max_right _ _) hM; omega))
                    (mul_le_mul_of_nonneg_left (hpow_le (n.val - j) (Nat.sub_le _ _)) hCerr_nn))
                  (S.hd0_nonneg j)
            _ = (∑ j ∈ Finset.range (n.val + 1), ((S.d0.coeff j : K) : ℝ)) *
                  (C_err * (max 1 (θ' ^ n.val) * θ' ^ M)) := by rw [← Finset.sum_mul]
            _ ≤ (∑ j ∈ Finset.range (S.d0.natDegree + 1), ((S.d0.coeff j : K) : ℝ)) *
                  (C_err * (max 1 (θ' ^ n.val) * θ' ^ M)) := by
                apply mul_le_mul_of_nonneg_right _ (mul_nonneg hCerr_nn (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (pow_nonneg hθ'_pos.le _)))
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => S.hd0_nonneg _
        calc |(_ - _)| ≤ |_| + |_| := abs_sub _ _
          _ ≤ C_err * (max 1 (θ' ^ n.val) * θ' ^ M) +
              (∑ j ∈ Finset.range (S.d0.natDegree + 1), ((S.d0.coeff j : K) : ℝ)) *
              (C_err * (max 1 (θ' ^ n.val) * θ' ^ M)) := add_le_add h1 h2
          _ = C_n * θ' ^ M := by dsimp only [C_n, A_d0]; ring
      rw [hcoeff_eq]
      have hdom := hM₁ M (le_trans (le_max_left _ _) hM)
      have hsub := (abs_sub_le_iff.mp herr_bd).2
      linarith
    choose M_n hM_n using hper_n
    refine ⟨Finset.univ.sup M_n, fun M hM n hn =>
      hM_n ⟨n, hn⟩ M (le_trans (Finset.le_sup (Finset.mem_univ (⟨n, hn⟩ : Fin S.d0.natDegree))) hM)⟩
  rcases hex_Md0 with ⟨M_d0, hM_d0⟩
  -- Choose M_tail0 such that for d0.natDegree ≤ n < ℓ_deg 0, the ρD 0 pole dominates the Q_0 error
  let i0 : Fin S.r_derog := ⟨0, S.hr⟩
  let HS0_inv : PowerSeries ℝ := (S.HStar i0 : PowerSeries ℝ)⁻¹
  let M_HS0 : ℝ := ∑ k ∈ Finset.range (S.ℓ_deg 0 + 1), |PowerSeries.coeff k HS0_inv|
  have hMHS0_nn : 0 ≤ M_HS0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc_tail0 : 0 < S.C_hat i0 * min 1 ((S.ρD i0) ^ S.ℓ_deg 0) := by
    have hmin : 0 < min 1 ((S.ρD i0) ^ S.ℓ_deg 0) := lt_min zero_lt_one (pow_pos (S.ρD_pos i0) _)
    exact mul_pos (S.C_hat_pos i0) hmin
  rcases exists_exp_dominate hc_tail0 (mul_nonneg hMHS0_nn hC_Q0_nn) (S.η_spec i0).1 (S.η_spec i0).2.1 with
    ⟨M_tail0, hM_tail0⟩
  -- Set L₀ = max of all thresholds
  let L₀ : ℕ := max (max 1 M_vs) (max (max M_d0 M_tail0) ((S.qRem 0).natDegree + 1))
  refine ⟨L₀, le_trans (le_max_left 1 M_vs) (le_max_left _ _), fun L hL => ?_⟩
  have hL1 : 1 ≤ L := by dsimp only [L₀] at hL; omega
  have hL_vs : M_vs ≤ L := by dsimp only [L₀] at hL; omega
  have hL_d0 : M_d0 ≤ L + S.S_R := by dsimp only [L₀] at hL; omega
  have hL_tail : M_tail0 ≤ L + S.S_R := by dsimp only [L₀] at hL; omega
  have hL_qRem : (S.qRem 0).natDegree + 1 ≤ L + S.S_R := by dsimp only [L₀] at hL; omega
  let a : Polynomial K := ∑ m ∈ Finset.range L, Polynomial.C (S.α m) * Polynomial.X ^ m
  let Rser : ℕ → PowerSeries K := fun j =>
    PowerSeries.mk (fun n => PowerSeries.coeff (L + S.prefS j + n) ((S.prefP j : PowerSeries K) * PowerSeries.mk S.α))
  let vs : Fin S.R → Polynomial K := fun r =>
    ∑ m ∈ Finset.range (S.ks r), Polynomial.C (PowerSeries.coeff m (Rser r.val)) * Polynomial.X ^ m
  -- Algebraic properties of a and vs
  have ha_coeff : ∀ m : ℕ, a.coeff m = if m < L then S.α m else 0 := fun m => by
    dsimp only [a]
    have h1 := truncSeries_coeff (PowerSeries.mk S.α) L m
    simp only [PowerSeries.coeff_mk] at h1
    exact h1
  have ha0 : a.coeff 0 = 0 := by rw [ha_coeff 0, ite_eq_left (by omega), S.hα0]
  have ha_hi : ∀ m : ℕ, L ≤ m → a.coeff m = 0 := fun m hm => by rw [ha_coeff m, ite_eq_right (by omega)]
  have ha_nn : ∀ m : ℕ, 0 ≤ ((a.coeff m : K) : ℝ) := fun m => by
    rw [ha_coeff m]; split_ifs
    · by_cases hm0 : m = 0
      · rw [hm0, S.hα0]; simp
      · by_cases hmN : m ≤ S.N
        · rw [S.hα_init m (by omega) hmN]; simp
        · exact (S.hα_pos m (by omega)).le
    · simp
  have hvs_coeff : ∀ (r : Fin S.R) (m : ℕ), (vs r).coeff m = if m < S.ks r then PowerSeries.coeff m (Rser r.val) else 0 :=
    fun r m => truncSeries_coeff (Rser r.val) (S.ks r) m
  have hvs_hi : ∀ (r : Fin S.R) (m : ℕ), S.ks r ≤ m → (vs r).coeff m = 0 := fun r m hm => by
    rw [hvs_coeff r m, ite_eq_right (by omega)]
  have hvs_nn : ∀ (r : Fin S.R) (m : ℕ), 0 ≤ (((vs r).coeff m : K) : ℝ) := fun r m => by
    rw [hvs_coeff r m]; split_ifs
    · dsimp only [Rser]; rw [PowerSeries.coeff_mk]
      exact (hM_vs r (L + S.prefS r.val + m) (by omega)).le
    · simp
  -- Peeling recurrence in PowerSeries K across j = 0 .. R!
  have hprefP_0 : S.prefP 0 = 1 := by unfold prefP; simp
  have hprefP_R : S.prefP S.R = S.P_K := by
    unfold prefP P_K; refine Finset.prod_congr rfl fun s _ => by simp [s.isLt]
  have hsufP_0 : S.sufP 0 = S.P_K := by unfold sufP P_K; simp
  have hsufP_R : S.sufP S.R = 1 := by
    unfold sufP; refine Finset.prod_eq_one fun s _ => by simp [show ¬ (S.R ≤ s.val) by have := s.isLt; omega]
  have hprefS_0 : S.prefS 0 = 0 := by unfold prefS; simp
  have hprefS_R : S.prefS S.R = S.S_R := by
    unfold prefS S_R; refine Finset.sum_congr rfl fun s _ => by simp [s.isLt]
  have hprefS_step : ∀ r : Fin S.R, S.prefS (r.val + 1) = S.prefS r.val + S.ks r := fun r => by
    unfold prefS
    have hsplit : ∀ s : Fin S.R, (if s.val < r.val + 1 then S.ks s else 0) =
        (if s.val < r.val then S.ks s else 0) + (if s = r then S.ks s else 0) := fun s => by
      by_cases h1 : s = r
      · subst h1; simp
      · have hne : s.val ≠ r.val := fun he => h1 (Fin.ext he)
        by_cases h2 : s.val < r.val
        · simp [h1, h2, show s.val < r.val + 1 by omega]
        · simp [h1, h2, show ¬ (s.val < r.val + 1) by omega]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hprefP_step : ∀ r : Fin S.R,
      S.prefP (r.val + 1) = S.prefP r.val * (1 - Polynomial.C (S.ws r) * Polynomial.X ^ (S.ks r)) := fun r => by
    unfold prefP
    have hsplit : ∀ s : Fin S.R,
        (if s.val < r.val + 1 then (1 - Polynomial.C (S.ws s) * Polynomial.X ^ (S.ks s)) else 1) =
        (if s.val < r.val then (1 - Polynomial.C (S.ws s) * Polynomial.X ^ (S.ks s)) else 1) *
        (if s = r then (1 - Polynomial.C (S.ws s) * Polynomial.X ^ (S.ks s)) else 1) := fun s => by
      by_cases h1 : s = r
      · subst h1; simp
      · have hne : s.val ≠ r.val := fun he => h1 (Fin.ext he)
        by_cases h2 : s.val < r.val
        · simp [h1, h2, show s.val < r.val + 1 by omega]
        · simp [h1, h2, show ¬ (s.val < r.val + 1) by omega]
    simp only [hsplit, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsufP_step : ∀ r : Fin S.R,
      S.sufP r.val = (1 - Polynomial.C (S.ws r) * Polynomial.X ^ (S.ks r)) * S.sufP (r.val + 1) := fun r => by
    unfold sufP
    have hsplit : ∀ s : Fin S.R,
        (if r.val ≤ s.val then (1 - Polynomial.C (S.ws s) * Polynomial.X ^ (S.ks s)) else 1) =
        (if s = r then (1 - Polynomial.C (S.ws s) * Polynomial.X ^ (S.ks s)) else 1) *
        (if r.val + 1 ≤ s.val then (1 - Polynomial.C (S.ws s) * Polynomial.X ^ (S.ks s)) else 1) := fun s => by
      by_cases h1 : s = r
      · subst h1; simp
      · have hne : s.val ≠ r.val := fun he => h1 (Fin.ext he)
        by_cases h2 : r.val + 1 ≤ s.val
        · simp [h1, h2, show r.val ≤ s.val by omega]
        · simp [h1, h2, show ¬ (r.val ≤ s.val) by omega]
    simp only [hsplit, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hRser_step : ∀ r : Fin S.R,
      Rser r.val * ((1 - Polynomial.C (S.ws r) * Polynomial.X ^ (S.ks r) : Polynomial K) : PowerSeries K) -
        (vs r : PowerSeries K) =
      PowerSeries.X ^ (S.ks r) * Rser (r.val + 1) := by
    intro r
    ext n
    have hlin_mul : ∀ m : ℕ, PowerSeries.coeff m (Rser r.val *
          ((1 - Polynomial.C (S.ws r) * Polynomial.X ^ (S.ks r) : Polynomial K) : PowerSeries K)) =
        PowerSeries.coeff m (Rser r.val) -
          if S.ks r ≤ m then S.ws r * PowerSeries.coeff (m - S.ks r) (Rser r.val) else 0 := fun m => by
      rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_X, mul_sub, mul_one, map_sub,
        mul_comm (Rser r.val), mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      split_ifs <;> simp
    rw [map_sub, hlin_mul n, Polynomial.coeff_coe, hvs_coeff r n, PowerSeries.coeff_X_pow_mul']
    by_cases hn : S.ks r ≤ n
    · have hnot : ¬ (n < S.ks r) := by omega
      simp only [hn, hnot, ↓reduceIte, sub_zero]
      dsimp only [Rser]; simp only [PowerSeries.coeff_mk]
      rw [hprefP_step r, Polynomial.coe_mul, mul_right_comm (S.prefP r.val : PowerSeries K),
        Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_X, mul_sub, mul_one, map_sub,
        mul_comm ((S.prefP r.val : PowerSeries K) * PowerSeries.mk S.α), mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      have hge : S.ks r ≤ L + S.prefS (r.val + 1) + (n - S.ks r) := by rw [hprefS_step r]; omega
      simp only [hge, ↓reduceIte]
      have h1 : L + S.prefS (r.val + 1) + (n - S.ks r) = L + S.prefS r.val + n := by rw [hprefS_step r]; omega
      rw [h1]
      have h2 : L + S.prefS r.val + n - S.ks r = L + S.prefS r.val + (n - S.ks r) := by omega
      rw [h2]
    · have hlt : n < S.ks r := by omega
      simp [hn, hlt]
  -- Telescoping over j = 0 .. R
  have hpeel_R : ∀ j : ℕ, j ≤ S.R →
      (((1 - a) * S.P_K -
        ∑ r : Fin S.R, if r.val < j then
          Polynomial.X ^ (L + S.prefS r.val) * vs r * S.sufP (r.val + 1) else 0 : Polynomial K) : PowerSeries K) =
      (1 - PowerSeries.mk S.α) * (S.P_K : PowerSeries K) +
      PowerSeries.X ^ (L + S.prefS j) * Rser j * (S.sufP j : PowerSeries K) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, sub_zero, hprefS_0, add_zero,
        hsufP_0, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one]
      have hsub := series_sub_trunc_eq_X_pow_mul_tail (PowerSeries.mk S.α) L
      have ha_eq : (a : PowerSeries K) =
          ((∑ m ∈ Finset.range L, Polynomial.C (PowerSeries.coeff m (PowerSeries.mk S.α)) * Polynomial.X ^ m : Polynomial K) : PowerSeries K) := by
        dsimp only [a]; congr 1; refine Finset.sum_congr rfl fun m _ => by simp
      have hR0 : Rser 0 = PowerSeries.mk (fun n => PowerSeries.coeff (L + n) (PowerSeries.mk S.α)) := by
        dsimp only [Rser]; simp [hprefS_0, hprefP_0]
      rw [hR0]; rw [← ha_eq] at hsub
      linear_combination (S.P_K : PowerSeries K) * hsub
    | succ j ih =>
      intro hj
      let r : Fin S.R := ⟨j, by omega⟩
      have hsum_step : (∑ s : Fin S.R, if s.val < j + 1 then
            Polynomial.X ^ (L + S.prefS s.val) * vs s * S.sufP (s.val + 1) else 0) =
          (∑ s : Fin S.R, if s.val < j then
            Polynomial.X ^ (L + S.prefS s.val) * vs s * S.sufP (s.val + 1) else 0) +
          Polynomial.X ^ (L + S.prefS r.val) * vs r * S.sufP (r.val + 1) := by
        have h1 : ∀ s : Fin S.R,
            (if s.val < j + 1 then Polynomial.X ^ (L + S.prefS s.val) * vs s * S.sufP (s.val + 1) else 0) =
            (if s.val < j then Polynomial.X ^ (L + S.prefS s.val) * vs s * S.sufP (s.val + 1) else 0) +
            (if s = r then Polynomial.X ^ (L + S.prefS s.val) * vs s * S.sufP (s.val + 1) else 0) := fun s => by
          by_cases hs : s = r
          · subst hs; simp [r]
          · have hne : s.val ≠ j := fun he => hs (Fin.ext he)
            by_cases hlt : s.val < j
            · simp [hs, hlt, show s.val < j + 1 by omega]
            · simp [hs, hlt, show ¬ (s.val < j + 1) by omega]
        simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum_step, ← sub_sub, Polynomial.coe_sub, ih (by omega)]
      have hstep := hRser_step r
      have hsuf := hsufP_step r
      have hSst := hprefS_step r
      simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
      have hpow : (PowerSeries.X : PowerSeries K) ^ (L + S.prefS (j + 1)) =
          PowerSeries.X ^ (L + S.prefS j) * PowerSeries.X ^ (S.ks r) := by
        rw [← pow_add]; congr 1; dsimp only [r] at hSst ⊢; omega
      rw [hsuf, Polynomial.coe_mul, hpow]
      dsimp only [r] at hstep ⊢
      linear_combination PowerSeries.X ^ (L + S.prefS j) * (S.sufP (j + 1) : PowerSeries K) * hstep
  -- Define G₀ polynomial and extract Num₀ from G₀ * Δ 0 - qRem 0 = X^M * Num₀
  let G₀ : Polynomial K :=
    (1 - a) * S.P_K * (1 - S.d0) -
    ∑ r : Fin S.R, Polynomial.X ^ (L + S.prefS r.val) * vs r * S.sufP (r.val + 1) * (1 - S.d0)
  have hpeel_full := hpeel_R S.R le_rfl
  have hG0_ser : (G₀ : PowerSeries K) * (S.suf1mD 0 : PowerSeries K) - (S.q : PowerSeries K) =
      PowerSeries.X ^ (L + S.S_R) * (((1 - S.d0 : Polynomial K) : PowerSeries K) * Rser S.R) *
      (S.suf1mD 0 : PowerSeries K) := by
    have hsum_G0 : G₀ = ((1 - a) * S.P_K -
        ∑ r : Fin S.R, if r.val < S.R then Polynomial.X ^ (L + S.prefS r.val) * vs r * S.sufP (r.val + 1) else 0) *
        (1 - S.d0) := by
      dsimp only [G₀]; conv_rhs => rw [sub_mul, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun r _ => by simp [r.isLt]
    have hFeq : (S.P_K : PowerSeries K) * ((1 - S.d0 : Polynomial K) : PowerSeries K) *
        (S.suf1mD 0 : PowerSeries K) * (1 - PowerSeries.mk S.α) = (S.q : PowerSeries K) := by
      have hsuf_eq : (∏ i : Fin S.r_derog, (1 - S.D_polys i)) = S.suf1mD 0 := by
        unfold suf1mD; have huniv : Finset.univ.filter (fun j : Fin S.r_derog => 0 ≤ j.val) = Finset.univ := by ext j; simp
        rw [huniv]
      simpa [P_K, hsuf_eq] using S.hF_eq
    rw [hsum_G0, Polynomial.coe_mul, hpeel_full, hprefS_R, hsufP_R, Polynomial.coe_one, mul_one]
    linear_combination hFeq
  -- Cancel sufQs 0 to get G₀ * Δ 0 - qRem 0 = X^M * S₀ * Δ 0, hence X^M ∣ (G₀ * Δ 0 - qRem 0) in K[X]!
  let S₀ : PowerSeries K := ((1 - S.d0 : Polynomial K) : PowerSeries K) * Rser S.R
  have hG0_Δ : ((G₀ * S.Δ i0 - S.qRem 0 : Polynomial K) : PowerSeries K) =
      PowerSeries.X ^ (L + S.S_R) * (S₀ * (S.Δ i0 : PowerSeries K)) := by
    have hq_fac : S.q = S.sufQs 0 * S.qRem 0 := by
      have h1 := S.q_eq_prod_mul_qRem 0
      have hqP0 : S.qPrev 0 = 1 := by unfold qPrev; simp
      have hsufQ0 : S.sufQs 0 = ∏ j : Fin S.r_derog, S.qs j.castSucc := by
        unfold sufQs; have huniv : Finset.univ.filter (fun j : Fin S.r_derog => 0 ≤ j.val) = Finset.univ := by ext j; simp
        rw [huniv]
      rw [hqP0, mul_one, ← hsufQ0] at h1; exact h1
    have hmul : (S.sufQs 0 : PowerSeries K) * ((G₀ * S.Δ i0 - S.qRem 0 : Polynomial K) : PowerSeries K) =
        (S.sufQs 0 : PowerSeries K) * (PowerSeries.X ^ (L + S.S_R) * (S₀ * (S.Δ i0 : PowerSeries K))) := by
      have hsuf := S.suf1mD_eq_sufQs_mul_Δ i0
      dsimp only [i0] at hsuf
      calc (S.sufQs 0 : PowerSeries K) * ((G₀ * S.Δ i0 - S.qRem 0 : Polynomial K) : PowerSeries K)
          = (G₀ : PowerSeries K) * ((S.sufQs 0 * S.Δ i0 : Polynomial K) : PowerSeries K) -
            ((S.sufQs 0 * S.qRem 0 : Polynomial K) : PowerSeries K) := by
              simp only [Polynomial.coe_sub, Polynomial.coe_mul]; ring
        _ = (G₀ : PowerSeries K) * (S.suf1mD 0 : PowerSeries K) - (S.q : PowerSeries K) := by
              rw [← hsuf, ← hq_fac]
        _ = PowerSeries.X ^ (L + S.S_R) * S₀ * (S.suf1mD 0 : PowerSeries K) := hG0_ser
        _ = (S.sufQs 0 : PowerSeries K) * (PowerSeries.X ^ (L + S.S_R) * (S₀ * (S.Δ i0 : PowerSeries K))) := by
              rw [hsuf, Polynomial.coe_mul]; ring
    have hsufQ0_cc : PowerSeries.constantCoeff (S.sufQs 0 : PowerSeries K) ≠ 0 := by
      rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
      unfold sufQs; rw [Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => by
        rw [← Polynomial.coeff_zero_eq_eval_zero, (S.hqs0 j.castSucc).1]; exact one_ne_zero
    have hdiff := congrArg (· * (S.sufQs 0 : PowerSeries K)⁻¹) (sub_eq_zero.mpr hmul)
    rw [← mul_sub, mul_comm (S.sufQs 0 : PowerSeries K), mul_assoc,
      PowerSeries.mul_inv_cancel _ hsufQ0_cc, mul_one, zero_mul] at hdiff
    exact sub_eq_zero.mp hdiff
  -- Therefore coeff m (G₀ * Δ 0 - qRem 0) = 0 for all m < L + S_R, so Num₀ := div by X^(L + S_R) exists!
  let M : ℕ := L + S.S_R
  let P_num : Polynomial K := G₀ * S.Δ i0 - S.qRem 0
  let Num₀ : Polynomial K :=
    ∑ r ∈ Finset.range (P_num.natDegree + 1), Polynomial.C (P_num.coeff (M + r)) * Polynomial.X ^ r
  have hNum0_coeff : ∀ r : ℕ, Num₀.coeff r = P_num.coeff (M + r) := fun r => by
    dsimp only [Num₀]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hr : r ≤ P_num.natDegree
    · rw [Finset.sum_eq_single r]
      · simp
      · intro b _ hbr; simp [Ne.symm hbr]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Finset.sum_eq_zero]
      · symm; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · intro b hb; rw [Finset.mem_range] at hb; simp [show r ≠ b by omega]
  have hXM_Num0 : Polynomial.X ^ M * Num₀ = P_num := by
    ext k
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hk : M ≤ k
    · simp only [hk, ↓reduceIte, hNum0_coeff (k - M), show M + (k - M) = k by omega]
    · simp only [hk, ↓reduceIte]
      have h0 := congrArg (PowerSeries.coeff k) hG0_Δ
      rw [Polynomial.coeff_coe, PowerSeries.coeff_X_pow_mul', ite_eq_right hk] at h0
      exact congrArg Subtype.val h0.symm
  -- Degree of G₀ ≤ M + d0.natDegree - 1, hence Num₀.natDegree ≤ P_max 0 + (Hpoly i0).natDegree!
  have hG0_deg : G₀.natDegree ≤ M + S.d0.natDegree - 1 := by
    have ha_deg : (1 - a).natDegree ≤ L - 1 := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right (by omega : k ≠ 0), ha_hi k (by omega), sub_zero]
    have hPK_deg : S.P_K.natDegree ≤ S.S_R := by
      unfold P_K S_R
      refine le_trans (Polynomial.natDegree_prod_le Finset.univ _) ?_
      refine Finset.sum_le_sum fun s _ => ?_
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have h1 : k ≠ 0 := by have := S.hks_pos s; omega
      have h2 : k ≠ S.ks s := by omega
      simp [h1, h2]
    have h1md0_deg : (1 - S.d0).natDegree ≤ S.d0.natDegree := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ le_rfl)
      rw [Polynomial.natDegree_one]; exact Nat.zero_le _
    have hterm1 : ((1 - a) * S.P_K * (1 - S.d0)).natDegree ≤ M + S.d0.natDegree - 1 := by
      refine le_trans Polynomial.natDegree_mul_le (le_trans (Nat.add_le_add (le_trans Polynomial.natDegree_mul_le (Nat.add_le_add ha_deg hPK_deg)) h1md0_deg) ?_)
      dsimp only [M]; omega
    have hterm2 : (∑ r : Fin S.R, Polynomial.X ^ (L + S.prefS r.val) * vs r * S.sufP (r.val + 1) * (1 - S.d0)).natDegree ≤
        M + S.d0.natDegree - 1 := by
      refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun r _ => ?_)
      have hvs_deg : (vs r).natDegree ≤ S.ks r - 1 := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro k hk; exact hvs_hi r k (by have := S.hks_pos r; omega)
      have hsuf_deg : (S.sufP (r.val + 1)).natDegree ≤ ∑ s : Fin S.R, if r.val + 1 ≤ s.val then S.ks s else 0 := by
        unfold sufP
        refine le_trans (Polynomial.natDegree_prod_le Finset.univ _) (Finset.sum_le_sum fun s _ => ?_)
        split_ifs
        · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
          intro k hk
          rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          have h1 : k ≠ 0 := by have := S.hks_pos s; omega
          have h2 : k ≠ S.ks s := by omega
          simp [h1, h2]
        · simp
      have hsum_k : S.prefS r.val + S.ks r + (∑ s : Fin S.R, if r.val + 1 ≤ s.val then S.ks s else 0) = S.S_R := by
        rw [← hprefS_step r]
        unfold prefS S_R
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : s.val < r.val + 1
        · simp [hs, show ¬ (r.val + 1 ≤ s.val) by omega]
        · simp [hs, show r.val + 1 ≤ s.val by omega]
      have hX_deg : (Polynomial.X ^ (L + S.prefS r.val) : Polynomial K).natDegree ≤ L + S.prefS r.val := by
        rw [Polynomial.natDegree_X_pow]
      refine le_trans Polynomial.natDegree_mul_le (le_trans (Nat.add_le_add (le_trans Polynomial.natDegree_mul_le
        (Nat.add_le_add (le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hX_deg hvs_deg)) hsuf_deg)) h1md0_deg) ?_)
      have hkr := S.hks_pos r
      dsimp only [M]; omega
    exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hterm1 hterm2)
  have hNum0_deg : Num₀.natDegree ≤ S.P_max 0 + (S.Hpoly i0).natDegree := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [hNum0_coeff k]
    have hPnum_deg : P_num.natDegree ≤ M + S.P_max 0 + (S.Hpoly i0).natDegree := by
      dsimp only [P_num]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · refine le_trans Polynomial.natDegree_mul_le ?_
        have hH0 : (S.Hpoly i0).natDegree = (S.Δ i0).natDegree := congrArg Polynomial.natDegree S.Hpoly_zero_eq_Δ
        have hP0 : S.P_max 0 = S.d0.natDegree - 1 := rfl
        have := S.hd0_deg
        omega
      · omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hNum0_dvd : S.Hpoly i0 ∣ (Polynomial.X ^ M * Polynomial.X ^ 0 * S.prefHU 0 * Num₀ + S.qRem 0) := by
    refine ⟨G₀, ?_⟩
    rw [pow_zero, mul_one, S.prefHU_zero, mul_one, hXM_Num0]
    dsimp only [P_num]; rw [S.Hpoly_zero_eq_Δ]; ring
  -- S₀ = (Num₀ : PowerSeries K) * (Hpoly i0 : PowerSeries K)⁻¹!
  have hS0_eq : ((Num₀ : PowerSeries K) * (S.Hpoly i0 : PowerSeries K)⁻¹) = S₀ := by
    have hS0_H : S₀ * (S.Hpoly i0 : PowerSeries K) = (Num₀ : PowerSeries K) := by
      have hmul : PowerSeries.X ^ M * (S₀ * (S.Hpoly i0 : PowerSeries K)) = PowerSeries.X ^ M * (Num₀ : PowerSeries K) := by
        dsimp only [P_num] at hXM_Num0
        rw [S.Hpoly_zero_eq_Δ, ← hG0_Δ, ← hXM_Num0, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
      ext n
      have hkn := congrArg (PowerSeries.coeff (M + n)) hmul
      rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul'] at hkn
      simpa using hkn
    have hH0_cc : PowerSeries.constantCoeff (S.Hpoly i0 : PowerSeries K) ≠ 0 := by
      rw [Polynomial.constantCoeff_coe]; exact S.Hpoly_coeff0_ne_zero i0
    rw [← hS0_H, mul_assoc, PowerSeries.mul_inv_cancel _ hH0_cc, mul_one]
  -- Positivity of coeff n (qStarPrev 0 * S₀) for all n < ℓ_deg 0!
  have hqStar0 : S.qStarPrev 0 = 1 := by unfold qStarPrev qPrev hDPrev; simp
  have hS0_pos : ∀ n : ℕ, n < S.ℓ_deg 0 →
      0 ≤ ((PowerSeries.coeff n ((S.qStarPrev 0 : PowerSeries K) *
        ((Num₀ : PowerSeries K) * (S.Hpoly i0 : PowerSeries K)⁻¹)) : K) : ℝ) := by
    rw [hqStar0, Polynomial.coe_one, one_mul, hS0_eq]
    rcases hdiv0 M Num₀ hNum0_dvd with ⟨Poly₀, Q₀, hdecomp0, _, hQ0_bd, hPoly0_deg⟩
    have hPoly0_le : Poly₀.natDegree ≤ S.d0.natDegree - 1 := hPoly0_deg (S.P_max 0) hNum0_deg
    have hS0_decomp : PowerSeries.map S.K2R S₀ =
        (Poly₀ : PowerSeries ℝ) +
        PowerSeries.C (S.C_hat i0 * (S.ρD i0) ^ M) * PowerSeries.mk (fun n => (S.ρD i0) ^ n) +
        (Q₀ : PowerSeries ℝ) * HS0_inv :=
      S.series_decomp_of_Hpoly_eq i0 Num₀ S₀ Poly₀ Q₀ (S.C_hat i0 * (S.ρD i0) ^ M)
        (by
          have hH0_cc : PowerSeries.constantCoeff (S.Hpoly i0 : PowerSeries K) ≠ 0 := by
            rw [Polynomial.constantCoeff_coe]; exact S.Hpoly_coeff0_ne_zero i0
          rw [← hS0_eq, mul_assoc, PowerSeries.inv_mul_cancel _ hH0_cc, mul_one])
        hdecomp0
    intro n hn
    by_cases hnd0 : n < S.d0.natDegree
    · have h1 := hM_d0 M hL_d0 n hnd0
      have hR_eq : Rser S.R = PowerSeries.mk (fun k =>
          PowerSeries.coeff (M + k) ((S.P_K : PowerSeries K) * PowerSeries.mk S.α)) := by
        dsimp only [Rser, M]; simp [hprefS_R, hprefP_R]
      dsimp only [S₀]; rw [hR_eq]; exact h1.le
    · -- d0.natDegree ≤ n < ℓ_deg 0: Poly₀.coeff n = 0, and C_hat 0 * ρD 0^(M + n) dominates Q₀ * HS0_inv!
      have hcoeff_eq : ((PowerSeries.coeff n S₀ : K) : ℝ) =
          S.C_hat i0 * (S.ρD i0) ^ M * (S.ρD i0) ^ n + PowerSeries.coeff n ((Q₀ : PowerSeries ℝ) * HS0_inv) := by
        have h1 := congrArg (PowerSeries.coeff n) hS0_decomp
        rw [PowerSeries.coeff_map, map_add, map_add, Polynomial.coeff_coe,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by have := S.hd0_deg; omega : Poly₀.natDegree < n),
          zero_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk] at h1
        exact h1
      have hQ_err : |PowerSeries.coeff n ((Q₀ : PowerSeries ℝ) * HS0_inv)| ≤ M_HS0 * C_Q0 * (S.η i0) ^ M := by
        rw [PowerSeries.coeff_mul]
        calc |∑ x ∈ Finset.antidiagonal n, PowerSeries.coeff x.1 (Q₀ : PowerSeries ℝ) * PowerSeries.coeff x.2 HS0_inv|
            ≤ ∑ x ∈ Finset.antidiagonal n, (C_Q0 * (S.η i0) ^ M) * |PowerSeries.coeff x.2 HS0_inv| := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
              rw [abs_mul, Polynomial.coeff_coe]
              exact mul_le_mul_of_nonneg_right (hQ0_bd x.1) (abs_nonneg _)
          _ ≤ ∑ k ∈ Finset.range (S.ℓ_deg 0 + 1), (C_Q0 * (S.η i0) ^ M) * |PowerSeries.coeff k HS0_inv| := by
              have hsub : (Finset.antidiagonal n).image Prod.snd ⊆ Finset.range (S.ℓ_deg 0 + 1) := by
                intro k hk; rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
                rw [Finset.mem_antidiagonal] at hx; exact Finset.mem_range.mpr (by omega)
              have hinj : Set.InjOn Prod.snd ((Finset.antidiagonal n) : Set (ℕ × ℕ)) := by
                intro x₁ hx₁ x₂ hx₂ heq
                simp only [Finset.mem_coe, Finset.mem_antidiagonal] at hx₁ hx₂
                exact Prod.ext (by omega) heq
              rw [← Finset.sum_image (f := fun k => (C_Q0 * (S.η i0) ^ M) * |PowerSeries.coeff k HS0_inv|) hinj]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                mul_nonneg (mul_nonneg hC_Q0_nn (pow_nonneg (S.η_spec i0).1.le _)) (abs_nonneg _)
          _ = M_HS0 * C_Q0 * (S.η i0) ^ M := by rw [← Finset.mul_sum]; dsimp only [M_HS0]; ring
      have hpow_ge : min 1 ((S.ρD i0) ^ S.ℓ_deg 0) ≤ (S.ρD i0) ^ n := by
        by_cases hρ1 : 1 ≤ S.ρD i0
        · exact le_trans (min_le_left _ _) (one_le_pow₀ hρ1)
        · push Not at hρ1
          exact le_trans (min_le_right _ _) (pow_le_pow_of_le_one (S.ρD_pos i0).le hρ1.le (by omega))
      have hmain_ge : S.C_hat i0 * min 1 ((S.ρD i0) ^ S.ℓ_deg 0) * (S.ρD i0) ^ M ≤
          S.C_hat i0 * (S.ρD i0) ^ M * (S.ρD i0) ^ n := by
        have h1 := mul_le_mul_of_nonneg_left hpow_ge (mul_nonneg (S.C_hat_pos i0).le (pow_nonneg (S.ρD_pos i0).le M))
        linarith
      have hdom := hM_tail0 M hL_tail
      have hneg := (abs_le.mp hQ_err).1
      rw [hcoeff_eq]; linarith
  -- Final Stage 0 polynomial identity
  have hpoly_id : (((1 - a) * S.P_K * (1 - S.d0) -
        ∑ r : Fin S.R,
          Polynomial.X ^ (L + S.prefS r.val) * vs r *
          (∏ s : Fin S.R, if r.val < s.val then (1 - Polynomial.C (S.ws s) * Polynomial.X ^ (S.ks s)) else 1) *
          (1 - S.d0)) * S.suf1mD 0 - S.q =
        Polynomial.X ^ M * (Num₀ * S.sufQs 0)) := by
    have hsuf_eq : ∀ r : Fin S.R,
        (∏ s : Fin S.R, if r.val < s.val then (1 - Polynomial.C (S.ws s) * Polynomial.X ^ (S.ks s)) else 1) =
        S.sufP (r.val + 1) := fun r => by
      unfold sufP; refine Finset.prod_congr rfl fun s _ => by simp
    simp_rw [hsuf_eq]
    have hq_fac : S.q = S.sufQs 0 * S.qRem 0 := by
      have h1 := S.q_eq_prod_mul_qRem 0
      have hqP0 : S.qPrev 0 = 1 := by unfold qPrev; simp
      have hsufQ0 : S.sufQs 0 = ∏ j : Fin S.r_derog, S.qs j.castSucc := by
        unfold sufQs; have huniv : Finset.univ.filter (fun j : Fin S.r_derog => 0 ≤ j.val) = Finset.univ := by ext j; simp
        rw [huniv]
      rw [hqP0, mul_one, ← hsufQ0] at h1; exact h1
    change G₀ * S.suf1mD 0 - S.q = Polynomial.X ^ M * (Num₀ * S.sufQs 0)
    have hsuf0 := S.suf1mD_eq_sufQs_mul_Δ i0
    dsimp only [i0] at hsuf0
    calc G₀ * S.suf1mD 0 - S.q
        = S.sufQs 0 * (G₀ * S.Δ i0 - S.qRem 0) := by rw [hsuf0, hq_fac]; ring
      _ = S.sufQs 0 * (Polynomial.X ^ M * Num₀) := by dsimp only [P_num] at hXM_Num0; rw [← hXM_Num0]
      _ = Polynomial.X ^ M * (Num₀ * S.sufQs 0) := by ring
  exact ⟨a, vs, Num₀, ha0, ha_hi, hvs_hi, ha_nn, hvs_nn, hNum0_deg, hNum0_dvd, hS0_pos, hpoly_id⟩

/-! ### Section 3: Inductive peeling step `i → i + 1` and terminal positivity -/

private lemma geom_trunc_mul_one_sub (c r : ℝ) (ℓ : ℕ) :
    (1 - Polynomial.C r * Polynomial.X) *
      (∑ m ∈ Finset.range ℓ, Polynomial.C (c * r ^ m) * Polynomial.X ^ m) =
    Polynomial.C c - Polynomial.C (c * r ^ ℓ) * Polynomial.X ^ ℓ := by
  ext k
  have hsum_c : ∀ n : ℕ,
      (∑ m ∈ Finset.range ℓ, Polynomial.C (c * r ^ m) * Polynomial.X ^ m).coeff n =
        if n < ℓ then c * r ^ n else 0 := fun n => by
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hn : n < ℓ
    · rw [Finset.sum_eq_single n]
      · simp [hn]
      · intro b _ hbn; simp [Ne.symm hbn]
      · intro h; exact absurd (Finset.mem_range.mpr hn) h
    · simp only [hn, ↓reduceIte]
      exact Finset.sum_eq_zero fun b hb => by
        have := Finset.mem_range.mp hb; simp [show n ≠ b by omega]
  rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, mul_zero, sub_zero, hsum_c 0]
    by_cases hℓ : 0 < ℓ
    · have hne : (0 : ℕ) ≠ ℓ := by omega
      simp [hℓ, hne]
    · have h0 : ℓ = 0 := by omega
      subst h0; simp
  | succ m =>
    rw [Polynomial.coeff_X_mul, hsum_c (m + 1), hsum_c m]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub]
    by_cases hm1 : m + 1 < ℓ
    · have hm : m < ℓ := by omega
      have hne : m + 1 ≠ ℓ := by omega
      simp only [hm1, hm, hne, ↓reduceIte, mul_zero, neg_zero]
      rw [pow_succ]; ring
    · by_cases hm : m + 1 = ℓ
      · have hmlt : m < ℓ := by omega
        rw [ite_eq_right hm1, ite_eq_left hmlt, ite_eq_left hm, zero_sub, mul_one, ← hm, pow_succ]; ring
      · have hnot : ¬ (m < ℓ) := by omega
        simp [hm1, hm, hnot]

private lemma coprime_Vbar_Hpoly (i : Fin S.r_derog) :
    IsCoprime (S.Vbar i) (S.Hpoly i) := by
  have h := S.hcop_V i
  unfold Hpoly hDPrev Δ
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceDIte] at h
    have hnot : ¬ (1 ≤ 0 ∧ 0 ≤ S.r_derog) := by omega
    simp only [hi0, hnot, ↓reduceDIte]
    exact h
  · have hcond : 1 ≤ i.val ∧ i.val ≤ S.r_derog := ⟨by omega, le_of_lt i.isLt⟩
    simp only [hi0, ↓reduceDIte] at h
    simp only [hcond, and_self, ↓reduceDIte]
    exact h

private lemma Hpoly_natDegree_pos (i : Fin S.r_derog) : 1 ≤ (S.Hpoly i).natDegree := by
  have hdeg_map : ((S.Hpoly i).map S.K2R).natDegree = (S.Hpoly i).natDegree :=
    Polynomial.natDegree_map_eq_of_injective Subtype.val_injective _
  have hfac := S.Hpoly_map_eq i
  have hlin_deg : (1 - Polynomial.C (S.ρD i) * Polynomial.X : Polynomial ℝ).natDegree = 1 := by
    have hC : (Polynomial.C (S.ρD i) * Polynomial.X : Polynomial ℝ).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul (S.ρD_pos i).ne', Polynomial.natDegree_X]
    rw [sub_eq_add_neg, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_neg, hC]
    · rw [Polynomial.natDegree_neg, hC, Polynomial.natDegree_one]; omega
  have hlin_ne : (1 - Polynomial.C (S.ρD i) * Polynomial.X : Polynomial ℝ) ≠ 0 := fun h => by
    rw [h, Polynomial.natDegree_zero] at hlin_deg; omega
  have hHS_ne : S.HStar i ≠ 0 := fun h => S.HStar_coeff0_ne_zero i (by simp [h])
  rw [← hdeg_map, hfac, Polynomial.natDegree_mul hlin_ne hHS_ne, hlin_deg]
  omega

private lemma Hpoly_ne_zero (i : Fin S.r_derog) : S.Hpoly i ≠ 0 := fun h =>
  S.Hpoly_coeff0_ne_zero i (by simp [h])

/-- One inductive peeling step `i → i + 1` (handles both interior step `i + 1 < r_derog`
and terminal step `i + 1 = r_derog` uniformly). -/
private lemma peel_step_one (i : Fin S.r_derog) (L_in : ℕ)
    (Num_fn : (L : ℕ) → L_in ≤ L → Polynomial K)
    (hdeg_in : ∀ (L : ℕ) (hL : L_in ≤ L),
      (Num_fn L hL).natDegree ≤ S.P_max i.val + (S.Hpoly i).natDegree)
    (hdvd_in : ∀ (L : ℕ) (hL : L_in ≤ L),
      S.Hpoly i ∣ (Polynomial.X ^ (L + S.S_R) * Polynomial.X ^ i.val * S.prefHU i.val * Num_fn L hL + S.qRem i.val))
    (hpos_in : ∀ (L : ℕ) (hL : L_in ≤ L), ∀ n : ℕ, n < S.ℓ_deg i.val →
      0 ≤ ((PowerSeries.coeff n ((S.qStarPrev i.val : PowerSeries K) *
        ((Num_fn L hL : PowerSeries K) * (S.Hpoly i : PowerSeries K)⁻¹)) : K) : ℝ)) :
    ∃ L_out : ℕ, ∃ hL_in_out : L_in ≤ L_out, ∀ (L : ℕ) (hL : L_out ≤ L),
      let Num := Num_fn L (le_trans hL_in_out hL)
      ∃ (vstar_i Num_next : Polynomial K),
        (∀ m : ℕ, 0 ≤ ((vstar_i.coeff m : K) : ℝ)) ∧
        S.qPrev i.val ∣ vstar_i ∧
        S.qPrev i.val * Num - vstar_i * S.Δ i = S.Us i * Num_next ∧
        (∀ hnext : i.val + 1 < S.r_derog,
          Num_next.natDegree ≤ S.P_max (i.val + 1) + (S.Hpoly ⟨i.val + 1, hnext⟩).natDegree ∧
          S.Hpoly ⟨i.val + 1, hnext⟩ ∣
            (Polynomial.X ^ (L + S.S_R) * Polynomial.X ^ (i.val + 1) * S.prefHU (i.val + 1) * Num_next + S.qRem (i.val + 1)) ∧
          ∀ n : ℕ, n < S.ℓ_deg (i.val + 1) →
            0 ≤ ((PowerSeries.coeff n ((S.qStarPrev (i.val + 1) : PowerSeries K) *
              ((Num_next : PowerSeries K) * (S.Hpoly ⟨i.val + 1, hnext⟩ : PowerSeries K)⁻¹)) : K) : ℝ)) ∧
        (i.val + 1 = S.r_derog →
          (∀ m : ℕ, 0 ≤ (((S.qs i.castSucc * Num_next).coeff m : K) : ℝ)) ∧
          S.qs i.castSucc * Num_next ≠ 0) := by
  have hdb := S.degBounds_props i.val i.isLt
  have hℓ_ge2 : 2 ≤ S.ℓ_deg i.val := hdb.1
  have hT_eq : S.T_deg i.val = S.P_max i.val + 1 + (S.qStarPrev i.val).natDegree := hdb.2.1
  have hℓ_eq : S.ℓ_deg i.val = S.T_deg i.val + (S.qStarPrev i.val).natDegree + 1 := hdb.2.2
  have hH_pos : 1 ≤ (S.Hpoly i).natDegree := S.Hpoly_natDegree_pos i
  have hH_ne : S.Hpoly i ≠ 0 := S.Hpoly_ne_zero i
  have hcop_VH : IsCoprime (S.Vbar i) (S.Hpoly i) := S.coprime_Vbar_Hpoly i
  let H_R : Polynomial ℝ := (S.Hpoly i).map S.K2R
  let V_R : Polynomial ℝ := (S.Vbar i).map S.K2R
  let lin : Polynomial ℝ := 1 - Polynomial.C (S.ρD i) * Polynomial.X
  have hH_R_ne : H_R ≠ 0 := fun h => by
    have := congrArg (fun p : Polynomial ℝ => p.coeff 0) h
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    exact S.Hpoly_coeff0_ne_zero i (Subtype.val_injective (by simpa using this))
  have hH_R_deg : H_R.natDegree = (S.Hpoly i).natDegree :=
    Polynomial.natDegree_map_eq_of_injective Subtype.val_injective _
  have hV_R_deg : V_R.natDegree = (S.Vbar i).natDegree :=
    Polynomial.natDegree_map_eq_of_injective Subtype.val_injective _
  have hV_R_pos : ∀ j : ℕ, j ≤ V_R.natDegree → 0 < V_R.coeff j := fun j hj => by
    rw [hV_R_deg] at hj; rw [Polynomial.coeff_map]; exact (S.hVbar_pos i).2 j hj
  -- Fixed L-independent constants for stage i
  rcases S.div_poly_of_Hpoly_dvd i with ⟨C_Q, hC_Q_nn, hdiv_i⟩
  rcases trunc_tail_rem_bound (S.HStar i) (S.HStar_coeff0_ne_zero i) (S.ℓ_deg i.val) with
    ⟨C_tr, hC_tr_nn, htr_bd⟩
  rcases poincare_pos_remainder V_R (by rw [hV_R_deg]; exact (S.hVbar_pos i).1) hV_R_pos (S.ρD i) (S.ρD_pos i) with
    ⟨W_pos, hWpos_pos, hWpos_zero, hVeval_pos, hWpos_id⟩
  rcases bezout_div_norm_bound V_R H_R (by rw [hV_R_deg]; exact (S.hVbar_pos i).1) hH_R_ne
      (isCoprime_map_K2R hcop_VH) with ⟨C_bz, hC_bz_nn, hbz_bd⟩
  let A_lin : ℝ := ∑ k ∈ Finset.range (lin.natDegree + 1), |lin.coeff k|
  have hAlin_nn : 0 ≤ A_lin := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let C_PE : ℝ := C_tr * C_Q
  let C_EQ : ℝ := C_bz * (A_lin * C_PE)
  have hCPE_nn : 0 ≤ C_PE := mul_nonneg hC_tr_nn hC_Q_nn
  have hCEQ_nn : 0 ≤ C_EQ := mul_nonneg hC_bz_nn (mul_nonneg hAlin_nn hCPE_nn)
  -- Threshold M_T: for b ∈ (P_max i, ℓ_deg i), coeff b S_hat > 0 (needed for overlap zone of qStarPrev i * T_i)
  let HS_inv : PowerSeries ℝ := (S.HStar i : PowerSeries ℝ)⁻¹
  let M_HS : ℝ := ∑ k ∈ Finset.range (S.ℓ_deg i.val + 1), |PowerSeries.coeff k HS_inv|
  have hMHS_nn : 0 ≤ M_HS := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc_T_pos : 0 < S.C_hat i * min 1 ((S.ρD i) ^ S.ℓ_deg i.val) :=
    mul_pos (S.C_hat_pos i) (lt_min zero_lt_one (pow_pos (S.ρD_pos i) _))
  rcases exists_exp_dominate hc_T_pos (mul_nonneg hMHS_nn hC_Q_nn) (S.η_spec i).1 (S.η_spec i).2.1 with
    ⟨M_T, hM_T⟩
  -- Threshold M_W: for m ≤ deg(qStarPrev i) + deg(Vbar i) - 1, coeff m (qStarPrev i * W_tot) > 0
  let qSP_R : Polynomial ℝ := (S.qStarPrev i.val).map S.K2R
  have hqSP_R_deg : qSP_R.natDegree = (S.qStarPrev i.val).natDegree :=
    Polynomial.natDegree_map_eq_of_injective Subtype.val_injective _
  have hqSP_R_pos : ∀ j : ℕ, j ≤ qSP_R.natDegree → 0 < qSP_R.coeff j := fun j hj => by
    rw [hqSP_R_deg] at hj; rw [Polynomial.coeff_map]; exact S.qStarPrev_pos_coeffs i.val (le_of_lt i.isLt) j hj
  have hWpos_deg : W_pos.natDegree = (S.Vbar i).natDegree - 1 := by
    apply le_antisymm
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj; exact hWpos_zero j (by have := (S.hVbar_pos i).1; rw [hV_R_deg]; omega)
    · apply Polynomial.le_natDegree_of_ne_zero
      exact (hWpos_pos ((S.Vbar i).natDegree - 1) (by have := (S.hVbar_pos i).1; rw [hV_R_deg]; omega)).ne'
  have hqW_pos := mul_pos_coeffs_real hqSP_R_pos (fun j hj => hWpos_pos j (by
    rw [hWpos_deg] at hj; rw [hV_R_deg]; have := (S.hVbar_pos i).1; omega))
  let D_W : ℕ := qSP_R.natDegree + W_pos.natDegree
  let c_W_min : ℝ := (Finset.range (D_W + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun m => (qSP_R * W_pos).coeff m)
  have hc_W_min_pos : 0 < c_W_min :=
    (Finset.lt_inf'_iff _).mpr fun m hm => hqW_pos.2 m (by rw [Finset.mem_range] at hm; omega)
  let A_qSP : ℝ := ∑ k ∈ Finset.range (qSP_R.natDegree + 1), |qSP_R.coeff k|
  have hAqSP_nn : 0 ≤ A_qSP := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases exists_exp_dominate (mul_pos (mul_pos (S.C_hat_pos i) (pow_pos (S.ρD_pos i) (S.ℓ_deg i.val))) hc_W_min_pos)
      (mul_nonneg hAqSP_nn hCEQ_nn) (S.η_spec i).1 (S.η_spec i).2.1 with ⟨M_W, hM_W⟩
  -- Threshold M_mid / M_end for hDPrev i * P_D i positivity (shared by interior [ℓ_i-1, T_deg(i+1)) and terminal step!)
  let hDP_R : Polynomial ℝ := (S.hDPrev i.val).map S.K2R
  have hhDP_R_deg : hDP_R.natDegree = (S.hDPrev i.val).natDegree :=
    Polynomial.natDegree_map_eq_of_injective Subtype.val_injective _
  have hhDP_R_pos : ∀ j : ℕ, j ≤ hDP_R.natDegree → 0 < hDP_R.coeff j := fun j hj => by
    rw [hhDP_R_deg] at hj; rw [Polynomial.coeff_map]; exact S.hDPrev_pos_coeffs i.val (le_of_lt i.isLt) j hj
  have hPD_pos_coeffs : ∀ j : ℕ, j ≤ (S.P_D i).natDegree → 0 < (S.P_D i).coeff j := fun j hj => by
    rw [(S.factor_D_spec i).2.1] at hj
    have := S.D_polys_natDegree_pos i
    exact (S.factor_D_spec i).2.2.1 j (by omega)
  have hhDP_PD := mul_pos_coeffs_real hhDP_R_pos hPD_pos_coeffs
  let D_PD : ℕ := hDP_R.natDegree + (S.P_D i).natDegree
  let c_PD_min : ℝ := (Finset.range (D_PD + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun m => (hDP_R * S.P_D i).coeff m)
  have hc_PD_min_pos : 0 < c_PD_min :=
    (Finset.lt_inf'_iff _).mpr fun m hm => hhDP_PD.2 m (by rw [Finset.mem_range] at hm; omega)
  let c_Q_lead : ℝ := S.C_hat i * (V_R.eval (1 / S.ρD i))⁻¹ * (S.ρD i) ^ (S.ℓ_deg i.val)
  have hc_Q_lead_pos : 0 < c_Q_lead :=
    mul_pos (mul_pos (S.C_hat_pos i) (inv_pos.mpr hVeval_pos)) (pow_pos (S.ρD_pos i) _)
  -- Terminal threshold M_term (when i + 1 = r_derog): qs i * Q_E dominated by c_Q_lead * c_PD_min * ρD i ^ M
  let qs_R : Polynomial ℝ := (S.qs i.castSucc).map S.K2R
  let A_qs : ℝ := ∑ k ∈ Finset.range (qs_R.natDegree + 1), |qs_R.coeff k|
  have hAqs_nn : 0 ≤ A_qs := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases exists_exp_dominate (mul_pos hc_Q_lead_pos hc_PD_min_pos) (mul_nonneg hAqs_nn hCEQ_nn)
      (S.η_spec i).1 (S.η_spec i).2.1 with ⟨M_term, hM_term⟩
  -- Interior next-stage thresholds (when i + 1 < r_derog)
  have hex_next_thresh : ∃ M_next : ℕ, ∀ hnext : i.val + 1 < S.r_derog,
      let i1 : Fin S.r_derog := ⟨i.val + 1, hnext⟩
      -- (a) Mid range [ℓ_i - 1, T_deg (i + 1)): qStarPrev (i + 1) * (X^{ℓ_i - 1} * Q_E) * (Hpoly i1)⁻¹ bounded by c_Q_lead * c_PD_min * ρD i ^ M
      let qSP1_R : Polynomial ℝ := (S.qStarPrev (i.val + 1)).map S.K2R
      let A_qSP1 : ℝ := ∑ k ∈ Finset.range (qSP1_R.natDegree + 1), |qSP1_R.coeff k|
      let H1_inv : PowerSeries ℝ := ((S.Hpoly i1).map S.K2R : PowerSeries ℝ)⁻¹
      let M_H1 : ℝ := ∑ k ∈ Finset.range (S.T_deg (i.val + 1) + 1), |PowerSeries.coeff k H1_inv|
      (∀ M : ℕ, M_next ≤ M → M_H1 * (A_qSP1 * C_EQ) * (S.η i) ^ M < c_Q_lead * c_PD_min * (S.ρD i) ^ M) ∧
      -- (b) Tail range [T_deg (i + 1), ℓ_deg (i + 1)): C_hat i1 * ρD i1 ^ M * coeff n (qSP1_R * geom(ρD i1)) dominates Q_{i+1} * (HStar i1)⁻¹
      ∃ C_Q1 : ℝ, 0 ≤ C_Q1 ∧
        (∀ (M : ℕ) (Num1 : Polynomial K),
          S.Hpoly i1 ∣ (Polynomial.X ^ M * Polynomial.X ^ (i.val + 1) * S.prefHU (i.val + 1) * Num1 + S.qRem (i.val + 1)) →
          ∃ Poly1 Q1 : Polynomial ℝ,
            Num1.map S.K2R =
              Poly1 * (S.Hpoly i1).map S.K2R +
              Polynomial.C (S.C_hat i1 * (S.ρD i1) ^ M) * S.HStar i1 +
              (1 - Polynomial.C (S.ρD i1) * Polynomial.X) * Q1 ∧
            (((S.HStar i1).natDegree = 0 ∧ Q1 = 0) ∨ Q1.natDegree < (S.HStar i1).natDegree) ∧
            (∀ j : ℕ, |Q1.coeff j| ≤ C_Q1 * (S.η i1) ^ M) ∧
            (∀ d : ℕ, Num1.natDegree ≤ d + (S.Hpoly i1).natDegree → Poly1.natDegree ≤ d)) ∧
        (∀ M : ℕ, M_next ≤ M →
          let HS1_inv : PowerSeries ℝ := (S.HStar i1 : PowerSeries ℝ)⁻¹
          let M_HS1 : ℝ := ∑ k ∈ Finset.range (S.ℓ_deg (i.val + 1) + 1), |PowerSeries.coeff k HS1_inv|
          M_HS1 * (A_qSP1 * C_Q1) * (S.η i1) ^ M <
            S.C_hat i1 * ((qSP1_R.coeff 0) * min 1 ((S.ρD i1) ^ S.ℓ_deg (i.val + 1))) * (S.ρD i1) ^ M) := by
    by_cases hnext : i.val + 1 < S.r_derog
    · let i1 : Fin S.r_derog := ⟨i.val + 1, hnext⟩
      let qSP1_R : Polynomial ℝ := (S.qStarPrev (i.val + 1)).map S.K2R
      let A_qSP1 : ℝ := ∑ k ∈ Finset.range (qSP1_R.natDegree + 1), |qSP1_R.coeff k|
      have hAqSP1_nn : 0 ≤ A_qSP1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
      let H1_inv : PowerSeries ℝ := ((S.Hpoly i1).map S.K2R : PowerSeries ℝ)⁻¹
      let M_H1 : ℝ := ∑ k ∈ Finset.range (S.T_deg (i.val + 1) + 1), |PowerSeries.coeff k H1_inv|
      have hMH1_nn : 0 ≤ M_H1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
      rcases exists_exp_dominate (mul_pos hc_Q_lead_pos hc_PD_min_pos)
          (mul_nonneg hMH1_nn (mul_nonneg hAqSP1_nn hCEQ_nn)) (S.η_spec i).1 (S.η_spec i).2.1 with ⟨M_a, hM_a⟩
      rcases S.div_poly_of_Hpoly_dvd i1 with ⟨C_Q1, hC_Q1_nn, hdiv1⟩
      let HS1_inv : PowerSeries ℝ := (S.HStar i1 : PowerSeries ℝ)⁻¹
      let M_HS1 : ℝ := ∑ k ∈ Finset.range (S.ℓ_deg (i.val + 1) + 1), |PowerSeries.coeff k HS1_inv|
      have hMHS1_nn : 0 ≤ M_HS1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hqSP1_0 : 0 < qSP1_R.coeff 0 := by
        dsimp only [qSP1_R]; rw [Polynomial.coeff_map]; exact S.qStarPrev_pos_coeffs (i.val + 1) (le_of_lt hnext) 0 (Nat.zero_le _)
      have hc_b_pos : 0 < S.C_hat i1 * (qSP1_R.coeff 0 * min 1 ((S.ρD i1) ^ S.ℓ_deg (i.val + 1))) :=
        mul_pos (S.C_hat_pos i1) (mul_pos hqSP1_0 (lt_min zero_lt_one (pow_pos (S.ρD_pos i1) _)))
      rcases exists_exp_dominate hc_b_pos (mul_nonneg hMHS1_nn (mul_nonneg hAqSP1_nn hC_Q1_nn))
          (S.η_spec i1).1 (S.η_spec i1).2.1 with ⟨M_b, hM_b⟩
      refine ⟨max M_a M_b, fun _ => ⟨fun M hM => hM_a M (le_trans (le_max_left _ _) hM),
        C_Q1, hC_Q1_nn, hdiv1, fun M hM => hM_b M (le_trans (le_max_right _ _) hM)⟩⟩
    · exact ⟨0, fun h => absurd h hnext⟩
  rcases hex_next_thresh with ⟨M_next, hM_next⟩
  -- Combine all thresholds into L_out
  let L_out : ℕ := max L_in (max (max M_T M_W) (max M_term M_next))
  have hL_in_le : L_in ≤ L_out := le_max_left _ _
  refine ⟨L_out, hL_in_le, fun L hL => ?_⟩
  dsimp only
  let M : ℕ := L + S.S_R
  have hM_T_le : M_T ≤ M := by dsimp only [M, L_out] at hL ⊢; omega
  have hM_W_le : M_W ≤ M := by dsimp only [M, L_out] at hL ⊢; omega
  have hM_term_le : M_term ≤ M := by dsimp only [M, L_out] at hL ⊢; omega
  have hM_next_le : M_next ≤ M := by dsimp only [M, L_out] at hL ⊢; omega
  have hL_in_L : L_in ≤ L := le_trans hL_in_le hL
  let Num : Polynomial K := Num_fn L hL_in_L
  have hNum_deg : Num.natDegree ≤ S.P_max i.val + (S.Hpoly i).natDegree := hdeg_in L hL_in_L
  have hNum_dvd : S.Hpoly i ∣ (Polynomial.X ^ M * Polynomial.X ^ i.val * S.prefHU i.val * Num + S.qRem i.val) :=
    hdvd_in L hL_in_L
  have hS_pos_in := hpos_in L hL_in_L
  -- Decomposition of Num_i and S_hat_i
  rcases hdiv_i M Num hNum_dvd with ⟨Poly, Q, hdecomp, hQ_deg, hQ_bd, hPoly_deg⟩
  have hPoly_le : Poly.natDegree ≤ S.P_max i.val := hPoly_deg (S.P_max i.val) hNum_deg
  let S_hat : PowerSeries K := (Num : PowerSeries K) * (S.Hpoly i : PowerSeries K)⁻¹
  have hH_cc : PowerSeries.constantCoeff (S.Hpoly i : PowerSeries K) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe]; exact S.Hpoly_coeff0_ne_zero i
  have hSH : S_hat * (S.Hpoly i : PowerSeries K) = (Num : PowerSeries K) := by
    dsimp only [S_hat]; rw [mul_assoc, PowerSeries.inv_mul_cancel _ hH_cc, mul_one]
  have hS_decomp : PowerSeries.map S.K2R S_hat =
      (Poly : PowerSeries ℝ) +
      PowerSeries.C (S.C_hat i * (S.ρD i) ^ M) * PowerSeries.mk (fun n => (S.ρD i) ^ n) +
      (Q : PowerSeries ℝ) * HS_inv :=
    S.series_decomp_of_Hpoly_eq i Num S_hat Poly Q (S.C_hat i * (S.ρD i) ^ M) hSH hdecomp
  -- Truncate S_hat at ℓ_deg i and extract P_tot
  let ℓ : ℕ := S.ℓ_deg i.val
  let T_i : Polynomial K := ∑ m ∈ Finset.range ℓ, Polynomial.C (PowerSeries.coeff m S_hat) * Polynomial.X ^ m
  have hNum_lt : Num.natDegree < ℓ + (S.Hpoly i).natDegree := by dsimp only [ℓ]; omega
  rcases tail_series_mul_eq_poly (S.Hpoly i) Num S_hat ℓ hSH (Or.inr hNum_lt) with
    ⟨P_tot, hPtot_deg0, hXP_tot, _⟩
  have hPtot_deg : P_tot.natDegree < (S.Hpoly i).natDegree := by
    rcases hPtot_deg0 with ⟨h0, _⟩ | hlt; · omega
    · exact hlt
  -- Compute P_tot.map K2R = C(C_hat i * ρD i^(M + ℓ)) * HStar i + lin * P_E!
  rcases htr_bd Q (C_Q * (S.η i) ^ M) (mul_nonneg hC_Q_nn (pow_nonneg (S.η_spec i).1.le _)) hQ_deg hQ_bd with
    ⟨P_E, hPE_deg, hXPE, _, hPE_bd⟩
  have hPtot_map : P_tot.map S.K2R =
      Polynomial.C (S.C_hat i * (S.ρD i) ^ (M + ℓ)) * S.HStar i + lin * P_E := by
    let T_geom : Polynomial ℝ :=
      ∑ m ∈ Finset.range ℓ, Polynomial.C (S.C_hat i * (S.ρD i) ^ M * (S.ρD i) ^ m) * Polynomial.X ^ m
    let T_Q : Polynomial ℝ :=
      ∑ n ∈ Finset.range ℓ, Polynomial.C (PowerSeries.coeff n ((Q : PowerSeries ℝ) * HS_inv)) * Polynomial.X ^ n
    have hTi_map : T_i.map S.K2R = Poly + T_geom + T_Q := by
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_add]
      have hTi_c : T_i.coeff k = if k < ℓ then PowerSeries.coeff k S_hat else 0 := truncSeries_coeff S_hat ℓ k
      have hTg_c : T_geom.coeff k = if k < ℓ then S.C_hat i * (S.ρD i) ^ M * (S.ρD i) ^ k else 0 := by
        dsimp only [T_geom]
        simpa [PowerSeries.coeff_mk] using
          truncSeries_coeff (PowerSeries.mk (fun m => S.C_hat i * (S.ρD i) ^ M * (S.ρD i) ^ m)) ℓ k
      have hTQ_c : T_Q.coeff k = if k < ℓ then PowerSeries.coeff k ((Q : PowerSeries ℝ) * HS_inv) else 0 :=
        truncSeries_coeff ((Q : PowerSeries ℝ) * HS_inv) ℓ k
      rw [hTi_c, hTg_c, hTQ_c]
      by_cases hk : k < ℓ
      · simp only [hk, ↓reduceIte]
        have h1 := congrArg (PowerSeries.coeff k) hS_decomp
        rw [PowerSeries.coeff_map, map_add, map_add, Polynomial.coeff_coe,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_mk] at h1
        exact h1
      · simp only [hk, ↓reduceIte, map_zero, add_zero]
        symm; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have : ℓ = S.ℓ_deg i.val := rfl; omega)
    have hX_eq : Polynomial.X ^ ℓ * P_tot.map S.K2R =
        Polynomial.X ^ ℓ * (Polynomial.C (S.C_hat i * (S.ρD i) ^ (M + ℓ)) * S.HStar i + lin * P_E) := by
      have hm := congrArg (Polynomial.map S.K2R) hXP_tot
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sub] at hm
      rw [hm, hdecomp, hTi_map]
      have hH_fac : (S.Hpoly i).map S.K2R = lin * S.HStar i := S.Hpoly_map_eq i
      have hgeom_eq := geom_trunc_mul_one_sub (S.C_hat i * (S.ρD i) ^ M) (S.ρD i) ℓ
      have hpow_eq : S.C_hat i * (S.ρD i) ^ M * (S.ρD i) ^ ℓ = S.C_hat i * (S.ρD i) ^ (M + ℓ) := by
        rw [pow_add]; ring
      rw [hpow_eq] at hgeom_eq
      change Poly * H_R + Polynomial.C (S.C_hat i * (S.ρD i) ^ M) * S.HStar i + lin * Q -
          (Poly + T_geom + T_Q) * H_R = _
      have h1 : lin * T_geom = Polynomial.C (S.C_hat i * (S.ρD i) ^ M) -
          Polynomial.C (S.C_hat i * (S.ρD i) ^ (M + ℓ)) * Polynomial.X ^ ℓ := hgeom_eq
      have h2 : Polynomial.X ^ ℓ * P_E = Q - T_Q * S.HStar i := hXPE
      have h3 : H_R = lin * S.HStar i := hH_fac
      linear_combination -(S.HStar i) * h1 - lin * h2 - (T_geom + T_Q) * h3
    ext n
    have hn := congrArg (fun p : Polynomial ℝ => p.coeff (ℓ + n)) hX_eq
    rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul'] at hn
    simpa using hn
  -- Bézout division of P_tot over K: P_tot = W_tot * Hpoly i + Vbar i * Q_tot
  have hbez_K := bezout_div_exists_unique (S.Vbar i) (S.Hpoly i) (S.hVbar_pos i).1 hH_ne hcop_VH P_tot (Or.inr hPtot_deg)
  rcases hbez_K.exists with ⟨⟨W_tot, Q_tot⟩, hWtot_deg, hQtot_deg0, hPtot_eq⟩
  have hQtot_deg : Q_tot.natDegree < (S.Hpoly i).natDegree := by
    rcases hQtot_deg0 with ⟨h0, _⟩ | hlt; · omega
    · exact hlt
  -- Bézout division of lin * P_E over ℝ with norm bound C_EQ * (η i) ^ M!
  have hlinPE_deg : (lin * P_E).natDegree < H_R.natDegree := by
    have hH_fac : H_R = lin * S.HStar i := S.Hpoly_map_eq i
    have hlin_deg : lin.natDegree = 1 := by
      have hC : (Polynomial.C (S.ρD i) * Polynomial.X : Polynomial ℝ).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul (S.ρD_pos i).ne', Polynomial.natDegree_X]
      dsimp only [lin]
      rw [sub_eq_add_neg, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · rw [Polynomial.natDegree_neg, hC]
      · rw [Polynomial.natDegree_neg, hC, Polynomial.natDegree_one]; omega
    have hlin_ne : lin ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hlin_deg; omega
    have hHS_ne : S.HStar i ≠ 0 := fun h => S.HStar_coeff0_ne_zero i (by simp [h])
    have hHR_d : H_R.natDegree = 1 + (S.HStar i).natDegree := by
      rw [hH_fac, Polynomial.natDegree_mul hlin_ne hHS_ne, hlin_deg]
    rcases hPE_deg with ⟨_, rfl⟩ | hlt
    · rw [mul_zero, Polynomial.natDegree_zero, hHR_d]; omega
    · refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_; omega
  have hbez_E := bezout_div_exists_unique V_R H_R (by rw [hV_R_deg]; exact (S.hVbar_pos i).1) hH_R_ne
    (isCoprime_map_K2R hcop_VH) (lin * P_E) (Or.inr hlinPE_deg)
  rcases hbez_E.exists with ⟨⟨W_E, Q_E⟩, hWE_deg, hQE_deg0, hPE_eq⟩
  dsimp only at hWE_deg hQE_deg0 hPE_eq
  have hQE_deg : Q_E.natDegree < H_R.natDegree := by
    rcases hQE_deg0 with ⟨h0, _⟩ | hlt; · rw [hH_R_deg] at h0; omega
    · exact hlt
  have hlinPE_bd : ∀ j : ℕ, |(lin * P_E).coeff j| ≤ A_lin * C_PE * (S.η i) ^ M := fun j => by
    have h1 := poly_mul_const_norm_bound lin P_E (C_PE * (S.η i) ^ M)
      (mul_nonneg hCPE_nn (pow_nonneg (S.η_spec i).1.le _))
      (fun k => by simpa [C_PE, mul_assoc] using hPE_bd k) j
    simpa [A_lin, mul_assoc] using h1
  have hEQ_bds := hbz_bd (lin * P_E) W_E Q_E (A_lin * C_PE * (S.η i) ^ M)
    (mul_nonneg (mul_nonneg hAlin_nn hCPE_nn) (pow_nonneg (S.η_spec i).1.le _))
    (Or.inr hlinPE_deg) hWE_deg (Or.inr hQE_deg) hPE_eq hlinPE_bd
  have hWE_bd : ∀ j : ℕ, |W_E.coeff j| ≤ C_EQ * (S.η i) ^ M := fun j => by
    simpa [C_EQ, mul_assoc] using hEQ_bds.1 j
  have hQE_bd : ∀ j : ℕ, |Q_E.coeff j| ≤ C_EQ * (S.η i) ^ M := fun j => by
    simpa [C_EQ, mul_assoc] using hEQ_bds.2 j
  -- Uniqueness of Bézout over ℝ identifies W_tot.map K2R and Q_tot.map K2R!
  have hWQ_map : W_tot.map S.K2R = Polynomial.C (S.C_hat i * (S.ρD i) ^ (M + ℓ)) * W_pos + W_E ∧
      Q_tot.map S.K2R = Polynomial.C (c_Q_lead * (S.ρD i) ^ M) * S.HStar i + Q_E := by
    have hPtot_R_deg : (P_tot.map S.K2R).natDegree < H_R.natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective, hH_R_deg]; exact hPtot_deg
    have huniq := bezout_div_exists_unique V_R H_R (by rw [hV_R_deg]; exact (S.hVbar_pos i).1) hH_R_ne
      (isCoprime_map_K2R hcop_VH) (P_tot.map S.K2R) (Or.inr hPtot_R_deg)
    have hpair1 : (W_tot.map S.K2R = 0 ∨ (W_tot.map S.K2R).natDegree < V_R.natDegree) ∧
        ((H_R.natDegree = 0 ∧ Q_tot.map S.K2R = 0) ∨ (Q_tot.map S.K2R).natDegree < H_R.natDegree) ∧
        P_tot.map S.K2R = W_tot.map S.K2R * H_R + V_R * Q_tot.map S.K2R := by
      refine ⟨?_, Or.inr ?_, ?_⟩
      · rcases hWtot_deg with rfl | hlt
        · left; simp
        · right; rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective, hV_R_deg]; exact hlt
      · rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective, hH_R_deg]; exact hQtot_deg
      · have hm := congrArg (Polynomial.map S.K2R) hPtot_eq
        simpa [H_R, V_R, Polynomial.map_add, Polynomial.map_mul] using hm
    let W_rhs : Polynomial ℝ := Polynomial.C (S.C_hat i * (S.ρD i) ^ (M + ℓ)) * W_pos + W_E
    let Q_rhs : Polynomial ℝ := Polynomial.C (c_Q_lead * (S.ρD i) ^ M) * S.HStar i + Q_E
    have hpair2 : (W_rhs = 0 ∨ W_rhs.natDegree < V_R.natDegree) ∧
        ((H_R.natDegree = 0 ∧ Q_rhs = 0) ∨ Q_rhs.natDegree < H_R.natDegree) ∧
        P_tot.map S.K2R = W_rhs * H_R + V_R * Q_rhs := by
      refine ⟨Or.inr ?_, Or.inr ?_, ?_⟩
      · dsimp only [W_rhs]
        refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
        · refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
          rw [hWpos_deg, hV_R_deg]; have := (S.hVbar_pos i).1; omega
        · rcases hWE_deg with rfl | hlt; · rw [Polynomial.natDegree_zero, hV_R_deg]; have := (S.hVbar_pos i).1; omega
          · exact hlt
      · dsimp only [Q_rhs]
        have hH_fac : H_R = lin * S.HStar i := S.Hpoly_map_eq i
        have hlin_deg : lin.natDegree = 1 := by
          have hC : (Polynomial.C (S.ρD i) * Polynomial.X : Polynomial ℝ).natDegree = 1 := by
            rw [Polynomial.natDegree_C_mul (S.ρD_pos i).ne', Polynomial.natDegree_X]
          dsimp only [lin]
          rw [sub_eq_add_neg, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
          · rw [Polynomial.natDegree_neg, hC]
          · rw [Polynomial.natDegree_neg, hC, Polynomial.natDegree_one]; omega
        have hlin_ne : lin ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hlin_deg; omega
        have hHS_ne : S.HStar i ≠ 0 := fun h => S.HStar_coeff0_ne_zero i (by simp [h])
        have hHR_d : H_R.natDegree = 1 + (S.HStar i).natDegree := by
          rw [hH_fac, Polynomial.natDegree_mul hlin_ne hHS_ne, hlin_deg]
        refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ hQE_deg)
        exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by omega)
      · rw [hPtot_map, hPE_eq]
        dsimp only [W_rhs, Q_rhs]
        have hH_fac : H_R = lin * S.HStar i := S.Hpoly_map_eq i
        have hc_eq : Polynomial.C (c_Q_lead * (S.ρD i) ^ M) =
            Polynomial.C (S.C_hat i * (S.ρD i) ^ (M + ℓ)) * Polynomial.C (V_R.eval (1 / S.ρD i))⁻¹ := by
          rw [← map_mul]; congr 1; dsimp only [c_Q_lead]; rw [pow_add]; ring
        rw [hc_eq]
        have h1 : lin * W_pos + Polynomial.C (V_R.eval (1 / S.ρD i))⁻¹ * V_R = 1 := hWpos_id
        linear_combination -(Polynomial.C (S.C_hat i * (S.ρD i) ^ (M + ℓ)) * S.HStar i) * h1 -
          (Polynomial.C (S.C_hat i * (S.ρD i) ^ (M + ℓ)) * W_pos) * hH_fac
    have heq := huniq.unique (y₁ := (W_tot.map S.K2R, Q_tot.map S.K2R)) (y₂ := (W_rhs, Q_rhs)) hpair1 hpair2
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  -- Define vstar_i and Num_next!
  let vstar_i : Polynomial K := S.qStarPrev i.val * (T_i + Polynomial.X ^ ℓ * W_tot)
  let Num_next : Polynomial K := Polynomial.X ^ (ℓ - 1) * Q_tot
  -- 1. Divisibility: qPrev i ∣ vstar_i
  have hvstar_dvd : S.qPrev i.val ∣ vstar_i :=
    dvd_mul_of_dvd_left (dvd_mul_right (S.qPrev i.val) (S.hDPrev i.val)) _
  -- 2. Nonnegativity of vstar_i = qStarPrev i * T_i + X^ℓ * (qStarPrev i * W_tot)
  have hqT_nn : ∀ n : ℕ, 0 ≤ (((S.qStarPrev i.val * T_i).coeff n : K) : ℝ) := by
    intro n
    by_cases hn : n < ℓ
    · have hcoeff_eq : (S.qStarPrev i.val * T_i).coeff n =
          PowerSeries.coeff n ((S.qStarPrev i.val : PowerSeries K) * S_hat) := by
        rw [Polynomial.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_antidiagonal] at hx
        rw [Polynomial.coeff_coe, truncSeries_coeff, ite_eq_left (by omega)]
      rw [hcoeff_eq]; exact hS_pos_in n hn
    · -- Overlap zone n ≥ ℓ: every term with a ≤ deg(qStarPrev i) and b < ℓ has b > P_max i, so coeff b S_hat > 0!
      rw [Polynomial.coeff_mul]
      push_cast
      apply Finset.sum_nonneg
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      by_cases ha : x.1 ≤ (S.qStarPrev i.val).natDegree
      · by_cases hb : x.2 < ℓ
        · have ha_pos : 0 ≤ (((S.qStarPrev i.val).coeff x.1 : K) : ℝ) :=
            (S.qStarPrev_pos_coeffs i.val (le_of_lt i.isLt) x.1 ha).le
          have hb_gt : S.P_max i.val < x.2 := by dsimp only [ℓ] at hb hn; omega
          have hTb_pos : 0 ≤ ((T_i.coeff x.2 : K) : ℝ) := by
            rw [truncSeries_coeff, ite_eq_left hb]
            have h1 := congrArg (PowerSeries.coeff x.2) hS_decomp
            rw [PowerSeries.coeff_map, map_add, map_add, Polynomial.coeff_coe,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Poly.natDegree < x.2),
              zero_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk] at h1
            have hQ_err : |PowerSeries.coeff x.2 ((Q : PowerSeries ℝ) * HS_inv)| ≤ M_HS * C_Q * (S.η i) ^ M := by
              rw [PowerSeries.coeff_mul]
              calc |∑ y ∈ Finset.antidiagonal x.2, PowerSeries.coeff y.1 (Q : PowerSeries ℝ) * PowerSeries.coeff y.2 HS_inv|
                  ≤ ∑ y ∈ Finset.antidiagonal x.2, (C_Q * (S.η i) ^ M) * |PowerSeries.coeff y.2 HS_inv| := by
                    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun y _ => ?_)
                    rw [abs_mul, Polynomial.coeff_coe]
                    exact mul_le_mul_of_nonneg_right (hQ_bd y.1) (abs_nonneg _)
                _ ≤ ∑ k ∈ Finset.range (ℓ + 1), (C_Q * (S.η i) ^ M) * |PowerSeries.coeff k HS_inv| := by
                    have hsub : (Finset.antidiagonal x.2).image Prod.snd ⊆ Finset.range (ℓ + 1) := by
                      intro k hk; rcases Finset.mem_image.mp hk with ⟨y, hy, rfl⟩
                      rw [Finset.mem_antidiagonal] at hy; exact Finset.mem_range.mpr (by omega)
                    have hinj : Set.InjOn Prod.snd ((Finset.antidiagonal x.2) : Set (ℕ × ℕ)) := by
                      intro y₁ hy₁ y₂ hy₂ heq
                      simp only [Finset.mem_coe, Finset.mem_antidiagonal] at hy₁ hy₂
                      exact Prod.ext (by omega) heq
                    rw [← Finset.sum_image (f := fun k => (C_Q * (S.η i) ^ M) * |PowerSeries.coeff k HS_inv|) hinj]
                    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                      mul_nonneg (mul_nonneg hC_Q_nn (pow_nonneg (S.η_spec i).1.le _)) (abs_nonneg _)
                _ = M_HS * C_Q * (S.η i) ^ M := by rw [← Finset.mul_sum]; dsimp only [M_HS, ℓ]; ring
            have hpow_ge : min 1 ((S.ρD i) ^ ℓ) ≤ (S.ρD i) ^ x.2 := by
              by_cases hρ1 : 1 ≤ S.ρD i
              · exact le_trans (min_le_left _ _) (one_le_pow₀ hρ1)
              · push Not at hρ1
                exact le_trans (min_le_right _ _) (pow_le_pow_of_le_one (S.ρD_pos i).le hρ1.le (by omega))
            have hmain_ge : S.C_hat i * min 1 ((S.ρD i) ^ ℓ) * (S.ρD i) ^ M ≤
                S.C_hat i * (S.ρD i) ^ M * (S.ρD i) ^ x.2 := by
              have := mul_le_mul_of_nonneg_left hpow_ge (mul_nonneg (S.C_hat_pos i).le (pow_nonneg (S.ρD_pos i).le M))
              linarith
            have hdom := hM_T M hM_T_le
            have hneg := (abs_le.mp hQ_err).1
            change 0 ≤ S.K2R (PowerSeries.coeff x.2 S_hat)
            rw [h1]; linarith
          exact mul_nonneg ha_pos hTb_pos
        · rw [truncSeries_coeff, ite_eq_right hb, ZeroMemClass.coe_zero, mul_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), ZeroMemClass.coe_zero, zero_mul]
  have hqW_nn : ∀ m : ℕ, 0 ≤ (((S.qStarPrev i.val * W_tot).coeff m : K) : ℝ) := by
    intro m
    have hmap : (S.qStarPrev i.val * W_tot).map S.K2R =
        Polynomial.C (S.C_hat i * (S.ρD i) ^ (M + ℓ)) * (qSP_R * W_pos) + qSP_R * W_E := by
      rw [Polynomial.map_mul, hWQ_map.1]; dsimp only [qSP_R]; ring
    have hcoeff : (((S.qStarPrev i.val * W_tot).coeff m : K) : ℝ) =
        S.C_hat i * (S.ρD i) ^ (M + ℓ) * (qSP_R * W_pos).coeff m + (qSP_R * W_E).coeff m := by
      have h1 := congrArg (fun p : Polynomial ℝ => p.coeff m) hmap
      rw [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_C_mul] at h1
      exact h1
    rw [hcoeff]
    by_cases hm : m ≤ D_W
    · have hmain_ge : S.C_hat i * (S.ρD i) ^ ℓ * c_W_min * (S.ρD i) ^ M ≤
          S.C_hat i * (S.ρD i) ^ (M + ℓ) * (qSP_R * W_pos).coeff m := by
        have hmin_le : c_W_min ≤ (qSP_R * W_pos).coeff m :=
          Finset.inf'_le (f := fun k => (qSP_R * W_pos).coeff k) (Finset.mem_range.mpr (by omega))
        have hpow : (S.ρD i) ^ (M + ℓ) = (S.ρD i) ^ ℓ * (S.ρD i) ^ M := by rw [pow_add, mul_comm]
        rw [hpow]
        have h1 := mul_le_mul_of_nonneg_left hmin_le
          (mul_nonneg (mul_nonneg (S.C_hat_pos i).le (pow_nonneg (S.ρD_pos i).le ℓ)) (pow_nonneg (S.ρD_pos i).le M))
        linarith
      have herr : |(qSP_R * W_E).coeff m| ≤ A_qSP * C_EQ * (S.η i) ^ M := by
        simpa [A_qSP, mul_assoc] using poly_mul_const_norm_bound qSP_R W_E (C_EQ * (S.η i) ^ M)
          (mul_nonneg hCEQ_nn (pow_nonneg (S.η_spec i).1.le _)) hWE_bd m
      have hdom := hM_W M hM_W_le
      have hneg := (abs_le.mp herr).1
      linarith
    · have h1 : (qSP_R * W_pos).coeff m = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hqW_pos.1]; dsimp only [D_W] at hm; omega)
      have h2 : (qSP_R * W_E).coeff m = 0 := by
        rcases hWE_deg with h0 | hlt
        · rw [h0, mul_zero, Polynomial.coeff_zero]
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
          dsimp only [D_W] at hm; rw [hWpos_deg] at hm; rw [hV_R_deg] at hlt; omega
      rw [h1, h2, mul_zero, add_zero]
  have hvstar_nn : ∀ n : ℕ, 0 ≤ ((vstar_i.coeff n : K) : ℝ) := fun n => by
    have hsplit : vstar_i = S.qStarPrev i.val * T_i + Polynomial.X ^ ℓ * (S.qStarPrev i.val * W_tot) := by
      dsimp only [vstar_i]; ring
    rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
    push_cast
    apply add_nonneg (hqT_nn n)
    split_ifs
    · exact hqW_nn (n - ℓ)
    · simp
  -- 3. Telescoping polynomial identity: qPrev i * Num - vstar_i * Δ i = Us i * Num_next!
  have htele_step : S.qPrev i.val * Num - vstar_i * S.Δ i = S.Us i * Num_next := by
    have hhD_ne : S.hDPrev i.val ≠ 0 := fun h => S.hDPrev_coeff0_ne_zero i.val (le_of_lt i.isLt) (by simp [h])
    apply mul_left_cancel₀ hhD_ne
    have hX_split : (Polynomial.X : Polynomial K) ^ ℓ = Polynomial.X ^ (ℓ - 1) * Polynomial.X := by
      rw [← pow_succ]; congr 1; dsimp only [ℓ]; omega
    have h1 : Num - (T_i + Polynomial.X ^ ℓ * W_tot) * S.Hpoly i = Polynomial.X ^ ℓ * S.Vbar i * Q_tot := by
      linear_combination -hXP_tot + Polynomial.X ^ ℓ * hPtot_eq
    calc S.hDPrev i.val * (S.qPrev i.val * Num - vstar_i * S.Δ i)
        = S.qStarPrev i.val * (Num - (T_i + Polynomial.X ^ ℓ * W_tot) * S.Hpoly i) := by
            dsimp only [vstar_i]; unfold qStarPrev Hpoly; ring
      _ = S.qStarPrev i.val * (Polynomial.X ^ ℓ * S.Vbar i * Q_tot) := by rw [h1]
      _ = Polynomial.X ^ (ℓ - 1) * (Polynomial.X * S.qStarPrev i.val * S.Vbar i) * Q_tot := by
            rw [hX_split]; ring
      _ = Polynomial.X ^ (ℓ - 1) * (S.hDPrev i.val * S.Us i) * Q_tot := by rw [S.qStarPrev_X_Vbar_eq i]
      _ = S.hDPrev i.val * (S.Us i * Num_next) := by dsimp only [Num_next]; ring
  refine ⟨vstar_i, Num_next, hvstar_nn, hvstar_dvd, htele_step, ?_, ?_⟩
  · -- 4. Interior step: i.val + 1 < S.r_derog
    intro hnext
    let i1 : Fin S.r_derog := ⟨i.val + 1, hnext⟩
    have hHpoly_deg_split : (S.Hpoly i).natDegree =
        (S.hDPrev i.val).natDegree + (S.Dhat_polys i).natDegree + (S.Hpoly i1).natDegree := by
      have h1 : S.Hpoly i = S.hDPrev i.val * S.Dhat_polys i * S.Hpoly i1 := by
        change S.hDPrev i.val * S.Δ i = S.hDPrev i.val * S.Dhat_polys i * S.Hpoly i1
        rw [S.Δ_eq_Dhat_mul_Hpoly_succ i hnext]; ring
      have hhD_ne : S.hDPrev i.val ≠ 0 := fun h => S.hDPrev_coeff0_ne_zero i.val (le_of_lt i.isLt) (by simp [h])
      have hDhat_ne : S.Dhat_polys i ≠ 0 := fun h => S.Dhat_coeff0_ne_zero i (by simp [h])
      rw [h1, Polynomial.natDegree_mul (mul_ne_zero hhD_ne hDhat_ne) (S.Hpoly_ne_zero i1),
        Polynomial.natDegree_mul hhD_ne hDhat_ne]
    have hNum_next_deg : Num_next.natDegree ≤ S.P_max (i.val + 1) + (S.Hpoly i1).natDegree := by
      dsimp only [Num_next]
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_X_pow]
      have hPm1 : S.P_max (i.val + 1) = ℓ - 2 + (S.hDPrev i.val).natDegree + (S.Dhat_polys i).natDegree := by
        simp [P_max, degBounds, i.isLt, ℓ, ℓ_deg]
      omega
    -- Modular divisibility at stage i + 1 via Δ i = Dhat_polys i * Hpoly i1!
    have hNum_next_dvd : S.Hpoly i1 ∣
        (Polynomial.X ^ M * Polynomial.X ^ (i.val + 1) * S.prefHU (i.val + 1) * Num_next + S.qRem (i.val + 1)) := by
      have hΔ_dvd_i : S.Δ i ∣
          (Polynomial.X ^ M * Polynomial.X ^ i.val * S.prefHU i.val * Num + S.qRem i.val) :=
        dvd_trans (dvd_mul_left (S.Δ i) (S.hDPrev i.val)) hNum_dvd
      have hqP_next : S.qPrev (i.val + 1) = S.qs i.castSucc := by
        unfold qPrev
        have hcond : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ S.r_derog := ⟨by omega, le_of_lt hnext⟩
        have hfin : (⟨i.val + 1 - 1, by omega⟩ : Fin (S.r_derog + 1)) = i.castSucc := Fin.ext (by simp)
        simp only [hcond, and_self, ↓reduceDIte, hfin]
      have hqRem_eq : S.qPrev i.val * S.qRem i.val = S.qs i.castSucc * S.qRem (i.val + 1) := by
        rw [← S.qRem_spec i.val, S.qRem_spec (i.val + 1), hqP_next]
      have hΔ_dvd_mul : S.Δ i ∣
          S.qs i.castSucc * (Polynomial.X ^ M * Polynomial.X ^ (i.val + 1) * S.prefHU (i.val + 1) * Num_next + S.qRem (i.val + 1)) := by
        have h_id : S.qs i.castSucc * (Polynomial.X ^ M * Polynomial.X ^ (i.val + 1) * S.prefHU (i.val + 1) * Num_next + S.qRem (i.val + 1)) =
            S.qPrev i.val * (Polynomial.X ^ M * Polynomial.X ^ i.val * S.prefHU i.val * Num + S.qRem i.val) -
            (Polynomial.X ^ M * Polynomial.X ^ i.val * S.prefHU i.val * vstar_i) * S.Δ i := by
          have hstep_U : S.Us i = Polynomial.X * S.qs i.castSucc * S.hU i := rfl
          have hpref_next := S.prefHU_step i
          rw [hpref_next, pow_succ]
          rw [hstep_U] at htele_step
          linear_combination -(Polynomial.X ^ M * Polynomial.X ^ i.val * S.prefHU i.val) * htele_step - hqRem_eq
        rw [h_id]
        exact dvd_sub (dvd_mul_of_dvd_right hΔ_dvd_i _) (dvd_mul_left (S.Δ i) _)
      have hΔ_dvd_next : S.Δ i ∣
          (Polynomial.X ^ M * Polynomial.X ^ (i.val + 1) * S.prefHU (i.val + 1) * Num_next + S.qRem (i.val + 1)) :=
        (S.qs_isCoprime_Δ i).symm.dvd_of_dvd_mul_left hΔ_dvd_mul
      exact dvd_trans ⟨S.Dhat_polys i, by rw [S.Δ_eq_Dhat_mul_Hpoly_succ i hnext]; ring⟩ hΔ_dvd_next
    -- Positivity of qStarPrev (i + 1) * S_hat_{i+1} on [0, ℓ_deg (i + 1))!
    refine ⟨hNum_next_deg, hNum_next_dvd, fun n hn => ?_⟩
    rcases hM_next hnext with ⟨hM_a, C_Q1, hC_Q1_nn, hdiv1, hM_b⟩
    let S_hat1 : PowerSeries K := (Num_next : PowerSeries K) * (S.Hpoly i1 : PowerSeries K)⁻¹
    have hH1_cc : PowerSeries.constantCoeff (S.Hpoly i1 : PowerSeries K) ≠ 0 := by
      rw [Polynomial.constantCoeff_coe]; exact S.Hpoly_coeff0_ne_zero i1
    have hS1H1 : S_hat1 * (S.Hpoly i1 : PowerSeries K) = (Num_next : PowerSeries K) := by
      dsimp only [S_hat1]; rw [mul_assoc, PowerSeries.inv_mul_cancel _ hH1_cc, mul_one]
    by_cases hn_lo : n < ℓ - 1
    · -- n < ℓ - 1: X^(ℓ - 1) divides Num_next, hence coeff n (qStarPrev (i + 1) * S_hat1) = 0!
      have hS1_eq : S_hat1 = PowerSeries.X ^ (ℓ - 1) * ((Q_tot : PowerSeries K) * (S.Hpoly i1 : PowerSeries K)⁻¹) := by
        dsimp only [S_hat1, Num_next]; rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc]
      have h0 : PowerSeries.coeff n ((S.qStarPrev (i.val + 1) : PowerSeries K) * S_hat1) = 0 := by
        rw [hS1_eq, mul_left_comm, PowerSeries.coeff_X_pow_mul']
        simp [show ¬ (ℓ - 1 ≤ n) by omega]
      rw [h0]; simp
    · by_cases hn_mid : n < S.T_deg (i.val + 1)
      · -- ℓ - 1 ≤ n < T_deg (i + 1): HStar i = hDPrev i * DhatStar i * Hpoly i1 ⇒
        -- (qStarPrev (i + 1) * S_hat1)_R = X^(ℓ-1) * C(c_Q_lead * ρD i ^ M) * (hDPrev i * P_D i) + (qSP1_R * X^(ℓ-1) * Q_E) * H1_inv!
        let qSP1_R : Polynomial ℝ := (S.qStarPrev (i.val + 1)).map S.K2R
        let A_qSP1 : ℝ := ∑ k ∈ Finset.range (qSP1_R.natDegree + 1), |qSP1_R.coeff k|
        let H1_inv : PowerSeries ℝ := ((S.Hpoly i1).map S.K2R : PowerSeries ℝ)⁻¹
        let M_H1 : ℝ := ∑ k ∈ Finset.range (S.T_deg (i.val + 1) + 1), |PowerSeries.coeff k H1_inv|
        have hHStar_split : S.HStar i = hDP_R * S.DhatStar i * (S.Hpoly i1).map S.K2R := by
          unfold HStar
          rw [S.ΔStar_step i hnext]
          have hH1_eq : S.Hpoly i1 = S.hD i * S.Δ i1 := by
            unfold Hpoly hDPrev
            have hcond : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ S.r_derog := ⟨by omega, le_of_lt hnext⟩
            have hfin : (⟨i.val + 1 - 1, by omega⟩ : Fin S.r_derog) = i := Fin.ext (by simp)
            simp only [i1, hcond, and_self, ↓reduceDIte, hfin]
          rw [hH1_eq, Polynomial.map_mul]; dsimp only [hDP_R]; ring
        have hqSP1_eq : S.qStarPrev (i.val + 1) = S.qs i.castSucc * S.hD i := by
          unfold qStarPrev qPrev hDPrev
          have hcond : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ S.r_derog := ⟨by omega, le_of_lt hnext⟩
          have h1 : (⟨i.val + 1 - 1, by omega⟩ : Fin (S.r_derog + 1)) = i.castSucc := Fin.ext (by simp)
          have h2 : (⟨i.val + 1 - 1, by omega⟩ : Fin S.r_derog) = i := Fin.ext (by simp)
          simp only [hcond, and_self, ↓reduceDIte, h1, h2]
        have hqSP1_Dhat : qSP1_R * S.DhatStar i = S.P_D i := by
          dsimp only [qSP1_R]; rw [hqSP1_eq, ← (S.factor_D_spec i).2.2.2.2.2.1]
        have hmap_poly : ∀ P : Polynomial K,
            PowerSeries.map S.K2R (P : PowerSeries K) = ((P.map S.K2R : Polynomial ℝ) : PowerSeries ℝ) := fun P => by
          ext k; simp [PowerSeries.coeff_map, Polynomial.coeff_coe]
        have hS1_map : PowerSeries.map S.K2R ((S.qStarPrev (i.val + 1) : PowerSeries K) * S_hat1) =
            ((Polynomial.X ^ (ℓ - 1) * Polynomial.C (c_Q_lead * (S.ρD i) ^ M) * (hDP_R * S.P_D i) : Polynomial ℝ) : PowerSeries ℝ) +
            ((Polynomial.X ^ (ℓ - 1) * (qSP1_R * Q_E) : Polynomial ℝ) : PowerSeries ℝ) * H1_inv := by
          have hH1R_cc : PowerSeries.constantCoeff (((S.Hpoly i1).map S.K2R : Polynomial ℝ) : PowerSeries ℝ) ≠ 0 := by
            rw [Polynomial.constantCoeff_coe, Polynomial.coeff_map]
            exact (map_ne_zero_iff S.K2R Subtype.val_injective).mpr (S.Hpoly_coeff0_ne_zero i1)
          have hLHS_mul : PowerSeries.map S.K2R ((S.qStarPrev (i.val + 1) : PowerSeries K) * S_hat1) *
                (((S.Hpoly i1).map S.K2R : Polynomial ℝ) : PowerSeries ℝ) =
              (((qSP1_R * (Polynomial.X ^ (ℓ - 1) * Q_tot.map S.K2R) : Polynomial ℝ) : PowerSeries ℝ)) := by
            have h1 := congrArg (PowerSeries.map S.K2R) (show (S.qStarPrev (i.val + 1) : PowerSeries K) * S_hat1 *
                (S.Hpoly i1 : PowerSeries K) = ((S.qStarPrev (i.val + 1) * Num_next : Polynomial K) : PowerSeries K) by
              rw [mul_assoc, hS1H1, ← Polynomial.coe_mul])
            rw [map_mul, hmap_poly, hmap_poly] at h1
            dsimp only [Num_next, qSP1_R] at h1 ⊢
            simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] using h1
          have hRHS_mul : (((Polynomial.X ^ (ℓ - 1) * Polynomial.C (c_Q_lead * (S.ρD i) ^ M) * (hDP_R * S.P_D i) : Polynomial ℝ) : PowerSeries ℝ) +
                ((Polynomial.X ^ (ℓ - 1) * (qSP1_R * Q_E) : Polynomial ℝ) : PowerSeries ℝ) * H1_inv) *
                (((S.Hpoly i1).map S.K2R : Polynomial ℝ) : PowerSeries ℝ) =
              (((qSP1_R * (Polynomial.X ^ (ℓ - 1) * Q_tot.map S.K2R) : Polynomial ℝ) : PowerSeries ℝ)) := by
            dsimp only [H1_inv]
            rw [add_mul, mul_assoc ((Polynomial.X ^ (ℓ - 1) * (qSP1_R * Q_E) : Polynomial ℝ) : PowerSeries ℝ),
              PowerSeries.inv_mul_cancel _ hH1R_cc, mul_one, ← Polynomial.coe_mul, ← Polynomial.coe_add]
            congr 1
            rw [hWQ_map.2, hHStar_split]
            linear_combination (Polynomial.X ^ (ℓ - 1) * Polynomial.C (c_Q_lead * (S.ρD i) ^ M) * hDP_R * (S.Hpoly i1).map S.K2R) * hqSP1_Dhat.symm
          have hdiff : (PowerSeries.map S.K2R ((S.qStarPrev (i.val + 1) : PowerSeries K) * S_hat1) -
                (((Polynomial.X ^ (ℓ - 1) * Polynomial.C (c_Q_lead * (S.ρD i) ^ M) * (hDP_R * S.P_D i) : Polynomial ℝ) : PowerSeries ℝ) +
                  ((Polynomial.X ^ (ℓ - 1) * (qSP1_R * Q_E) : Polynomial ℝ) : PowerSeries ℝ) * H1_inv)) *
              (((S.Hpoly i1).map S.K2R : Polynomial ℝ) : PowerSeries ℝ) = 0 := by
            rw [sub_mul, hLHS_mul, hRHS_mul, sub_self]
          have h0 := congrArg (· * H1_inv) hdiff
          rw [mul_assoc, PowerSeries.mul_inv_cancel _ hH1R_cc, mul_one, zero_mul] at h0
          exact sub_eq_zero.mp h0
        have hcoeff_eq := congrArg (PowerSeries.coeff n) hS1_map
        rw [PowerSeries.coeff_map, map_add, Polynomial.coeff_coe] at hcoeff_eq
        have hmain_ge : c_Q_lead * c_PD_min * (S.ρD i) ^ M ≤
            (Polynomial.X ^ (ℓ - 1) * Polynomial.C (c_Q_lead * (S.ρD i) ^ M) * (hDP_R * S.P_D i)).coeff n := by
          conv_rhs => rw [mul_assoc]
          rw [Polynomial.coeff_X_pow_mul', ite_eq_left (by omega : ℓ - 1 ≤ n), Polynomial.coeff_C_mul]
          have hidx_le : n - (ℓ - 1) ≤ D_PD := by
            have hT1 : S.T_deg (i.val + 1) = ℓ - 1 + (S.hDPrev i.val).natDegree + (S.D_polys i).natDegree := by
              simp [T_deg, degBounds, i.isLt, ℓ, ℓ_deg]
            have hPDd := (S.factor_D_spec i).2.1
            have hDpos := S.D_polys_natDegree_pos i
            dsimp only [D_PD]; omega
          have hmin := Finset.inf'_le (f := fun k => (hDP_R * S.P_D i).coeff k) (Finset.mem_range.mpr (by omega : n - (ℓ - 1) < D_PD + 1))
          have h1 := mul_le_mul_of_nonneg_left hmin (mul_nonneg hc_Q_lead_pos.le (pow_nonneg (S.ρD_pos i).le M))
          linarith
        have herr : |PowerSeries.coeff n (((Polynomial.X ^ (ℓ - 1) * (qSP1_R * Q_E) : Polynomial ℝ) : PowerSeries ℝ) * H1_inv)| ≤
            M_H1 * (A_qSP1 * C_EQ) * (S.η i) ^ M := by
          have hpoly_bd : ∀ k : ℕ, |(Polynomial.X ^ (ℓ - 1) * (qSP1_R * Q_E)).coeff k| ≤ A_qSP1 * C_EQ * (S.η i) ^ M := fun k => by
            rw [Polynomial.coeff_X_pow_mul']
            split_ifs
            · simpa [A_qSP1, mul_assoc] using poly_mul_const_norm_bound qSP1_R Q_E (C_EQ * (S.η i) ^ M)
                (mul_nonneg hCEQ_nn (pow_nonneg (S.η_spec i).1.le _)) hQE_bd (k - (ℓ - 1))
            · rw [abs_zero]
              have hA_nn : 0 ≤ A_qSP1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
              exact mul_nonneg (mul_nonneg hA_nn hCEQ_nn) (pow_nonneg (S.η_spec i).1.le _)
          rw [PowerSeries.coeff_mul]
          calc |∑ x ∈ Finset.antidiagonal n, PowerSeries.coeff x.1 ((Polynomial.X ^ (ℓ - 1) * (qSP1_R * Q_E) : Polynomial ℝ) : PowerSeries ℝ) *
                  PowerSeries.coeff x.2 H1_inv|
              ≤ ∑ x ∈ Finset.antidiagonal n, (A_qSP1 * C_EQ * (S.η i) ^ M) * |PowerSeries.coeff x.2 H1_inv| := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
                rw [abs_mul, Polynomial.coeff_coe]
                exact mul_le_mul_of_nonneg_right (hpoly_bd x.1) (abs_nonneg _)
            _ ≤ ∑ k ∈ Finset.range (S.T_deg (i.val + 1) + 1), (A_qSP1 * C_EQ * (S.η i) ^ M) * |PowerSeries.coeff k H1_inv| := by
                have hsub : (Finset.antidiagonal n).image Prod.snd ⊆ Finset.range (S.T_deg (i.val + 1) + 1) := by
                  intro k hk; rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
                  rw [Finset.mem_antidiagonal] at hx; exact Finset.mem_range.mpr (by omega)
                have hinj : Set.InjOn Prod.snd ((Finset.antidiagonal n) : Set (ℕ × ℕ)) := by
                  intro x₁ hx₁ x₂ hx₂ heq
                  simp only [Finset.mem_coe, Finset.mem_antidiagonal] at hx₁ hx₂
                  exact Prod.ext (by omega) heq
                rw [← Finset.sum_image (f := fun k => (A_qSP1 * C_EQ * (S.η i) ^ M) * |PowerSeries.coeff k H1_inv|) hinj]
                exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
                  have hA_nn : 0 ≤ A_qSP1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
                  exact mul_nonneg (mul_nonneg (mul_nonneg hA_nn hCEQ_nn) (pow_nonneg (S.η_spec i).1.le _)) (abs_nonneg _)
            _ = M_H1 * (A_qSP1 * C_EQ) * (S.η i) ^ M := by rw [← Finset.mul_sum]; dsimp only [M_H1]; ring
        have hdom := hM_a M hM_next_le
        have hneg := (abs_le.mp herr).1
        change 0 ≤ S.K2R (PowerSeries.coeff n ((S.qStarPrev (i.val + 1) : PowerSeries K) * S_hat1))
        rw [hcoeff_eq]; linarith
      · -- T_deg (i + 1) ≤ n < ℓ_deg (i + 1): Poly1 term vanishes, ρD i1 ^ M pole dominates Q1 * (HStar i1)⁻¹!
        rcases hdiv1 M Num_next hNum_next_dvd with ⟨Poly1, Q1, hdecomp1, _, hQ1_bd, hPoly1_deg⟩
        have hPoly1_le : Poly1.natDegree ≤ S.P_max (i.val + 1) := hPoly1_deg (S.P_max (i.val + 1)) hNum_next_deg
        have hS1_decomp : PowerSeries.map S.K2R S_hat1 =
            (Poly1 : PowerSeries ℝ) +
            PowerSeries.C (S.C_hat i1 * (S.ρD i1) ^ M) * PowerSeries.mk (fun m => (S.ρD i1) ^ m) +
            (Q1 : PowerSeries ℝ) * (S.HStar i1 : PowerSeries ℝ)⁻¹ :=
          S.series_decomp_of_Hpoly_eq i1 Num_next S_hat1 Poly1 Q1 (S.C_hat i1 * (S.ρD i1) ^ M) hS1H1 hdecomp1
        let qSP1_R : Polynomial ℝ := (S.qStarPrev (i.val + 1)).map S.K2R
        let A_qSP1 : ℝ := ∑ k ∈ Finset.range (qSP1_R.natDegree + 1), |qSP1_R.coeff k|
        let HS1_inv : PowerSeries ℝ := (S.HStar i1 : PowerSeries ℝ)⁻¹
        let M_HS1 : ℝ := ∑ k ∈ Finset.range (S.ℓ_deg (i.val + 1) + 1), |PowerSeries.coeff k HS1_inv|
        have hqSP1_deg : qSP1_R.natDegree = (S.qStarPrev (i.val + 1)).natDegree :=
          Polynomial.natDegree_map_eq_of_injective Subtype.val_injective _
        have hdb1 := S.degBounds_props (i.val + 1) hnext
        have hqPoly1_zero : (qSP1_R * Poly1).coeff n = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_; omega
        have hmap_mul : PowerSeries.map S.K2R ((S.qStarPrev (i.val + 1) : PowerSeries K) * S_hat1) =
            ((qSP1_R * Poly1 : Polynomial ℝ) : PowerSeries ℝ) +
            PowerSeries.C (S.C_hat i1 * (S.ρD i1) ^ M) * ((qSP1_R : PowerSeries ℝ) * PowerSeries.mk (fun m => (S.ρD i1) ^ m)) +
            ((qSP1_R * Q1 : Polynomial ℝ) : PowerSeries ℝ) * HS1_inv := by
          have h1 : PowerSeries.map S.K2R (S.qStarPrev (i.val + 1) : PowerSeries K) = (qSP1_R : PowerSeries ℝ) := by
            ext k; simp [PowerSeries.coeff_map, Polynomial.coeff_coe, qSP1_R]
          rw [map_mul, h1, hS1_decomp, Polynomial.coe_mul, Polynomial.coe_mul]
          ring
        have hcoeff_eq := congrArg (PowerSeries.coeff n) hmap_mul
        rw [PowerSeries.coeff_map, map_add, map_add, Polynomial.coeff_coe, hqPoly1_zero, zero_add,
          PowerSeries.coeff_C_mul] at hcoeff_eq
        -- Lower bound coeff n (qSP1_R * geom(ρD i1)) ≥ qSP1_R.coeff 0 * (ρD i1) ^ n (all terms ≥ 0!)
        have hgeom_ge : qSP1_R.coeff 0 * (S.ρD i1) ^ n ≤
            PowerSeries.coeff n ((qSP1_R : PowerSeries ℝ) * PowerSeries.mk (fun m => (S.ρD i1) ^ m)) := by
          rw [PowerSeries.coeff_mul]
          have hmem : (0, n) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (zero_add n)
          have hterm : PowerSeries.coeff 0 (qSP1_R : PowerSeries ℝ) *
              PowerSeries.coeff n (PowerSeries.mk (fun m => (S.ρD i1) ^ m)) = qSP1_R.coeff 0 * (S.ρD i1) ^ n := by
            simp [Polynomial.coeff_coe]
          rw [← hterm]
          apply Finset.single_le_sum (f := fun p : ℕ × ℕ =>
            PowerSeries.coeff p.1 (qSP1_R : PowerSeries ℝ) * PowerSeries.coeff p.2 (PowerSeries.mk (fun m => (S.ρD i1) ^ m))) _ hmem
          intro x _
          rw [Polynomial.coeff_coe, PowerSeries.coeff_mk]
          have hc_nn : 0 ≤ qSP1_R.coeff x.1 := by
            by_cases hx : x.1 ≤ qSP1_R.natDegree
            · dsimp only [qSP1_R]; rw [Polynomial.coeff_map]
              exact (S.qStarPrev_pos_coeffs (i.val + 1) (le_of_lt hnext) x.1 (by omega)).le
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          exact mul_nonneg hc_nn (pow_nonneg (S.ρD_pos i1).le _)
        have hpow_ge : min 1 ((S.ρD i1) ^ S.ℓ_deg (i.val + 1)) ≤ (S.ρD i1) ^ n := by
          by_cases hρ1 : 1 ≤ S.ρD i1
          · exact le_trans (min_le_left _ _) (one_le_pow₀ hρ1)
          · push Not at hρ1
            exact le_trans (min_le_right _ _) (pow_le_pow_of_le_one (S.ρD_pos i1).le hρ1.le (by omega))
        have hqSP1_0 : 0 < qSP1_R.coeff 0 := by
          dsimp only [qSP1_R]; rw [Polynomial.coeff_map]
          exact S.qStarPrev_pos_coeffs (i.val + 1) (le_of_lt hnext) 0 (Nat.zero_le _)
        have hmain_ge : S.C_hat i1 * (qSP1_R.coeff 0 * min 1 ((S.ρD i1) ^ S.ℓ_deg (i.val + 1))) * (S.ρD i1) ^ M ≤
            S.C_hat i1 * (S.ρD i1) ^ M *
              PowerSeries.coeff n ((qSP1_R : PowerSeries ℝ) * PowerSeries.mk (fun m => (S.ρD i1) ^ m)) := by
          have h1 : qSP1_R.coeff 0 * min 1 ((S.ρD i1) ^ S.ℓ_deg (i.val + 1)) ≤
              PowerSeries.coeff n ((qSP1_R : PowerSeries ℝ) * PowerSeries.mk (fun m => (S.ρD i1) ^ m)) :=
            le_trans (mul_le_mul_of_nonneg_left hpow_ge hqSP1_0.le) hgeom_ge
          have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (S.C_hat_pos i1).le (pow_nonneg (S.ρD_pos i1).le M))
          linarith
        have herr : |PowerSeries.coeff n (((qSP1_R * Q1 : Polynomial ℝ) : PowerSeries ℝ) * HS1_inv)| ≤
            M_HS1 * (A_qSP1 * C_Q1) * (S.η i1) ^ M := by
          rw [PowerSeries.coeff_mul]
          calc |∑ x ∈ Finset.antidiagonal n, PowerSeries.coeff x.1 ((qSP1_R * Q1 : Polynomial ℝ) : PowerSeries ℝ) *
                  PowerSeries.coeff x.2 HS1_inv|
              ≤ ∑ x ∈ Finset.antidiagonal n, (A_qSP1 * C_Q1 * (S.η i1) ^ M) * |PowerSeries.coeff x.2 HS1_inv| := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
                rw [abs_mul, Polynomial.coeff_coe]
                have hbd := poly_mul_const_norm_bound qSP1_R Q1 (C_Q1 * (S.η i1) ^ M)
                  (mul_nonneg hC_Q1_nn (pow_nonneg (S.η_spec i1).1.le _)) hQ1_bd x.1
                exact mul_le_mul_of_nonneg_right (by simpa [A_qSP1, mul_assoc] using hbd) (abs_nonneg _)
            _ ≤ ∑ k ∈ Finset.range (S.ℓ_deg (i.val + 1) + 1), (A_qSP1 * C_Q1 * (S.η i1) ^ M) * |PowerSeries.coeff k HS1_inv| := by
                have hsub : (Finset.antidiagonal n).image Prod.snd ⊆ Finset.range (S.ℓ_deg (i.val + 1) + 1) := by
                  intro k hk; rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
                  rw [Finset.mem_antidiagonal] at hx; exact Finset.mem_range.mpr (by omega)
                have hinj : Set.InjOn Prod.snd ((Finset.antidiagonal n) : Set (ℕ × ℕ)) := by
                  intro x₁ hx₁ x₂ hx₂ heq
                  simp only [Finset.mem_coe, Finset.mem_antidiagonal] at hx₁ hx₂
                  exact Prod.ext (by omega) heq
                rw [← Finset.sum_image (f := fun k => (A_qSP1 * C_Q1 * (S.η i1) ^ M) * |PowerSeries.coeff k HS1_inv|) hinj]
                exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
                  have hA_nn : 0 ≤ A_qSP1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
                  exact mul_nonneg (mul_nonneg (mul_nonneg hA_nn hC_Q1_nn) (pow_nonneg (S.η_spec i1).1.le _)) (abs_nonneg _)
            _ = M_HS1 * (A_qSP1 * C_Q1) * (S.η i1) ^ M := by rw [← Finset.mul_sum]; dsimp only [M_HS1]; ring
        have hdom := hM_b M hM_next_le
        have hneg := (abs_le.mp herr).1
        change 0 ≤ S.K2R (PowerSeries.coeff n ((S.qStarPrev (i.val + 1) : PowerSeries K) * S_hat1))
        rw [hcoeff_eq]; linarith
  · -- 5. Terminal step: i.val + 1 = S.r_derog
    intro hlast
    have hHStar_last : S.HStar i = hDP_R * ((S.hD i).map S.K2R * S.DhatStar i) := by
      unfold HStar; rw [S.ΔStar_last i hlast]
    have hqs_HStar : qs_R * S.HStar i = hDP_R * S.P_D i := by
      rw [hHStar_last]
      have hPD_eq := (S.factor_D_spec i).2.2.2.2.2.1
      rw [Polynomial.map_mul] at hPD_eq
      dsimp only [qs_R]; linear_combination -hDP_R * hPD_eq
    have hterm_map : (S.qs i.castSucc * Q_tot).map S.K2R =
        Polynomial.C (c_Q_lead * (S.ρD i) ^ M) * (hDP_R * S.P_D i) + qs_R * Q_E := by
      rw [Polynomial.map_mul, hWQ_map.2]
      dsimp only [qs_R]; linear_combination Polynomial.C (c_Q_lead * (S.ρD i) ^ M) * hqs_HStar
    have hqQ_pos : ∀ m : ℕ, m ≤ D_PD → 0 < (((S.qs i.castSucc * Q_tot).coeff m : K) : ℝ) := by
      intro m hm
      have h1 := congrArg (fun p : Polynomial ℝ => p.coeff m) hterm_map
      rw [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_C_mul] at h1
      have hmin := Finset.inf'_le (f := fun k => (hDP_R * S.P_D i).coeff k) (Finset.mem_range.mpr (by omega : m < D_PD + 1))
      have hmain_ge : c_Q_lead * c_PD_min * (S.ρD i) ^ M ≤
          c_Q_lead * (S.ρD i) ^ M * (hDP_R * S.P_D i).coeff m := by
        have := mul_le_mul_of_nonneg_left hmin (mul_nonneg hc_Q_lead_pos.le (pow_nonneg (S.ρD_pos i).le M))
        linarith
      have herr : |(qs_R * Q_E).coeff m| ≤ A_qs * C_EQ * (S.η i) ^ M := by
        simpa [A_qs, mul_assoc] using poly_mul_const_norm_bound qs_R Q_E (C_EQ * (S.η i) ^ M)
          (mul_nonneg hCEQ_nn (pow_nonneg (S.η_spec i).1.le _)) hQE_bd m
      have hdom := hM_term M hM_term_le
      have hneg := (abs_le.mp herr).1
      change 0 < S.K2R ((S.qs i.castSucc * Q_tot).coeff m)
      rw [h1]; linarith
    have hqQ_zero : ∀ m : ℕ, D_PD < m → (S.qs i.castSucc * Q_tot).coeff m = 0 := by
      intro m hm
      apply Subtype.val_injective
      change S.K2R ((S.qs i.castSucc * Q_tot).coeff m) = 0
      have h1 := congrArg (fun p : Polynomial ℝ => p.coeff m) hterm_map
      rw [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_C_mul] at h1
      rw [h1]
      have hz1 : (hDP_R * S.P_D i).coeff m = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hhDP_PD.1]; dsimp only [D_PD] at hm; omega)
      have hz2 : (qs_R * Q_E).coeff m = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
        have hH_fac : H_R = lin * S.HStar i := S.Hpoly_map_eq i
        have hlin_deg : lin.natDegree = 1 := by
          have hC : (Polynomial.C (S.ρD i) * Polynomial.X : Polynomial ℝ).natDegree = 1 := by
            rw [Polynomial.natDegree_C_mul (S.ρD_pos i).ne', Polynomial.natDegree_X]
          dsimp only [lin]
          rw [sub_eq_add_neg, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
          · rw [Polynomial.natDegree_neg, hC]
          · rw [Polynomial.natDegree_neg, hC, Polynomial.natDegree_one]; omega
        have hlin_ne : lin ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hlin_deg; omega
        have hHS_ne : S.HStar i ≠ 0 := fun h => S.HStar_coeff0_ne_zero i (by simp [h])
        have hHR_d : H_R.natDegree = 1 + (S.HStar i).natDegree := by
          rw [hH_fac, Polynomial.natDegree_mul hlin_ne hHS_ne, hlin_deg]
        have hqs_ne : qs_R ≠ 0 := fun h => by
          have := congrArg (fun p : Polynomial ℝ => p.coeff 0) h
          rw [Polynomial.coeff_map, (S.hqs0 i.castSucc).1, map_one, Polynomial.coeff_zero] at this
          exact one_ne_zero this
        have hdeg_eq : qs_R.natDegree + (S.HStar i).natDegree = D_PD := by
          rw [← Polynomial.natDegree_mul hqs_ne hHS_ne, hqs_HStar, hhDP_PD.1]
        omega
      rw [hz1, hz2, mul_zero, add_zero]
    have hmul_eq : S.qs i.castSucc * Num_next = Polynomial.X ^ (ℓ - 1) * (S.qs i.castSucc * Q_tot) := by
      dsimp only [Num_next]; ring
    constructor
    · intro m
      rw [hmul_eq, Polynomial.coeff_X_pow_mul']
      split_ifs with hge
      · by_cases hle : m - (ℓ - 1) ≤ D_PD
        · exact (hqQ_pos (m - (ℓ - 1)) hle).le
        · rw [hqQ_zero (m - (ℓ - 1)) (by omega)]; simp
      · simp
    · intro hzero
      have h0 := congrArg (fun p : Polynomial K => p.coeff (ℓ - 1)) hzero
      rw [hmul_eq, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, Polynomial.coeff_zero] at h0
      have hpos0 := hqQ_pos 0 (Nat.zero_le D_PD)
      rw [h0] at hpos0; simp at hpos0

/-! ### Section 4: Induction over `0 ≤ k ≤ r_derog` and Main Theorem `lemma_A_1_inductive_peeling_proved` (`C04`) -/

private lemma peel_all :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ (a : Polynomial K) (vs : Fin S.R → Polynomial K) (vstar : Fin (S.r_derog + 1) → Polynomial K),
        a.coeff 0 = 0 ∧
        (∀ m : ℕ, L ≤ m → a.coeff m = 0) ∧
        (∀ r : Fin S.R, ∀ m : ℕ, S.ks r ≤ m → (vs r).coeff m = 0) ∧
        (∀ m : ℕ, 0 ≤ ((a.coeff m : K) : ℝ)) ∧
        (∀ r : Fin S.R, ∀ m : ℕ, 0 ≤ (((vs r).coeff m : K) : ℝ)) ∧
        (∀ i : Fin (S.r_derog + 1), ∀ m : ℕ, 0 ≤ (((vstar i).coeff m : K) : ℝ)) ∧
        (∀ i : Fin S.r_derog, S.qs i.castSucc ∣ vstar i.succ) ∧
        vstar (Fin.last S.r_derog) ≠ 0 ∧
        (derogIB L S.ks S.ws a vs S.d0 vstar
          (fun i => Polynomial.X * S.qs i.castSucc * S.hU i) S.D_polys).det = S.q := by
  -- Induct on k ≤ S.r_derog
  have h_ind : ∀ k : ℕ, k ≤ S.r_derog →
      ∃ L_k : ℕ, 1 ≤ L_k ∧ ∀ L : ℕ, L_k ≤ L →
        ∃ (a : Polynomial K) (vs : Fin S.R → Polynomial K)
          (vstar_pre : Fin (S.r_derog + 1) → Polynomial K) (Num_k : Polynomial K),
          a.coeff 0 = 0 ∧
          (∀ m : ℕ, L ≤ m → a.coeff m = 0) ∧
          (∀ r : Fin S.R, ∀ m : ℕ, S.ks r ≤ m → (vs r).coeff m = 0) ∧
          (∀ m : ℕ, 0 ≤ ((a.coeff m : K) : ℝ)) ∧
          (∀ r : Fin S.R, ∀ m : ℕ, 0 ≤ (((vs r).coeff m : K) : ℝ)) ∧
          (∀ j : Fin (S.r_derog + 1), j.val < k → ∀ m : ℕ, 0 ≤ (((vstar_pre j).coeff m : K) : ℝ)) ∧
          (∀ j : Fin S.r_derog, j.val + 1 < k → S.qs j.castSucc ∣ vstar_pre j.succ) ∧
          (((1 - a) * S.P_K * (1 - S.d0) -
            ∑ r : Fin S.R,
              Polynomial.X ^ (L + S.prefS r.val) * vs r *
              (∏ s : Fin S.R, if r.val < s.val then (1 - Polynomial.C (S.ws s) * Polynomial.X ^ (S.ks s)) else 1) *
              (1 - S.d0)) * S.suf1mD 0 - S.q =
            Polynomial.X ^ (L + S.S_R) *
              (S.prefU k * S.qPrev k * Num_k * S.sufQs k +
               ∑ j : Fin (S.r_derog + 1), if j.val < k then S.prefU j.val * vstar_pre j * S.suf1mD j.val else 0)) ∧
          (∀ hk : k < S.r_derog,
            Num_k.natDegree ≤ S.P_max k + (S.Hpoly ⟨k, hk⟩).natDegree ∧
            S.Hpoly ⟨k, hk⟩ ∣
              (Polynomial.X ^ (L + S.S_R) * Polynomial.X ^ k * S.prefHU k * Num_k + S.qRem k) ∧
            ∀ n : ℕ, n < S.ℓ_deg k →
              0 ≤ ((PowerSeries.coeff n ((S.qStarPrev k : PowerSeries K) *
                ((Num_k : PowerSeries K) * (S.Hpoly ⟨k, hk⟩ : PowerSeries K)⁻¹)) : K) : ℝ)) ∧
          (k = S.r_derog →
            (∀ m : ℕ, 0 ≤ (((S.qs (⟨S.r_derog - 1, Nat.sub_lt S.hr Nat.zero_lt_one⟩ : Fin S.r_derog).castSucc * Num_k).coeff m : K) : ℝ)) ∧
            S.qs (⟨S.r_derog - 1, Nat.sub_lt S.hr Nat.zero_lt_one⟩ : Fin S.r_derog).castSucc * Num_k ≠ 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      rcases S.stage0_peel with ⟨L₀, hL₀1, hstage0⟩
      refine ⟨L₀, hL₀1, fun L hL => ?_⟩
      rcases hstage0 L hL with ⟨a, vs, Num₀, ha0, ha_hi, hvs_hi, ha_nn, hvs_nn, hdeg0, hdvd0, hpos0, hpoly0⟩
      refine ⟨a, vs, fun _ => 0, Num₀, ha0, ha_hi, hvs_hi, ha_nn, hvs_nn,
        fun j hj => absurd hj (Nat.not_lt_zero _),
        fun j hj => absurd hj (Nat.not_lt_zero _), ?_, fun _ => ⟨hdeg0, hdvd0, hpos0⟩, fun h => by have := S.hr; omega⟩
      have hqP0 : S.qPrev 0 = 1 := by unfold qPrev; simp
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, add_zero, S.prefU_zero, hqP0, one_mul]
      exact hpoly0
    | succ k ih =>
      intro hk_le
      have hk_lt : k < S.r_derog := by omega
      rcases ih (by omega) with ⟨L_k, hLk1, hstep_k⟩
      choose a_fn vs_fn vpre_fn Num_fn ha0_fn ha_hi_fn hvs_hi_fn ha_nn_fn hvs_nn_fn
        hvpre_nn_fn hvpre_dvd_fn htele_fn hvalid_fn _ using hstep_k
      let i : Fin S.r_derog := ⟨k, hk_lt⟩
      rcases S.peel_step_one i L_k Num_fn
          (fun L hL => (hvalid_fn L hL hk_lt).1)
          (fun L hL => (hvalid_fn L hL hk_lt).2.1)
          (fun L hL => (hvalid_fn L hL hk_lt).2.2) with ⟨L_out, hLk_le, hpeel⟩
      refine ⟨L_out, le_trans hLk1 hLk_le, fun L hL => ?_⟩
      have hLkL : L_k ≤ L := le_trans hLk_le hL
      rcases hpeel L hL with ⟨vstar_i, Num_next, hvi_nn, hvi_dvd, hvi_tele, hnext_valid, hlast_valid⟩
      let vpre_next : Fin (S.r_derog + 1) → Polynomial K := fun j =>
        if j = i.castSucc then vstar_i else vpre_fn L hLkL j
      refine ⟨a_fn L hLkL, vs_fn L hLkL, vpre_next, Num_next,
        ha0_fn L hLkL, ha_hi_fn L hLkL, hvs_hi_fn L hLkL, ha_nn_fn L hLkL, hvs_nn_fn L hLkL, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj m
        dsimp only [vpre_next]
        by_cases hjeq : j = i.castSucc
        · simp only [hjeq, ↓reduceIte]; exact hvi_nn m
        · simp only [hjeq, ↓reduceIte]
          have hjlt : j.val < k := by
            have hne : j.val ≠ k := fun he => hjeq (Fin.ext he)
            omega
          exact hvpre_nn_fn L hLkL j hjlt m
      · intro j hj
        dsimp only [vpre_next]
        by_cases hjeq : j.succ = i.castSucc
        · simp only [hjeq, ↓reduceIte]
          have hqP : S.qPrev k = S.qs j.castSucc := by
            unfold qPrev
            have hjk : j.val + 1 = k := by have := congrArg Fin.val hjeq; simpa [i] using this
            have hcond : 1 ≤ k ∧ k ≤ S.r_derog := ⟨by omega, le_of_lt hk_lt⟩
            have hfin : (⟨k - 1, by omega⟩ : Fin (S.r_derog + 1)) = j.castSucc := Fin.ext (by simp; omega)
            simp only [hcond, and_self, ↓reduceDIte, hfin]
          rw [← hqP]; exact hvi_dvd
        · simp only [hjeq, ↓reduceIte]
          have hjlt : j.val + 1 < k := by
            have hne : j.val + 1 ≠ k := fun he => hjeq (Fin.ext (by simpa [i] using he))
            omega
          exact hvpre_dvd_fn L hLkL j hjlt
      · -- Advance telescoping identity by one step!
        rw [htele_fn L hLkL]
        congr 1
        have hsum_split : (∑ j : Fin (S.r_derog + 1), if j.val < k + 1 then S.prefU j.val * vpre_next j * S.suf1mD j.val else 0) =
            (∑ j : Fin (S.r_derog + 1), if j.val < k then S.prefU j.val * vpre_fn L hLkL j * S.suf1mD j.val else 0) +
            S.prefU k * vstar_i * S.suf1mD k := by
          have h1 : ∀ j : Fin (S.r_derog + 1),
              (if j.val < k + 1 then S.prefU j.val * vpre_next j * S.suf1mD j.val else 0) =
              (if j.val < k then S.prefU j.val * vpre_fn L hLkL j * S.suf1mD j.val else 0) +
              (if j = i.castSucc then S.prefU k * vstar_i * S.suf1mD k else 0) := fun j => by
            by_cases hjeq : j = i.castSucc
            · subst hjeq; simp [vpre_next, i]
            · have hne : j.val ≠ k := fun he => hjeq (Fin.ext (by simpa [i] using he))
              by_cases hjlt : j.val < k
              · simp [vpre_next, hjeq, hjlt, show j.val < k + 1 by omega]
              · simp [hjeq, hjlt, show ¬ (j.val < k + 1) by omega]
          simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsum_split]
        have hrem_step : S.prefU k * S.qPrev k * Num_fn L hLkL * S.sufQs k -
            S.prefU k * vstar_i * S.suf1mD k =
            S.prefU (k + 1) * S.qPrev (k + 1) * Num_next * S.sufQs (k + 1) := by
          have hsuf1 := S.suf1mD_eq_sufQs_mul_Δ i
          have hsufQ := S.sufQs_step i
          have hpref := S.prefU_step i
          have hqP1 : S.qPrev (k + 1) = S.qs i.castSucc := by
            unfold qPrev
            have hcond : 1 ≤ k + 1 ∧ k + 1 ≤ S.r_derog := ⟨by omega, hk_le⟩
            have hfin : (⟨k + 1 - 1, by omega⟩ : Fin (S.r_derog + 1)) = i.castSucc := Fin.ext (by simp [i])
            simp only [hcond, and_self, ↓reduceDIte, hfin]
          dsimp only [i] at hsuf1 hsufQ hpref hvi_tele ⊢
          rw [hsuf1, hpref, hqP1]
          calc S.prefU k * S.qPrev k * Num_fn L hLkL * S.sufQs k - S.prefU k * vstar_i * (S.sufQs k * S.Δ i)
              = S.prefU k * (S.qPrev k * Num_fn L hLkL - vstar_i * S.Δ i) * S.sufQs k := by ring
            _ = S.prefU k * (S.Us i * Num_next) * (S.qs i.castSucc * S.sufQs (k + 1)) := by rw [hvi_tele, hsufQ]
            _ = S.prefU k * S.Us i * S.qs i.castSucc * Num_next * S.sufQs (k + 1) := by ring
        linear_combination hrem_step
      · intro hnext; exact hnext_valid hnext
      · intro hlast
        have hfin_eq : (⟨S.r_derog - 1, Nat.sub_lt S.hr Nat.zero_lt_one⟩ : Fin S.r_derog) = i :=
          Fin.ext (by dsimp [i]; omega)
        rw [hfin_eq]; exact hlast_valid hlast
  -- Specialize h_ind at k = S.r_derog and conclude det_derogIB_eq!
  rcases h_ind S.r_derog le_rfl with ⟨L₀, hL₀1, hfinal⟩
  refine ⟨L₀, hL₀1, fun L hL => ?_⟩
  rcases hfinal L hL with ⟨a, vs, vpre, Num_r, ha0, ha_hi, hvs_hi, ha_nn, hvs_nn,
    hvpre_nn, hvpre_dvd, htele, _, hterm⟩
  rcases hterm rfl with ⟨hterm_nn, hterm_ne⟩
  let ilast : Fin S.r_derog := ⟨S.r_derog - 1, Nat.sub_lt S.hr Nat.zero_lt_one⟩
  let vstar : Fin (S.r_derog + 1) → Polynomial K := fun j =>
    if j = Fin.last S.r_derog then S.qs ilast.castSucc * Num_r else vpre j
  refine ⟨a, vs, vstar, ha0, ha_hi, hvs_hi, ha_nn, hvs_nn, ?_, ?_, ?_, ?_⟩
  · intro j m
    dsimp only [vstar]
    by_cases hjeq : j = Fin.last S.r_derog
    · simp only [hjeq, ↓reduceIte]; exact hterm_nn m
    · simp only [hjeq, ↓reduceIte]
      exact hvpre_nn j (by have := j.isLt; have hne : j.val ≠ S.r_derog := fun h => hjeq (Fin.ext h); omega) m
  · intro j
    dsimp only [vstar]
    by_cases hjeq : j.succ = Fin.last S.r_derog
    · simp only [hjeq, ↓reduceIte]
      have hji : j = ilast := Fin.ext (by have := congrArg Fin.val hjeq; dsimp [ilast]; simp at this; omega)
      rw [hji]; exact dvd_mul_right _ _
    · simp only [hjeq, ↓reduceIte]
      exact hvpre_dvd j (by have := j.isLt; have hne : j.val + 1 ≠ S.r_derog := fun h => hjeq (Fin.ext (by simpa using h)); omega)
  · dsimp only [vstar]; simp only [↓reduceIte]; exact hterm_ne
  · -- Plug htele into det_derogIB_eq!
    have hL1 : 1 ≤ L := le_trans hL₀1 hL
    rw [det_derogIB_eq L hL1 S.ks S.ws a vs S.d0 vstar (fun i => Polynomial.X * S.qs i.castSucc * S.hU i) S.D_polys]
    have hsuf0_eq : (∏ d : Fin S.r_derog, (1 - S.D_polys d)) = S.suf1mD 0 := by
      unfold suf1mD; have huniv : Finset.univ.filter (fun j : Fin S.r_derog => 0 ≤ j.val) = Finset.univ := by ext j; simp
      rw [huniv]
    have hS_R_eq : (∑ s : Fin S.R, S.ks s) = S.S_R := rfl
    have hprefS_eq : ∀ r : Fin S.R, (∑ s : Fin S.R, if s.val < r.val then S.ks s else 0) = S.prefS r.val := fun _ => rfl
    have hqP_r : S.qPrev S.r_derog = S.qs ilast.castSucc := by
      unfold qPrev
      have hcond : 1 ≤ S.r_derog ∧ S.r_derog ≤ S.r_derog := ⟨S.hr, le_rfl⟩
      simp only [hcond, and_self, ↓reduceDIte]; rfl
    have hsum_vstar : S.prefU S.r_derog * S.qPrev S.r_derog * Num_r * S.sufQs S.r_derog +
        (∑ j : Fin (S.r_derog + 1), if j.val < S.r_derog then S.prefU j.val * vpre j * S.suf1mD j.val else 0) =
        vstar 0 * S.suf1mD 0 +
        ∑ d : Fin S.r_derog,
          (∏ ℓ : Fin S.r_derog, if ℓ.val ≤ d.val then S.Us ℓ else 1) * vstar d.succ *
          (∏ j : Fin S.r_derog, if d.val < j.val then (1 - S.D_polys j) else 1) := by
      rw [hqP_r, S.sufQs_end, mul_one]
      have hfull_sum : S.prefU S.r_derog * (S.qs ilast.castSucc * Num_r) +
          (∑ j : Fin (S.r_derog + 1), if j.val < S.r_derog then S.prefU j.val * vpre j * S.suf1mD j.val else 0) =
          ∑ j : Fin (S.r_derog + 1), S.prefU j.val * vstar j * S.suf1mD j.val := by
        conv_rhs => rw [Fin.sum_univ_castSucc]
        have hlast_term : S.prefU (Fin.last S.r_derog).val * vstar (Fin.last S.r_derog) * S.suf1mD (Fin.last S.r_derog).val =
            S.prefU S.r_derog * (S.qs ilast.castSucc * Num_r) := by
          simp [vstar, S.suf1mD_end]
        rw [hlast_term, add_comm]
        congr 1
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hjne : j.castSucc ≠ Fin.last S.r_derog := Fin.castSucc_ne_last j
        simp [vstar, hjne]
      rw [mul_assoc (S.prefU S.r_derog), hfull_sum, Fin.sum_univ_succ]
      congr 1
      · simp [S.prefU_zero]
      · refine Finset.sum_congr rfl fun d _ => ?_
        have hpU : S.prefU d.succ.val = ∏ ℓ : Fin S.r_derog, if ℓ.val ≤ d.val then S.Us ℓ else 1 := by
          unfold prefU; rw [← Finset.prod_filter]
          refine Finset.prod_congr ?_ fun _ _ => rfl
          ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
        have hsuf : S.suf1mD d.succ.val = ∏ j : Fin S.r_derog, if d.val < j.val then (1 - S.D_polys j) else 1 := by
          unfold suf1mD; rw [← Finset.prod_filter]
          refine Finset.prod_congr ?_ fun _ _ => rfl
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
        rw [hpU, hsuf]
    rw [hsum_vstar] at htele
    simp_rw [hsuf0_eq, hS_R_eq, hprefS_eq, P_K] at htele ⊢
    change _ - Polynomial.X ^ (L + S.S_R) * vstar 0 * S.suf1mD 0 -
        ∑ d : Fin S.r_derog,
          Polynomial.X ^ (L + S.S_R) * (∏ ℓ : Fin S.r_derog, if ℓ.val ≤ d.val then S.Us ℓ else 1) *
          vstar d.succ * (∏ j : Fin S.r_derog, if d.val < j.val then (1 - S.D_polys j) else 1) = S.q
    have hmul_sum : Polynomial.X ^ (L + S.S_R) *
        (vstar 0 * S.suf1mD 0 +
         ∑ d : Fin S.r_derog,
           (∏ ℓ : Fin S.r_derog, if ℓ.val ≤ d.val then S.Us ℓ else 1) * vstar d.succ *
           (∏ j : Fin S.r_derog, if d.val < j.val then (1 - S.D_polys j) else 1)) =
        Polynomial.X ^ (L + S.S_R) * vstar 0 * S.suf1mD 0 +
        ∑ d : Fin S.r_derog,
          Polynomial.X ^ (L + S.S_R) * (∏ ℓ : Fin S.r_derog, if ℓ.val ≤ d.val then S.Us ℓ else 1) *
          vstar d.succ * (∏ j : Fin S.r_derog, if d.val < j.val then (1 - S.D_polys j) else 1) := by
      rw [mul_add, Finset.mul_sum]; congr 1; · ring
      · refine Finset.sum_congr rfl fun d _ => by ring
    rw [hmul_sum] at htele
    linear_combination htele

end PeelSetup

/-- **C04 — Lemma A.1 (Appendix A) PROVED:**
Uniform-in-`M` principal-part, degree-bound, and terminal-positivity inductive peeling for Step 3
of Theorem 2. -/
theorem lemma_A_1_inductive_peeling_proved (K : Subfield ℝ)
    {r_derog : ℕ} (hr : 1 ≤ r_derog) (qs : Fin (r_derog + 1) → Polynomial K)
    (hqs0 : ∀ i : Fin (r_derog + 1), (qs i).coeff 0 = 1 ∧ 1 ≤ (qs i).natDegree)
    (hqs_div : ∀ i : Fin r_derog, qs i.castSucc ∣ qs i.succ)
    (q : Polynomial K) (hq_prod : q = ∏ i : Fin (r_derog + 1), qs i)
    (lam₁ ρ : ℝ) (hρ : 0 < ρ) (hlam₁ : ρ < lam₁)
    (hU hD Vbar D_polys Dhat_polys : Fin r_derog → Polynomial K)
    (ρD : Fin r_derog → ℝ)
    (hρD_ord : ∀ i : Fin r_derog, ρ < ρD i ∧ ρD i < lam₁)
    (hρD_desc : ∀ i : Fin r_derog, ∀ h : i.val + 1 < r_derog, ρD ⟨i.val + 1, h⟩ < ρD i)
    (hD_fac : ∀ i : Fin r_derog, 1 - D_polys i = qs i.castSucc * hD i * Dhat_polys i)
    (hD_deg_gt : q.natDegree < (D_polys ⟨0, hr⟩).natDegree)
    (hD_pos_coeffs : ∀ i : Fin r_derog,
      (D_polys i).coeff 0 = 0 ∧ (∀ j, 0 ≤ (((D_polys i).coeff j : K) : ℝ)) ∧
      0 < (((D_polys i).coeff (D_polys i).natDegree : K) : ℝ))
    (hVbar_pos : ∀ i : Fin r_derog,
      1 ≤ (Vbar i).natDegree ∧
      (∀ j : ℕ, j ≤ (Vbar i).natDegree → 0 < (((Vbar i).coeff j : K) : ℝ)))
    (hVbar_mul : ∀ i : Fin r_derog,
      (if hi : i.val = 0 then (1 : Polynomial K)
       else qs ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.zero_lt_one)
         (Nat.lt_succ_of_lt i.isLt)⟩) * Vbar i = qs i.castSucc * hU i)
    (hU_pos : ∀ i : Fin r_derog, ∀ j : ℕ, j ≤ (qs i.castSucc * hU i).natDegree →
      0 < (((qs i.castSucc * hU i).coeff j : K) : ℝ))
    (hD_qstar_pos : ∀ i : Fin r_derog, ∀ j : ℕ, j ≤ (qs i.castSucc * hD i).natDegree →
      0 < (((qs i.castSucc * hD i).coeff j : K) : ℝ))
    (hhD_pos : ∀ i : Fin r_derog, ∀ j : ℕ, j ≤ (hD i).natDegree →
      0 < (((hD i).coeff j : K) : ℝ))
    (hD_hD_roots : ∀ i : Fin r_derog, ∀ ζ : ℂ,
      ((hD i).map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval ζ = 0 → 1 / ρ < ‖ζ‖)
    (hD_roots : ∀ i : Fin r_derog,
      ((D_polys i).map (algebraMap K ℝ)).eval (1 / ρD i) = 1 ∧
      ((D_polys i).map (algebraMap K ℝ)).derivative.eval (1 / ρD i) ≠ 0 ∧
      ∀ z : ℂ, ((D_polys i).map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval z = 1 →
        z ≠ ((1 / ρD i : ℝ) : ℂ) → 1 / ρD i < ‖z‖)
    {R : ℕ} (ks : Fin R → ℕ) (ws : Fin R → K)
    (hks_pos : ∀ j : Fin R, 1 ≤ ks j)
    (hws_pos : ∀ j : Fin R, 0 < ((ws j : K) : ℝ) ∧
      ((ws j : K) : ℝ) < (ρD ⟨r_derog - 1, Nat.sub_lt hr Nat.zero_lt_one⟩) ^ (ks j))
    (d0 : Polynomial K) (μ : ℝ) (N : ℕ)
    (hd0_deg : 1 ≤ d0.natDegree) (hd0_0 : d0.coeff 0 = 0)
    (hd0_nonneg : ∀ j, 0 ≤ ((d0.coeff j : K) : ℝ))
    (hd0_top : 0 < ((d0.coeff d0.natDegree : K) : ℝ))
    (hμ_gt : ∀ i : Fin r_derog, ρD i < μ) (hμ_lt : μ < lam₁)
    (hd0_root : (d0.map (algebraMap K ℝ)).eval (1 / μ) = 1 ∧
      (d0.map (algebraMap K ℝ)).derivative.eval (1 / μ) ≠ 0 ∧
      ∀ z : ℂ, (d0.map (Complex.ofRealHom.comp (algebraMap K ℝ))).eval z = 1 →
        z ≠ ((1 / μ : ℝ) : ℂ) → 1 / μ < ‖z‖)
    (hq_neg_μ : (q.map (algebraMap K ℝ)).eval (1 / μ) < 0)
    (hq_neg_D : ∀ i : Fin r_derog, (q.map (algebraMap K ℝ)).eval (1 / ρD i) < 0)
    (hcop_V : ∀ i : Fin r_derog,
      IsCoprime (Vbar i)
        ((if hi : i.val = 0 then (1 : Polynomial K)
          else hD ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.zero_lt_one) i.isLt⟩) *
         ∏ j ∈ Finset.univ.filter (fun j : Fin r_derog => i.val ≤ j.val),
           hD j * Dhat_polys j))
    (hcop_hD_hD : ∀ i j : Fin r_derog, i ≠ j → IsCoprime (hD i) (hD j))
    (hcop_hD_Dhat : ∀ i j : Fin r_derog, IsCoprime (hD i) (Dhat_polys j))
    (hcop_Dhat_Dhat : ∀ i j : Fin r_derog, i ≠ j → IsCoprime (Dhat_polys i) (Dhat_polys j))
    (hcop_q_Dhat : ∀ i : Fin r_derog, IsCoprime q (Dhat_polys i))
    (hcop_q_hD : ∀ i : Fin r_derog, IsCoprime q (hD i))
    (hcop_hU_Dhat : ∀ i j : Fin r_derog, IsCoprime (hU i) (Dhat_polys j))
    (hcop_hU_hD : ∀ i j : Fin r_derog, IsCoprime (hU i) (hD j))
    (α : ℕ → K) (hα0 : α 0 = 0)
    (hα_init : ∀ n : ℕ, 1 ≤ n → n ≤ N → α n = 0)
    (hα_pos : ∀ n : ℕ, N + 1 ≤ n → 0 < ((α n : K) : ℝ))
    (hF_eq :
      ((∏ j : Fin R, (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j)) : Polynomial K) : PowerSeries K) *
      ((1 - d0 : Polynomial K) : PowerSeries K) *
      ((∏ i : Fin r_derog, (1 - D_polys i) : Polynomial K) : PowerSeries K) *
      (1 - PowerSeries.mk α) = (q : PowerSeries K)) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ (a : Polynomial K) (vs : Fin R → Polynomial K) (vstar : Fin (r_derog + 1) → Polynomial K),
        a.coeff 0 = 0 ∧
        (∀ m : ℕ, L ≤ m → a.coeff m = 0) ∧
        (∀ r : Fin R, ∀ m : ℕ, ks r ≤ m → (vs r).coeff m = 0) ∧
        (∀ m : ℕ, 0 ≤ ((a.coeff m : K) : ℝ)) ∧
        (∀ r : Fin R, ∀ m : ℕ, 0 ≤ (((vs r).coeff m : K) : ℝ)) ∧
        (∀ i : Fin (r_derog + 1), ∀ m : ℕ, 0 ≤ (((vstar i).coeff m : K) : ℝ)) ∧
        (∀ i : Fin r_derog, qs i.castSucc ∣ vstar i.succ) ∧
        vstar (Fin.last r_derog) ≠ 0 ∧
        (derogIB L ks ws a vs d0 vstar
          (fun i => Polynomial.X * qs i.castSucc * hU i) D_polys).det = q := by
  let S : PeelSetup K :=
    { r_derog := r_derog, hr := hr, qs := qs, hqs0 := hqs0, hqs_div := hqs_div,
      q := q, hq_prod := hq_prod, lam₁ := lam₁, ρ := ρ, hρ := hρ, hlam₁ := hlam₁,
      hU := hU, hD := hD, Vbar := Vbar, D_polys := D_polys, Dhat_polys := Dhat_polys,
      ρD := ρD, hρD_ord := hρD_ord, hρD_desc := hρD_desc, hD_fac := hD_fac,
      hD_deg_gt := hD_deg_gt, hD_pos_coeffs := hD_pos_coeffs, hVbar_pos := hVbar_pos,
      hVbar_mul := hVbar_mul, hU_pos := hU_pos, hD_qstar_pos := hD_qstar_pos,
      hhD_pos := hhD_pos, hD_hD_roots := hD_hD_roots, hD_roots := hD_roots,
      R := R, ks := ks, ws := ws, hks_pos := hks_pos, hws_pos := hws_pos,
      d0 := d0, μ := μ, N := N, hd0_deg := hd0_deg, hd0_0 := hd0_0,
      hd0_nonneg := hd0_nonneg, hd0_top := hd0_top, hμ_gt := hμ_gt, hμ_lt := hμ_lt,
      hd0_root := hd0_root, hq_neg_μ := hq_neg_μ, hq_neg_D := hq_neg_D,
      hcop_V := hcop_V, hcop_hD_hD := hcop_hD_hD, hcop_hD_Dhat := hcop_hD_Dhat,
      hcop_Dhat_Dhat := hcop_Dhat_Dhat, hcop_q_Dhat := hcop_q_Dhat,
      hcop_q_hD := hcop_q_hD, hcop_hU_Dhat := hcop_hU_Dhat, hcop_hU_hD := hcop_hU_hD,
      α := α, hα0 := hα0, hα_init := hα_init, hα_pos := hα_pos, hF_eq := hF_eq }
  rcases S.peel_all with ⟨L₀, _, h⟩
  exact ⟨L₀, h⟩

end BoyleHandelmanGSC.Proofs


