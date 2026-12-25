/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
public import BoyleHandelmanGSC.Defs.Construction
public import Mathlib.LinearAlgebra.Matrix.Rank
import BoyleHandelmanGSC.Proofs.CyclicGSC
import BoyleHandelmanGSC.Proofs.PoincareMult
import BoyleHandelmanGSC.Proofs.InductivePeelingMain
import BoyleHandelmanGSC.Proofs.DerogatoryGSC
import BoyleHandelmanGSC.Proofs.VertexReplace
import BoyleHandelmanGSC.Proofs.PrePeelCore
import BoyleHandelmanGSC.Proofs.PrePeel
import BoyleHandelmanGSC.Proofs.NonUnital
import BoyleHandelmanGSC.Proofs.ExamplesCert

@[expose] public section

namespace BoyleHandelmanGSC

/-!
# Paper Statements — Boyle--Handelman (1993) Generalized Spectral Conjecture Over Subfields

Complete formal statements of all 25 mathematical claims (`C01`--`C24`, including `C07b`) of
*The Boyle--Handelman (1993) generalized spectral conjecture holds over subfields for repeated
non-real and negative-real Jordan blocks* (Zenodo Concept DOI `10.5281/zenodo.24970312`).
Open Problem 7.1 and Conjecture 7.2 are open problems (`NOT COUNTED` in `CLAIM_MAP.tsv`).
-/

/-- **C01 — Theorem 1 (Section 2):**
Cyclic-cokernel Weak GSC over all dense unital subrings `R \ne \mathbb{Z}` (and Strong GSC with
`K`-similarity of nonsingular parts over every subfield `K \subseteq \mathbb{R}`). -/
theorem theorem_1_cyclic_cokernel_gsc (R : Subring ℝ) (hR : R ≠ ⊥)
    {n k : ℕ} (B : Matrix (Fin n) (Fin n) R) (Λ : Fin k → ℂ)
    (hk : 1 ≤ k) (hspec : HasNonzeroSpectrum (B.map R.subtype) Λ)
    (hBH : SatisfiesBH R Λ) (hcyc : HasCyclicLaurentCoker B) :
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverRNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ ∧
      IsShiftEquiv R (B.map R.subtype) A ∧
      (∀ A_R : Matrix (Fin D) (Fin D) R, (∀ i j, (A_R i j : ℝ) = A i j) →
        Nonempty (laurentCoker A_R ≃ₗ[LaurentPolynomial R] laurentCoker B)) ∧
      (∀ K : Subfield ℝ, K.toSubring = R →
        IsStrongShiftEquiv R (B.map R.subtype) A ∧
        ∀ (B_K : Matrix (Fin n) (Fin n) K) (A_K : Matrix (Fin D) (Fin D) K),
          (∀ i j, (B_K i j : ℝ) = (B i j : ℝ)) → (∀ i j, (A_K i j : ℝ) = A i j) →
          NonsingularPartsSimilar B_K A_K) :=
  Proofs.theorem_1_cyclic_cokernel_gsc_proved R hR B Λ hk hspec hBH hcyc

/-- **C02 — Lemma 3.1 (Section 3):**
Elementary Poincar\'e positivity lemma over any subfield `K \subseteq \mathbb{R}`:
if `q(t) \in 1 + t K[t]` has no positive real roots and `a \in K_+`, then for all sufficiently
large `M`, every coefficient of `(1 + a t)^M q(t)` in degrees `0, \dots, M + \deg q` is strictly positive. -/
theorem lemma_3_1_poincare (K : Subfield ℝ) (q : Polynomial K) (a : K)
    (hq0 : q.coeff 0 = 1)
    (hno_pos : ∀ r : ℝ, 0 < r → (q.map (algebraMap K ℝ)).eval r ≠ 0)
    (ha : 0 < (a : ℝ)) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ j : ℕ, j ≤ M + q.natDegree →
      0 < ((((1 + Polynomial.C a * Polynomial.X) ^ M * q).coeff j : K) : ℝ) :=
  Proofs.lemma_3_1_poincare_proved K q a hq0 hno_pos ha

/-- **C03 — Lemma 3.2 (Section 3):**
Primitive positive polynomial multiple with prescribed Perron root `\rho_D \in (\varrho - \eta, \varrho + \eta)`
and avoiding a finite forbidden set `\mathcal{F} \subset \mathbb{C} \setminus \{0\}`. -/
theorem lemma_3_2_prim_mult (K : Subfield ℝ) (qStar : Polynomial K)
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
            (((D_fam m').coeff j : K) : ℝ) * r₁⁻¹ ^ j ≤ C * (ϱ / r₁) ^ m') :=
  Proofs.lemma_3_2_prim_mult_proved K qStar hdStar hq0 hq_pos ρStar ϱ η hρStar hϱ hη0 hη1 hroots F hF0

/-- **C04 — Lemma A.1 (Appendix A):**
Uniform-in-`M` principal-part, degree-bound, and terminal-positivity inductive peeling for Step 3
of Theorem 2: given fixed Step 1--2 data `(P, d_0, D_1, \dots, D_{s-1}, h_i^{(U)}, h_i^{(D)})`
with `s = r_{\mathrm{derog}} + 1 \ge 2`, for all sufficiently large `L`, the inductive peeling
produces nonnegative `K`-polynomials `a, v_1, \dots, v_R, v_{*,0}, \dots, v_{*,s-1}` with
`(derogIB L ks ws a vs d0 vstar Us D_polys).det = q`, `a(0) = 0`, `\deg a < L`, `\deg v_j < k_j`,
`q_{i-1} \mid v_{*,i-1}`, and `v_{*,s-1} \ne 0`. -/
theorem lemma_A_1_inductive_peeling (K : Subfield ℝ)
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
          (fun i => Polynomial.X * qs i.castSucc * hU i) D_polys).det = q :=
  Proofs.lemma_A_1_inductive_peeling_proved K hr qs hqs0 hqs_div q hq_prod lam₁ ρ hρ hlam₁
    hU hD Vbar D_polys Dhat_polys ρD hρD_ord hρD_desc hD_fac hD_deg_gt hD_pos_coeffs
    hVbar_pos hVbar_mul hU_pos hD_qstar_pos hhD_pos hD_hD_roots hD_roots
    ks ws hks_pos hws_pos d0 μ N hd0_deg hd0_0 hd0_nonneg hd0_top hμ_gt hμ_lt hd0_root
    hq_neg_μ hq_neg_D hcop_V hcop_hD_hD hcop_hD_Dhat hcop_Dhat_Dhat hcop_q_Dhat
    hcop_q_hD hcop_hU_Dhat hcop_hU_hD α hα0 hα_init hα_pos hF_eq

/-- **C05 — Theorem 2 (Section 3):**
Derogatory Generalized Spectral Theorem over every subfield `K \subseteq \mathbb{R}`. -/
theorem theorem_2_derogatory_subfield_gsc (K : Subfield ℝ)
    {k s : ℕ} (B : Matrix (Fin k) (Fin k) K) (Λ : Fin k → ℂ) (qs : Fin s → Polynomial K)
    (hk : 1 ≤ k) (hB_ns : IsUnit B.det)
    (hspec : HasNonzeroSpectrum (B.map (algebraMap K ℝ)) Λ)
    (hBH : SatisfiesBH K.toSubring Λ)
    (hqs : HasReciprocalInvariantFactors B qs)
    (hno_pos : ∀ i : Fin s, i.val + 1 < s → ∀ r : ℝ, 0 < r →
      ((qs i).map (algebraMap K ℝ)).eval r ≠ 0) :
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) K),
      MatrixOverRNonneg K.toSubring (A.map (algebraMap K ℝ)) ∧
      IsPrimitive (A.map (algebraMap K ℝ)) ∧
      IsNonsingularPart B A ∧
      IsShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) ∧
      IsStrongShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) :=
  Proofs.theorem_2_derogatory_subfield_gsc_proved K B Λ qs hk hB_ns hspec hBH hqs hno_pos

/-- **C06 — Remark 3.3 (Section 3):**
Singular matrices in Theorem 2: if `B \in M_n(K)` has nonsingular part `B_{\mathrm{ns}}`
satisfying Theorem 2's hypotheses, then `B` is `SE-K` and `SSE-K` to the same primitive `A`. -/
theorem remark_3_3_singular_derog (K : Subfield ℝ)
    {n k s : ℕ} (B : Matrix (Fin n) (Fin n) K) (B_ns : Matrix (Fin k) (Fin k) K)
    (Λ : Fin k → ℂ) (qs : Fin s → Polynomial K)
    (hk : 1 ≤ k) (hns : IsNonsingularPart B_ns B)
    (hspec : HasNonzeroSpectrum (B_ns.map (algebraMap K ℝ)) Λ)
    (hBH : SatisfiesBH K.toSubring Λ)
    (hqs : HasReciprocalInvariantFactors B_ns qs)
    (hno_pos : ∀ i : Fin s, i.val + 1 < s → ∀ r : ℝ, 0 < r →
      ((qs i).map (algebraMap K ℝ)).eval r ≠ 0) :
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) K),
      MatrixOverRNonneg K.toSubring (A.map (algebraMap K ℝ)) ∧
      IsPrimitive (A.map (algebraMap K ℝ)) ∧
      IsNonsingularPart B_ns A ∧
      IsShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) ∧
      IsStrongShiftEquiv K.toSubring (B.map (algebraMap K ℝ)) (A.map (algebraMap K ℝ)) :=
  Proofs.remark_3_3_singular_derog_proved K B B_ns Λ qs hk hns hspec hBH hqs hno_pos

/-- **C07 — Lemma 4.1 (Section 4):**
Primitive \v{S}migoc--Soto vertex-replacement lemma: substituting irreducible blocks `A_1, \dots, A_r`
into positive diagonal entries `\beta_1, \dots, \beta_r` of a primitive host `A_0 \in M_m(K_{\ge 0})`
(`m \ge 2`) via entrywise-positive rank-1 coupling `(A_0)_{ij} u_i v_j^T` yields an unconditionally
primitive matrix `\mathcal{A}` over `K_{\ge 0}` satisfying
`\mathcal{A} \sim_K A_0 \oplus \bigoplus_{i=1}^r A_i|_{\ker_K(v_i^T)}`. -/
theorem lemma_4_1_vertex_replacement (K : Subfield ℝ)
    {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m)
    (A₀ : Matrix (Fin m) (Fin m) K)
    (hA₀_prim : IsPrimitive (A₀.map (algebraMap K ℝ)))
    (β : Fin r → K) (hβ_pos : ∀ i : Fin r, 0 < (β i : ℝ))
    (hA₀_diag : ∀ i : Fin r,
      A₀ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrm⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrm⟩ = β i)
    (ns : Fin r → ℕ)
    (As : (i : Fin r) → Matrix (Fin (ns i)) (Fin (ns i)) K)
    (us vs : (i : Fin r) → Fin (ns i) → K)
    (hAs_irr : ∀ i : Fin r, IsIrreducible ((As i).map (algebraMap K ℝ)))
    (hus_pos : ∀ i j, 0 < ((us i j : K) : ℝ))
    (hvs_pos : ∀ i j, 0 < ((vs i j : K) : ℝ))
    (hright : ∀ i j, ∑ t, As i j t * us i t = β i * us i j)
    (hleft : ∀ i j, ∑ t, vs i t * As i t j = β i * vs i j)
    (hnorm : ∀ i, ∑ t, vs i t * us i t = 1)
    (Cs : (i : Fin r) → Matrix (Fin (ns i - 1)) (Fin (ns i - 1)) K)
    (hCs : ∀ i : Fin r, ∃ (hm' : (ns i - 1) + 1 = ns i)
      (Pi : Matrix (Fin (ns i)) (Fin (ns i)) K),
      IsUnit Pi.det ∧
      (∀ j : Fin (ns i - 1), ∑ t, vs i t * Pi t (Fin.cast hm' j.castSucc) = 0) ∧
      As i * Pi = Pi * blockDiagMat hm' (Cs i) (fun _ _ => β i)) :
    ∃ (N : ℕ) (A_cal : Matrix (Fin N) (Fin N) K),
      MatrixOverRNonneg K.toSubring (A_cal.map (algebraMap K ℝ)) ∧
      IsPrimitive (A_cal.map (algebraMap K ℝ)) ∧
      ∃ (d_rem : ℕ) (hd : m + d_rem = N) (C_all : Matrix (Fin d_rem) (Fin d_rem) K),
        SimilarToDirectSum C_all Cs ∧
        MatrixSimilar A_cal (blockDiagMat hd A₀ C_all) :=
  lemma_4_1_vertex_replacement_proved K hm hr hrm A₀ hA₀_prim β hβ_pos hA₀_diag ns As us vs
    hAs_irr hus_pos hvs_pos hright hleft hnorm Cs hCs

/-- **C07b — Lemma 4.1 (`m = 1` sharpness, Section 4):**
At `m = 1`, substituting a periodic irreducible `2 \times 2` block `A_1 = \bigl(\begin{smallmatrix}0 & 1 \\ 1 & 0\end{smallmatrix}\bigr)`
into primitive `A_0 = (1)` yields `\mathcal{A} = A_1`, which is irreducible but not primitive. -/
theorem lemma_4_1_m_eq_one_sharpness :
    let A₀ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    IsPrimitive A₀ ∧ IsIrreducible A₁ ∧ ¬ IsPrimitive A₁ :=
  lemma_4_1_m_eq_one_sharpness_proved

/-- **C08 — Remark 4.2 (Section 4):**
Subring entry control in Lemma 4.1: when `A_0, A_i` have entries in `R_{\ge 0}` for a unital
subring `R \subset \mathbb{R}`, `u_i, v_i \in R_+^{n_i}`, and `v_i^T u_i \in R^\times`, the
vertex-replaced matrix `\mathcal{A}` is primitive over `R_{\ge 0}` and `K`-similar to
`A_0 \oplus \bigoplus A_i|_{W_i}` over `K = \operatorname{Frac}(R)`. -/
theorem remark_4_2_subring_vertex (R : Subring ℝ)
    {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m)
    (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (hA₀_R : MatrixOverRNonneg R A₀) (hA₀_prim : IsPrimitive A₀)
    (β : Fin r → ℝ) (hβ_pos : ∀ i : Fin r, RPos R (β i))
    (hA₀_diag : ∀ i : Fin r,
      A₀ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrm⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrm⟩ = β i)
    (ns : Fin r → ℕ)
    (As : (i : Fin r) → Matrix (Fin (ns i)) (Fin (ns i)) ℝ)
    (us vs : (i : Fin r) → Fin (ns i) → ℝ)
    (hAs_R : ∀ i, MatrixOverRNonneg R (As i))
    (hAs_irr : ∀ i, IsIrreducible (As i))
    (hus : ∀ i j, RPos R (us i j))
    (hvs : ∀ i j, RPos R (vs i j))
    (hright : ∀ i j, ∑ t, As i j t * us i t = β i * us i j)
    (hleft : ∀ i j, ∑ t, vs i t * As i t j = β i * vs i j)
    (hunit : ∀ i, ∃ inv : ℝ, inv ∈ R ∧ (∑ t, vs i t * us i t) * inv = 1) :
    let K : Subfield ℝ := Subfield.closure (R : Set ℝ)
    ∃ (N : ℕ) (A_cal : Matrix (Fin N) (Fin N) K),
      MatrixOverRNonneg R (A_cal.map (algebraMap K ℝ)) ∧
      IsPrimitive (A_cal.map (algebraMap K ℝ)) ∧
      ∀ (A₀_K : Matrix (Fin m) (Fin m) K)
        (Cs : (i : Fin r) → Matrix (Fin (ns i - 1)) (Fin (ns i - 1)) K),
        (∀ a b, (A₀_K a b : ℝ) = A₀ a b) →
        (∀ i : Fin r, ∃ (hm' : (ns i - 1) + 1 = ns i)
          (As_K : Matrix (Fin (ns i)) (Fin (ns i)) K)
          (Pi : Matrix (Fin (ns i)) (Fin (ns i)) K),
          (∀ a b, (As_K a b : ℝ) = As i a b) ∧
          IsUnit Pi.det ∧
          (∀ j : Fin (ns i - 1), ∑ t, vs i t * (Pi t (Fin.cast hm' j.castSucc) : ℝ) = 0) ∧
          As_K * Pi = Pi * blockDiagMat hm' (Cs i) (fun _ _ => ⟨β i, Subfield.subset_closure (hβ_pos i).1⟩)) →
        ∃ (d_rem : ℕ) (hd : m + d_rem = N) (C_all : Matrix (Fin d_rem) (Fin d_rem) K),
          SimilarToDirectSum C_all Cs ∧
          MatrixSimilar A_cal (blockDiagMat hd A₀_K C_all) :=
  remark_4_2_subring_vertex_proved R hm hr hrm A₀ hA₀_R hA₀_prim β hβ_pos hA₀_diag ns As us vs
    hAs_R hAs_irr hus hvs hright hleft hunit

/-- **C09 — Proposition 4.3 (Section 4):**
Pre-peeled spectral realization over any dense unital subring `R \ne \mathbb{Z}`:
given `q_*(t) = q_\Lambda(t) \in 1 + t R[t]` with Perron root `\lambda_1` and
`\beta_1, \dots, \beta_r \in R_+ \cap (0, \lambda_1)` (`r \ge 1`) whose pre-peeled traces
`s_n^* = s_n(\Lambda) - \sum \beta_i^n` satisfy Trace Condition (3), there exists a primitive
`A_0 \in M_m(R_{\ge 0})` (`m \ge r + 2`) with cyclic Laurent cokernel `R[t, t^{-1}]/(q_*)`
and exact diagonal entries `(A_0)_{ii} = \beta_i` for `i < r`. -/
theorem proposition_4_3_prepeel (R : Subring ℝ) (hR : R ≠ ⊥)
    {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (Λ : Fin k → ℂ) (h_nz : ∀ j : Fin k, Λ j ≠ 0)
    (lam₁ : ℝ) (i₀ : Fin k) (hlam₁ : 0 < lam₁)
    (hi₀ : Λ i₀ = (lam₁ : ℂ)) (hdom : ∀ j : Fin k, j ≠ i₀ → ‖Λ j‖ < lam₁)
    (hcoeffs : SatisfiesCoeffs R Λ)
    (β : Fin r → ℝ) (hβ_R : ∀ i : Fin r, RPos R (β i)) (hβ_lt : ∀ i : Fin r, β i < lam₁)
    (hpre_nonneg : ∀ n : ℕ, 1 ≤ n →
      ∃ s : ℝ, 0 ≤ s ∧ powerTrace Λ n - ∑ i : Fin r, ((β i : ℂ) ^ n) = (s : ℂ))
    (hpre_mult : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      (∃ s : ℝ, 0 < s ∧ powerTrace Λ n - ∑ i : Fin r, ((β i : ℂ) ^ n) = (s : ℂ)) →
      (∃ s' : ℝ, 0 < s' ∧ powerTrace Λ (n * m) - ∑ i : Fin r, ((β i : ℂ) ^ (n * m)) = (s' : ℂ))) :
    ∃ (m : ℕ) (hm : r + 2 ≤ m) (A₀ : Matrix (Fin m) (Fin m) ℝ),
      MatrixOverRNonneg R A₀ ∧ IsPrimitive A₀ ∧ HasNonzeroSpectrum A₀ Λ ∧
      (∀ i : Fin r,
        A₀ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.le_add_right r 2) hm)⟩
           ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.le_add_right r 2) hm)⟩ = β i) ∧
      (∀ A₀_R : Matrix (Fin m) (Fin m) R, (∀ a b, (A₀_R a b : ℝ) = A₀ a b) →
        HasCyclicLaurentCoker A₀_R) :=
  proposition_4_3_prepeel_proved R hR hk hr Λ h_nz lam₁ i₀ hlam₁ hi₀ hdom hcoeffs β hβ_R hβ_lt
    hpre_nonneg hpre_mult

/-- **C10 — Theorem 3 (Section 4):**
Pre-peeled derogatory GSC over every subfield `K \subseteq \mathbb{R}`. -/
theorem theorem_3_prepeeled_derogatory_gsc (K : Subfield ℝ)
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
  theorem_3_prepeeled_derogatory_gsc_proved K B B_ns hns Λ lam₁ i₀ hspec hlam₁ hi₀ hdom
    dims Bs hdecomp hBstar_cyc hBstar_lam₁ β hβ hblocks hpre_nonneg hpre_mult

/-- **C11 — Corollary 4.4 (Section 4):**
Sharp-boundary complex derogatory closure: for every real `\lambda_1 > 2`, setting
`K = \mathbb{Q}(\lambda_1)`, `B = \operatorname{diag}(\lambda_1, R_{\pi/2}, R_{\pi/2})`
is realized by a primitive matrix over `K_{\ge 0}`. -/
theorem corollary_4_4_sharp_complex (lam₁ : ℝ) (hlam₁ : 2 < lam₁) :
    let K : Subfield ℝ := ratAdjoin lam₁
    let lam₁_K : K := ⟨lam₁, Subfield.subset_closure (Set.mem_singleton lam₁)⟩
    let B : Matrix (Fin 5) (Fin 5) K := sharpComplexMat lam₁_K
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) K),
      MatrixOverRNonneg K.toSubring (A.map (algebraMap K ℝ)) ∧
      IsPrimitive (A.map (algebraMap K ℝ)) ∧
      IsNonsingularPart B A :=
  corollary_4_4_sharp_complex_proved lam₁ hlam₁

/-- **C12 — Corollary 4.5 (Section 4):**
Constructive trace-zero Laffey--Meehan realizations over `\mathbb{Z}[1/2, \gamma]_{\ge 0}`
for every real `\gamma > 0` (including `\gamma = 3` and `\gamma = 5`). -/
theorem corollary_4_5_laffey_meehan (γ : ℝ) (hγ : 0 < γ) :
    let R : Subring ℝ := zHalfGamma γ
    let K : Subfield ℝ := ratAdjoin γ
    let γ_K : K := ⟨γ, Subfield.subset_closure (Set.mem_singleton γ)⟩
    let B : Matrix (Fin 5) (Fin 5) K := laffeyMeehanMat γ_K
    ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) K),
      MatrixOverRNonneg R (A.map (algebraMap K ℝ)) ∧
      IsPrimitive (A.map (algebraMap K ℝ)) ∧
      NonsingularPartsSimilar B A :=
  corollary_4_5_laffey_meehan_proved γ hγ

/-- **C13 — Corollary 4.6 (Section 4):**
Universal large-Perron derogatory theorem over every subfield `K \subseteq \mathbb{R}`,
including arbitrary repeated positive real eigenvalues and arbitrary Jordan block sizes. -/
theorem corollary_4_6_large_perron_derogatory (K : Subfield ℝ)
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
  corollary_4_6_large_perron_derogatory_proved K hm B B_ns C lam₁ hns hlam₁ hsplit dims Bs hC hcyc hsum

/-- **C14 — Section 4 Asymmetric Lag-1 Example:**
Explicit `6 \times 6` primitive lag-1 realization of `\operatorname{diag}(2\sqrt{3}, R_{\pi/2}, R_{\pi/2})`
over `\mathbb{R}_{\ge 0}` (strictly below the symmetric barrier `\lambda_1 = 4`). -/
theorem remark_4_6_asymmetric_lag1 :
    ∃ (A : Matrix (Fin 6) (Fin 6) ℝ) (V : Matrix (Fin 5) (Fin 6) ℝ) (W : Matrix (Fin 6) (Fin 5) ℝ),
      IsPrimitive A ∧ A = W * V ∧ V * W = sharpComplexMat (2 * Real.sqrt 3) :=
  remark_4_6_asymmetric_lag1_proved

/-- **C15 — Proposition 4.7 (Section 4):**
Rotationally symmetric lag-1 impossibility barrier:
(1) for any primitive lag-1 realization `A = W V \in M_N(\mathbb{R}_{\ge 0})` with
`V W = \operatorname{diag}(\lambda_1, R_{\pi/2}, R_{\pi/2})` (`\lambda_1 > 0`), sign-flipping
row 0 of `V`/column 0 of `W` and positive diagonal scaling normalize row 0 of `V` to `(1,\dots,1)`
preserving `V' W' = B` and `W' V' \ge 0`;
(2) whenever the normalized vertex set `\{\vec{x}_1, \dots, \vec{x}_N\} \subset \mathbb{R}^4` is
`R_{\mathrm{rot}}`-invariant, necessarily `\lambda_1 \ge 4`. -/
theorem proposition_4_7_lag1_barrier {N : ℕ} (lam₁ : ℝ) :
    (∀ (V : Matrix (Fin 5) (Fin N) ℝ) (W : Matrix (Fin N) (Fin 5) ℝ),
      0 < lam₁ → IsPrimitive (W * V) → V * W = sharpComplexMat lam₁ →
      ∃ (V' : Matrix (Fin 5) (Fin N) ℝ) (W' : Matrix (Fin N) (Fin 5) ℝ),
        (∀ i j : Fin N, 0 ≤ (W' * V') i j) ∧
        V' * W' = sharpComplexMat lam₁ ∧
        (∀ j : Fin N, V' 0 j = 1)) ∧
    (∀ (V : Matrix (Fin 5) (Fin N) ℝ) (W : Matrix (Fin N) (Fin 5) ℝ),
      (∀ i j : Fin N, 0 ≤ (W * V) i j) →
      V * W = sharpComplexMat lam₁ →
      (∀ j : Fin N, V 0 j = 1) →
      (∀ k : Fin N, ∃ j : Fin N, ∀ i : Fin 4,
        V i.succ j = ∑ t : Fin 4, (rotBlock4 (α := ℝ)) i t * V t.succ k) →
      4 ≤ lam₁) :=
  proposition_4_7_lag1_barrier_proved lam₁

/-- **C16 — Remark 4.8 (Section 4):**
Sharp uncovered prototypes `B^{(1)} = \operatorname{diag}(5/2, 1, 1, 2 R_{\pi/2})` over `\mathbb{R}`
and `B^{(2)} = \operatorname{diag}(6, 1, 1) \oplus \bigl(\begin{smallmatrix}-4 & 2 \\ 1 & -4\end{smallmatrix}\bigr)`
over `\mathbb{Q}`: both satisfy Conditions (1)--(3), the quadratic block of `B^{(2)}` is
irreducible over `\mathbb{Q}`, yet every cyclic-block splitting under Theorem 3 hits a trace or
Perron obstruction (`s_2^* < 0`, `s_1^* < 0`, or `\beta_1 \ge \lambda_1`). -/
theorem remark_4_8_uncovered_frontier :
    let Λ₁ : Fin 5 → ℂ := ![(5 / 2 : ℂ), 1, 1, 2 * Complex.I, -(2 * Complex.I)]
    let Λ₂ : Fin 5 → ℂ := ![(6 : ℂ), 1, 1, -4 + ((Real.sqrt 2 : ℝ) : ℂ), -4 - ((Real.sqrt 2 : ℝ) : ℂ)]
    (HasNonzeroSpectrum frontierB1 Λ₁ ∧ SatisfiesBH (⊤ : Subring ℝ) Λ₁ ∧
      (∀ β₁ : ℝ, 0 < β₁ → (5 / 2 : ℝ) ^ 2 + 1 ^ 2 - 8 - β₁ ^ 2 < 0) ∧
      (∀ β₁ β₂ : ℝ, 0 < β₁ → 0 < β₂ → (5 / 2 : ℝ) ^ 2 - 8 - β₁ ^ 2 - β₂ ^ 2 < 0) ∧
      (∀ β₁ : ℝ, 0 < β₁ → 0 ≤ β₁ ^ 2 + 1 ^ 2 - 8 → (5 / 2 : ℝ) < β₁) ∧
      (∀ β₁ : ℝ, 0 < β₁ → 0 ≤ β₁ ^ 2 - 8 → (5 / 2 : ℝ) < β₁)) ∧
    (HasNonzeroSpectrum (frontierB2.map (algebraMap ℚ ℝ)) Λ₂ ∧
      SatisfiesBH ((⊥ : Subfield ℝ).toSubring) Λ₂ ∧
      Irreducible (Matrix.charpoly !![(-4 : ℚ), 2; 1, -4]) ∧
      (∀ β₁ : ℝ, 0 < β₁ → (6 : ℝ) + 1 - 8 - β₁ < 0) ∧
      (∀ β₁ : ℝ, 0 < β₁ → 0 ≤ β₁ + 1 - 8 → (6 : ℝ) < β₁) ∧
      (∀ β₁ : ℝ, 0 < β₁ → 0 ≤ β₁ - 8 → (6 : ℝ) < β₁) ∧
      (∀ β₁ : ℝ, 0 < β₁ → 0 ≤ β₁ + 2 - 8 → (6 : ℝ) ≤ β₁)) :=
  remark_4_8_uncovered_frontier_proved

/-- **C17 — Proposition 5.1 (Section 5):**
(1) Graded necessity: if `A \in M_D(R_{\ge 0})` has nonzero spectrum `\Lambda`, then
`e_m(\Lambda) \in R^m` for all `1 \le m \le k`.
(2) Over `2\mathbb{Z}[\sqrt{2}]`, `\Lambda = (1 + \sqrt{3}, 1 - \sqrt{3})` satisfies Perron,
unital Condition (2) (`-2 \in 2\mathbb{Z}[\sqrt{2}]`), and `s_n(\Lambda) > 0` for all `n \ge 1`,
yet is not the nonzero spectrum of any matrix over `2\mathbb{Z}[\sqrt{2}]`. -/
theorem proposition_5_1_graded_necessity :
    (∀ (R : NonUnitalRealSubring) {D k : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (Λ : Fin k → ℂ),
      (∀ i j : Fin D, A i j ∈ R.carrier) → HasNonzeroSpectrum A Λ → GradedCoeffs R Λ) ∧
    (let s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
     let Λ : Fin 2 → ℂ := ![1 + s3, 1 - s3]
     SatisfiesPerron Λ ∧
     ((-2 : ℝ) ∈ twoZSqrt2Subring.carrier) ∧
     (pPoly Λ = Polynomial.X ^ 2 - Polynomial.C (2 : ℂ) * Polynomial.X - Polynomial.C (2 : ℂ)) ∧
     (∀ n : ℕ, 1 ≤ n → ∃ r : ℝ, 0 < r ∧ powerTrace Λ n = (r : ℂ)) ∧
     (∀ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
       (∀ i j : Fin D, A i j ∈ twoZSqrt2Subring.carrier) → ¬ HasNonzeroSpectrum A Λ)) :=
  proposition_5_1_graded_necessity_proved

/-- **C18 — Lemma 5.2 (Section 5):**
Dense positive-product decomposition: for every dense subring `R \subset \mathbb{R}` (unital or not)
and every `m \ge 1`, `R_+^m` is dense in `(0, \infty)` and `R_+^m = \mathcal{P}_m(R_+)`. -/
theorem lemma_5_2_posprod (R : NonUnitalRealSubring) (hR : IsDenseNonUnitalSubring R)
    (m : ℕ) (hm : 1 ≤ m) :
    (∀ a b : ℝ, 0 < a → a < b → ∃ x : ℝ, x ∈ ringPow R m ∧ a < x ∧ x < b) ∧
    { x : ℝ | x ∈ ringPow R m ∧ 0 < x } = posProdSemigroup R m :=
  lemma_5_2_posprod_proved R hR m hm

/-- **C19 — Theorem 4(1) (Section 5):**
Discrete nonzero subrings of `\mathbb{R}`:
(a) every discrete nonzero subring equals `c\mathbb{Z}` for some `c \in \mathbb{Z}_{\ge 1}`;
(b) exact scaling equivalence to `\mathbb{Z}_{\ge 0}` via `A = c B` and `\Lambda/c`;
(c) necessity of Perron Condition (1), `e_m(\Lambda) \in (c\mathbb{Z})^m`, and nonnegative integer
scaled M\"obius net traces `\nu_n(\Lambda/c) \in \mathbb{Z}_{\ge 0}` (sufficiency over `\mathbb{Z}`
is the external Kim--Ormes--Roush 2000 theorem). -/
theorem theorem_4_1_discrete_subrings :
    (∀ R : NonUnitalRealSubring, IsDiscreteNonUnitalSubring R →
      ∃ c : ℕ, 1 ≤ c ∧ R.carrier = (intMultipleSubring c).carrier) ∧
    (∀ (c : ℕ), 1 ≤ c → ∀ {k : ℕ} (Λ : Fin k → ℂ),
      (∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
        MatrixOverNonUnitalNonneg (intMultipleSubring c) A ∧
        IsPrimitive A ∧ HasNonzeroSpectrum A Λ) ↔
      (∃ (D : ℕ) (B : Matrix (Fin D) (Fin D) ℝ),
        MatrixOverRNonneg (⊥ : Subring ℝ) B ∧
        IsPrimitive B ∧ HasNonzeroSpectrum B (fun j => Λ j / (c : ℂ)))) ∧
    (∀ (c : ℕ), 1 ≤ c → ∀ {k D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (Λ : Fin k → ℂ),
      1 ≤ k → MatrixOverNonUnitalNonneg (intMultipleSubring c) A →
      IsPrimitive A → HasNonzeroSpectrum A Λ →
      SatisfiesPerron Λ ∧ GradedCoeffs (intMultipleSubring c) Λ ∧
      ∀ n : ℕ, 1 ≤ n → ∃ z : ℕ, scaledMobiusNetTrace Λ c n = (z : ℂ)) :=
  theorem_4_1_discrete_subrings_proved

/-- **C20 — Theorem 4(2) (Section 5):**
Principal scaled dense non-unital subrings `R = u \mathcal{O}`. -/
theorem theorem_4_2_principal_scaled_nonunital (O : Subring ℝ) (hO : O ≠ ⊥)
    (u : ℝ) (hu : RPos O u)
    {k : ℕ} (Λ : Fin k → ℂ) (hk : 1 ≤ k) (h_nz : ∀ j : Fin k, Λ j ≠ 0) :
    (∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverNonUnitalNonneg (scaledSubring O u hu.1) A ∧
      IsPrimitive A ∧ HasNonzeroSpectrum A Λ) ↔
    (SatisfiesPerron Λ ∧ GradedCoeffs (scaledSubring O u hu.1) Λ ∧ SatisfiesTrace Λ) :=
  theorem_4_2_principal_scaled_nonunital_proved O hO u hu Λ hk h_nz

/-- **C21 — Theorem 4(3a)--(3b) (Section 5):**
Arbitrary dense non-unital subrings (including non-principal Dedekind ideals):
positive-coefficient bouquets (3a) and Direct `u`-Divisible Denominator Criterion (3b). -/
theorem theorem_4_3_dense_nonunital_realization (R : NonUnitalRealSubring)
    (hR : IsDenseNonUnitalSubring R)
    {k : ℕ} (Λ : Fin k → ℂ) (hk : 1 ≤ k) (h_nz : ∀ j : Fin k, Λ j ≠ 0) :
    ((∃ c : ℕ → ℝ,
        (∀ m : ℕ, 1 ≤ m → m ≤ k → c m = 0 ∨ (c m ∈ ringPow R m ∧ 0 < c m)) ∧
        (qPoly Λ = 1 - ∑ m ∈ Finset.Icc 1 k, Polynomial.C (c m : ℂ) * Polynomial.X ^ m) ∧
        (∃ m ∈ Finset.Icc 1 k, 0 < c m) ∧
        (∀ g : ℕ, (∀ m ∈ Finset.Icc 1 k, 0 < c m → g ∣ m) → g ∣ 1)) →
      ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
        MatrixOverNonUnitalNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ) ∧
    ((GradedCoeffs R Λ ∧
      ∃ (u : ℝ) (d0 : Polynomial ℝ) (μ : ℝ) (α : ℕ → ℝ),
        u ∈ R.carrier ∧ 0 < u ∧
        2 ≤ d0.natDegree ∧ d0.coeff 0 = 0 ∧ d0.coeff 1 = 0 ∧ 0 < d0.coeff d0.natDegree ∧
        (∀ j : ℕ, 2 ≤ j → j ≤ d0.natDegree →
          d0.coeff j = 0 ∨ ∃ r ∈ ringPow R (j - 1), 0 < r ∧ d0.coeff j = u * r) ∧
        (∀ g : ℕ, (∀ j : ℕ, 0 < d0.coeff j → g ∣ j) → g ∣ 1) ∧
        0 < μ ∧ d0.eval (1 / μ) = 1 ∧ d0.derivative.eval (1 / μ) ≠ 0 ∧
        (∀ z : ℂ, (d0.map Complex.ofRealHom).eval z = 1 → z ≠ ((1 / μ : ℝ) : ℂ) → (1 / μ) < ‖z‖) ∧
        (∃ qv : ℝ, qv < 0 ∧ (qPoly Λ).eval ((1 / μ : ℝ) : ℂ) = (qv : ℂ)) ∧
        α 0 = 0 ∧ (∀ n : ℕ, 1 ≤ n → 0 ≤ α n) ∧
        ((1 - d0.map Complex.ofRealHom : Polynomial ℂ) : PowerSeries ℂ) *
          (1 - PowerSeries.mk (fun n => (α n : ℂ))) = (qPoly Λ : PowerSeries ℂ)) →
      ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
        MatrixOverNonUnitalNonneg R A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ) :=
  theorem_4_3_dense_nonunital_realization_proved R hR Λ hk h_nz

/-- **C22 — Example 5.3 (Section 5):**
Explicit realizations over the non-principal Dedekind ideal `I = (2, \sqrt{10}) \trianglelefteq \mathbb{Z}[\sqrt{10}]`:
(1) explicit `3 \times 3` primitive matrix (`k_0 = 2`) for `1 - 2t - 2t^2`;
(2) trace-zero quartic `1 - 10t^2 - 4t^3 + 8t^4` impossible over principal `2\mathbb{Z}[\sqrt{10}]`,
outside (3a), and realized by a primitive matrix over `I_{\ge 0}` via Theorem 4(3b). -/
theorem example_5_3_dedekind_ideal :
    (let A : Matrix (Fin 3) (Fin 3) ℝ :=
       !![2, 16 - 5 * Real.sqrt 10, 2;
          Real.sqrt 10, 0, 0;
          26 - 8 * Real.sqrt 10, 0, 0]
     MatrixOverNonUnitalNonneg dedekindIdealI A ∧
     IsPrimitive A ∧ HasExactPrimitivityExp A 2 ∧
     (charMatRecip A).det = 1 - Polynomial.C 2 * Polynomial.X - Polynomial.C 2 * Polynomial.X ^ 2) ∧
    (let Λ : Fin 4 → ℂ :=
       ![1 + ((Real.sqrt 5 : ℝ) : ℂ), -1 + ((Real.sqrt 3 : ℝ) : ℂ),
         1 - ((Real.sqrt 5 : ℝ) : ℂ), -1 - ((Real.sqrt 3 : ℝ) : ℂ)]
     qPoly Λ = 1 - Polynomial.C 10 * Polynomial.X ^ 2 -
       Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C 8 * Polynomial.X ^ 4 ∧
     powerTrace Λ 1 = 0 ∧
     (∀ n : ℕ, 2 ≤ n → ∃ r : ℝ, 0 < r ∧ powerTrace Λ n = (r : ℂ)) ∧
     (∀ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
       (∀ i j : Fin D, A i j ∈ twoZSqrt10Subring.carrier) → ¬ HasNonzeroSpectrum A Λ) ∧
     GradedCoeffs dedekindIdealI Λ ∧
     ∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
       MatrixOverNonUnitalNonneg dedekindIdealI A ∧ IsPrimitive A ∧ HasNonzeroSpectrum A Λ) :=
  example_5_3_dedekind_ideal_proved

/-- **C23 — Example 6.1 (Section 6, Table 2):**
Explicit rational primitive matrix (`D = 247`, `nnz = 457`, entries in `\mathbb{Z}[1/2, 1/10]_{\ge 0}`,
exact `k_0 = 233`, `\operatorname{rank}_{\mathbb{Q}}(A + 2I) = 244 = D - 3`) realizing
`B_{1/10} = \operatorname{diag}(31/10, 29/10, -2, -2, -2)`. -/
theorem example_6_1_laffey_meehan_cert :
    let Λ : Fin 5 → ℂ := ![(31 / 10 : ℂ), (29 / 10 : ℂ), -2, -2, -2]
    ∃ A : Matrix (Fin 247) (Fin 247) ℚ,
      MatrixOverRNonneg (zHalfGamma (1 / 10 : ℝ)) (A.map (algebraMap ℚ ℝ)) ∧
      matrixNnz (A.map (algebraMap ℚ ℝ)) = 457 ∧
      IsPrimitive (A.map (algebraMap ℚ ℝ)) ∧
      HasExactPrimitivityExp (A.map (algebraMap ℚ ℝ)) 233 ∧
      HasNonzeroSpectrum (A.map (algebraMap ℚ ℝ)) Λ ∧
      Matrix.rank (A + (2 : ℚ) • (1 : Matrix (Fin 247) (Fin 247) ℚ)) = 244 :=
  example_6_1_laffey_meehan_cert_proved

/-- **C24 — Example 6.2 (Section 6, Table 2):**
Explicit rational primitive matrix (`D = 204`, `nnz = 723`, entries in `\mathbb{Q}_{\ge 0}`,
exact `k_0 = 97`, `\operatorname{rank}_{\mathbb{Q}}(A^2 + I) = 200 = D - 4`) realizing
`\operatorname{diag}(21/10, R_{\pi/2}, R_{\pi/2})`. -/
theorem example_6_2_complex_cert :
    let Λ : Fin 5 → ℂ := ![(21 / 10 : ℂ), Complex.I, -Complex.I, Complex.I, -Complex.I]
    ∃ A : Matrix (Fin 204) (Fin 204) ℚ,
      (∀ i j : Fin 204, 0 ≤ A i j) ∧
      matrixNnz (A.map (algebraMap ℚ ℝ)) = 723 ∧
      IsPrimitive (A.map (algebraMap ℚ ℝ)) ∧
      HasExactPrimitivityExp (A.map (algebraMap ℚ ℝ)) 97 ∧
      HasNonzeroSpectrum (A.map (algebraMap ℚ ℝ)) Λ ∧
      Matrix.rank (A ^ 2 + (1 : Matrix (Fin 204) (Fin 204) ℚ)) = 200 :=
  example_6_2_complex_cert_proved

end BoyleHandelmanGSC
