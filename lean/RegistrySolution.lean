/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
import BoyleHandelmanGSC.Paper.Statements

@[expose] public section

namespace BoyleHandelmanGSC

namespace Registry

/-- Theorem 1 (Cyclic-cokernel Weak GSC over all dense unital `R \ne \mathbb{Z}`, and Strong GSC
with `K`-similarity of nonsingular parts over every subfield `K \subseteq \mathbb{R}`). -/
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
  BoyleHandelmanGSC.theorem_1_cyclic_cokernel_gsc R hR B Λ hk hspec hBH hcyc

/-- Theorem 2 (Derogatory Generalized Spectral Theorem over every subfield `K \subseteq \mathbb{R}`). -/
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
  BoyleHandelmanGSC.theorem_2_derogatory_subfield_gsc K B Λ qs hk hB_ns hspec hBH hqs hno_pos

/-- Theorem 3 (Pre-peeled derogatory GSC over every subfield `K \subseteq \mathbb{R}`). -/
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
  BoyleHandelmanGSC.theorem_3_prepeeled_derogatory_gsc K B B_ns hns Λ lam₁ i₀ hspec hlam₁ hi₀ hdom
    dims Bs hdecomp hBstar_cyc hBstar_lam₁ β hβ hblocks hpre_nonneg hpre_mult

/-- Corollary 4.6 (Universal large-Perron derogatory theorem over every subfield `K \subseteq \mathbb{R}`). -/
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
  BoyleHandelmanGSC.corollary_4_6_large_perron_derogatory K hm B B_ns C lam₁ hns hlam₁ hsplit
    dims Bs hC hcyc hsum

/-- Theorem 4(2) (Principal scaled dense non-unital subrings `R = u \mathcal{O}`). -/
theorem theorem_4_2_principal_scaled_nonunital (O : Subring ℝ) (hO : O ≠ ⊥)
    (u : ℝ) (hu : RPos O u)
    {k : ℕ} (Λ : Fin k → ℂ) (hk : 1 ≤ k) (h_nz : ∀ j : Fin k, Λ j ≠ 0) :
    (∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverNonUnitalNonneg (scaledSubring O u hu.1) A ∧
      IsPrimitive A ∧ HasNonzeroSpectrum A Λ) ↔
    (SatisfiesPerron Λ ∧ GradedCoeffs (scaledSubring O u hu.1) Λ ∧ SatisfiesTrace Λ) :=
  BoyleHandelmanGSC.theorem_4_2_principal_scaled_nonunital O hO u hu Λ hk h_nz

/-- Theorem 4(3a)--(3b) (Arbitrary dense non-unital subrings, including non-principal Dedekind ideals). -/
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
  BoyleHandelmanGSC.theorem_4_3_dense_nonunital_realization R hR Λ hk h_nz

end Registry

end BoyleHandelmanGSC
