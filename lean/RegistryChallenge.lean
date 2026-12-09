/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Relation
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Palomar Comparator Challenge — Boyle--Handelman (1993) Generalized Spectral Conjecture Over Subfields

This standalone challenge file declares the six headline unconditional theorems of the paper
*The Boyle--Handelman (1993) generalized spectral conjecture holds over subfields for repeated
non-real and negative-real Jordan blocks* (Zenodo Concept DOI `10.5281/zenodo.24970312`)
verified by `lake comparator` against `RegistrySolution.lean` (`BoyleHandelmanGSC` library):

1. `theorem_1_cyclic_cokernel_gsc` (Theorem 1): Cyclic-cokernel Weak GSC (`SE-R` and Laurent
   cokernel isomorphism) over every dense unital subring `R ≠ ℤ`, plus Strong GSC (`SSE-K`) and
   `K`-similarity of nonsingular parts over every subfield `K ⊆ ℝ`. (General non-field `SE-R` to
   `SSE-R` lifting via Boyle--Schmieding 2016 Thm. 1.1 and Dedekind-domain `SE-R = SSE-R` via
   Boyle--Handelman 1993 Prop. 2.4 are external-literature deductions in the paper, not axioms here.)
2. `theorem_2_derogatory_subfield_gsc` (Theorem 2): Derogatory Generalized Spectral Theorem over
   every subfield `K ⊆ ℝ` whenever all repeated-block eigenvalues are negative real or non-real.
3. `theorem_3_prepeeled_derogatory_gsc` (Theorem 3): Pre-peeled derogatory GSC over every subfield
   `K ⊆ ℝ`.
4. `corollary_4_6_large_perron_derogatory` (Corollary 4.6): Universal large-Perron derogatory
   theorem over every subfield `K ⊆ ℝ`, including arbitrary repeated positive real eigenvalues.
5. `theorem_4_2_principal_scaled_nonunital` (Theorem 4(2)): Exact iff spectral characterization
   over every principal scaled dense non-unital subring `u O`.
6. `theorem_4_3_dense_nonunital_realization` (Theorem 4(3a)--(3b)): Primitive spectral realization
   over arbitrary dense non-unital subrings (including non-principal Dedekind ideals).

Additional paper results—including discrete subring classification and scaling reduction to `ℤ`
in Theorem 4(1) (where `ℤ`-sufficiency cites Kim--Ormes--Roush 2000), Lemmas 3.1, 3.2, 4.1, 5.2,
A.1, Propositions 4.3, 4.7, 5.1, Corollaries 4.4--4.5, Remarks 3.3, 4.2, 4.8, Example 5.3 over
`(2, √10)`, and Examples 6.1--6.2—are proved unconditionally in the companion library
`BoyleHandelmanGSC/Paper/Statements.lean` (zero custom axioms; zero unfinished proofs in `BoyleHandelmanGSC/`
and `RegistrySolution.lean`, whereas this challenge file holds six open proof placeholders).
-/

@[expose] public section

namespace BoyleHandelmanGSC

/-- `R_{\ge 0} = R \cap [0, \infty)`. -/
def RNonneg (R : Subring ℝ) (x : ℝ) : Prop := x ∈ R ∧ 0 ≤ x

/-- `R_+ = R \cap (0, \infty)`. -/
def RPos (R : Subring ℝ) (x : ℝ) : Prop := x ∈ R ∧ 0 < x

/-- A real matrix has all entries in `R_{\ge 0}`. -/
def MatrixOverRNonneg (R : Subring ℝ) {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∀ i j : Fin D, RNonneg R (A i j)

/-- Characteristic-factor polynomial `p_\Lambda(t) = \prod_{j=1}^k (t - \lambda_j)`. -/
noncomputable def pPoly {k : ℕ} (Λ : Fin k → ℂ) : Polynomial ℂ :=
  ∏ j : Fin k, (Polynomial.X - Polynomial.C (Λ j))

/-- Reciprocal polynomial `q_\Lambda(t) = \prod_{j=1}^k (1 - \lambda_j t)`. -/
noncomputable def qPoly {k : ℕ} (Λ : Fin k → ℂ) : Polynomial ℂ :=
  ∏ j : Fin k, (1 - Polynomial.C (Λ j) * Polynomial.X)

/-- Power sum trace `s_n(\Lambda) = \sum_{j=1}^k \lambda_j^n`. -/
def powerTrace {k : ℕ} (Λ : Fin k → ℂ) (n : ℕ) : ℂ :=
  ∑ j : Fin k, (Λ j) ^ n

/-- `\Lambda` is the nonzero spectrum of `A`: `\Lambda_j \ne 0`, `k \le D`, and `\det(tI - A) = t^{D-k} p_\Lambda(t)`. -/
def HasNonzeroSpectrum {D k : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (Λ : Fin k → ℂ) : Prop :=
  (∀ j : Fin k, Λ j ≠ 0) ∧ k ≤ D ∧
  Matrix.charpoly (A.map Complex.ofReal) = Polynomial.X ^ (D - k) * pPoly Λ

/-- `A` is primitive: `D > 0`, `A \ge 0` entrywise, and `A^m > 0` entrywise for some `m \ge 1`. -/
def IsPrimitive {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  0 < D ∧ (∀ i j : Fin D, 0 ≤ A i j) ∧ ∃ m : ℕ, 1 ≤ m ∧ ∀ i j : Fin D, 0 < (A ^ m) i j

/-- `A` is irreducible: `D > 0`, `A \ge 0`, and every `(i, j)` has a positive walk of length `m \ge 1`. -/
def IsIrreducible {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  0 < D ∧ (∀ i j : Fin D, 0 ≤ A i j) ∧ ∀ i j : Fin D, ∃ m : ℕ, 1 ≤ m ∧ 0 < (A ^ m) i j

/-- Perron Condition (1): `\Lambda` has a unique positive real element of strictly maximal modulus. -/
def SatisfiesPerron {k : ℕ} (Λ : Fin k → ℂ) : Prop :=
  ∃ i₀ : Fin k, ∃ r : ℝ, 0 < r ∧ Λ i₀ = (r : ℂ) ∧ ∀ j : Fin k, j ≠ i₀ → ‖Λ j‖ < r

/-- Coefficients Condition (2): `p_\Lambda(t) \in R[t]`. -/
def SatisfiesCoeffs (R : Subring ℝ) {k : ℕ} (Λ : Fin k → ℂ) : Prop :=
  ∀ n : ℕ, ∃ c : ℝ, c ∈ R ∧ (pPoly Λ).coeff n = (c : ℂ)

/-- Trace Condition (3): for all `n, m \ge 1`, `s_n(\Lambda) \ge 0` and `s_n(\Lambda) > 0 \implies s_{nm}(\Lambda) > 0`. -/
def SatisfiesTrace {k : ℕ} (Λ : Fin k → ℂ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∃ s : ℝ, 0 ≤ s ∧ powerTrace Λ n = (s : ℂ)) ∧
  (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
    (∃ s : ℝ, 0 < s ∧ powerTrace Λ n = (s : ℂ)) →
    (∃ s' : ℝ, 0 < s' ∧ powerTrace Λ (n * m) = (s' : ℂ)))

/-- Combined Boyle--Handelman Conditions (1)--(3) for a nonzero complex tuple. -/
def SatisfiesBH (R : Subring ℝ) {k : ℕ} (Λ : Fin k → ℂ) : Prop :=
  (∀ j : Fin k, Λ j ≠ 0) ∧ SatisfiesPerron Λ ∧ SatisfiesCoeffs R Λ ∧ SatisfiesTrace Λ

/-- Shift equivalence (`SE-R`): `A P = P B`, `B Q = Q A`, `P Q = A^\ell`, `Q P = B^\ell` over `R` (`\ell \ge 1`). -/
def IsShiftEquiv (R : Subring ℝ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (ℓ : ℕ) (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin m) ℝ),
    1 ≤ ℓ ∧ (∀ i j, P i j ∈ R) ∧ (∀ i j, Q i j ∈ R) ∧
    A * P = P * B ∧ B * Q = Q * A ∧ P * Q = A ^ ℓ ∧ Q * P = B ^ ℓ

/-- Elementary lag-1 equivalence over `R`: `A = P Q` and `B = Q P` with `P, Q` over `R`. -/
def Lag1Equiv (R : Subring ℝ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin m) ℝ),
    (∀ i j, P i j ∈ R) ∧ (∀ i j, Q i j ∈ R) ∧ A = P * Q ∧ B = Q * P

/-- Strong shift equivalence (`SSE-R`): equivalence relation generated by lag-1 factorizations over `R`. -/
def IsStrongShiftEquiv (R : Subring ℝ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Relation.ReflTransGen
    (fun X Y : Σ d : ℕ, Matrix (Fin d) (Fin d) ℝ => Lag1Equiv R X.2 Y.2) ⟨m, A⟩ ⟨n, B⟩

/-- Reciprocal characteristic matrix `I - t B` over `R[t, t^{-1}]`. -/
noncomputable def charMatLaurent {R : Subring ℝ} {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) (LaurentPolynomial R) :=
  (1 : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) -
    (LaurentPolynomial.T 1 : LaurentPolynomial R) • B.map LaurentPolynomial.C

/-- Shift-equivalence module `\operatorname{coker}_{R[t, t^{-1}]}(I - t B)`. -/
abbrev laurentCoker {R : Subring ℝ} {n : ℕ} (B : Matrix (Fin n) (Fin n) R) : Type :=
  (Fin n → LaurentPolynomial R) ⧸ LinearMap.range (Matrix.mulVecLin (charMatLaurent B))

/-- `\operatorname{coker}_{R[t, t^{-1}]}(I - t B)` is a cyclic `R[t, t^{-1}]`-module. -/
def HasCyclicLaurentCoker {R : Subring ℝ} {n : ℕ} (B : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ g : laurentCoker B, ∀ x : laurentCoker B, ∃ s : LaurentPolynomial R, s • g = x

/-- Block diagonal matrix `A \oplus B` on `Fin n` where `a + b = n`. -/
def blockDiagMat {α : Type*} [Zero α] {a b n : ℕ} (_h : a + b = n)
    (A : Matrix (Fin a) (Fin a) α) (B : Matrix (Fin b) (Fin b) α) :
    Matrix (Fin n) (Fin n) α :=
  fun i j =>
    if hi : i.val < a then
      if hj : j.val < a then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if j.val < a then 0
    else if hi' : i.val - a < b then
      if hj' : j.val - a < b then B ⟨i.val - a, hi'⟩ ⟨j.val - a, hj'⟩ else 0
    else 0

/-- Similarity of square matrices over `\alpha`: `A P = P B` with `P` invertible. -/
def MatrixSimilar {α : Type*} [CommRing α] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) α) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) α, IsUnit P.det ∧ A * P = P * B

/-- `B_{\mathrm{ns}}` is `K`-similar to the nonsingular part of `A`: `B_{\mathrm{ns}}` is
nonsingular and `A \sim_K B_{\mathrm{ns}} \oplus N` for nilpotent `N`. -/
def IsNonsingularPart {K : Subfield ℝ} {k D : ℕ}
    (B_ns : Matrix (Fin k) (Fin k) K) (A : Matrix (Fin D) (Fin D) K) : Prop :=
  IsUnit B_ns.det ∧
  ∃ (r : ℕ) (h : k + r = D) (N : Matrix (Fin r) (Fin r) K),
    N ^ r = 0 ∧ MatrixSimilar A (blockDiagMat h B_ns N)

/-- `B` and `A` have `K`-similar nonsingular parts. -/
def NonsingularPartsSimilar {K : Subfield ℝ} {n D : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin D) (Fin D) K) : Prop :=
  ∃ (k : ℕ) (B_ns : Matrix (Fin k) (Fin k) K),
    IsNonsingularPart B_ns B ∧ IsNonsingularPart B_ns A

/-- Diagonal polynomial matrix `\operatorname{diag}(1, \dots, 1, q_0, \dots, q_{s-1})` on `Fin k`. -/
def diagPolyMat {α : Type*} [Zero α] [One α] {k s : ℕ} (qs : Fin s → α) :
    Matrix (Fin k) (Fin k) α :=
  fun i j =>
    if i ≠ j then 0
    else if k - s ≤ i.val then
      if h' : i.val - (k - s) < s then qs ⟨i.val - (k - s), h'⟩ else 1
    else 1

/-- Non-constant reciprocal invariant factors `q_0 \mid \cdots \mid q_{s-1}` in `1 + t K[t]` of
nonsingular `B \in M_k(K)`: `I - t B` is `GL_k(K[t])`-equivalent to `\operatorname{diag}(1,\dots,1,q_0,\dots,q_{s-1})`. -/
def HasReciprocalInvariantFactors {K : Subfield ℝ} {k s : ℕ}
    (B : Matrix (Fin k) (Fin k) K) (qs : Fin s → Polynomial K) : Prop :=
  1 ≤ s ∧ s ≤ k ∧
  (∀ i : Fin s, (qs i).coeff 0 = 1 ∧ 1 ≤ (qs i).natDegree) ∧
  (∀ i : Fin s, ∀ h : i.val + 1 < s, qs i ∣ qs ⟨i.val + 1, h⟩) ∧
  ∃ U V : Matrix (Fin k) (Fin k) (Polynomial K),
    IsUnit U.det ∧ IsUnit V.det ∧
    U * ((1 : Matrix (Fin k) (Fin k) (Polynomial K)) -
         (Polynomial.X : Polynomial K) • B.map Polynomial.C) * V = diagPolyMat qs

/-- A nonsingular matrix `B \in M_k(K)` is cyclic (nonderogatory) over `K`. -/
def IsCyclicOverK {K : Subfield ℝ} {k : ℕ} (B : Matrix (Fin k) (Fin k) K) : Prop :=
  IsUnit B.det ∧ ∃ q : Polynomial K, HasReciprocalInvariantFactors B (fun _ : Fin 1 => q)

/-- Block direct sum of a finite family of square matrices on the sigma index type. -/
def directSumMat {α : Type*} [Zero α] {m : ℕ} {dims : Fin m → ℕ}
    (Bs : (i : Fin m) → Matrix (Fin (dims i)) (Fin (dims i)) α) :
    Matrix (Σ i : Fin m, Fin (dims i)) (Σ i : Fin m, Fin (dims i)) α :=
  fun x y => if h : x.1 = y.1 then Bs x.1 x.2 (h ▸ y.2) else 0

/-- `B_{\mathrm{ns}}` is `K`-similar to `\bigoplus_{i} B_i`. -/
def SimilarToDirectSum {K : Subfield ℝ} {k m : ℕ} {dims : Fin m → ℕ}
    (B_ns : Matrix (Fin k) (Fin k) K)
    (Bs : (i : Fin m) → Matrix (Fin (dims i)) (Fin (dims i)) K) : Prop :=
  ∃ e : (Σ i : Fin m, Fin (dims i)) ≃ Fin k,
    MatrixSimilar B_ns ((directSumMat Bs).reindex e e)

/-- `B` is `K`-similar to the nonsingular part of `A|_{\ker_K(v^T)}` for irreducible
`A \in M_n(K_{\ge 0})` with Perron root `\beta \in K_+` and left Perron eigenvector `v \in K_+^n`. -/
def IsLeftPerronKernelNonsing {K : Subfield ℝ} {n d : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (β : K) (v : Fin n → K)
    (B : Matrix (Fin d) (Fin d) K) : Prop :=
  IsIrreducible (A.map (algebraMap K ℝ)) ∧
  0 < (β : ℝ) ∧ (∀ j : Fin n, 0 < (v j : ℝ)) ∧
  (∀ j : Fin n, ∑ i : Fin n, v i * A i j = β * v j) ∧
  ∃ (m : ℕ) (hm : m + 1 = n) (C : Matrix (Fin m) (Fin m) K)
    (P : Matrix (Fin n) (Fin n) K),
    IsUnit P.det ∧
    (∀ j : Fin m, ∑ i : Fin n, v i * P i (Fin.cast hm j.castSucc) = 0) ∧
    A * P = P * blockDiagMat hm C (fun _ _ => β) ∧
    IsNonsingularPart B C

/-- Minimal Perron threshold `\beta_{\min}(B)` (Corollary 4.6). -/
noncomputable def minPerronThreshold {K : Subfield ℝ} {k : ℕ}
    (B : Matrix (Fin k) (Fin k) K) : ℝ :=
  sInf { β : ℝ | 0 < β ∧
    ∃ Λ : Fin k → ℂ, HasNonzeroSpectrum (B.map (algebraMap K ℝ)) Λ ∧
      (∀ j : Fin k, ‖Λ j‖ < β) ∧ SatisfiesTrace (Fin.cons (β : ℂ) Λ) }

/-- A (possibly non-unital) subring of `\mathbb{R}`. -/
structure NonUnitalRealSubring where
  carrier : Set ℝ
  zero_mem : (0 : ℝ) ∈ carrier
  add_mem : ∀ {a b}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  neg_mem : ∀ {a}, a ∈ carrier → -a ∈ carrier
  mul_mem : ∀ {a b}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier

/-- Density of a (possibly non-unital) subring in `\mathbb{R}`. -/
def IsDenseNonUnitalSubring (R : NonUnitalRealSubring) : Prop :=
  ∀ a b : ℝ, a < b → ∃ x : ℝ, x ∈ R.carrier ∧ a < x ∧ x < b

/-- Matrix with all entries in `R_{\ge 0}` for a possibly non-unital subring `R`. -/
def MatrixOverNonUnitalNonneg (R : NonUnitalRealSubring) {D : ℕ}
    (A : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∀ i j : Fin D, A i j ∈ R.carrier ∧ 0 ≤ A i j

/-- `m`-th ring power `R^m = \operatorname{span}_{\mathbb{Z}}\{r_1 \cdots r_m : r_i \in R\}`. -/
def ringPow (R : NonUnitalRealSubring) (m : ℕ) : Set ℝ :=
  (AddSubgroup.closure
    { x : ℝ | ∃ f : Fin m → ℝ, (∀ i, f i ∈ R.carrier) ∧ x = ∏ i, f i } : Set ℝ)

/-- `m`-th elementary symmetric function `e_m(\Lambda) = (-1)^m [t^m] q_\Lambda(t)`. -/
noncomputable def elemSymm {k : ℕ} (Λ : Fin k → ℂ) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * (qPoly Λ).coeff m

/-- Graded coefficients condition `e_m(\Lambda) \in R^m` for all `1 \le m \le k`. -/
def GradedCoeffs (R : NonUnitalRealSubring) {k : ℕ} (Λ : Fin k → ℂ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ k → ∃ c : ℝ, c ∈ ringPow R m ∧ elemSymm Λ m = (c : ℂ)

/-- Principal scaled non-unital subring `u \mathcal{O}` (`\mathcal{O}` unital, `u \in \mathcal{O}`). -/
def scaledSubring (O : Subring ℝ) (u : ℝ) (hu : u ∈ O) : NonUnitalRealSubring where
  carrier := { x : ℝ | ∃ r : ℝ, r ∈ O ∧ x = u * r }
  zero_mem := ⟨0, O.zero_mem, (mul_zero u).symm⟩
  add_mem := fun ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩ =>
    ⟨r₁ + r₂, O.add_mem hr₁ hr₂, h₁.symm ▸ h₂.symm ▸ (mul_add u r₁ r₂).symm⟩
  neg_mem := fun ⟨r, hr, h⟩ => ⟨-r, O.neg_mem hr, h.symm ▸ (mul_neg u r).symm⟩
  mul_mem := fun ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩ =>
    ⟨u * (r₁ * r₂), O.mul_mem hu (O.mul_mem hr₁ hr₂),
      h₁.symm ▸ h₂.symm ▸ (mul_assoc u r₁ (u * r₂)).trans (congrArg (u * ·) (mul_left_comm r₁ u r₂))⟩

namespace Registry

/-- Theorem 1 (Cyclic-cokernel Weak GSC over all dense unital `R \ne \mathbb{Z}`, and Strong GSC
with `K`-similarity of nonsingular parts over every subfield `K \subseteq \mathbb{R}`):
every square matrix `B \in M_n(R)` whose nonzero spectrum `\Lambda` (`|\Lambda| \ge 1`) satisfies
Conditions (1)--(3) and whose Laurent cokernel `\operatorname{coker}_{R[t,t^{-1}]}(I - tB)` is
cyclic is `SE-R` (with isomorphic Laurent cokernel) to a primitive matrix `A` over `R_{\ge 0}`
with nonzero spectrum `\Lambda`; over every subfield `K \subseteq \mathbb{R}` (`K = R`), `B` is
also `SSE-K` to `A` and has nonsingular part `K`-similar to that of `A`. -/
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
  sorry

/-- Theorem 2 (Derogatory Generalized Spectral Theorem over every subfield `K \subseteq \mathbb{R}`):
every nonsingular matrix `B \in M_k(K)` (`k \ge 1`) whose spectrum `\Lambda` satisfies
Conditions (1)--(3) and whose non-constant reciprocal invariant factors `q_0 \mid \cdots \mid q_{s-1}`
have no positive real roots in `q_0, \dots, q_{s-2}` (i.e. every eigenvalue of geometric
multiplicity `\ge 2` is negative real or non-real complex) is `K`-similar to the nonsingular part
of a primitive matrix `A` over `K_{\ge 0}` (and `B` is `SE-K` and `SSE-K` to `A`). -/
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
  sorry

/-- Theorem 3 (Pre-peeled derogatory GSC over every subfield `K \subseteq \mathbb{R}`):
if `B \in M_n(K)` has nonsingular part `B_{\mathrm{ns}} \sim_K B_s^* \oplus B_1 \oplus \cdots \oplus B_r`
(`s = r + 1 \ge 1`) satisfying strict Perron Condition (1) with Perron root `\lambda_1` belonging
to cyclic nonsingular `B_s^*`, and there exist `\beta_1, \dots, \beta_r \in K_+ \cap (0, \lambda_1)`
such that each `B_i` is `K`-similar to the nonsingular part of `A_i|_{\ker_K(v_i^T)}` for an
irreducible `A_i` over `K_{\ge 0}` with Perron root `\beta_i` and left Perron eigenvector `v_i \in K_+^{n_i}`
while the pre-peeled power sums `s_m^* = \operatorname{tr}((B_s^*)^m) - \sum_i \beta_i^m` satisfy
Trace Condition (3), then `B_{\mathrm{ns}}` is `K`-similar to the nonsingular part of a primitive
matrix `A` over `K_{\ge 0}` (and `B` is `SE-K` and `SSE-K` to `A`). -/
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
  sorry

/-- Corollary 4.6 (Universal large-Perron derogatory theorem over every subfield `K \subseteq \mathbb{R}`,
including arbitrary repeated positive real eigenvalues and arbitrary Jordan block sizes):
if `B_{\mathrm{ns}} \sim_K (\lambda_1) \oplus B_1 \oplus \cdots \oplus B_s` with `\lambda_1 \in K_+`,
each `B_i` nonsingular and cyclic over `K`, and `\sum_{i=1}^s \beta_{\min}(B_i) < \lambda_1`,
then `B_{\mathrm{ns}}` is `K`-similar to the nonsingular part of a primitive matrix `A` over
`K_{\ge 0}` (and `B` is `SE-K` and `SSE-K` to `A`). -/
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
  sorry

/-- Theorem 4(2) (Principal scaled dense non-unital subrings `R = u \mathcal{O}`):
if `\mathcal{O} \subset \mathbb{R}` is a dense unital subring (`\mathcal{O} \ne \mathbb{Z}`) and
`u \in \mathcal{O}_+`, then a nonempty nonzero tuple `\Lambda` is the nonzero spectrum of a
primitive matrix over `(u\mathcal{O})_{\ge 0}` if and only if `\Lambda` satisfies Perron
Condition (1), graded coefficients `e_m(\Lambda) \in (u\mathcal{O})^m` (`1 \le m \le k`), and
Trace Condition (3). -/
theorem theorem_4_2_principal_scaled_nonunital (O : Subring ℝ) (hO : O ≠ ⊥)
    (u : ℝ) (hu : RPos O u)
    {k : ℕ} (Λ : Fin k → ℂ) (hk : 1 ≤ k) (h_nz : ∀ j : Fin k, Λ j ≠ 0) :
    (∃ (D : ℕ) (A : Matrix (Fin D) (Fin D) ℝ),
      MatrixOverNonUnitalNonneg (scaledSubring O u hu.1) A ∧
      IsPrimitive A ∧ HasNonzeroSpectrum A Λ) ↔
    (SatisfiesPerron Λ ∧ GradedCoeffs (scaledSubring O u hu.1) Λ ∧ SatisfiesTrace Λ) :=
  sorry

/-- Theorem 4(3a)--(3b) (Arbitrary dense non-unital subrings, including non-principal Dedekind ideals):
over any dense subring `R \subset \mathbb{R}`:
(a) if `q_\Lambda(t) = 1 - \sum_{m=1}^k c_m t^m` with `c_m \in R_+^m \cup \{0\}` and
`\gcd\{m : c_m > 0\} = 1`, then `\Lambda` is realized by a primitive matrix over `R_{\ge 0}`;
(b) (Direct `u`-Divisible Denominator Criterion) if `e_m(\Lambda) \in R^m` and there exist
`u \in R_+` and primitive `d_0(t) = \sum_{j=2}^D d_{0,j} t^j` (`D \ge 2`, `d_{0,D} > 0`,
`d_{0,j} \in u R_+^{j-1} \cup \{0\}`) whose unique simple minimum-modulus root `1/\mu > 0`
satisfies `q_\Lambda(1/\mu) < 0` and `q_\Lambda(t)/(1 - d_0(t)) = 1 - \sum_{n=1}^\infty \alpha_n t^n`
with `\alpha_n \ge 0`, then `\Lambda` is realized by a primitive matrix over `R_{\ge 0}`. -/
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
  sorry

end Registry

end BoyleHandelmanGSC
