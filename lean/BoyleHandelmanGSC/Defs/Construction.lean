/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

@[expose] public section

namespace BoyleHandelmanGSC

/-! ### Companion Paper 1 spectral helpers and construction definitions -/

/-- Dominant modulus `\lambda_1 = \max_j |\lambda_j|` of `\Lambda`. -/
noncomputable def perronRoot {k : ℕ} (Λ : Fin k → ℂ) : ℝ :=
  sSup (Set.range (fun j : Fin k => ‖Λ j‖))

/-- Secondary spectral radius `\rho = \max_{|\lambda_j| < \lambda_1} |\lambda_j|`. -/
noncomputable def secondaryRadius {k : ℕ} (Λ : Fin k → ℂ) : ℝ :=
  sSup { x : ℝ | ∃ j : Fin k, ‖Λ j‖ < perronRoot Λ ∧ x = ‖Λ j‖ }

/-- Positive-product additive subsemigroup `\mathcal{P}_m(R_+)`. -/
def posProdSemigroup (R : NonUnitalRealSubring) (m : ℕ) : Set ℝ :=
  { x : ℝ | ∃ (L : ℕ) (f : Fin L → Fin m → ℝ),
      1 ≤ L ∧ (∀ ℓ i, f ℓ i ∈ R.carrier ∧ 0 < f ℓ i) ∧
      x = ∑ ℓ : Fin L, ∏ i : Fin m, f ℓ i }

/-- Finite product of cycle polynomials `P(t) = \prod_{j=1}^R (1 - w_j t^{k_j})`. -/
noncomputable def cyclePoly {R : ℕ} (ks : Fin R → ℕ) (ws : Fin R → ℝ) : Polynomial ℝ :=
  ∏ j : Fin R, (1 - Polynomial.C (ws j) * Polynomial.X ^ (ks j))

/-- Power-sum trace `\operatorname{tr}_m(P) = \sum_{j : k_j \mid m} k_j w_j^{m / k_j}`. -/
def cyclePowerTrace {R : ℕ} (ks : Fin R → ℕ) (ws : Fin R → ℝ) (m : ℕ) : ℝ :=
  ∑ j : Fin R, if ks j ∣ m then (ks j : ℝ) * (ws j) ^ (m / ks j) else 0

/-- `N`-th truncated logarithm polynomial `H_N(u) = \sum_{m=1}^N u^m / m`. -/
noncomputable def harmonicPoly (N : ℕ) : Polynomial ℝ :=
  ∑ m ∈ Finset.Icc 1 N, Polynomial.C ((1 : ℝ) / (m : ℝ)) * Polynomial.X ^ m

/-- `N`-th harmonic number `H_N = \sum_{m=1}^N 1/m`. -/
noncomputable def harmonicNum (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ)

/-- Formal exponential power series `e^{H_N(u)} = \sum_{m=0}^\infty \gamma_m u^m`. -/
noncomputable def dickmanExpSeries (N : ℕ) : PowerSeries ℝ :=
  PowerSeries.subst (harmonicPoly N : PowerSeries ℝ) (PowerSeries.exp ℝ)

/-- Dickman--de Bruijn series coefficient `\gamma_m = [u^m] e^{H_N(u)}`. -/
noncomputable def dickmanGamma (N : ℕ) (m : ℕ) : ℝ :=
  PowerSeries.coeff m (dickmanExpSeries N)

/-- Formal power series `\Phi_N(u) = (1 - u) e^{H_N(u)}`. -/
noncomputable def dickmanPhi (N : ℕ) : PowerSeries ℝ :=
  (1 - PowerSeries.X) * dickmanExpSeries N

/-- Tail coefficient `\tilde{b}_m = -[u^m] \Phi_N(u)` for `m \ge N + 1` (and `0` otherwise). -/
noncomputable def dickmanB (N : ℕ) (m : ℕ) : ℝ :=
  if N + 1 ≤ m then -PowerSeries.coeff m (dickmanPhi N) else 0

/-- Uniform `O(1)` MVT constant `C_1 = 2 + 2 e^{3 + 2 e^2}` from companion Lemma 2.3(3). -/
noncomputable def dickmanC1 : ℝ :=
  2 + 2 * Real.exp (3 + 2 * Real.exp 2)

/-- Weighted `\ell^1(\theta^{-s})` norm `\|H\|_\theta = \sum_{s=0}^\infty |h_s| \theta^{-s}`. -/
noncomputable def weightedL1Norm (H : PowerSeries ℝ) (θ : ℝ) : ℝ :=
  ∑' s : ℕ, |PowerSeries.coeff s H| * θ⁻¹ ^ s

/-- Scale a formal power series `F(t)` to `F(c \cdot u)` by multiplying the `n`-th coefficient by `c^n`. -/
noncomputable def scaleSeries (c : ℝ) (F : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => PowerSeries.coeff n F * c ^ n

/-- The `(R + 2) \times (R + 2)` upper-bidiagonal polynomial matrix `I - B(t)` from companion Lemma 2.5. -/
noncomputable def bidiagIB {R : ℕ} (L : ℕ) (ks : Fin R → ℕ) (ws : Fin R → ℝ)
    (a : Polynomial ℝ) (vs : Fin R → Polynomial ℝ) (v0 d0 : Polynomial ℝ) :
    Matrix (Fin (R + 2)) (Fin (R + 2)) (Polynomial ℝ) :=
  fun i j =>
    if hi : i.val = 0 then
      if j.val = 0 then 1 - a
      else if j.val = 1 then -Polynomial.X ^ (L - 1)
      else 0
    else if hiR : i.val = R + 1 then
      if j.val = 0 then -(Polynomial.X * v0)
      else if j.val = R + 1 then 1 - d0
      else 0
    else
      let idx : Fin R := ⟨i.val - 1, Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero hi)
        (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hiR)⟩
      if j.val = 0 then -(Polynomial.X * vs idx)
      else if j.val = i.val then 1 - Polynomial.C (ws idx) * Polynomial.X ^ (ks idx)
      else if j.val = i.val + 1 then -Polynomial.X ^ (ks idx)
      else 0

/-- Polynomial matrix `B(t)` corresponding to `I - B(t)` (`bidiagIB = 1 - bidiagB`). -/
noncomputable def bidiagB {R : ℕ} (L : ℕ) (ks : Fin R → ℕ) (ws : Fin R → ℝ)
    (a : Polynomial ℝ) (vs : Fin R → Polynomial ℝ) (v0 d0 : Polynomial ℝ) :
    Matrix (Fin (R + 2)) (Fin (R + 2)) (Polynomial ℝ) :=
  1 - bidiagIB L ks ws a vs v0 d0

/-- Two `n \times n` polynomial matrices over `R[t]` are `GL_n(R[t])`-equivalent. -/
def IsGLEquiv (R : Subring ℝ) {n : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) (Polynomial R)) : Prop :=
  ∃ U V : Matrix (Fin n) (Fin n) (Polynomial R),
    IsUnit U.det ∧ IsUnit V.det ∧ U * M₁ * V = M₂

/-- Block direct sum `M \oplus I_m` on `Fin (a + m)`. -/
def padWithId {α : Type*} [Zero α] [One α] {a : ℕ} (m : ℕ)
    (M : Matrix (Fin a) (Fin a) α) : Matrix (Fin (a + m)) (Fin (a + m)) α :=
  fun i j =>
    if hi : i.val < a then
      if hj : j.val < a then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if i = j then 1 else 0

/-- Reciprocal characteristic matrix `I - t A` over `Polynomial ℝ`. -/
noncomputable def charMatRecip {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    Matrix (Fin D) (Fin D) (Polynomial ℝ) :=
  (1 : Matrix (Fin D) (Fin D) (Polynomial ℝ)) -
    (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C

/-- Submatrix obtained by deleting the bottom row (`R + 1`) and first column (`0`). -/
def deleteLastRowFirstCol {α : Type*} {R : ℕ}
    (M : Matrix (Fin (R + 2)) (Fin (R + 2)) α) :
    Matrix (Fin (R + 1)) (Fin (R + 1)) α :=
  fun i j => M i.castSucc j.succ

/-! ### Paper 2 concrete matrices, subrings, and certificate definitions -/

/-- `2 \times 2` quarter-turn rotation matrix `R_{\pi/2} = \bigl(\begin{smallmatrix} 0 & -1 \\ 1 & 0 \end{smallmatrix}\bigr)`. -/
def rotPiHalf {α : Type*} [Ring α] : Matrix (Fin 2) (Fin 2) α :=
  !![0, -1; 1, 0]

/-- `4 \times 4` doubled quarter-turn rotation `R_{\mathrm{rot}} = R_{\pi/2} \oplus R_{\pi/2}`. -/
def rotBlock4 {α : Type*} [Ring α] : Matrix (Fin 4) (Fin 4) α :=
  blockDiagMat (rfl : 2 + 2 = 4) (rotPiHalf (α := α)) (rotPiHalf (α := α))

/-- `5 \times 5` sharp-boundary complex derogatory matrix `\operatorname{diag}(\lambda_1, R_{\pi/2}, R_{\pi/2})`. -/
def sharpComplexMat {α : Type*} [Ring α] (lam₁ : α) : Matrix (Fin 5) (Fin 5) α :=
  blockDiagMat (rfl : 1 + 4 = 5) (fun _ _ => lam₁) (rotBlock4 (α := α))

/-- `5 \times 5` Laffey--Meehan trace-zero diagonal matrix `B_\gamma = \operatorname{diag}(3+\gamma, 3-\gamma, -2, -2, -2)`. -/
def laffeyMeehanMat {α : Type*} [Ring α] (γ : α) : Matrix (Fin 5) (Fin 5) α :=
  Matrix.diagonal ![3 + γ, 3 - γ, -2, -2, -2]

/-- Dense unital subring `\mathbb{Z}[1/2, \gamma] \subset \mathbb{R}` (Corollary 4.5). -/
noncomputable def zHalfGamma (γ : ℝ) : Subring ℝ :=
  Subring.closure {(1 / 2 : ℝ), γ}

/-- Subfield `\mathbb{Q}(\alpha) \subseteq \mathbb{R}` generated by a single real number `\alpha`. -/
noncomputable def ratAdjoin (α : ℝ) : Subfield ℝ :=
  Subfield.closure {α}

/-- Concrete non-unital dense subring `2\mathbb{Z}[\sqrt{2}] \subset \mathbb{R}` (Proposition 5.1(2)). -/
def twoZSqrt2Set : Set ℝ :=
  { x : ℝ | ∃ a b : ℤ, x = 2 * (a : ℝ) + 2 * (b : ℝ) * Real.sqrt 2 }

/-- Concrete non-unital subring structure on `2\mathbb{Z}[\sqrt{2}]`. -/
def twoZSqrt2Subring : NonUnitalRealSubring where
  carrier := twoZSqrt2Set
  zero_mem := ⟨0, 0, by norm_num⟩
  add_mem := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
  neg_mem := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩
  mul_mem := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨2 * a₁ * a₂ + 4 * b₁ * b₂, 2 * a₁ * b₂ + 2 * b₁ * a₂, ?_⟩
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    push_cast
    linear_combination (4 * (b₁ : ℝ) * (b₂ : ℝ)) * h2

/-- Ring of integers `\mathcal{O} = \mathbb{Z}[\sqrt{10}] \subset \mathbb{R}` (Example 5.3). -/
noncomputable def zSqrt10 : Subring ℝ :=
  Subring.closure {Real.sqrt 10}

/-- Non-principal Dedekind prime ideal `I = (2, \sqrt{10}) \trianglelefteq \mathbb{Z}[\sqrt{10}]`
represented as `\{2a + b\sqrt{10} : a, b \in \mathbb{Z}\}` (Example 5.3). -/
def dedekindIdealI : NonUnitalRealSubring where
  carrier := { x : ℝ | ∃ a b : ℤ, x = 2 * (a : ℝ) + (b : ℝ) * Real.sqrt 10 }
  zero_mem := ⟨0, 0, by norm_num⟩
  add_mem := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
  neg_mem := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩
  mul_mem := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨2 * a₁ * a₂ + 5 * b₁ * b₂, 2 * a₁ * b₂ + 2 * b₁ * a₂, ?_⟩
    have h10 : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
    push_cast
    linear_combination ((b₁ : ℝ) * (b₂ : ℝ)) * h10

/-- Discrete nonzero subring predicate on `NonUnitalRealSubring`. -/
def IsDiscreteNonUnitalSubring (R : NonUnitalRealSubring) : Prop :=
  (∃ x : ℝ, x ∈ R.carrier ∧ x ≠ 0) ∧
  ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, x ∈ R.carrier → x ≠ 0 → ε ≤ |x|

/-- Scaled integer subring `c\mathbb{Z}` (`c \in \mathbb{Z}_{\ge 1}`) as a `NonUnitalRealSubring`. -/
def intMultipleSubring (c : ℕ) : NonUnitalRealSubring where
  carrier := { x : ℝ | ∃ m : ℤ, x = (c : ℝ) * (m : ℝ) }
  zero_mem := ⟨0, by norm_num⟩
  add_mem := by
    rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
    exact ⟨m₁ + m₂, by push_cast; ring⟩
  neg_mem := by
    rintro _ ⟨m, rfl⟩
    exact ⟨-m, by push_cast; ring⟩
  mul_mem := by
    rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
    exact ⟨(c : ℤ) * m₁ * m₂, by push_cast; ring⟩

/-- Scaled M\"obius net trace `\nu_n(\Lambda/c) = \sum_{d \mid n} \mu(n/d) s_d(\Lambda) / c^d` (Theorem 4(1)). -/
noncomputable def scaledMobiusNetTrace {k : ℕ} (Λ : Fin k → ℂ) (c : ℕ) (n : ℕ) : ℂ :=
  ∑ d ∈ Nat.divisors n,
    ((ArithmeticFunction.moebius (n / d) : ℤ) : ℂ) * (powerTrace Λ d / ((c : ℂ) ^ d))

/-- Uncovered frontier prototype `B^{(1)} = \operatorname{diag}(5/2, 1, 1, 2 R_{\pi/2})` over `\mathbb{R}` (Remark 4.8(i)). -/
noncomputable def frontierB1 : Matrix (Fin 5) (Fin 5) ℝ :=
  blockDiagMat (rfl : 3 + 2 = 5)
    (Matrix.diagonal ![(5 / 2 : ℝ), 1, 1])
    ((2 : ℝ) • rotPiHalf)

/-- Uncovered frontier prototype `B^{(2)} = \operatorname{diag}(6, 1, 1) \oplus \bigl(\begin{smallmatrix} -4 & 2 \\ 1 & -4 \end{smallmatrix}\bigr)` over `\mathbb{Q}` (Remark 4.8(ii)). -/
def frontierB2 : Matrix (Fin 5) (Fin 5) ℚ :=
  blockDiagMat (rfl : 3 + 2 = 5)
    (Matrix.diagonal ![(6 : ℚ), 1, 1])
    !![(-4 : ℚ), 2; 1, -4]

/-- Scaled subring `2\mathbb{Z}[\sqrt{10}]` as a `NonUnitalRealSubring` (Example 5.3(2)). -/
noncomputable def twoZSqrt10Subring : NonUnitalRealSubring :=
  scaledSubring zSqrt10 2 (by
    have h2 : (2 : ℝ) = 1 + 1 := by norm_num
    rw [h2]; exact zSqrt10.add_mem zSqrt10.one_mem zSqrt10.one_mem)

/-- The `(R + r_{\mathrm{derog}} + 2) \times (R + r_{\mathrm{derog}} + 2)` polynomial matrix
`I - \widetilde{\mathcal{B}}(t)` from Section 3 (eq. (3.1)), where `s = r_{\mathrm{derog}} + 1`. -/
noncomputable def derogIB {K : Subfield ℝ} {R r_derog : ℕ}
    (L : ℕ) (ks : Fin R → ℕ) (ws : Fin R → K)
    (a : Polynomial K) (vs : Fin R → Polynomial K) (d0 : Polynomial K)
    (vstar : Fin (r_derog + 1) → Polynomial K)
    (Us Ds : Fin r_derog → Polynomial K) :
    Matrix (Fin (R + r_derog + 2)) (Fin (R + r_derog + 2)) (Polynomial K) :=
  fun i j =>
    if hi0 : i.val = 0 then
      if j.val = 0 then 1 - a
      else if j.val = 1 then -Polynomial.X ^ (L - 1)
      else 0
    else if hiR : i.val ≤ R then
      let idx : Fin R := ⟨i.val - 1, Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero hi0) (Nat.lt_succ_of_le hiR)⟩
      if j.val = 0 then -(Polynomial.X * vs idx)
      else if j.val = i.val then 1 - Polynomial.C (ws idx) * Polynomial.X ^ (ks idx)
      else if j.val = i.val + 1 then -Polynomial.X ^ (ks idx)
      else 0
    else if i.val = R + 1 then
      if j.val = 0 then -(Polynomial.X * vstar 0)
      else if j.val = R + 1 then 1 - d0
      else if j.val = R + 2 then
        if h0 : 0 < r_derog then -(Us ⟨0, h0⟩) else 0
      else 0
    else
      if hd : i.val - (R + 2) < r_derog then
        let didx : Fin r_derog := ⟨i.val - (R + 2), hd⟩
        if j.val = 0 then -(Polynomial.X * vstar didx.succ)
        else if j.val = i.val then 1 - Ds didx
        else if j.val = i.val + 1 then
          if hnext : didx.val + 1 < r_derog then -(Us ⟨didx.val + 1, hnext⟩) else 0
        else 0
      else 0

/-- Number of nonzero entries (`nnz`) of a real matrix `A`. -/
noncomputable def matrixNnz {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) : ℕ :=
  letI := Classical.decPred (fun p : Fin D × Fin D => A p.1 p.2 ≠ 0)
  (Finset.univ.filter (fun p : Fin D × Fin D => A p.1 p.2 ≠ 0)).card

/-- Exact primitivity exponent `k_0`. -/
def HasExactPrimitivityExp {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (k₀ : ℕ) : Prop :=
  1 ≤ k₀ ∧
  (∀ i j : Fin D, 0 < (A ^ k₀) i j) ∧
  (2 ≤ k₀ → ∃ i j : Fin D, (A ^ (k₀ - 1)) i j = 0)

end BoyleHandelmanGSC
