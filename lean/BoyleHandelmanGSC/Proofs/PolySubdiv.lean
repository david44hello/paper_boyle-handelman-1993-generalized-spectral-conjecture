/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
public import BoyleHandelmanGSC.Defs.Construction
public import BoyleHandelmanGSC.Companion.Subdivision
public import BoyleHandelmanGSC.Proofs.DerogatorySNF
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace BoyleHandelmanGSC.Proofs

open BoyleHandelmanGSC

/-!
# General Polynomial-Matrix Path Subdivision (`PolySubdiv`)

Subdivides ANY `m × m` nonnegative polynomial matrix `B(t)` over `K[t]` with `B(0) = 0` into a
scalar nonnegative matrix `A` over `K` via the nilpotent block-Schur-complement identity:
`(I - t A_AA)⁻¹ = ∑_{r=0}^{D_max - 1} (t A_AA)^r`, proving:
1. `IsMatGLEquiv (1 - X • A.map C) (blockDiagMat (m + aux = D) (1 - B) 1)` over `Polynomial K`;
2. Exact positive-weight walks between base and auxiliary vertices (feeding `Companion.isPrimitive_of_hub`).
-/

private lemma matrix_pow_entry_pos_of_step {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hnn : ∀ x y, 0 ≤ A x y)
    {k : ℕ} {x y z : V} (h1 : 0 < (A ^ k) x y) (h2 : 0 < A y z) :
    0 < (A ^ (k + 1)) x z := by
  have hpow_nn : ∀ (n : ℕ) (a b : V), 0 ≤ (A ^ n) a b :=
    fun n => Companion.subdiv_matrix_pow_nonneg A hnn n
  rw [pow_succ, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos h1 h2)
    (Finset.single_le_sum (fun u _ => mul_nonneg (hpow_nn k x u) (hnn u z)) (Finset.mem_univ y))

/-- General path subdivision of any `m × m` nonnegative polynomial matrix `B` over `K[t]`
with `B(0) = 0`: produces a scalar matrix `A : Matrix (Fin D) (Fin D) K` (`D = m + aux`)
that is entrywise nonnegative, `GL_D(K[t])`-equivalent (as `I - tA`) to `(I - B) ⊕ I_aux`,
and realizes every positive monomial `(B i j).coeff d > 0` (`d ≥ 1`) as a positive-weight
walk of length `d` in `A`, with every auxiliary vertex connected from and to base vertices. -/
theorem subdiv_poly_matrix {K : Subfield ℝ} {m : ℕ}
    (B : Matrix (Fin m) (Fin m) (Polynomial K))
    (hB0 : ∀ i j : Fin m, (B i j).coeff 0 = 0)
    (hB_nn : ∀ i j : Fin m, ∀ n : ℕ, 0 ≤ (((B i j).coeff n : K) : ℝ)) :
    ∃ (aux : ℕ) (A : Matrix (Fin (m + aux)) (Fin (m + aux)) K),
      (∀ a b : Fin (m + aux), 0 ≤ ((A a b : K) : ℝ)) ∧
      IsMatGLEquiv
        ((1 : Matrix (Fin (m + aux)) (Fin (m + aux)) (Polynomial K)) -
          (Polynomial.X : Polynomial K) • A.map Polynomial.C)
        (blockDiagMat (rfl : m + aux = m + aux)
          ((1 : Matrix (Fin m) (Fin m) (Polynomial K)) - B)
          (1 : Matrix (Fin aux) (Fin aux) (Polynomial K))) ∧
      (∀ (i j : Fin m) (d : ℕ), 1 ≤ d → 0 < (((B i j).coeff d : K) : ℝ) →
        0 < ((A.map (algebraMap K ℝ)) ^ d) (Fin.castAdd aux i) (Fin.castAdd aux j)) ∧
      (∀ w : Fin (m + aux),
        (∃ (i : Fin m) (k : ℕ), 0 < ((A.map (algebraMap K ℝ)) ^ k) (Fin.castAdd aux i) w) ∧
        (∃ (j : Fin m) (k : ℕ), 0 < ((A.map (algebraMap K ℝ)) ^ k) w (Fin.castAdd aux j))) := by
  classical
  let D_max : ℕ := max 2 (Finset.univ.sup (fun p : Fin m × Fin m => (B p.1 p.2).natDegree))
  have hD_ge : ∀ i j : Fin m, (B i j).natDegree ≤ D_max := fun i j =>
    le_trans (Finset.le_sup (f := fun p : Fin m × Fin m => (B p.1 p.2).natDegree) (Finset.mem_univ (i, j)))
      (le_max_right _ _)
  -- Active multi-step edges (i, j, d) with 2 ≤ d ≤ D_max and coeff d ≠ 0
  let Edge := { e : Fin m × Fin m × Fin (D_max + 1) // 2 ≤ e.2.2.val ∧ (B e.1 e.2.1).coeff e.2.2.val ≠ 0 }
  let AuxV := Σ e : Edge, Fin (e.1.2.2.val - 1)
  let aux : ℕ := Fintype.card AuxV
  let eAux : AuxV ≃ Fin aux := Fintype.equivFin AuxV
  let eTot : Fin m ⊕ AuxV ≃ Fin (m + aux) :=
    (Equiv.sumCongr (Equiv.refl (Fin m)) eAux).trans finSumFinEquiv
  -- Define the four blocks of A on Fin m ⊕ AuxV
  let A_BB : Matrix (Fin m) (Fin m) K := fun i j => (B i j).coeff 1
  let A_BA : Matrix (Fin m) AuxV K := fun i w =>
    if w.1.1.1 = i ∧ w.2.val = 0 then (B w.1.1.1 w.1.1.2.1).coeff w.1.1.2.2.val else 0
  let A_AB : Matrix AuxV (Fin m) K := fun w j =>
    if w.1.1.2.1 = j ∧ w.2.val + 2 = w.1.1.2.2.val then 1 else 0
  let A_AA : Matrix AuxV AuxV K := fun w₁ w₂ =>
    if w₁.1 = w₂.1 ∧ w₁.2.val + 1 = w₂.2.val then 1 else 0
  let A_blk : Matrix (Fin m ⊕ AuxV) (Fin m ⊕ AuxV) K := Matrix.fromBlocks A_BB A_BA A_AB A_AA
  let A : Matrix (Fin (m + aux)) (Fin (m + aux)) K := A_blk.reindex eTot eTot
  -- 1. Entrywise nonnegativity of A_blk (hence A)
  have hA_blk_nn : ∀ x y : Fin m ⊕ AuxV, 0 ≤ ((A_blk x y : K) : ℝ) := by
    rintro (i | w₁) (j | w₂)
    · exact hB_nn i j 1
    · change 0 ≤ ((A_BA i w₂ : K) : ℝ)
      dsimp only [A_BA]
      split_ifs
      · exact hB_nn _ _ _
      · simp
    · change 0 ≤ ((A_AB w₁ j : K) : ℝ)
      dsimp only [A_AB]
      split_ifs <;> simp
    · change 0 ≤ ((A_AA w₁ w₂ : K) : ℝ)
      dsimp only [A_AA]
      split_ifs <;> simp
  have hA_nn : ∀ a b : Fin (m + aux), 0 ≤ ((A a b : K) : ℝ) := fun a b =>
    hA_blk_nn (eTot.symm a) (eTot.symm b)
  -- 2. Exact power formula for A_AA: (A_AA ^ r) w₁ w₂ = 1 iff same edge & w₁.2 + r = w₂.2!
  have hAAA_pow : ∀ (r : ℕ) (w₁ w₂ : AuxV),
      (A_AA ^ r) w₁ w₂ = if w₁.1 = w₂.1 ∧ w₁.2.val + r = w₂.2.val then 1 else 0 := by
    intro r
    induction r with
    | zero =>
      intro w₁ w₂
      rw [pow_zero, Matrix.one_apply]
      by_cases h : w₁ = w₂
      · subst h; simp
      · have hnot : ¬ (w₁.1 = w₂.1 ∧ w₁.2.val + 0 = w₂.2.val) := by
          rintro ⟨he, hv⟩
          apply h
          rcases w₁ with ⟨e₁, k₁⟩; rcases w₂ with ⟨e₂, k₂⟩
          dsimp at he hv; subst he
          exact congrArg (Sigma.mk e₁) (Fin.ext (by omega))
        simp only [h, hnot, ↓reduceIte]
    | succ r ihr =>
      intro w₁ w₂
      rw [pow_succ, Matrix.mul_apply]
      by_cases hcond : w₁.1 = w₂.1 ∧ w₁.2.val + (r + 1) = w₂.2.val
      · rcases hcond with ⟨he, hv⟩
        have hk_lt : w₁.2.val + r < w₁.1.1.2.2.val - 1 := by
          have h1 : w₂.2.val < w₂.1.1.2.2.val - 1 := w₂.2.isLt
          have h2 : w₁.1.1.2.2.val = w₂.1.1.2.2.val := congrArg (fun e : Edge => e.1.2.2.val) he
          omega
        let mid : AuxV := ⟨w₁.1, ⟨w₁.2.val + r, hk_lt⟩⟩
        rw [Finset.sum_eq_single mid]
        · rw [ihr w₁ mid]
          have hv' : w₁.2.val + r + 1 = w₂.2.val := by omega
          simp [mid, A_AA, he, hv, hv']
        · intro u _ hum
          rw [ihr w₁ u]
          by_cases hu : w₁.1 = u.1 ∧ w₁.2.val + r = u.2.val
          · exfalso; apply hum
            rcases u with ⟨eu, ku⟩; dsimp [mid] at hu ⊢
            rcases hu with ⟨heu, hku⟩; subst heu
            exact congrArg (Sigma.mk w₁.1) (Fin.ext hku.symm)
          · simp [hu]
        · intro h; exact absurd (Finset.mem_univ mid) h
      · simp only [hcond, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro u _
        rw [ihr w₁ u]
        by_cases hu : w₁.1 = u.1 ∧ w₁.2.val + r = u.2.val
        · have hnot2 : ¬ (u.1 = w₂.1 ∧ u.2.val + 1 = w₂.2.val) := by
            rintro ⟨he2, hv2⟩; exact hcond ⟨hu.1.trans he2, by omega⟩
          simp [hu, A_AA, hnot2]
        · simp [hu]
  have hAAA_nilp : A_AA ^ D_max = 0 := by
    ext w₁ w₂
    rw [hAAA_pow D_max w₁ w₂, Matrix.zero_apply]
    have hnot : ¬ (w₁.1 = w₂.1 ∧ w₁.2.val + D_max = w₂.2.val) := by
      rintro ⟨_, hv⟩
      have h1 : w₂.2.val < w₂.1.1.2.2.val - 1 := w₂.2.isLt
      have h2 : w₂.1.1.2.2.val ≤ D_max := Nat.lt_succ_iff.mp w₂.1.1.2.2.isLt
      omega
    simp [hnot]
  -- 3. Polynomial inverse M_inv = ∑_{r < D_max} X^r • (A_AA^r).map C of (1 - X • A_AA.map C)
  let Xmat : Matrix AuxV AuxV (Polynomial K) := (Polynomial.X : Polynomial K) • A_AA.map Polynomial.C
  have hXmat_pow : ∀ r : ℕ, Xmat ^ r = (Polynomial.X : Polynomial K) ^ r • (A_AA ^ r).map Polynomial.C := by
    intro r
    induction r with
    | zero =>
      simp only [pow_zero, one_smul]
      ext a b; simp [Matrix.one_apply, apply_ite]
    | succ r ihr =>
      rw [pow_succ, ihr]
      dsimp only [Xmat]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ, ← Matrix.map_mul, ← pow_succ]
  let M_inv : Matrix AuxV AuxV (Polynomial K) := ∑ r ∈ Finset.range D_max, Xmat ^ r
  have hMinv_left : (1 - Xmat) * M_inv = 1 := by
    dsimp only [M_inv]
    rw [sub_mul, one_mul, Finset.mul_sum]
    have hshift : ∑ r ∈ Finset.range D_max, Xmat * Xmat ^ r = ∑ r ∈ Finset.range D_max, Xmat ^ (r + 1) :=
      Finset.sum_congr rfl fun r _ => (pow_succ' Xmat r).symm
    rw [hshift]
    have htele := Finset.sum_range_sub' (fun r => Xmat ^ r) D_max
    -- htele : ∑ r ∈ range D_max, (Xmat ^ r - Xmat ^ (r + 1)) = Xmat ^ 0 - Xmat ^ D_max
    rw [← Finset.sum_sub_distrib, htele, pow_zero, hXmat_pow D_max, hAAA_nilp]
    simp only [Matrix.map_zero, map_zero, smul_zero, sub_zero]
  have hMinv_right : M_inv * (1 - Xmat) = 1 := by
    dsimp only [M_inv]
    rw [mul_sub, mul_one, Finset.sum_mul]
    have hshift : ∑ r ∈ Finset.range D_max, Xmat ^ r * Xmat = ∑ r ∈ Finset.range D_max, Xmat ^ (r + 1) :=
      Finset.sum_congr rfl fun r _ => (pow_succ Xmat r).symm
    rw [hshift, ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun r => Xmat ^ r) D_max,
      pow_zero, hXmat_pow D_max, hAAA_nilp]
    simp only [Matrix.map_zero, map_zero, smul_zero, sub_zero]
  -- 4. Schur complement identity: X • A_BB.map C + X^2 • (A_BA.map C * M_inv * A_AB.map C) = B!
  have hwalk_coeff : ∀ (r : ℕ) (i j : Fin m), r < D_max →
      (A_BA * A_AA ^ r * A_AB) i j = if r + 2 ≤ D_max then (B i j).coeff (r + 2) else 0 := by
    intro r i j _
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, hAAA_pow r]
    by_cases hr2 : r + 2 ≤ D_max
    · simp only [hr2, ↓reduceIte]
      by_cases hnz : (B i j).coeff (r + 2) = 0
      · rw [hnz]
        apply Finset.sum_eq_zero; intro w₂ _
        by_cases hAB : w₂.1.1.2.1 = j ∧ w₂.2.val + 2 = w₂.1.1.2.2.val
        · apply mul_eq_zero_of_left
          apply Finset.sum_eq_zero; intro w₁ _
          by_cases hBA : w₁.1.1.1 = i ∧ w₁.2.val = 0
          · by_cases hAA : w₁.1 = w₂.1 ∧ w₁.2.val + r = w₂.2.val
            · exfalso
              have hne := w₁.1.2.2
              have hi : w₁.1.1.1 = i := hBA.1
              have hj : w₁.1.1.2.1 = j := by rw [hAA.1]; exact hAB.1
              have hd : w₁.1.1.2.2.val = r + 2 := by rw [hAA.1]; omega
              rw [hi, hj, hd] at hne
              exact hne hnz
            · rw [ite_eq_right hAA, mul_zero]
          · simp [A_BA, hBA]
        · simp [A_AB, hAB]
      · -- Active edge e₀ = ⟨(i, j, ⟨r+2, _⟩), _⟩ gives the unique nonzero term w₁ = (e₀, 0), w₂ = (e₀, r)!
        let e₀ : Edge := ⟨(i, j, ⟨r + 2, by omega⟩), ⟨by dsimp; omega, hnz⟩⟩
        let w₁₀ : AuxV := ⟨e₀, ⟨0, by dsimp [e₀]; omega⟩⟩
        let w₂₀ : AuxV := ⟨e₀, ⟨r, by dsimp [e₀]; omega⟩⟩
        rw [Finset.sum_eq_single w₂₀]
        · rw [Finset.sum_eq_single w₁₀]
          · simp [w₁₀, w₂₀, e₀, A_BA, A_AB]
          · intro w₁ _ hw1
            dsimp only [A_BA]
            by_cases h1 : w₁.1.1.1 = i ∧ w₁.2.val = 0
            · by_cases h2 : w₁.1 = w₂₀.1 ∧ w₁.2.val + r = w₂₀.2.val
              · exfalso; apply hw1
                rcases w₁ with ⟨e₁, k₁⟩; dsimp [w₁₀, w₂₀] at h1 h2 ⊢
                rcases h2 with ⟨he, _⟩; subst he
                exact congrArg (Sigma.mk e₀) (Fin.ext h1.2)
              · rw [ite_eq_right h2, mul_zero]
            · simp [h1]
          · intro h; exact absurd (Finset.mem_univ w₁₀) h
        · intro w₂ _ hw2
          by_cases hAB : w₂.1.1.2.1 = j ∧ w₂.2.val + 2 = w₂.1.1.2.2.val
          · apply mul_eq_zero_of_left
            apply Finset.sum_eq_zero; intro w₁ _
            by_cases hBA : w₁.1.1.1 = i ∧ w₁.2.val = 0
            · by_cases hAA : w₁.1 = w₂.1 ∧ w₁.2.val + r = w₂.2.val
              · exfalso; apply hw2
                have hd : w₂.1.1.2.2.val = r + 2 := by omega
                have hk2 : w₂.2.val = r := by omega
                have heq_e : w₂.1 = e₀ := Subtype.ext (Prod.ext (by rw [← hAA.1]; exact hBA.1)
                  (Prod.ext hAB.1 (Fin.ext hd)))
                rcases w₂ with ⟨e₂, k₂⟩; dsimp [w₂₀] at heq_e hk2 ⊢
                subst heq_e
                exact congrArg (Sigma.mk e₀) (Fin.ext hk2)
              · rw [ite_eq_right hAA, mul_zero]
            · simp [A_BA, hBA]
          · simp [A_AB, hAB]
        · intro h; exact absurd (Finset.mem_univ w₂₀) h
    · simp only [hr2, ↓reduceIte]
      apply Finset.sum_eq_zero; intro w₂ _
      by_cases hAB : w₂.1.1.2.1 = j ∧ w₂.2.val + 2 = w₂.1.1.2.2.val
      · apply mul_eq_zero_of_left
        apply Finset.sum_eq_zero; intro w₁ _
        by_cases hAA : w₁.1 = w₂.1 ∧ w₁.2.val + r = w₂.2.val
        · exfalso
          have h1 : w₂.1.1.2.2.val ≤ D_max := Nat.lt_succ_iff.mp w₂.1.1.2.2.isLt
          omega
        · simp [hAA]
      · simp [A_AB, hAB]
  have hschur : (Polynomial.X : Polynomial K) • A_BB.map Polynomial.C +
      (Polynomial.X : Polynomial K) ^ 2 • (A_BA.map Polynomial.C * M_inv * A_AB.map Polynomial.C) = B := by
    funext i j
    -- Expand M_inv = ∑_{r < D_max} X^r • (A_AA^r).map C
    have hM_expand : (A_BA.map Polynomial.C * M_inv * A_AB.map Polynomial.C) i j =
        ∑ r ∈ Finset.range D_max, Polynomial.C ((A_BA * A_AA ^ r * A_AB) i j) * Polynomial.X ^ r := by
      dsimp only [M_inv]
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hXmat_pow r, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
        ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply, mul_comm]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, hM_expand]
    ext d
    rw [Polynomial.coeff_add]
    cases d with
    | zero =>
      simp [A_BB, hB0 i j]
    | succ d' =>
      cases d' with
      | zero =>
        simp [A_BB, Polynomial.coeff_X_pow_mul']
      | succ r =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul']
        have hge2 : 2 ≤ r + 2 := by omega
        simp only [hge2, ↓reduceIte, Polynomial.coeff_C, Nat.succ_ne_zero,
          zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hrD : r < D_max
        · rw [Finset.sum_eq_single r]
          · simp only [hwalk_coeff r i j hrD]
            by_cases hr2 : r + 2 ≤ D_max
            · simp [hr2]
            · simp only [hr2, ↓reduceIte, zero_mul]
              symm; exact congrArg Subtype.val (Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hD_ge i j; omega : (B i j).natDegree < r + 2))
          · intro b _ hbr; simp [Ne.symm hbr]
          · intro hnot; exact absurd (Finset.mem_range.mpr hrD) hnot
        · rw [Finset.sum_eq_zero]
          · symm; exact congrArg Subtype.val (Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hD_ge i j; omega : (B i j).natDegree < r + 2))
          · intro b hb; rw [Finset.mem_range] at hb; simp [show r ≠ b by omega]
  -- 5. Block-Schur-complement GL(K[t]) equivalence:
  let U_blk : Matrix (Fin m ⊕ AuxV) (Fin m ⊕ AuxV) (Polynomial K) :=
    Matrix.fromBlocks 1 ((Polynomial.X : Polynomial K) • A_BA.map Polynomial.C * M_inv) 0 1
  let V_blk : Matrix (Fin m ⊕ AuxV) (Fin m ⊕ AuxV) (Polynomial K) :=
    Matrix.fromBlocks 1 0 ((Polynomial.X : Polynomial K) • M_inv * A_AB.map Polynomial.C) M_inv
  have hU_det : IsUnit U_blk.det := by
    dsimp only [U_blk]; rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]; exact isUnit_one
  have hV_det : IsUnit V_blk.det := by
    dsimp only [V_blk]; rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    have h1 : M_inv.det * (1 - Xmat).det = 1 := by rw [← Matrix.det_mul, hMinv_right, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨_, h1⟩
  have hblk_eq : U_blk * ((1 : Matrix (Fin m ⊕ AuxV) (Fin m ⊕ AuxV) (Polynomial K)) -
        (Polynomial.X : Polynomial K) • A_blk.map Polynomial.C) * V_blk =
      Matrix.fromBlocks ((1 : Matrix (Fin m) (Fin m) (Polynomial K)) - B) 0 0 1 := by
    have h1mXA : (1 : Matrix (Fin m ⊕ AuxV) (Fin m ⊕ AuxV) (Polynomial K)) -
          (Polynomial.X : Polynomial K) • A_blk.map Polynomial.C =
        Matrix.fromBlocks
          (1 - (Polynomial.X : Polynomial K) • A_BB.map Polynomial.C)
          (-((Polynomial.X : Polynomial K) • A_BA.map Polynomial.C))
          (-((Polynomial.X : Polynomial K) • A_AB.map Polynomial.C))
          (1 - Xmat) := by
      ext (i | w₁) (j | w₂) <;> simp [A_blk, Xmat, Matrix.one_apply]
    rw [h1mXA]
    dsimp only [U_blk, V_blk]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1
    · -- Top-left block = 1 - B!
      simp only [Matrix.one_mul, Matrix.mul_one]
      have h1 : (1 - (Polynomial.X : Polynomial K) • A_BB.map Polynomial.C +
          ((Polynomial.X : Polynomial K) • A_BA.map Polynomial.C * M_inv) *
            (-((Polynomial.X : Polynomial K) • A_AB.map Polynomial.C))) +
          (-((Polynomial.X : Polynomial K) • A_BA.map Polynomial.C) +
            ((Polynomial.X : Polynomial K) • A_BA.map Polynomial.C * M_inv) * (1 - Xmat)) *
            ((Polynomial.X : Polynomial K) • M_inv * A_AB.map Polynomial.C) =
          1 - ((Polynomial.X : Polynomial K) • A_BB.map Polynomial.C +
            (Polynomial.X : Polynomial K) ^ 2 • (A_BA.map Polynomial.C * M_inv * A_AB.map Polynomial.C)) := by
        rw [Matrix.mul_assoc ((Polynomial.X : Polynomial K) • A_BA.map Polynomial.C) M_inv (1 - Xmat),
          hMinv_right, Matrix.mul_one, neg_add_cancel, Matrix.zero_mul, add_zero,
          Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq]
        simp only [Matrix.mul_assoc, sub_eq_add_neg, neg_add, add_assoc]
      rw [h1, hschur]
    · -- Top-right block = 0!
      simp only [Matrix.one_mul, Matrix.mul_zero, zero_add]
      rw [Matrix.mul_assoc ((Polynomial.X : Polynomial K) • A_BA.map Polynomial.C) M_inv (1 - Xmat),
        hMinv_right, Matrix.mul_one, neg_add_cancel, Matrix.zero_mul]
    · -- Bottom-left block = 0!
      simp only [Matrix.zero_mul, zero_add, Matrix.one_mul, Matrix.mul_one]
      rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc (1 - Xmat) M_inv, hMinv_left,
        Matrix.one_mul, neg_add_cancel]
    · -- Bottom-right block = 1!
      simp only [Matrix.zero_mul, zero_add, Matrix.one_mul, Matrix.mul_zero, hMinv_left]
  -- Reindex U_blk, V_blk to Fin (m + aux)
  have hGL : IsMatGLEquiv
      ((1 : Matrix (Fin (m + aux)) (Fin (m + aux)) (Polynomial K)) -
        (Polynomial.X : Polynomial K) • A.map Polynomial.C)
      (blockDiagMat (rfl : m + aux = m + aux)
        ((1 : Matrix (Fin m) (Fin m) (Polynomial K)) - B)
        (1 : Matrix (Fin aux) (Fin aux) (Polynomial K))) := by
    refine ⟨U_blk.reindex eTot eTot, V_blk.reindex eTot eTot, ?_, ?_, ?_⟩
    · rw [Matrix.det_reindex_self]; exact hU_det
    · rw [Matrix.det_reindex_self]; exact hV_det
    · have hA_re : (1 : Matrix (Fin (m + aux)) (Fin (m + aux)) (Polynomial K)) -
            (Polynomial.X : Polynomial K) • A.map Polynomial.C =
          ((1 : Matrix (Fin m ⊕ AuxV) (Fin m ⊕ AuxV) (Polynomial K)) -
            (Polynomial.X : Polynomial K) • A_blk.map Polynomial.C).reindex eTot eTot := by
        ext a b; simp [A, Matrix.reindex_apply, Matrix.one_apply]
      rw [hA_re]
      have hmul : U_blk.reindex eTot eTot *
          ((1 - (Polynomial.X : Polynomial K) • A_blk.map Polynomial.C).reindex eTot eTot) *
          V_blk.reindex eTot eTot =
          (U_blk * (1 - (Polynomial.X : Polynomial K) • A_blk.map Polynomial.C) * V_blk).reindex eTot eTot := by
        simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
      rw [hmul, hblk_eq]
      funext a b
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, blockDiagMat]
      have he_inl : ∀ i : Fin m, eTot (Sum.inl i) = Fin.castAdd aux i := fun i =>
        Fin.ext (by dsimp [eTot]; simp [finSumFinEquiv_apply_left])
      have he_inr : ∀ w : AuxV, eTot (Sum.inr w) = Fin.natAdd m (eAux w) := fun w =>
        Fin.ext (by dsimp [eTot]; simp [finSumFinEquiv_apply_right])
      have hsymm_lt : ∀ (x : Fin (m + aux)) (hx : x.val < m), eTot.symm x = Sum.inl ⟨x.val, hx⟩ := by
        intro x hx; apply eTot.injective; rw [Equiv.apply_symm_apply, he_inl]; exact Fin.ext rfl
      have hsymm_ge : ∀ (x : Fin (m + aux)) (hx : ¬ (x.val < m)),
          eTot.symm x = Sum.inr (eAux.symm ⟨x.val - m, by omega⟩) := by
        intro x hx; apply eTot.injective; rw [Equiv.apply_symm_apply, he_inr, Equiv.apply_symm_apply]
        exact Fin.ext (by simp; omega)
      by_cases ha : a.val < m <;> by_cases hb : b.val < m
      · simp [ha, hb, hsymm_lt a ha, hsymm_lt b hb]
      · simp [ha, hb, hsymm_lt a ha, hsymm_ge b hb]
      · simp [ha, hb, hsymm_ge a ha, hsymm_lt b hb]
      · have ha' : a.val - m < aux := by omega
        have hb' : b.val - m < aux := by omega
        simp [ha, hb, ha', hb', hsymm_ge a ha, hsymm_ge b hb, Matrix.one_apply]
  -- 6. Positive walks on A_R := A.map (algebraMap K ℝ) via A_blkR := A_blk.map (algebraMap K ℝ)!
  let A_blkR : Matrix (Fin m ⊕ AuxV) (Fin m ⊕ AuxV) ℝ := A_blk.map (algebraMap K ℝ)
  have hpow_re : ∀ (k : ℕ) (x y : Fin m ⊕ AuxV),
      ((A.map (algebraMap K ℝ)) ^ k) (eTot x) (eTot y) = (A_blkR ^ k) x y := by
    intro k
    have hmap : A.map (algebraMap K ℝ) = A_blkR.reindex eTot eTot := by
      ext a b; rfl
    have hpow_eq : (A_blkR.reindex eTot eTot) ^ k = (A_blkR ^ k).reindex eTot eTot := by
      induction k with
      | zero => ext a b; simp [Matrix.reindex_apply, Matrix.one_apply]
      | succ k ihk =>
        rw [pow_succ, ihk, pow_succ]
        simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    intro x y
    rw [hmap, hpow_eq, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have he_base : ∀ i : Fin m, eTot (Sum.inl i) = Fin.castAdd aux i := fun i =>
    Fin.ext (by dsimp [eTot]; simp [finSumFinEquiv_apply_left])
  -- Helper: positive walk along edge e from step k₁ to step k₂ (k₁ ≤ k₂)
  have hwalk_aux : ∀ (e : Edge) (k₁ k₂ : Fin (e.1.2.2.val - 1)), k₁.val ≤ k₂.val →
      0 < (A_blkR ^ (k₂.val - k₁.val)) (Sum.inr ⟨e, k₁⟩) (Sum.inr ⟨e, k₂⟩) := by
    intro e k₁ k₂ hle
    suffices h : ∀ s : ℕ, ∀ (k : Fin (e.1.2.2.val - 1)), k.val = k₁.val + s →
        0 < (A_blkR ^ s) (Sum.inr ⟨e, k₁⟩) (Sum.inr ⟨e, k⟩) by
      exact h (k₂.val - k₁.val) k₂ (by omega)
    intro s
    induction s with
    | zero =>
      intro k hk; have : k = k₁ := Fin.ext (by omega); subst this; simp
    | succ s ihs =>
      intro k hk
      have hprev_lt : k₁.val + s < e.1.2.2.val - 1 := by omega
      let kprev : Fin (e.1.2.2.val - 1) := ⟨k₁.val + s, hprev_lt⟩
      have h1 : 0 < (A_blkR ^ s) (Sum.inr ⟨e, k₁⟩) (Sum.inr ⟨e, kprev⟩) := ihs kprev rfl
      have h2 : 0 < A_blkR (Sum.inr ⟨e, kprev⟩) (Sum.inr ⟨e, k⟩) := by
        change 0 < ((A_AA ⟨e, kprev⟩ ⟨e, k⟩ : K) : ℝ)
        dsimp only [A_AA, kprev]
        have hstep : k₁.val + s + 1 = k.val := by omega
        simp [hstep]
      exact matrix_pow_entry_pos_of_step hA_blk_nn h1 h2
  -- Helper: positive walk from base i to aux vertex (e, k) of length k + 1, and from (e, k) to base j of length d - 1 - k!
  have hwalk_from_base : ∀ (e : Edge) (k : Fin (e.1.2.2.val - 1)),
      0 < (A_blkR ^ (k.val + 1)) (Sum.inl e.1.1) (Sum.inr ⟨e, k⟩) := by
    intro e k
    have h0_lt : 0 < e.1.2.2.val - 1 := by have := e.2.1; omega
    let k0 : Fin (e.1.2.2.val - 1) := ⟨0, h0_lt⟩
    have hfirst : 0 < A_blkR (Sum.inl e.1.1) (Sum.inr ⟨e, k0⟩) := by
      change 0 < ((A_BA e.1.1 ⟨e, k0⟩ : K) : ℝ)
      dsimp only [A_BA, k0]
      simp only [true_and, ↓reduceIte]
      have hnn := hB_nn e.1.1 e.1.2.1 e.1.2.2.val
      have hne : (((B e.1.1 e.1.2.1).coeff e.1.2.2.val : K) : ℝ) ≠ 0 := by
        intro h0; exact e.2.2 (Subtype.ext h0)
      exact lt_of_le_of_ne hnn hne.symm
    have hfirst1 : 0 < (A_blkR ^ 1) (Sum.inl e.1.1) (Sum.inr ⟨e, k0⟩) := by rwa [pow_one]
    have hmid : 0 < (A_blkR ^ k.val) (Sum.inr ⟨e, k0⟩) (Sum.inr ⟨e, k⟩) := by
      simpa [k0] using hwalk_aux e k0 k (Nat.zero_le _)
    have hmul := Companion.matrix_pow_pos_mul A_blkR hA_blk_nn hfirst1 hmid
    have hexp : 1 + k.val = k.val + 1 := add_comm 1 k.val
    rwa [hexp] at hmul
  have hwalk_to_base : ∀ (e : Edge) (k : Fin (e.1.2.2.val - 1)),
      0 < (A_blkR ^ (e.1.2.2.val - 1 - k.val)) (Sum.inr ⟨e, k⟩) (Sum.inl e.1.2.1) := by
    intro e k
    have hlast_lt : e.1.2.2.val - 2 < e.1.2.2.val - 1 := by have := e.2.1; omega
    let klast : Fin (e.1.2.2.val - 1) := ⟨e.1.2.2.val - 2, hlast_lt⟩
    have hkle : k.val ≤ klast.val := by dsimp [klast]; have := k.isLt; omega
    have hmid : 0 < (A_blkR ^ (klast.val - k.val)) (Sum.inr ⟨e, k⟩) (Sum.inr ⟨e, klast⟩) :=
      hwalk_aux e k klast hkle
    have hlast : 0 < A_blkR (Sum.inr ⟨e, klast⟩) (Sum.inl e.1.2.1) := by
      change 0 < ((A_AB ⟨e, klast⟩ e.1.2.1 : K) : ℝ)
      dsimp only [A_AB, klast]
      have h2 : e.1.2.2.val - 2 + 2 = e.1.2.2.val := by have := e.2.1; omega
      simp [h2]
    have hstep := matrix_pow_entry_pos_of_step hA_blk_nn hmid hlast
    have hexp : klast.val - k.val + 1 = e.1.2.2.val - 1 - k.val := by
      dsimp [klast]; have := k.isLt; have := e.2.1; omega
    rwa [hexp] at hstep
  refine ⟨aux, A, hA_nn, hGL, ?_, ?_⟩
  · -- Base-to-base positive walk for any (B i j).coeff d > 0 (d ≥ 1)
    intro i j d hd hpos
    rw [← he_base i, ← he_base j, hpow_re d]
    by_cases hd1 : d = 1
    · subst hd1; rw [pow_one]
      exact hpos
    · have hd2 : 2 ≤ d := by omega
      have hnz : (B i j).coeff d ≠ 0 := fun h0 => by rw [h0] at hpos; simp at hpos
      have hd_le : d ≤ D_max := le_trans (Polynomial.le_natDegree_of_ne_zero hnz) (hD_ge i j)
      let e : Edge := ⟨(i, j, ⟨d, by omega⟩), ⟨hd2, hnz⟩⟩
      let k0 : Fin (e.1.2.2.val - 1) := ⟨0, by dsimp [e]; omega⟩
      have h1 : 0 < (A_blkR ^ 1) (Sum.inl i) (Sum.inr ⟨e, k0⟩) := hwalk_from_base e k0
      have h2 : 0 < (A_blkR ^ (d - 1)) (Sum.inr ⟨e, k0⟩) (Sum.inl j) := by
        simpa [e, k0] using hwalk_to_base e k0
      have hmul := Companion.matrix_pow_pos_mul A_blkR hA_blk_nn h1 h2
      have hexp : 1 + (d - 1) = d := by omega
      rwa [hexp] at hmul
  · -- Every vertex w has a positive walk from a base vertex and to a base vertex
    intro w
    rcases eTot.surjective w with ⟨x, rfl⟩
    cases x with
    | inl i =>
      refine ⟨⟨i, 0, ?_⟩, ⟨i, 0, ?_⟩⟩ <;> (rw [← he_base i, hpow_re 0]; simp)
    | inr u =>
      rcases u with ⟨e, k⟩
      refine ⟨⟨e.1.1, k.val + 1, ?_⟩, ⟨e.1.2.1, e.1.2.2.val - 1 - k.val, ?_⟩⟩
      · rw [← he_base e.1.1, hpow_re]; exact hwalk_from_base e k
      · rw [← he_base e.1.2.1, hpow_re]; exact hwalk_to_base e k

end BoyleHandelmanGSC.Proofs

