/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
public import BoyleHandelmanGSC.Defs.Construction
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Int.GCD
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace BoyleHandelmanGSC.Companion

open BoyleHandelmanGSC

/-! ### Part 1: Frobenius / Schur additive semigroup lemma & nonnegative walk positivity -/

/-- Elementary Frobenius/Schur semigroup lemma: any additive subsemigroup `S \subseteq \mathbb{N}`
containing a positive element and having overall gcd `1` contains all sufficiently large integers. -/
theorem semigroup_eventually_all (S : Set ℕ)
    (hadd : ∀ a b : ℕ, a ∈ S → b ∈ S → a + b ∈ S)
    (hne : ∃ a : ℕ, a ∈ S ∧ 0 < a)
    (hgcd1 : ∀ g : ℕ, (∀ d : ℕ, d ∈ S → g ∣ d) → g ∣ 1) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → n ∈ S := by
  -- Closed under positive natural multiples: k ≥ 1, a ∈ S ⇒ k * a ∈ S.
  have hmul : ∀ (k a : ℕ), 1 ≤ k → a ∈ S → k * a ∈ S := by
    intro k a hk ha
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using ha
      | succ k' =>
        have h1 : (k' + 1 + 1) * a = (k' + 1) * a + a := by ring
        rw [h1]
        exact hadd _ _ (ih (by omega)) ha
  -- Step 1: Find a finite nonempty list `l` of positive elements of `S` with `l.foldr Nat.gcd 0 = 1`.
  have hfin : ∃ l : List ℕ, (∀ x ∈ l, x ∈ S) ∧ l.foldr Nat.gcd 0 = 1 := by
    rcases hne with ⟨a₀, ha₀S, ha₀_pos⟩
    -- Strong descent on g = l.foldr Nat.gcd 0.
    suffices ∀ g : ℕ, ∀ l : List ℕ, 0 < g → (∀ x ∈ l, x ∈ S) → l.foldr Nat.gcd 0 = g →
        ∃ l' : List ℕ, (∀ x ∈ l', x ∈ S) ∧ l'.foldr Nat.gcd 0 = 1 by
      exact this a₀ [a₀] ha₀_pos (by simp [ha₀S]) (by simp)
    intro g
    induction g using Nat.strong_induction_on with
    | _ g ih =>
      intro l hg hl hfold
      by_cases hg1 : g = 1
      · exact ⟨l, hl, hg1 ▸ hfold⟩
      · have hnotdvd : ¬ ∀ d : ℕ, d ∈ S → g ∣ d := by
          intro hall
          have := hgcd1 g hall
          have := Nat.le_of_dvd (by norm_num) this
          omega
        push Not at hnotdvd
        rcases hnotdvd with ⟨b, hbS, hnb⟩
        set g' : ℕ := Nat.gcd b g
        have hg'_pos : 0 < g' := Nat.gcd_pos_of_pos_right b hg
        have hg'_le : g' ≤ g := Nat.gcd_le_right b hg
        have hg'_ne : g' ≠ g := by
          intro heq
          apply hnb
          rw [← heq]
          exact Nat.gcd_dvd_left b g
        have hg'_lt : g' < g := lt_of_le_of_ne hg'_le hg'_ne
        refine ih g' hg'_lt (b :: l) hg'_pos ?_ ?_
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxl
          · exact hbS
          · exact hl x hxl
        · simp [g', hfold]
  rcases hfin with ⟨l, hlS, hlgcd⟩
  -- Step 2: Bezout identity on `l`: there exist `u, v : ℕ` that are `ℕ`-combinations of `l`
  -- with `v = u + 1`.
  have hbezout : ∀ (xs : List ℕ), (∀ x ∈ xs, x ∈ S) →
      ∃ u v : ℕ, (u = 0 ∨ u ∈ S) ∧ (v = 0 ∨ v ∈ S) ∧ (v : ℤ) - (u : ℤ) = ((xs.foldr Nat.gcd 0 : ℕ) : ℤ) := by
    intro xs
    induction xs with
    | nil =>
      intro _
      exact ⟨0, 0, Or.inl rfl, Or.inl rfl, by simp⟩
    | cons x t ih =>
      intro hxs
      have hxS : x ∈ S := hxs x List.mem_cons_self
      have htS : ∀ y ∈ t, y ∈ S := fun y hy => hxs y (List.mem_cons_of_mem x hy)
      rcases ih htS with ⟨u, v, hu, hv, huv⟩
      set g := t.foldr Nat.gcd 0
      -- Nat.gcd x g = a * x + b * g in ℤ.
      have hbez : (Nat.gcd x g : ℤ) = (x : ℤ) * Nat.gcdA x g + (g : ℤ) * Nat.gcdB x g :=
        Nat.gcd_eq_gcd_ab x g
      -- Split integers a = Nat.gcdA x g and b = Nat.gcdB x g into nonnegative parts!
      let ap : ℕ := (Nat.gcdA x g).toNat
      let an : ℕ := (-(Nat.gcdA x g)).toNat
      let bp : ℕ := (Nat.gcdB x g).toNat
      let bn : ℕ := (-(Nat.gcdB x g)).toNat
      have ha_eq : Nat.gcdA x g = (ap : ℤ) - (an : ℤ) := by
        dsimp [ap, an]; omega
      have hb_eq : Nat.gcdB x g = (bp : ℤ) - (bn : ℤ) := by
        dsimp [bp, bn]; omega
      have hmem_comb : ∀ (c a : ℕ), (a = 0 ∨ a ∈ S) → (c * a = 0 ∨ c * a ∈ S) := by
        intro c a ha
        rcases Nat.eq_zero_or_pos c with rfl | hc
        · exact Or.inl (by simp)
        · rcases ha with rfl | haS
          · exact Or.inl (by simp)
          · exact Or.inr (hmul c a hc haS)
      have hmem_add : ∀ (a b : ℕ), (a = 0 ∨ a ∈ S) → (b = 0 ∨ b ∈ S) → (a + b = 0 ∨ a + b ∈ S) := by
        intro a b ha hb
        rcases ha with rfl | haS
        · simpa using hb
        · rcases hb with rfl | hbS
          · simpa using Or.inr haS
          · exact Or.inr (hadd a b haS hbS)
      let V : ℕ := ap * x + bp * v + bn * u
      let U : ℕ := an * x + bp * u + bn * v
      refine ⟨U, V, ?_, ?_, ?_⟩
      · exact hmem_add _ _ (hmem_add _ _ (hmem_comb an x (Or.inr hxS)) (hmem_comb bp u hu))
          (hmem_comb bn v hv)
      · exact hmem_add _ _ (hmem_add _ _ (hmem_comb ap x (Or.inr hxS)) (hmem_comb bp v hv))
          (hmem_comb bn u hu)
      · simp only [List.foldr_cons]
        change (V : ℤ) - (U : ℤ) = (Nat.gcd x g : ℤ)
        rw [hbez, ha_eq, hb_eq, ← huv]
        dsimp [U, V]
        ring
  rcases hbezout l hlS with ⟨u, v, hu, hv, huv⟩
  rw [hlgcd] at huv
  -- Add one positive element a₀ ∈ S to both u and v so u' ≥ 1, u' ∈ S, and u' + 1 ∈ S!
  rcases hne with ⟨a₀, ha₀S, ha₀_pos⟩
  set u' : ℕ := u + a₀
  set v' : ℕ := v + a₀
  have hu'S : u' ∈ S := by
    rcases hu with rfl | huS
    · simpa [u'] using ha₀S
    · exact hadd u a₀ huS ha₀S
  have hv'S : v' ∈ S := by
    rcases hv with rfl | hvS
    · simpa [v'] using ha₀S
    · exact hadd v a₀ hvS ha₀S
  have hv'_eq : v' = u' + 1 := by
    have : (v' : ℤ) = (u' : ℤ) + 1 := by dsimp [u', v']; norm_num at huv; linarith
    exact Int.ofNat.inj this
  have hu'_pos : 1 ≤ u' := by omega
  -- Every n ≥ u' * u' lies in S!
  refine ⟨u' * u', fun n hn => ?_⟩
  set q : ℕ := n / u'
  set rem : ℕ := n % u'
  have hrem_lt : rem < u' := Nat.mod_lt n (by omega)
  have hq_ge : u' ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr hn
  have hn_eq : n = (q - rem) * u' + rem * v' := by
    have hdiv : n = q * u' + rem := (Nat.div_add_mod' n u').symm
    rw [hv'_eq]
    have hq_ge_rem : rem ≤ q := le_trans hrem_lt.le hq_ge
    zify [hq_ge_rem] at hdiv ⊢
    linarith
  rw [hn_eq]
  have hqr_pos : 1 ≤ q - rem := by omega
  have h1 : (q - rem) * u' ∈ S := hmul (q - rem) u' hqr_pos hu'S
  rcases Nat.eq_zero_or_pos rem with hrem0 | hrem_pos
  · rw [hrem0, Nat.sub_zero] at h1
    simpa [hrem0] using h1
  · exact hadd _ _ h1 (hmul rem v' hrem_pos hv'S)

/-! ### Nonnegative matrix power positivity & walk composition -/

lemma subdiv_matrix_pow_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    ∀ m : ℕ, ∀ i j : V, 0 ≤ (A ^ m) i j := by
  intro m
  induction m with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ m ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hA k j)

lemma matrix_pow_pos_mul {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : ∀ i j, 0 ≤ A i j)
    {m n : ℕ} {i k j : V}
    (h1 : 0 < (A ^ m) i k) (h2 : 0 < (A ^ n) k j) :
    0 < (A ^ (m + n)) i j := by
  rw [pow_add, Matrix.mul_apply]
  have hterm : 0 < (A ^ m) i k * (A ^ n) k j := mul_pos h1 h2
  exact lt_of_lt_of_le hterm (Finset.single_le_sum
    (fun x _ => mul_nonneg (subdiv_matrix_pow_nonneg A hA m i x) (subdiv_matrix_pow_nonneg A hA n x j))
    (Finset.mem_univ k))

/-- Primitivity criterion via a single hub vertex `v*` with gcd-1 return lengths and
reachability to/from every vertex. -/
lemma isPrimitive_of_hub {D : ℕ} (hD : 0 < D) (A : Matrix (Fin D) (Fin D) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (vStar : Fin D)
    (hto : ∀ i : Fin D, ∃ m : ℕ, 1 ≤ m ∧ 0 < (A ^ m) i vStar)
    (hfrom : ∀ j : Fin D, ∃ n : ℕ, 1 ≤ n ∧ 0 < (A ^ n) vStar j)
    (hret_pos : ∃ d : ℕ, 1 ≤ d ∧ 0 < (A ^ d) vStar vStar)
    (hgcd1 : ∀ g : ℕ, (∀ d : ℕ, 1 ≤ d → 0 < (A ^ d) vStar vStar → g ∣ d) → g ∣ 1) :
    IsPrimitive A := by
  let S : Set ℕ := { d : ℕ | 1 ≤ d ∧ 0 < (A ^ d) vStar vStar }
  have hS_add : ∀ a b : ℕ, a ∈ S → b ∈ S → a + b ∈ S := fun a b ha hb => by
    have ha1 : 1 ≤ a := ha.1
    have hb1 : 1 ≤ b := hb.1
    exact ⟨by omega, matrix_pow_pos_mul A hA ha.2 hb.2⟩
  have hS_ne : ∃ a : ℕ, a ∈ S ∧ 0 < a := by
    rcases hret_pos with ⟨d, hd1, hdpos⟩
    exact ⟨d, ⟨hd1, hdpos⟩, by omega⟩
  have hS_gcd : ∀ g : ℕ, (∀ d : ℕ, d ∈ S → g ∣ d) → g ∣ 1 :=
    fun g hg => hgcd1 g fun d hd1 hdpos => hg d ⟨hd1, hdpos⟩
  rcases semigroup_eventually_all S hS_add hS_ne hS_gcd with ⟨N₀, hN₀⟩
  choose m_to hm_to1 hm_to_pos using hto
  choose n_fr hn_fr1 hn_fr_pos using hfrom
  let M_to : ℕ := Finset.univ.sup m_to
  let N_fr : ℕ := Finset.univ.sup n_fr
  let M : ℕ := N₀ + M_to + N_fr + 1
  refine ⟨hD, hA, M, by omega, fun i j => ?_⟩
  have hmi : m_to i ≤ M_to := Finset.le_sup (Finset.mem_univ i)
  have hnj : n_fr j ≤ N_fr := Finset.le_sup (Finset.mem_univ j)
  let t : ℕ := M - m_to i - n_fr j
  have ht_ge : N₀ ≤ t := by omega
  have hret_t : 0 < (A ^ t) vStar vStar := (hN₀ t ht_ge).2
  have hwalk1 : 0 < (A ^ (m_to i + t)) i vStar := matrix_pow_pos_mul A hA (hm_to_pos i) hret_t
  have hwalk2 : 0 < (A ^ (m_to i + t + n_fr j)) i j := matrix_pow_pos_mul A hA hwalk1 (hn_fr_pos j)
  have hMeq : m_to i + t + n_fr j = M := by omega
  rwa [hMeq] at hwalk2

/-! ### Part 2: Explicit auxiliary vertex type and shared companion-chain subdivision -/

/-- Auxiliary vertices `V_{\mathrm{aux}} = Y \sqcup X \sqcup (\bigsqcup_{j=1}^r Z_j) \sqcup U`
of Proposition 2.6. -/
inductive AuxVertex (r L M0 dStar : ℕ) (ks : Fin r → ℕ) where
  | y (m : Fin (M0 - 1))
  | x (m : Fin (L - 2))
  | z (j : Fin r) (m : Fin (ks j - 1))
  | u (m : Fin (dStar - 1))
  deriving DecidableEq

/-- Explicit equivalence `AuxVertex \simeq Fin (M0 - 1) \oplus Fin (L - 2) \oplus (\Sigma j, Fin (ks j - 1)) \oplus Fin (dStar - 1)`. -/
def auxVertexEquivSum (r L M0 dStar : ℕ) (ks : Fin r → ℕ) :
    AuxVertex r L M0 dStar ks ≃
      (Fin (M0 - 1) ⊕ Fin (L - 2)) ⊕ ((Σ j : Fin r, Fin (ks j - 1)) ⊕ Fin (dStar - 1)) where
  toFun
    | .y m => Sum.inl (Sum.inl m)
    | .x m => Sum.inl (Sum.inr m)
    | .z j m => Sum.inr (Sum.inl ⟨j, m⟩)
    | .u m => Sum.inr (Sum.inr m)
  invFun
    | Sum.inl (Sum.inl m) => .y m
    | Sum.inl (Sum.inr m) => .x m
    | Sum.inr (Sum.inl ⟨j, m⟩) => .z j m
    | Sum.inr (Sum.inr m) => .u m
  left_inv := by rintro (m | m | ⟨j, m⟩ | m) <;> rfl
  right_inv := by rintro ((m | m) | (⟨j, m⟩ | m)) <;> rfl

instance instFintypeAuxVertex (r L M0 dStar : ℕ) (ks : Fin r → ℕ) :
    Fintype (AuxVertex r L M0 dStar ks) :=
  Fintype.ofEquiv _ (auxVertexEquivSum r L M0 dStar ks).symm

lemma card_auxVertex (r L M0 dStar : ℕ) (ks : Fin r → ℕ) :
    Fintype.card (AuxVertex r L M0 dStar ks) =
      (M0 - 1) + (L - 2) + (∑ j : Fin r, (ks j - 1)) + (dStar - 1) := by
  rw [Fintype.card_congr (auxVertexEquivSum r L M0 dStar ks)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  omega

/-- Auxiliary adjacency matrix entries over `R` on `Fin (r + 2) \oplus AuxVertex`. -/
def subdivAdj {R : Subring ℝ} {r : ℕ} (L M0 dStar : ℕ) (ks : Fin r → ℕ) (ws : Fin r → R)
    (ac : ℕ → R) (vsc : Fin r → ℕ → R) (v0c : ℕ → R) (d0c : ℕ → R) :
    Matrix (Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks)
           (Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks) R :=
  fun s t =>
    match s, t with
    -- Base -> Base edges
    | .inl i, .inl j =>
      if hi0 : i.val = 0 then
        (if j.val = 0 then ac 1 else 0) +
        (if L = 2 ∧ j.val = 1 then 1 else 0)
      else if hiR : i.val = r + 1 then
        (if j.val = 0 then v0c 0 else 0) +
        (if j.val = r + 1 then d0c 1 else 0)
      else
        let idx : Fin r := ⟨i.val - 1, by omega⟩
        (if j.val = 0 then vsc idx 0 else 0) +
        (if ks idx = 1 ∧ j.val = i.val then ws idx else 0) +
        (if ks idx = 1 ∧ j.val = i.val + 1 then 1 else 0)
    -- Base -> Aux edges
    | .inl i, .inr a =>
      match a with
      | .y m =>
        if hi0 : i.val = 0 then ac (m.val + 2)
        else if hiR : i.val = r + 1 then v0c (m.val + 1)
        else vsc ⟨i.val - 1, by omega⟩ (m.val + 1)
      | .x m => if i.val = 0 ∧ m.val = 0 then 1 else 0
      | .z idx m => if i.val = idx.val + 1 ∧ m.val = 0 then 1 else 0
      | .u m => if i.val = r + 1 then d0c (m.val + 2) else 0
    -- Aux -> Base edges
    | .inr a, .inl j =>
      match a with
      | .y m => if m.val = 0 ∧ j.val = 0 then 1 else 0
      | .x m => if m.val + 1 = L - 2 ∧ j.val = 1 then 1 else 0
      | .z idx m =>
        (if m.val + 1 = ks idx - 1 ∧ j.val = idx.val + 1 then ws idx else 0) +
        (if m.val + 1 = ks idx - 1 ∧ j.val = idx.val + 2 then 1 else 0)
      | .u m => if m.val = 0 ∧ j.val = r + 1 then 1 else 0
    -- Aux -> Aux edges (the 4 disjoint directed unit chains!)
    | .inr a, .inr b =>
      match a, b with
      | .y m₁, .y m₂ => if m₁.val = m₂.val + 1 then 1 else 0
      | .x m₁, .x m₂ => if m₂.val = m₁.val + 1 then 1 else 0
      | .z j₁ m₁, .z j₂ m₂ => if j₁ = j₂ ∧ m₂.val = m₁.val + 1 then 1 else 0
      | .u m₁, .u m₂ => if m₁.val = m₂.val + 1 then 1 else 0
      | _, _ => 0

/-- Explicit polynomial inverse `N_{11} = (I - t A_{11})^{-1}` on `AuxVertex`. -/
noncomputable def auxInv {R : Subring ℝ} {r : ℕ} (L M0 dStar : ℕ) (ks : Fin r → ℕ) :
    Matrix (AuxVertex r L M0 dStar ks) (AuxVertex r L M0 dStar ks) (Polynomial R) :=
  fun a b =>
    match a, b with
    | .y m₁, .y m₂ => if m₂.val ≤ m₁.val then Polynomial.X ^ (m₁.val - m₂.val) else 0
    | .x m₁, .x m₂ => if m₁.val ≤ m₂.val then Polynomial.X ^ (m₂.val - m₁.val) else 0
    | .z j₁ m₁, .z j₂ m₂ =>
      if j₁ = j₂ ∧ m₁.val ≤ m₂.val then Polynomial.X ^ (m₂.val - m₁.val) else 0
    | .u m₁, .u m₂ => if m₂.val ≤ m₁.val then Polynomial.X ^ (m₁.val - m₂.val) else 0
    | _, _ => 0

/-- Key block identity: `M_{11} * N_{11} = 1` on `AuxVertex` over `Polynomial R`. -/
private lemma aux_M11_mul_N11 {R : Subring ℝ} {r : ℕ} (L M0 dStar : ℕ) (ks : Fin r → ℕ)
    (ws : Fin r → R) (ac : ℕ → R) (vsc : Fin r → ℕ → R) (v0c : ℕ → R) (d0c : ℕ → R) :
    let A := subdivAdj (R := R) L M0 dStar ks ws ac vsc v0c d0c
    let M11 : Matrix (AuxVertex r L M0 dStar ks) (AuxVertex r L M0 dStar ks) (Polynomial R) :=
      fun a b => (if a = b then 1 else 0) - Polynomial.X * Polynomial.C (A (.inr a) (.inr b))
    M11 * auxInv (R := R) L M0 dStar ks = 1 := by
  intro A M11
  apply Matrix.ext
  intro a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  -- Helper for backward chain (y and u): M11(m₁, k) = δ_{m₁, k} - X δ_{m₁, k+1}.
  have hback : ∀ (n : ℕ) (m₁ m₂ : Fin n),
      (∑ k : Fin n,
        ((if m₁ = k then (1 : Polynomial R) else 0) -
          Polynomial.X * Polynomial.C (if m₁.val = k.val + 1 then (1 : R) else 0)) *
        (if m₂.val ≤ k.val then Polynomial.X ^ (k.val - m₂.val) else 0)) =
      if m₁ = m₂ then 1 else 0 := by
    intro n m₁ m₂
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    have hsum1 : (∑ k : Fin n, (if m₁ = k then (1 : Polynomial R) else 0) *
        (if m₂.val ≤ k.val then Polynomial.X ^ (k.val - m₂.val) else 0)) =
        if m₂.val ≤ m₁.val then Polynomial.X ^ (m₁.val - m₂.val) else 0 := by
      rw [Finset.sum_eq_single m₁]
      · simp
      · intro k _ hkm; simp [Ne.symm hkm]
      · intro hnot; exact absurd (Finset.mem_univ m₁) hnot
    have hsum2 : (∑ k : Fin n,
        Polynomial.X * Polynomial.C (if m₁.val = k.val + 1 then (1 : R) else 0) *
        (if m₂.val ≤ k.val then Polynomial.X ^ (k.val - m₂.val) else 0)) =
        if m₂.val < m₁.val then Polynomial.X ^ (m₁.val - m₂.val) else 0 := by
      by_cases hm10 : m₁.val = 0
      · have hnot : ¬ (m₂.val < m₁.val) := by omega
        simp only [hnot, ite_false]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : m₁.val ≠ k.val + 1 := by omega
        simp [hne]
      · let k0 : Fin n := ⟨m₁.val - 1, by omega⟩
        rw [Finset.sum_eq_single k0]
        · have hk0_eq : m₁.val = k0.val + 1 := by dsimp [k0]; omega
          simp only [hk0_eq, ite_true, map_one, mul_one]
          by_cases hlt : m₂.val < m₁.val
          · have hle : m₂.val ≤ k0.val := by dsimp [k0]; omega
            have hlt' : m₂.val < k0.val + 1 := by omega
            simp only [hle, hlt', ite_true]
            rw [← pow_succ']
            have hsub : k0.val - m₂.val + 1 = k0.val + 1 - m₂.val := by omega
            rw [hsub]
          · have hnle : ¬ (m₂.val ≤ k0.val) := by dsimp [k0]; omega
            have hnlt' : ¬ (m₂.val < k0.val + 1) := by omega
            simp [hnle, hnlt']
        · intro k _ hkne
          have hne : m₁.val ≠ k.val + 1 := by
            intro heq; apply hkne; apply Fin.ext; dsimp [k0]; omega
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ k0) hnot
    rw [hsum1, hsum2]
    by_cases heq : m₁ = m₂
    · subst heq; simp
    · have hval_ne : m₁.val ≠ m₂.val := fun h => heq (Fin.ext h)
      simp only [heq, ite_false]
      by_cases hle : m₂.val ≤ m₁.val
      · have hlt : m₂.val < m₁.val := by omega
        simp [hle, hlt]
      · have hnlt : ¬ (m₂.val < m₁.val) := by omega
        simp [hle, hnlt]
  -- Helper for forward chain (x and z j): M11(m₁, k) = δ_{m₁, k} - X δ_{k, m₁+1}.
  have hfwd : ∀ (n : ℕ) (m₁ m₂ : Fin n),
      (∑ k : Fin n,
        ((if m₁ = k then (1 : Polynomial R) else 0) -
          Polynomial.X * Polynomial.C (if k.val = m₁.val + 1 then (1 : R) else 0)) *
        (if k.val ≤ m₂.val then Polynomial.X ^ (m₂.val - k.val) else 0)) =
      if m₁ = m₂ then 1 else 0 := by
    intro n m₁ m₂
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    have hsum1 : (∑ k : Fin n, (if m₁ = k then (1 : Polynomial R) else 0) *
        (if k.val ≤ m₂.val then Polynomial.X ^ (m₂.val - k.val) else 0)) =
        if m₁.val ≤ m₂.val then Polynomial.X ^ (m₂.val - m₁.val) else 0 := by
      rw [Finset.sum_eq_single m₁]
      · simp
      · intro k _ hkm; simp [Ne.symm hkm]
      · intro hnot; exact absurd (Finset.mem_univ m₁) hnot
    have hsum2 : (∑ k : Fin n,
        Polynomial.X * Polynomial.C (if k.val = m₁.val + 1 then (1 : R) else 0) *
        (if k.val ≤ m₂.val then Polynomial.X ^ (m₂.val - k.val) else 0)) =
        if m₁.val < m₂.val then Polynomial.X ^ (m₂.val - m₁.val) else 0 := by
      by_cases htop : m₁.val + 1 < n
      · let k0 : Fin n := ⟨m₁.val + 1, htop⟩
        rw [Finset.sum_eq_single k0]
        · have hk0_eq : k0.val = m₁.val + 1 := rfl
          simp only [hk0_eq, ite_true, map_one, mul_one]
          by_cases hlt : m₁.val < m₂.val
          · have hle : m₁.val + 1 ≤ m₂.val := by omega
            simp only [hle, hlt, ite_true]
            rw [← pow_succ']
            congr 1; omega
          · have hnle : ¬ (m₁.val + 1 ≤ m₂.val) := by omega
            simp [hlt, hnle]
        · intro k _ hkne
          have hne : k.val ≠ m₁.val + 1 := by
            intro heq; apply hkne; apply Fin.ext; exact heq
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ k0) hnot
      · have hnlt : ¬ (m₁.val < m₂.val) := by have := m₂.isLt; omega
        simp only [hnlt, ite_false]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : k.val ≠ m₁.val + 1 := by have := k.isLt; omega
        simp [hne]
    rw [hsum1, hsum2]
    by_cases heq : m₁ = m₂
    · subst heq; simp
    · have hval_ne : m₁.val ≠ m₂.val := fun h => heq (Fin.ext h)
      simp only [heq, ite_false]
      by_cases hle : m₁.val ≤ m₂.val
      · have hlt : m₁.val < m₂.val := by omega
        simp [hle, hlt]
      · have hnlt : ¬ (m₁.val < m₂.val) := by omega
        simp [hle, hnlt]
  -- Split sum over AuxVertex via auxVertexEquivSum!
  rw [← Equiv.sum_comp (auxVertexEquivSum r L M0 dStar ks).symm]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, auxVertexEquivSum, Equiv.coe_fn_symm_mk]
  cases a <;> cases b <;>
    simp only [M11, A, subdivAdj, auxInv, AuxVertex.y.injEq, AuxVertex.x.injEq, AuxVertex.z.injEq,
      AuxVertex.u.injEq, reduceCtorEq, ite_false, map_zero, mul_zero, sub_zero, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
  · exact hback (M0 - 1) _ _
  · exact hfwd (L - 2) _ _
  · rename_i j₁ m₁ j₂ m₂
    by_cases hj : j₁ = j₂
    · subst hj
      rw [Finset.sum_eq_single j₁]
      · simp only [true_and, AuxVertex.z.injEq, heq_eq_eq]
        exact hfwd (ks j₁ - 1) m₁ m₂
      · intro j _ hjj; simp [hjj, Ne.symm hjj]
      · intro hnot; exact absurd (Finset.mem_univ j₁) hnot
    · have hne_z : (AuxVertex.z (r := r) (L := L) (M0 := M0) (dStar := dStar) (ks := ks) j₁ m₁) ≠
          AuxVertex.z j₂ m₂ := by
        intro h; cases h; exact hj rfl
      simp only [hne_z, ite_false]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : j₁ = j
      · subst h1; simp [hj]
      · simp [h1]
  · exact hback (dStar - 1) _ _

/-- Determinant of `M_{11}` is `1` (since `M_{11} * N_{11} = 1` over the integral domain `R`
and `M_{11}(0) = I`). -/
private lemma aux_M11_det_eq_one {R : Subring ℝ} {r : ℕ} (L M0 dStar : ℕ) (ks : Fin r → ℕ)
    (ws : Fin r → R) (ac : ℕ → R) (vsc : Fin r → ℕ → R) (v0c : ℕ → R) (d0c : ℕ → R) :
    let A := subdivAdj (R := R) L M0 dStar ks ws ac vsc v0c d0c
    let M11 : Matrix (AuxVertex r L M0 dStar ks) (AuxVertex r L M0 dStar ks) (Polynomial R) :=
      fun a b => (if a = b then 1 else 0) - Polynomial.X * Polynomial.C (A (.inr a) (.inr b))
    M11.det = 1 ∧ (auxInv (R := R) L M0 dStar ks).det = 1 := by
  intro A M11
  have hmul : M11 * auxInv (R := R) L M0 dStar ks = 1 :=
    aux_M11_mul_N11 L M0 dStar ks ws ac vsc v0c d0c
  have hdet_mul : M11.det * (auxInv (R := R) L M0 dStar ks).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hunit : IsUnit M11.det := isUnit_iff_exists_inv.mpr ⟨_, hdet_mul⟩
  -- Over integral domain R, every unit of Polynomial R is a constant C c.
  rcases Polynomial.isUnit_iff.mp hunit with ⟨c, _, hc⟩
  -- Evaluate M11.det at 0: M11(0) = 1, so c = 1!
  have hev0 : M11.det.eval 0 = 1 := by
    have hmap : M11.det.eval 0 = (M11.map (Polynomial.evalRingHom 0)).det := by
      change (Polynomial.evalRingHom 0) M11.det = _
      exact RingHom.map_det (Polynomial.evalRingHom 0) M11
    rw [hmap]
    have hM0 : M11.map (Polynomial.evalRingHom 0) = 1 := by
      apply Matrix.ext; intro a b
      change (Polynomial.evalRingHom 0) (M11 a b) = (1 : Matrix _ _ R) a b
      by_cases hab : a = b <;> simp [M11, Matrix.one_apply, hab]
    rw [hM0, Matrix.det_one]
  have hc1 : c = 1 := by
    rw [← hc, Polynomial.eval_C] at hev0
    exact hev0
  have hM11_det : M11.det = 1 := by rw [← hc, hc1, map_one]
  refine ⟨hM11_det, ?_⟩
  rw [hM11_det, one_mul] at hdet_mul
  exact hdet_mul

/-- Schur complement identity: `M_{00} - M_{01} * N_{11} * M_{10}` equals the `R[t]` lift of
`bidiagIB` entry by entry! -/
private lemma schur_complement_eq_bidiagIB {R : Subring ℝ} {r : ℕ} (L M0 dStar : ℕ)
    (hL2 : 2 ≤ L) (hdStar2 : 2 ≤ dStar) (hM0_L : L - 1 ≤ M0) (hM0_d : dStar ≤ M0)
    (ks : Fin r → ℕ) (hks1 : ∀ j, 1 ≤ ks j) (hks_d : ∀ j, ks j ≤ dStar) (ws : Fin r → R)
    (ac : ℕ → R) (vsc : Fin r → ℕ → R) (v0c : ℕ → R) (d0c : ℕ → R)
    (ha_0 : ac 0 = 0) (ha_deg : ∀ m, L ≤ m → ac m = 0)
    (hvs_deg : ∀ j m, ks j ≤ m → vsc j m = 0)
    (hv0_deg : ∀ m, dStar ≤ m → v0c m = 0)
    (hd0_0 : d0c 0 = 0) (_hd0_deg : ∀ m, dStar < m → d0c m = 0) :
    let A := subdivAdj (R := R) L M0 dStar ks ws ac vsc v0c d0c
    let M00 : Matrix (Fin (r + 2)) (Fin (r + 2)) (Polynomial R) :=
      fun i j => (if i = j then 1 else 0) - Polynomial.X * Polynomial.C (A (.inl i) (.inl j))
    let M01 : Matrix (Fin (r + 2)) (AuxVertex r L M0 dStar ks) (Polynomial R) :=
      fun i a => -Polynomial.X * Polynomial.C (A (.inl i) (.inr a))
    let M10 : Matrix (AuxVertex r L M0 dStar ks) (Fin (r + 2)) (Polynomial R) :=
      fun a j => -Polynomial.X * Polynomial.C (A (.inr a) (.inl j))
    let aP : Polynomial R := ∑ m ∈ Finset.range L, Polynomial.C (ac m) * Polynomial.X ^ m
    let vsP : Fin r → Polynomial R := fun j =>
      ∑ m ∈ Finset.range (ks j), Polynomial.C (vsc j m) * Polynomial.X ^ m
    let v0P : Polynomial R := ∑ m ∈ Finset.range dStar, Polynomial.C (v0c m) * Polynomial.X ^ m
    let d0P : Polynomial R := ∑ m ∈ Finset.range (dStar + 1), Polynomial.C (d0c m) * Polynomial.X ^ m
    ∀ i j : Fin (r + 2),
      (M00 - M01 * auxInv (R := R) L M0 dStar ks * M10) i j =
        if hi0 : i.val = 0 then
          if j.val = 0 then 1 - aP
          else if j.val = 1 then -Polynomial.X ^ (L - 1)
          else 0
        else if hiR : i.val = r + 1 then
          if j.val = 0 then -(Polynomial.X * v0P)
          else if j.val = r + 1 then 1 - d0P
          else 0
        else
          let idx : Fin r := ⟨i.val - 1, by omega⟩
          if j.val = 0 then -(Polynomial.X * vsP idx)
          else if j.val = i.val then 1 - Polynomial.C (ws idx) * Polynomial.X ^ (ks idx)
          else if j.val = i.val + 1 then -Polynomial.X ^ (ks idx)
          else 0 := by
  intro A M00 M01 M10 aP vsP v0P d0P i j
  -- Compute (M01 * N11 * M10) i j by splitting the double sum over the 4 disjoint chains Y, X, Z, U!
  have hprod_split : (M01 * auxInv (R := R) L M0 dStar ks * M10) i j =
      (∑ m : Fin (M0 - 1),
        Polynomial.X ^ (m.val + 2) * Polynomial.C (A (.inl i) (.inr (.y m))) *
          (if j.val = 0 then (1 : Polynomial R) else 0)) +
      (if hL3 : 3 ≤ L then
        (if i.val = 0 ∧ j.val = 1 then Polynomial.X ^ (L - 1) else 0)
       else 0) +
      (∑ idx : Fin r,
        if hk2 : 2 ≤ ks idx then
          if i.val = idx.val + 1 then
            Polynomial.X ^ (ks idx) *
              ((if j.val = idx.val + 1 then Polynomial.C (ws idx) else 0) +
               (if j.val = idx.val + 2 then 1 else 0))
          else 0
        else 0) +
      (∑ m : Fin (dStar - 1),
        if i.val = r + 1 ∧ j.val = r + 1 then
          Polynomial.X ^ (m.val + 2) * Polynomial.C (d0c (m.val + 2))
        else 0) := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [← Equiv.sum_comp (auxVertexEquivSum r L M0 dStar ks).symm]
    simp only [Fintype.sum_sum_type, Fintype.sum_sigma, auxVertexEquivSum, Equiv.coe_fn_symm_mk]
    have hinner : ∀ a : AuxVertex r L M0 dStar ks,
        (∑ k : AuxVertex r L M0 dStar ks, M01 i k * auxInv (R := R) L M0 dStar ks k a * M10 a j) =
        ((∑ m : Fin (M0 - 1), M01 i (.y m) * auxInv (R := R) L M0 dStar ks (.y m) a * M10 a j) +
         (∑ m : Fin (L - 2), M01 i (.x m) * auxInv (R := R) L M0 dStar ks (.x m) a * M10 a j)) +
        ((∑ idx : Fin r, ∑ m : Fin (ks idx - 1),
            M01 i (.z idx m) * auxInv (R := R) L M0 dStar ks (.z idx m) a * M10 a j) +
         (∑ m : Fin (dStar - 1), M01 i (.u m) * auxInv (R := R) L M0 dStar ks (.u m) a * M10 a j)) := by
      intro a
      rw [← Equiv.sum_comp (auxVertexEquivSum r L M0 dStar ks).symm]
      simp only [Fintype.sum_sum_type, Fintype.sum_sigma, auxVertexEquivSum, Equiv.coe_fn_symm_mk]
    simp_rw [hinner]
    -- Each of the 4 outer sums only pairs with its own constructor in `auxInv`!
    -- Evaluate Y contribution:
    have hY : (∑ b : Fin (M0 - 1),
        (((∑ m : Fin (M0 - 1), M01 i (.y m) * auxInv (R := R) L M0 dStar ks (.y m) (.y b) * M10 (.y b) j) +
          (∑ m : Fin (L - 2), M01 i (.x m) * auxInv (R := R) L M0 dStar ks (.x m) (.y b) * M10 (.y b) j)) +
         ((∑ idx : Fin r, ∑ m : Fin (ks idx - 1),
             M01 i (.z idx m) * auxInv (R := R) L M0 dStar ks (.z idx m) (.y b) * M10 (.y b) j) +
          (∑ m : Fin (dStar - 1), M01 i (.u m) * auxInv (R := R) L M0 dStar ks (.u m) (.y b) * M10 (.y b) j)))) =
        ∑ m : Fin (M0 - 1),
          Polynomial.X ^ (m.val + 2) * Polynomial.C (A (.inl i) (.inr (.y m))) *
            (if j.val = 0 then (1 : Polynomial R) else 0) := by
      simp only [auxInv, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have hM0_pos : 0 < M0 - 1 := by omega
      rw [Finset.sum_eq_single (⟨0, hM0_pos⟩ : Fin (M0 - 1))]
      · refine Finset.sum_congr rfl fun m _ => ?_
        simp only [M01, M10, A, subdivAdj, Nat.zero_le, ite_true, Nat.sub_zero, true_and]
        by_cases hj0 : j.val = 0
        · simp only [hj0, ite_true, map_one, mul_one]
          rw [show m.val + 2 = m.val + 1 + 1 by omega, pow_succ, pow_succ]
          ring
        · simp [hj0]
      · intro b _ hbne
        have hb0 : b.val ≠ 0 := fun h => hbne (Fin.ext h)
        refine Finset.sum_eq_zero fun m _ => ?_
        simp [M10, A, subdivAdj, hb0]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    -- Evaluate X contribution:
    have hX : (∑ b : Fin (L - 2),
        (((∑ m : Fin (M0 - 1), M01 i (.y m) * auxInv (R := R) L M0 dStar ks (.y m) (.x b) * M10 (.x b) j) +
          (∑ m : Fin (L - 2), M01 i (.x m) * auxInv (R := R) L M0 dStar ks (.x m) (.x b) * M10 (.x b) j)) +
         ((∑ idx : Fin r, ∑ m : Fin (ks idx - 1),
             M01 i (.z idx m) * auxInv (R := R) L M0 dStar ks (.z idx m) (.x b) * M10 (.x b) j) +
          (∑ m : Fin (dStar - 1), M01 i (.u m) * auxInv (R := R) L M0 dStar ks (.u m) (.x b) * M10 (.x b) j)))) =
        if hL3 : 3 ≤ L then
          if i.val = 0 ∧ j.val = 1 then Polynomial.X ^ (L - 1) else 0
        else 0 := by
      simp only [auxInv, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      by_cases hL3 : 3 ≤ L
      · simp only [hL3, dite_true]
        let b_last : Fin (L - 2) := ⟨L - 3, by omega⟩
        let m_zero : Fin (L - 2) := ⟨0, by omega⟩
        rw [Finset.sum_eq_single b_last]
        · rw [Finset.sum_eq_single m_zero]
          · simp only [M01, M10, A, subdivAdj, m_zero, b_last, Nat.zero_le, ite_true, Nat.sub_zero]
            have hlast_eq : L - 3 + 1 = L - 2 := by omega
            simp only [hlast_eq, true_and, and_true]
            by_cases hi0 : i.val = 0
            · by_cases hj1 : j.val = 1
              · simp only [hi0, hj1, and_self, ite_true, map_one, mul_one]
                have hexp : L - 1 = (L - 3) + 1 + 1 := by omega
                rw [hexp, pow_succ, pow_succ]
                ring
              · simp [hi0, hj1]
            · simp [hi0]
          · intro m _ hmne
            have hm0 : m.val ≠ 0 := fun h => hmne (Fin.ext h)
            simp [M01, A, subdivAdj, hm0]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro b _ hbne
          have hbl : b.val + 1 ≠ L - 2 := by
            intro heq; apply hbne; apply Fin.ext; dsimp [b_last]; omega
          refine Finset.sum_eq_zero fun m _ => ?_
          simp [M10, A, subdivAdj, hbl]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp only [hL3, dite_false]
        refine Finset.sum_eq_zero fun b _ => by have := b.isLt; omega
    -- Evaluate Z contribution:
    have hZ : (∑ idx : Fin r, ∑ b : Fin (ks idx - 1),
        (((∑ m : Fin (M0 - 1), M01 i (.y m) * auxInv (R := R) L M0 dStar ks (.y m) (.z idx b) * M10 (.z idx b) j) +
          (∑ m : Fin (L - 2), M01 i (.x m) * auxInv (R := R) L M0 dStar ks (.x m) (.z idx b) * M10 (.z idx b) j)) +
         ((∑ idx' : Fin r, ∑ m : Fin (ks idx' - 1),
             M01 i (.z idx' m) * auxInv (R := R) L M0 dStar ks (.z idx' m) (.z idx b) * M10 (.z idx b) j) +
          (∑ m : Fin (dStar - 1), M01 i (.u m) * auxInv (R := R) L M0 dStar ks (.u m) (.z idx b) * M10 (.z idx b) j)))) =
        ∑ idx : Fin r,
          if hk2 : 2 ≤ ks idx then
            if i.val = idx.val + 1 then
              Polynomial.X ^ (ks idx) *
                ((if j.val = idx.val + 1 then Polynomial.C (ws idx) else 0) +
                 (if j.val = idx.val + 2 then 1 else 0))
            else 0
          else 0 := by
      simp only [auxInv, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      refine Finset.sum_congr rfl fun idx _ => ?_
      by_cases hk2 : 2 ≤ ks idx
      · simp only [hk2, dite_true]
        let b_last : Fin (ks idx - 1) := ⟨ks idx - 2, by omega⟩
        let m_zero : Fin (ks idx - 1) := ⟨0, by omega⟩
        rw [Finset.sum_eq_single b_last]
        · rw [Finset.sum_eq_single idx]
          · rw [Finset.sum_eq_single m_zero]
            · simp only [M01, M10, A, subdivAdj, m_zero, b_last, Nat.zero_le, ite_true,
                Nat.sub_zero, and_true]
              have hlast_eq : ks idx - 2 + 1 = ks idx - 1 := by omega
              simp only [hlast_eq, true_and]
              by_cases hi : i.val = idx.val + 1
              · simp only [hi, ite_true, map_one, mul_one, map_add]
                have hexp : ks idx = (ks idx - 2) + 1 + 1 := by omega
                rw [hexp, pow_succ, pow_succ]
                by_cases h1 : j.val = idx.val + 1 <;> by_cases h2 : j.val = idx.val + 2 <;>
                  simp [h1, h2] <;> first | omega | ring
              · simp [hi]
            · intro m _ hmne
              have hm0 : m.val ≠ 0 := fun h => hmne (Fin.ext h)
              simp [M01, A, subdivAdj, hm0]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · intro idx' _ hne
            refine Finset.sum_eq_zero fun m _ => ?_
            simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro b _ hbne
          have hbl : b.val + 1 ≠ ks idx - 1 := by
            intro heq; apply hbne; apply Fin.ext; dsimp [b_last]; omega
          refine Finset.sum_eq_zero fun idx' _ => Finset.sum_eq_zero fun m _ => ?_
          simp [M10, A, subdivAdj, hbl]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp only [hk2, dite_false]
        refine Finset.sum_eq_zero fun b _ => by have := b.isLt; omega
    -- Evaluate U contribution:
    have hU : (∑ b : Fin (dStar - 1),
        (((∑ m : Fin (M0 - 1), M01 i (.y m) * auxInv (R := R) L M0 dStar ks (.y m) (.u b) * M10 (.u b) j) +
          (∑ m : Fin (L - 2), M01 i (.x m) * auxInv (R := R) L M0 dStar ks (.x m) (.u b) * M10 (.u b) j)) +
         ((∑ idx : Fin r, ∑ m : Fin (ks idx - 1),
             M01 i (.z idx m) * auxInv (R := R) L M0 dStar ks (.z idx m) (.u b) * M10 (.u b) j) +
          (∑ m : Fin (dStar - 1), M01 i (.u m) * auxInv (R := R) L M0 dStar ks (.u m) (.u b) * M10 (.u b) j)))) =
        ∑ m : Fin (dStar - 1),
          if i.val = r + 1 ∧ j.val = r + 1 then
            Polynomial.X ^ (m.val + 2) * Polynomial.C (d0c (m.val + 2))
          else 0 := by
      simp only [auxInv, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      have hd_pos : 0 < dStar - 1 := by omega
      rw [Finset.sum_eq_single (⟨0, hd_pos⟩ : Fin (dStar - 1))]
      · refine Finset.sum_congr rfl fun m _ => ?_
        simp only [M01, M10, A, subdivAdj, Nat.zero_le, ite_true, Nat.sub_zero, true_and]
        by_cases hiR : i.val = r + 1
        · by_cases hjR : j.val = r + 1
          · simp only [hiR, hjR, and_self, ite_true, map_one, mul_one]
            rw [show m.val + 2 = m.val + 1 + 1 by omega, pow_succ, pow_succ]
            ring
          · simp [hiR, hjR]
        · simp [hiR]
      · intro b _ hbne
        have hb0 : b.val ≠ 0 := fun h => hbne (Fin.ext h)
        refine Finset.sum_eq_zero fun m _ => ?_
        simp [M10, A, subdivAdj, hb0]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hY, hX, hZ, hU]
    ring
  -- Helper: sum over Fin (M0 - 1) of X^(m+2) * C(f (m+2)) + X * C(f 1) = ∑_{k < N} C(f k) X^k
  -- when f 0 = 0 and f k = 0 for k ≥ N (with N - 1 ≤ M0).
  have hsum_poly0 : ∀ (N : ℕ) (f : ℕ → R), 1 ≤ N → N - 1 ≤ M0 → f 0 = 0 →
      (∀ k, N ≤ k → f k = 0) →
      Polynomial.X * Polynomial.C (f 1) +
        ∑ m : Fin (M0 - 1), Polynomial.X ^ (m.val + 2) * Polynomial.C (f (m.val + 2)) =
      ∑ k ∈ Finset.range N, Polynomial.C (f k) * Polynomial.X ^ k := by
    intro N f hN1 hNM hf0 hfdeg
    -- Rewrite Fin (M0 - 1) sum as sum over range (M0 - 1), then shift by 2.
    have hshift : (∑ m : Fin (M0 - 1), Polynomial.X ^ (m.val + 2) * Polynomial.C (f (m.val + 2))) =
        ∑ k ∈ Finset.Ico 2 (M0 + 1), Polynomial.C (f k) * Polynomial.X ^ k := by
      rw [Fin.sum_univ_eq_sum_range (fun m => Polynomial.X ^ (m + 2) * Polynomial.C (f (m + 2)))]
      have h1 : Finset.Ico 2 (M0 + 1) = (Finset.range (M0 - 1)).image (fun m => m + 2) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h2, hlt⟩; exact ⟨k - 2, by omega, by omega⟩
        · rintro ⟨m, hm, rfl⟩; omega
      rw [h1, Finset.sum_image (fun x _ y _ h => by omega)]
      refine Finset.sum_congr rfl fun m _ => mul_comm _ _
    rw [hshift]
    have hrange_eq : ∑ k ∈ Finset.range (max N (M0 + 1)), Polynomial.C (f k) * Polynomial.X ^ k =
        ∑ k ∈ Finset.range N, Polynomial.C (f k) * Polynomial.X ^ k := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_left N (M0 + 1)))]
      intro k hk hknot
      rw [Finset.mem_range] at hknot
      rw [hfdeg k (by omega), map_zero, zero_mul]
    rw [← hrange_eq]
    have hM0_ge2 : 2 ≤ max N (M0 + 1) := by omega
    have hIco_eq : ∑ k ∈ Finset.Ico 2 (M0 + 1), Polynomial.C (f k) * Polynomial.X ^ k =
        ∑ k ∈ Finset.Ico 2 (max N (M0 + 1)), Polynomial.C (f k) * Polynomial.X ^ k := by
      rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right (le_max_right N (M0 + 1)))]
      intro k hk hknot
      rw [Finset.mem_Ico] at hk hknot
      have hgeN : N ≤ k := by omega
      rw [hfdeg k hgeN, map_zero, zero_mul]
    rw [hIco_eq]
    have hsplit_range : Finset.range (max N (M0 + 1)) = {0, 1} ∪ Finset.Ico 2 (max N (M0 + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ico]; omega
    have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 (max N (M0 + 1))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
      rw [Finset.mem_Ico] at hk2
      omega
    rw [hsplit_range, Finset.sum_union hdisj, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    simp only [hf0, map_zero, zero_mul, zero_add, pow_one]
    ring
  have hsum_poly1 : ∀ (N : ℕ) (f : ℕ → R), 1 ≤ N → N ≤ M0 →
      (∀ k, N ≤ k → f k = 0) →
      Polynomial.X * Polynomial.C (f 0) +
        ∑ m : Fin (M0 - 1), Polynomial.X ^ (m.val + 2) * Polynomial.C (f (m.val + 1)) =
      Polynomial.X * ∑ k ∈ Finset.range N, Polynomial.C (f k) * Polynomial.X ^ k := by
    intro N f hN1 hNM hfdeg
    rw [Finset.mul_sum]
    have hshift : (∑ m : Fin (M0 - 1), Polynomial.X ^ (m.val + 2) * Polynomial.C (f (m.val + 1))) =
        ∑ k ∈ Finset.Ico 1 M0, Polynomial.X * (Polynomial.C (f k) * Polynomial.X ^ k) := by
      rw [Fin.sum_univ_eq_sum_range (fun m => Polynomial.X ^ (m + 2) * Polynomial.C (f (m + 1)))]
      have h1 : Finset.Ico 1 M0 = (Finset.range (M0 - 1)).image (fun m => m + 1) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, hlt⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨m, hm, rfl⟩; omega
      rw [h1, Finset.sum_image (fun x _ y _ h => by omega)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_succ']; ring
    rw [hshift]
    have hrange_eq : ∑ k ∈ Finset.range M0, Polynomial.X * (Polynomial.C (f k) * Polynomial.X ^ k) =
        ∑ k ∈ Finset.range N, Polynomial.X * (Polynomial.C (f k) * Polynomial.X ^ k) := by
      rw [← Finset.sum_subset (Finset.range_mono hNM)]
      intro k hk hknot
      rw [Finset.mem_range] at hknot
      rw [hfdeg k (by omega), map_zero, zero_mul, mul_zero]
    rw [← hrange_eq]
    have hsplit_range : Finset.range M0 = {0} ∪ Finset.Ico 1 M0 := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
      omega
    have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 M0) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_singleton] at hk1; rw [Finset.mem_Ico] at hk2; omega
    rw [hsplit_range, Finset.sum_union hdisj, Finset.sum_singleton]
    simp
  -- Now finish case-by-case on i, j!
  rw [Matrix.sub_apply, hprod_split]
  by_cases hi0 : i.val = 0
  · have hZ0 : (∑ idx : Fin r,
        if hk2 : 2 ≤ ks idx then
          if i.val = idx.val + 1 then
            Polynomial.X ^ (ks idx) *
              ((if j.val = idx.val + 1 then Polynomial.C (ws idx) else 0) +
               (if j.val = idx.val + 2 then 1 else 0))
          else 0
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun idx _ => ?_
      have hne : i.val ≠ idx.val + 1 := by omega
      by_cases hk2 : 2 ≤ ks idx <;> simp [hk2, hne]
    have hU0 : (∑ m : Fin (dStar - 1),
        if i.val = r + 1 ∧ j.val = r + 1 then
          Polynomial.X ^ (m.val + 2) * Polynomial.C (d0c (m.val + 2))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      have hne : i.val ≠ r + 1 := by omega
      simp [hne]
    rw [hZ0, hU0, add_zero, add_zero]
    by_cases hj0 : j.val = 0
    · have hij : i = j := Fin.ext (by omega)
      have hj1 : j.val ≠ 1 := by omega
      have hX0 : (if hL3 : 3 ≤ L then
          if i.val = 0 ∧ j.val = 1 then (Polynomial.X : Polynomial R) ^ (L - 1) else 0 else 0) = 0 := by
        by_cases hL3 : 3 ≤ L <;> simp [hL3, hj1]
      rw [hX0, add_zero]
      simp only [M00, A, subdivAdj, hj0, hij, dite_true, ite_true, ite_false, and_false,
        add_zero, mul_one, Nat.zero_ne_one]
      have ha_eq := hsum_poly0 L ac (by omega) hM0_L ha_0 ha_deg
      dsimp [aP]
      rw [← ha_eq]
      ring
    · have hij : i ≠ j := fun h => hj0 (by have := congrArg Fin.val h; omega)
      simp only [hi0, hj0, dite_true, ite_false, mul_zero, Finset.sum_const_zero, zero_add]
      by_cases hj1 : j.val = 1
      · simp only [M00, A, subdivAdj, hi0, hj1, hij, dite_true, ite_true, ite_false,
          zero_add, and_true, zero_sub]
        by_cases hL3 : 3 ≤ L
        · have hLne2 : L ≠ 2 := by omega
          simp [hL3, hLne2]
        · have hLeq2 : L = 2 := by omega
          simp [hLeq2]
      · simp only [M00, A, subdivAdj, hi0, hj0, hj1, hij, dite_true, ite_false, and_false,
          add_zero, map_zero, mul_zero, sub_zero, zero_sub]
        split_ifs <;> simp
  · have hX0 : (if hL3 : 3 ≤ L then
        if i.val = 0 ∧ j.val = 1 then (Polynomial.X : Polynomial R) ^ (L - 1) else 0 else 0) = 0 := by
      by_cases hL3 : 3 ≤ L <;> simp [hL3, hi0]
    rw [hX0, add_zero]
    simp only [hi0, dite_false]
    by_cases hiR : i.val = r + 1
    · have hZ0 : (∑ idx : Fin r,
          if hk2 : 2 ≤ ks idx then
            if i.val = idx.val + 1 then
              Polynomial.X ^ (ks idx) *
                ((if j.val = idx.val + 1 then Polynomial.C (ws idx) else 0) +
                 (if j.val = idx.val + 2 then 1 else 0))
            else 0
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun idx _ => ?_
        have hne : i.val ≠ idx.val + 1 := by have := idx.isLt; omega
        by_cases hk2 : 2 ≤ ks idx <;> simp [hk2, hne]
      rw [hZ0, add_zero]
      by_cases hj0 : j.val = 0
      · have hij : i ≠ j := fun h => hi0 (by have := congrArg Fin.val h; omega)
        have hjR : j.val ≠ r + 1 := by omega
        have hU0 : (∑ m : Fin (dStar - 1),
            if i.val = r + 1 ∧ j.val = r + 1 then
              Polynomial.X ^ (m.val + 2) * Polynomial.C (d0c (m.val + 2))
            else 0) = 0 := Finset.sum_eq_zero fun m _ => by simp [hjR]
        rw [hU0, add_zero]
        simp only [M00, A, subdivAdj, hiR, hj0, hij, dite_true, ite_true,
          ite_false, add_zero, mul_one, Nat.zero_ne_add_one]
        have hv0_eq := hsum_poly1 dStar v0c (by omega) hM0_d hv0_deg
        dsimp [v0P]
        rw [← hv0_eq]
        ring
      · simp only [hj0, ite_false, mul_zero, Finset.sum_const_zero, zero_add]
        by_cases hjR : j.val = r + 1
        · have hij : i = j := Fin.ext (by omega)
          have hU_eq : (∑ m : Fin (dStar - 1),
              if i.val = r + 1 ∧ j.val = r + 1 then
                Polynomial.X ^ (m.val + 2) * Polynomial.C (d0c (m.val + 2))
              else 0) =
              ∑ m : Fin (dStar - 1), Polynomial.X ^ (m.val + 2) * Polynomial.C (d0c (m.val + 2)) :=
            Finset.sum_congr rfl fun m _ => by simp [hiR, hjR]
          rw [hU_eq]
          simp only [M00, A, subdivAdj, hjR, hij, dite_false, dite_true, ite_true,
            ite_false, zero_add, Nat.add_one_ne_zero]
          have hd0_eq : Polynomial.X * Polynomial.C (d0c 1) +
              ∑ m : Fin (dStar - 1), Polynomial.X ^ (m.val + 2) * Polynomial.C (d0c (m.val + 2)) =
              d0P := by
            dsimp [d0P]
            have hshift : (∑ m : Fin (dStar - 1), Polynomial.X ^ (m.val + 2) * Polynomial.C (d0c (m.val + 2))) =
                ∑ k ∈ Finset.Ico 2 (dStar + 1), Polynomial.C (d0c k) * Polynomial.X ^ k := by
              rw [Fin.sum_univ_eq_sum_range (fun m => Polynomial.X ^ (m + 2) * Polynomial.C (d0c (m + 2)))]
              have h1 : Finset.Ico 2 (dStar + 1) = (Finset.range (dStar - 1)).image (fun m => m + 2) := by
                ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
                constructor
                · intro ⟨h2, hlt⟩; exact ⟨k - 2, by omega, by omega⟩
                · rintro ⟨m, hm, rfl⟩; omega
              rw [h1, Finset.sum_image (fun x _ y _ h => by omega)]
              refine Finset.sum_congr rfl fun m _ => mul_comm _ _
            rw [hshift]
            have hsplit : Finset.range (dStar + 1) = {0, 1} ∪ Finset.Ico 2 (dStar + 1) := by
              ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton, Finset.mem_Ico]; omega
            have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 (dStar + 1)) := by
              rw [Finset.disjoint_left]; intro k hk1 hk2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
              rw [Finset.mem_Ico] at hk2; omega
            rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
            simp only [hd0_0, map_zero, zero_mul, zero_add, pow_one]
            ring
          rw [← hd0_eq]
          ring
        · have hij : i ≠ j := fun h => hjR (by have := congrArg Fin.val h; omega)
          have hi0' : i ≠ 0 := fun h => hi0 (by rw [h]; rfl)
          have hj0' : j ≠ 0 := fun h => hj0 (by rw [h]; rfl)
          have hU0 : (∑ m : Fin (dStar - 1),
              if i.val = r + 1 ∧ j.val = r + 1 then
                Polynomial.X ^ (m.val + 2) * Polynomial.C (d0c (m.val + 2))
              else 0) = 0 := Finset.sum_eq_zero fun m _ => by simp [hjR]
          rw [hU0]
          simp [M00, A, subdivAdj, hiR, hjR, hij, hi0', hj0']
    · have hU0 : (∑ m : Fin (dStar - 1),
          if i.val = r + 1 ∧ j.val = r + 1 then
            Polynomial.X ^ (m.val + 2) * Polynomial.C (d0c (m.val + 2))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun m _ => by simp [hiR]
      rw [hU0, add_zero]
      simp only [hiR, dite_false]
      let idx : Fin r := ⟨i.val - 1, by omega⟩
      have hidx_val : idx.val + 1 = i.val := by dsimp [idx]; omega
      have hZ_single : (∑ idx' : Fin r,
          if hk2 : 2 ≤ ks idx' then
            if i.val = idx'.val + 1 then
              Polynomial.X ^ (ks idx') *
                ((if j.val = idx'.val + 1 then Polynomial.C (ws idx') else 0) +
                 (if j.val = idx'.val + 2 then 1 else 0))
            else 0
          else 0) =
          if hk2 : 2 ≤ ks idx then
            Polynomial.X ^ (ks idx) *
              ((if j.val = i.val then Polynomial.C (ws idx) else 0) +
               (if j.val = i.val + 1 then 1 else 0))
          else 0 := by
        rw [Finset.sum_eq_single idx]
        · have h2 : idx.val + 2 = i.val + 1 := by omega
          simp [hidx_val, h2]
        · intro idx' _ hne
          have hval : i.val ≠ idx'.val + 1 := by
            intro heq; apply hne; apply Fin.ext; dsimp [idx]; omega
          simp [hval]
        · intro hnot; exact absurd (Finset.mem_univ idx) hnot
      rw [hZ_single]
      by_cases hj0 : j.val = 0
      · have hij : i ≠ j := fun h => hi0 (by have := congrArg Fin.val h; omega)
        have hji : j.val ≠ i.val := by omega
        have hji1 : j.val ≠ i.val + 1 := by omega
        have hZ0 : (if hk2 : 2 ≤ ks idx then
            Polynomial.X ^ (ks idx) *
              ((if j.val = i.val then Polynomial.C (ws idx) else 0) +
               (if j.val = i.val + 1 then 1 else 0)) else 0) = 0 := by
          by_cases hk2 : 2 ≤ ks idx <;> simp [hk2, hji, hji1]
        rw [hZ0, add_zero]
        have hM00_eq : M00 i j = -(Polynomial.X * Polynomial.C (vsc idx 0)) := by
          simp only [M00, A, subdivAdj, hi0, hiR, hj0, hij, dite_false, ite_true, ite_false,
            zero_sub]
          have h1 : (0 : ℕ) ≠ i.val := by omega
          have h2 : (0 : ℕ) ≠ i.val + 1 := by omega
          simp [h1, idx]
        have hY_eq : (∑ m : Fin (M0 - 1),
            Polynomial.X ^ (m.val + 2) * Polynomial.C (A (.inl i) (.inr (.y m))) *
              (if j.val = 0 then (1 : Polynomial R) else 0)) =
            ∑ m : Fin (M0 - 1), Polynomial.X ^ (m.val + 2) * Polynomial.C (vsc idx (m.val + 1)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          simp [A, subdivAdj, hi0, hiR, hj0, idx]
        rw [hM00_eq, hY_eq]
        simp only [hj0, ite_true]
        have hvs_eq := hsum_poly1 (ks idx) (vsc idx) (hks1 idx) (le_trans (hks_d idx) hM0_d) (hvs_deg idx)
        dsimp [vsP]
        rw [← hvs_eq]
        ring
      · simp only [hj0, ite_false, mul_zero, Finset.sum_const_zero, zero_add]
        by_cases hji : j.val = i.val
        · have hij : i = j := Fin.ext hji.symm
          have hji1 : j.val ≠ i.val + 1 := by omega
          have hM00_eq : M00 i j = 1 - Polynomial.X * Polynomial.C (if ks idx = 1 then ws idx else 0) := by
            simp only [M00, A, subdivAdj, hi0, hiR, hji, hij, dite_false, ite_true,
              ite_false, zero_add, add_zero, and_true]
            have hidx_eq : (⟨i.val - 1, by omega⟩ : Fin r) = idx := rfl
            simp [hidx_eq]
          rw [hM00_eq]
          have hneq : i.val ≠ i.val + 1 := by omega
          have hidx_eq : (⟨i.val - 1, by omega⟩ : Fin r) = idx := rfl
          simp only [hji, hneq, hidx_eq, ite_true, ite_false, add_zero]
          by_cases hk2 : 2 ≤ ks idx
          · have hk_ne1 : ks idx ≠ 1 := by omega
            simp only [hk2, hk_ne1, dite_true, ite_false, map_zero, mul_zero, sub_zero]
            ring
          · have hk_eq1 : ks idx = 1 := by have := hks1 idx; omega
            rw [dite_eq_right_iff.mpr (fun h => absurd h hk2)]
            simp only [hk_eq1, ite_true, sub_zero, pow_one]
            ring
        · have hij : i ≠ j := fun h => hji (congrArg Fin.val h.symm)
          by_cases hji1 : j.val = i.val + 1
          · have hM00_eq : M00 i j = -(Polynomial.X * Polynomial.C (if ks idx = 1 then 1 else 0)) := by
              simp only [M00, A, subdivAdj, hi0, hiR, hji1, hij, dite_false,
                ite_false, and_true, zero_sub]
              have hidx_eq : (⟨i.val - 1, by omega⟩ : Fin r) = idx := rfl
              simp [hidx_eq]
            rw [hM00_eq]
            have hidx_eq : (⟨i.val - 1, by omega⟩ : Fin r) = idx := rfl
            simp only [hji1, hidx_eq, ite_true]
            by_cases hk2 : 2 ≤ ks idx
            · have hk_ne1 : ks idx ≠ 1 := by omega
              simp [hk2, hk_ne1]
            · have hk_eq1 : ks idx = 1 := by have := hks1 idx; omega
              simp [hk_eq1]
          · simp only [M00, A, subdivAdj, hi0, hiR, hj0, hji, hji1, hij, dite_false, ite_false,
              and_false, add_zero, map_zero, mul_zero, sub_zero, zero_sub]
            split_ifs <;> simp

/-! ### Part 3: Proposition 2.6 assembly -/

/-- Proposition 2.6 (Linear-size shared companion-chain subdivision, `C09`). -/
theorem proposition_2_6_subdiv_proved (R : Subring ℝ)
    (q : Polynomial ℝ) (r : ℕ) (L : ℕ) (hL : max 2 (q.natDegree + 1) ≤ L)
    (ks : Fin r → ℕ) (ws : Fin r → ℝ) (dStar : ℕ) (hdStar : 2 ≤ dStar)
    (hks_pos : ∀ j : Fin r, 1 ≤ ks j) (hks_le : ∀ j : Fin r, ks j ≤ dStar)
    (hws : ∀ j : Fin r, RPos R (ws j))
    (a : Polynomial ℝ) (vs : Fin r → Polynomial ℝ) (v0 d0 : Polynomial ℝ)
    (ha_0 : a.coeff 0 = 0) (ha_deg : ∀ m : ℕ, L ≤ m → a.coeff m = 0)
    (ha_R : ∀ m : ℕ, RNonneg R (a.coeff m))
    (hvs_deg : ∀ j : Fin r, ∀ m : ℕ, ks j ≤ m → (vs j).coeff m = 0)
    (hvs_R : ∀ j : Fin r, ∀ m : ℕ, RNonneg R ((vs j).coeff m))
    (hv0_deg : ∀ m : ℕ, dStar ≤ m → v0.coeff m = 0)
    (hv0_R : ∀ m : ℕ, RNonneg R (v0.coeff m))
    (hv0_0 : 0 < v0.coeff 0)
    (hd0_0 : d0.coeff 0 = 0) (hd0_deg : ∀ m : ℕ, dStar < m → d0.coeff m = 0)
    (hd0_R : ∀ m : ℕ, RNonneg R (d0.coeff m))
    (hd0_top : 0 < d0.coeff dStar)
    (hd0_prim : ∀ g : ℕ, (∀ d : ℕ, 0 < d0.coeff d → g ∣ d) → g ∣ 1)
    (h_max_edge : (max (L - 1) dStar = L - 1 ∧ 0 < a.coeff (L - 1)) ∨
                  (max (L - 1) dStar = dStar ∧ 0 < v0.coeff (dStar - 1)))
    (hdet : (bidiagIB L ks ws a vs v0 d0).det = q) :
    let SR : ℕ := ∑ j : Fin r, ks j
    let M0 : ℕ := max (L - 1) dStar
    let D : ℕ := SR + L + M0 + dStar - 2
    ∃ A : Matrix (Fin D) (Fin D) ℝ,
      MatrixOverRNonneg R A ∧
      IsPrimitive A ∧
      (charMatRecip A).det = q ∧
      (∃ (A_R : Matrix (Fin D) (Fin D) (Polynomial R))
         (IB_R : Matrix (Fin (r + 2)) (Fin (r + 2)) (Polynomial R))
         (hD : (r + 2) + (D - (r + 2)) = D),
        (∀ i j, (A_R i j).map R.subtype = charMatRecip A i j) ∧
        (∀ i j, (IB_R i j).map R.subtype = bidiagIB L ks ws a vs v0 d0 i j) ∧
        IsGLEquiv R
          (A_R.reindex (finCongr hD.symm) (finCongr hD.symm))
          (padWithId (D - (r + 2)) IB_R)) ∧
      (∀ j : Fin r, ks j = 1 →
        ∀ hidx : j.val + 1 < D, A ⟨j.val + 1, hidx⟩ ⟨j.val + 1, hidx⟩ = ws j) := by
  intro SR M0 D
  have hL2 : 2 ≤ L := le_trans (le_max_left 2 _) hL
  have hM0_L : L - 1 ≤ M0 := le_max_left _ _
  have hM0_d : dStar ≤ M0 := le_max_right _ _
  have hSR_ge_r : r ≤ SR := by
    have : ∑ _ : Fin r, (1 : ℕ) ≤ ∑ j : Fin r, ks j := Finset.sum_le_sum fun j _ => hks_pos j
    simpa using this
  have hSR_sub : (∑ j : Fin r, (ks j - 1)) = SR - r := by
    have h1 : (∑ j : Fin r, (ks j - 1)) + r = SR := by
      have h2 : ∑ j : Fin r, ((ks j - 1) + 1) = ∑ j : Fin r, ks j :=
        Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hks_pos j)
      rw [Finset.sum_add_distrib] at h2
      simpa using h2
    omega
  have hD_ge : r + 2 ≤ D := by omega
  have hD_eq : (r + 2) + (D - (r + 2)) = D := Nat.add_sub_of_le hD_ge
  have hcard_aux : Fintype.card (AuxVertex r L M0 dStar ks) = D - (r + 2) := by
    rw [card_auxVertex, hSR_sub]; omega
  -- Lift scalar coefficients into R.
  let wsR : Fin r → R := fun j => ⟨ws j, (hws j).1⟩
  let acR : ℕ → R := fun m => ⟨a.coeff m, (ha_R m).1⟩
  let vscR : Fin r → ℕ → R := fun j m => ⟨(vs j).coeff m, (hvs_R j m).1⟩
  let v0cR : ℕ → R := fun m => ⟨v0.coeff m, (hv0_R m).1⟩
  let d0cR : ℕ → R := fun m => ⟨d0.coeff m, (hd0_R m).1⟩
  -- Build adjacency matrix over R on V := Fin (r + 2) ⊕ AuxVertex.
  let A_vR := subdivAdj (R := R) L M0 dStar ks wsR acR vscR v0cR d0cR
  let A_v : Matrix (Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks)
      (Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks) ℝ := A_vR.map R.subtype
  -- Explicit bijection e : (Fin (r + 2) ⊕ AuxVertex) ≃ Fin D preserving base vertices!
  let e_aux : AuxVertex r L M0 dStar ks ≃ Fin (D - (r + 2)) := Fintype.equivFinOfCardEq hcard_aux
  let e_sum : (Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks) ≃ Fin ((r + 2) + (D - (r + 2))) :=
    (Equiv.sumCongr (Equiv.refl _) e_aux).trans finSumFinEquiv
  let e : (Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks) ≃ Fin D := e_sum.trans (finCongr hD_eq)
  let A : Matrix (Fin D) (Fin D) ℝ := A_v.reindex e e
  -- 1. Nonnegativity & membership in R.
  have hAv_nonneg : ∀ s t, 0 ≤ A_v s t := by
    intro s t
    change 0 ≤ (A_vR s t : ℝ)
    cases s with
    | inl i =>
      cases t with
      | inl j =>
        dsimp [A_vR, subdivAdj]
        by_cases hi0 : i.val = 0
        · simp only [hi0, dite_true, Subring.coe_add]
          exact add_nonneg
            (by split_ifs; exact (ha_R 1).2; simp)
            (by split_ifs; norm_num; simp)
        · simp only [hi0, dite_false]
          by_cases hiR : i.val = r + 1
          · simp only [hiR, dite_true, Subring.coe_add]
            exact add_nonneg
              (by split_ifs; exact (hv0_R 0).2; simp)
              (by split_ifs; exact (hd0_R 1).2; simp)
          · simp only [hiR, dite_false, Subring.coe_add]
            exact add_nonneg
              (add_nonneg
                (by split_ifs; exact (hvs_R _ 0).2; simp)
                (by split_ifs; exact (hws _).2.le; simp))
              (by split_ifs; norm_num; simp)
      | inr b =>
        cases b with
        | y m =>
          dsimp [A_vR, subdivAdj]
          split_ifs
          · exact (ha_R _).2
          · exact (hv0_R _).2
          · exact (hvs_R _ _).2
        | x m => dsimp [A_vR, subdivAdj]; split_ifs <;> norm_num
        | z idx m => dsimp [A_vR, subdivAdj]; split_ifs <;> norm_num
        | u m => dsimp [A_vR, subdivAdj]; split_ifs; exact (hd0_R _).2; exact le_rfl
    | inr a' =>
      cases t with
      | inl j =>
        cases a' with
        | y m => dsimp [A_vR, subdivAdj]; split_ifs <;> norm_num
        | x m => dsimp [A_vR, subdivAdj]; split_ifs <;> norm_num
        | z idx m =>
          dsimp [A_vR, subdivAdj]
          exact add_nonneg (by split_ifs; exact (hws idx).2.le; exact le_rfl)
            (by split_ifs; norm_num; exact le_rfl)
        | u m => dsimp [A_vR, subdivAdj]; split_ifs <;> norm_num
      | inr b =>
        cases a' <;> cases b <;> dsimp [A_vR, subdivAdj] <;> (try split_ifs) <;> norm_num
  have hA_R : MatrixOverRNonneg R A := fun i j => ⟨(A_vR (e.symm i) (e.symm j)).2, hAv_nonneg _ _⟩
  -- 2. Block Gaussian elimination over Polynomial R (gives GL(R[t])-equivalence AND det = q!).
  let M_vR : Matrix (Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks)
      (Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks) (Polynomial R) :=
    (1 : Matrix _ _ (Polynomial R)) - (Polynomial.X : Polynomial R) • A_vR.map Polynomial.C
  let M00 : Matrix (Fin (r + 2)) (Fin (r + 2)) (Polynomial R) :=
    fun i j => (if i = j then 1 else 0) - Polynomial.X * Polynomial.C (A_vR (.inl i) (.inl j))
  let M01 : Matrix (Fin (r + 2)) (AuxVertex r L M0 dStar ks) (Polynomial R) :=
    fun i b => -Polynomial.X * Polynomial.C (A_vR (.inl i) (.inr b))
  let M10 : Matrix (AuxVertex r L M0 dStar ks) (Fin (r + 2)) (Polynomial R) :=
    fun b j => -Polynomial.X * Polynomial.C (A_vR (.inr b) (.inl j))
  let M11 : Matrix (AuxVertex r L M0 dStar ks) (AuxVertex r L M0 dStar ks) (Polynomial R) :=
    fun b₁ b₂ => (if b₁ = b₂ then 1 else 0) - Polynomial.X * Polynomial.C (A_vR (.inr b₁) (.inr b₂))
  have hMvR_blocks : M_vR = Matrix.fromBlocks M00 M01 M10 M11 := by
    apply Matrix.ext; intro s t
    cases s with
    | inl i => cases t with
      | inl j =>
        simp [M_vR, M00, Matrix.fromBlocks, Matrix.one_apply]
      | inr b =>
        simp [M_vR, M01, Matrix.fromBlocks]; ring
    | inr a => cases t with
      | inl j =>
        simp [M_vR, M10, Matrix.fromBlocks]; ring
      | inr b =>
        simp [M_vR, M11, Matrix.fromBlocks, Matrix.one_apply]
  let N11 := auxInv (R := R) L M0 dStar ks
  have hMN : M11 * N11 = 1 := aux_M11_mul_N11 L M0 dStar ks wsR acR vscR v0cR d0cR
  have hM11_det := aux_M11_det_eq_one L M0 dStar ks wsR acR vscR v0cR d0cR
  have hNM : N11 * M11 = 1 := by
    have hinv : M11⁻¹ = N11 := Matrix.inv_eq_right_inv hMN
    rw [← hinv]
    exact Matrix.nonsing_inv_mul M11 (by rw [hM11_det.1]; exact isUnit_one)
  let U_v : Matrix (Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks)
      (Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks) (Polynomial R) :=
    Matrix.fromBlocks 1 (-(M01 * N11)) 0 N11
  let V_v : Matrix (Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks)
      (Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks) (Polynomial R) :=
    Matrix.fromBlocks 1 0 (-(N11 * M10)) 1
  have hU_det : U_v.det = 1 := by
    dsimp [U_v]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, hM11_det.2]
  have hV_det : V_v.det = 1 := by
    dsimp [V_v]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  let IB_R : Matrix (Fin (r + 2)) (Fin (r + 2)) (Polynomial R) := M00 - M01 * N11 * M10
  have hUMV : U_v * M_vR * V_v = Matrix.fromBlocks IB_R 0 0 1 := by
    rw [hMvR_blocks]
    dsimp [U_v, V_v, IB_R]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1 <;> simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, Matrix.neg_mul, Matrix.mul_neg]
    · -- (0, 0) block: M00 - M01*N11*M10 + (M01 - M01*N11*M11)*(-N11*M10) = M00 - M01*N11*M10
      rw [Matrix.mul_assoc M01 N11 M11, hNM, Matrix.mul_one, add_neg_cancel, Matrix.zero_mul,
        neg_zero, add_zero, sub_eq_add_neg, Matrix.mul_assoc]
    · -- (0, 1) block: M01 - M01 * N11 * M11 = 0
      rw [Matrix.mul_assoc M01 N11 M11, hNM, Matrix.mul_one, add_neg_cancel]
    · -- (1, 0) block: N11 * M10 - (N11 * M11) * (N11 * M10) = 0
      rw [hNM, Matrix.one_mul, add_neg_cancel]
    · -- (1, 1) block: N11 * M11 = 1
      exact hNM
  -- Show IB_R maps via R.subtype to bidiagIB L ks ws a vs v0 d0!
  have hIB_map : ∀ i j : Fin (r + 2), (IB_R i j).map R.subtype = bidiagIB L ks ws a vs v0 d0 i j := by
    intro i j
    have hschur := schur_complement_eq_bidiagIB (R := R) L M0 dStar hL2 hdStar hM0_L hM0_d
      ks hks_pos hks_le wsR acR vscR v0cR d0cR
      (Subtype.ext ha_0) (fun m hm => Subtype.ext (ha_deg m hm))
      (fun idx m hm => Subtype.ext (hvs_deg idx m hm))
      (fun m hm => Subtype.ext (hv0_deg m hm))
      (Subtype.ext hd0_0) (fun m hm => Subtype.ext (hd0_deg m hm)) i j
    change ((M00 - M01 * N11 * M10) i j).map R.subtype = _
    rw [hschur]
    have haP_map : (∑ m ∈ Finset.range L, Polynomial.C (acR m) * Polynomial.X ^ m).map R.subtype = a := by
      rw [Polynomial.map_sum]
      ext m
      rw [Polynomial.finsetSum_coeff]
      by_cases hm : m < L
      · rw [Finset.sum_eq_single m]
        · simp [acR]
        · intro b _ hbm; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hbm]
        · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
      · rw [Finset.sum_eq_zero, ha_deg m (by omega)]
        intro b hb
        have hbm : b ≠ m := by have := Finset.mem_range.mp hb; omega
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hbm]
    have hvsP_map : ∀ idx : Fin r,
        (∑ m ∈ Finset.range (ks idx), Polynomial.C (vscR idx m) * Polynomial.X ^ m).map R.subtype = vs idx := by
      intro idx
      rw [Polynomial.map_sum]
      ext m
      rw [Polynomial.finsetSum_coeff]
      by_cases hm : m < ks idx
      · rw [Finset.sum_eq_single m]
        · simp [vscR]
        · intro b _ hbm; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hbm]
        · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
      · rw [Finset.sum_eq_zero, hvs_deg idx m (by omega)]
        intro b hb
        have hbm : b ≠ m := by have := Finset.mem_range.mp hb; omega
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hbm]
    have hv0P_map : (∑ m ∈ Finset.range dStar, Polynomial.C (v0cR m) * Polynomial.X ^ m).map R.subtype = v0 := by
      rw [Polynomial.map_sum]
      ext m
      rw [Polynomial.finsetSum_coeff]
      by_cases hm : m < dStar
      · rw [Finset.sum_eq_single m]
        · simp [v0cR]
        · intro b _ hbm; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hbm]
        · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
      · rw [Finset.sum_eq_zero, hv0_deg m (by omega)]
        intro b hb
        have hbm : b ≠ m := by have := Finset.mem_range.mp hb; omega
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hbm]
    have hd0P_map : (∑ m ∈ Finset.range (dStar + 1), Polynomial.C (d0cR m) * Polynomial.X ^ m).map R.subtype = d0 := by
      rw [Polynomial.map_sum]
      ext m
      rw [Polynomial.finsetSum_coeff]
      by_cases hm : m < dStar + 1
      · rw [Finset.sum_eq_single m]
        · simp [d0cR]
        · intro b _ hbm; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hbm]
        · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
      · rw [Finset.sum_eq_zero, hd0_deg m (by omega)]
        intro b hb
        have hbm : b ≠ m := by have := Finset.mem_range.mp hb; omega
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hbm]
    unfold bidiagIB
    split_ifs <;> simp [haP_map, hvsP_map, hv0P_map, hd0P_map, wsR]
  -- Define A_R := M_vR.reindex e e, verify A_R maps to charMatRecip A, GL-equiv, and det = q!
  let A_R : Matrix (Fin D) (Fin D) (Polynomial R) := M_vR.reindex e e
  have hAR_map : ∀ i j : Fin D, (A_R i j).map R.subtype = charMatRecip A i j := by
    intro i j
    dsimp [A_R, M_vR, charMatRecip, A, A_v]
    simp only [Matrix.one_apply, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, Equiv.apply_eq_iff_eq]
    split_ifs <;> simp
  have hGL : IsGLEquiv R
      (A_R.reindex (finCongr hD_eq.symm) (finCongr hD_eq.symm))
      (padWithId (D - (r + 2)) IB_R) := by
    let U_fin := U_v.reindex e_sum e_sum
    let V_fin := V_v.reindex e_sum e_sum
    refine ⟨U_fin, V_fin, ?_, ?_, ?_⟩
    · rw [Matrix.det_reindex_self, hU_det]; exact isUnit_one
    · rw [Matrix.det_reindex_self, hV_det]; exact isUnit_one
    · have hA_reindex : A_R.reindex (finCongr hD_eq.symm) (finCongr hD_eq.symm) =
          M_vR.reindex e_sum e_sum := by
        apply Matrix.ext; intro i j; simp [A_R, e]
      rw [hA_reindex]
      have hre_mul : ∀ (X Y : Matrix (Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks)
            (Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks) (Polynomial R)),
          X.reindex e_sum e_sum * Y.reindex e_sum e_sum = (X * Y).reindex e_sum e_sum := by
        intro X Y
        apply Matrix.ext; intro i j
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact Equiv.sum_comp e_sum.symm (fun k => X (e_sum.symm i) k * Y k (e_sum.symm j))
      have hmul_re : U_fin * M_vR.reindex e_sum e_sum * V_fin =
          (U_v * M_vR * V_v).reindex e_sum e_sum := by
        change U_v.reindex e_sum e_sum * M_vR.reindex e_sum e_sum * V_v.reindex e_sum e_sum = _
        rw [hre_mul, hre_mul]
      rw [hmul_re, hUMV]
      apply Matrix.ext; intro i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, padWithId]
      have he_inl : ∀ k : Fin ((r + 2) + (D - (r + 2))), (hk : k.val < r + 2) →
          e_sum.symm k = .inl ⟨k.val, hk⟩ := by
        intro k hk
        have h1 : finSumFinEquiv.symm k = Sum.inl ⟨k.val, hk⟩ := by
          apply finSumFinEquiv.injective
          simp [finSumFinEquiv_apply_left]
        show ((Equiv.sumCongr (Equiv.refl _) e_aux).symm (finSumFinEquiv.symm k)) = .inl ⟨k.val, hk⟩
        rw [h1]; rfl
      have he_inr : ∀ k : Fin ((r + 2) + (D - (r + 2))), (hk : ¬ k.val < r + 2) →
          e_sum.symm k = .inr (e_aux.symm ⟨k.val - (r + 2), by omega⟩) := by
        intro k hk
        have h1 : finSumFinEquiv.symm k = Sum.inr ⟨k.val - (r + 2), by omega⟩ := by
          apply finSumFinEquiv.injective
          simp [finSumFinEquiv_apply_right, Nat.add_sub_of_le (by omega : r + 2 ≤ k.val)]
        show ((Equiv.sumCongr (Equiv.refl _) e_aux).symm (finSumFinEquiv.symm k)) =
          .inr (e_aux.symm ⟨k.val - (r + 2), by omega⟩)
        rw [h1]; rfl
      by_cases hi : i.val < r + 2
      · by_cases hj : j.val < r + 2
        · rw [he_inl i hi, he_inl j hj]; simp [hi, hj]
        · rw [he_inl i hi, he_inr j hj]; simp [hi, hj]
      · by_cases hj : j.val < r + 2
        · have hij : i ≠ j := fun h => hi (h ▸ hj)
          rw [he_inr i hi, he_inl j hj]; simp [hi, hij]
        · rw [he_inr i hi, he_inr j hj]
          simp only [hi, dite_false, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Equiv.apply_eq_iff_eq]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : (⟨i.val - (r + 2), by omega⟩ : Fin (D - (r + 2))) ≠ ⟨j.val - (r + 2), by omega⟩ := by
              intro h; apply hij; apply Fin.ext
              have := congrArg Fin.val h; dsimp at this; omega
            simp [hij, hne]
  have hdet_A : (charMatRecip A).det = q := by
    let φ : Polynomial R →+* Polynomial ℝ := Polynomial.mapRingHom R.subtype
    have hmap_det : (charMatRecip A).det = φ A_R.det := by
      have hM : charMatRecip A = A_R.map φ := by
        apply Matrix.ext; intro i j; exact (hAR_map i j).symm
      rw [hM]
      exact (RingHom.map_det φ A_R).symm
    have hAR_det : A_R.det = IB_R.det := by
      change (M_vR.reindex e e).det = IB_R.det
      rw [Matrix.det_reindex_self]
      have h1 := congrArg Matrix.det hUMV
      rw [Matrix.det_mul, Matrix.det_mul, hU_det, hV_det, one_mul, mul_one,
        Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at h1
      exact h1
    have hIB_det : φ IB_R.det = q := by
      have hM : bidiagIB L ks ws a vs v0 d0 = IB_R.map φ := by
        apply Matrix.ext; intro i j; exact (hIB_map i j).symm
      rw [← hdet, hM]
      exact RingHom.map_det φ IB_R
    rw [hmap_det, hAR_det]
    exact hIB_det
  -- 3. Untouched length-1 self-loops!
  have hself_loop : ∀ j : Fin r, ks j = 1 →
      ∀ hidx : j.val + 1 < D, A ⟨j.val + 1, hidx⟩ ⟨j.val + 1, hidx⟩ = ws j := by
    intro j hkj hidx
    have he_eq : e (.inl ⟨j.val + 1, by omega⟩) = ⟨j.val + 1, hidx⟩ := by
      apply Fin.ext; simp [e, e_sum, finSumFinEquiv_apply_left]
    have he_symm : e.symm ⟨j.val + 1, hidx⟩ = .inl ⟨j.val + 1, by omega⟩ :=
      e.symm_apply_eq.mpr he_eq.symm
    change A_v (e.symm ⟨j.val + 1, hidx⟩) (e.symm ⟨j.val + 1, hidx⟩) = ws j
    rw [he_symm]
    change (A_vR (.inl ⟨j.val + 1, by omega⟩) (.inl ⟨j.val + 1, by omega⟩) : ℝ) = ws j
    dsimp [A_vR, subdivAdj]
    have hjr : j.val ≠ r := by omega
    simp [hjr, hkj, wsR]
  -- 4. Primitivity of A (proved on A_v via hub vertex vStar = .inl (Fin.last (r + 1)), then transported along e!).
  have hAv_prim : IsPrimitive A := by
    -- Transport walks between A_v and A via e: (A^m) (e s) (e t) = (A_v^m) s t.
    have hpow_reindex : ∀ (m : ℕ) (s t : Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks),
        (A ^ m) (e s) (e t) = (A_v ^ m) s t := by
      intro m
      have hre : A ^ m = (A_v ^ m).reindex e e := by
        induction m with
        | zero => apply Matrix.ext; intro i j; simp [Matrix.one_apply]
        | succ m ih =>
          rw [pow_succ, pow_succ, ih]
          apply Matrix.ext; intro i j
          simp only [A, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
          exact Equiv.sum_comp e.symm (fun k => (A_v ^ m) (e.symm i) k * A_v k (e.symm j))
      intro s t
      rw [hre]
      simp
    -- Helper: single positive edge gives 0 < (A_v ^ 1) s t.
    have hedge : ∀ s t, 0 < A_v s t → 0 < (A_v ^ 1) s t := by
      intro s t h; simpa using h
    -- Helper: chain walk along `Fin n` forward/backward.
    have hchain_y : ∀ m : Fin (M0 - 1), 0 < (A_v ^ (m.val + 1)) (.inr (.y m)) (.inl 0) := by
      intro ⟨k, hk⟩
      induction k with
      | zero =>
        apply hedge
        change 0 < (A_vR (.inr (.y ⟨0, hk⟩)) (.inl 0) : ℝ)
        simp [A_vR, subdivAdj]
      | succ k ih =>
        have hstep : 0 < A_v (.inr (.y ⟨k + 1, hk⟩)) (.inr (.y ⟨k, by omega⟩)) := by
          change 0 < (A_vR (.inr (.y ⟨k + 1, hk⟩)) (.inr (.y ⟨k, by omega⟩)) : ℝ)
          simp [A_vR, subdivAdj]
        have hwalk := matrix_pow_pos_mul A_v hAv_nonneg (hedge _ _ hstep) (ih (by omega))
        simpa [add_comm] using hwalk
    have hchain_u : ∀ m : Fin (dStar - 1),
        0 < (A_v ^ (m.val + 1)) (.inr (.u m)) (.inl ⟨r + 1, by omega⟩) := by
      intro ⟨k, hk⟩
      induction k with
      | zero =>
        apply hedge
        change 0 < (A_vR (.inr (.u ⟨0, hk⟩)) (.inl ⟨r + 1, by omega⟩) : ℝ)
        simp [A_vR, subdivAdj]
      | succ k ih =>
        have hstep : 0 < A_v (.inr (.u ⟨k + 1, hk⟩)) (.inr (.u ⟨k, by omega⟩)) := by
          change 0 < (A_vR (.inr (.u ⟨k + 1, hk⟩)) (.inr (.u ⟨k, by omega⟩)) : ℝ)
          simp [A_vR, subdivAdj]
        have hwalk := matrix_pow_pos_mul A_v hAv_nonneg (hedge _ _ hstep) (ih (by omega))
        simpa [add_comm] using hwalk
    -- Walk from .inl 0 to .inl 1 (via X chain, length L - 1):
    have hwalk_0_1 : 0 < (A_v ^ (L - 1)) (.inl 0) (.inl ⟨1, by omega⟩) := by
      by_cases hL3 : 3 ≤ L
      · -- 0 -> x 0 -> ... -> x (L - 3) -> 1
        have hx_from0 : ∀ k : ℕ, (hk : k < L - 2) → 0 < (A_v ^ (k + 1)) (.inl 0) (.inr (.x ⟨k, hk⟩)) := by
          intro k
          induction k with
          | zero =>
            intro hk
            apply hedge
            change 0 < (A_vR (.inl 0) (.inr (.x ⟨0, hk⟩)) : ℝ)
            simp [A_vR, subdivAdj]
          | succ k ih =>
            intro hk
            have hstep : 0 < A_v (.inr (.x ⟨k, by omega⟩)) (.inr (.x ⟨k + 1, hk⟩)) := by
              change 0 < (A_vR (.inr (.x ⟨k, by omega⟩)) (.inr (.x ⟨k + 1, hk⟩)) : ℝ)
              simp [A_vR, subdivAdj]
            exact matrix_pow_pos_mul A_v hAv_nonneg (ih (by omega)) (hedge _ _ hstep)
        have hlast : 0 < A_v (.inr (.x ⟨L - 3, by omega⟩)) (.inl ⟨1, by omega⟩) := by
          change 0 < (A_vR (.inr (.x ⟨L - 3, by omega⟩)) (.inl ⟨1, by omega⟩) : ℝ)
          simp [A_vR, subdivAdj, show L - 3 + 1 = L - 2 by omega]
        have htot := matrix_pow_pos_mul A_v hAv_nonneg (hx_from0 (L - 3) (by omega)) (hedge _ _ hlast)
        have hexp : L - 3 + 1 + 1 = L - 1 := by omega
        rwa [hexp] at htot
      · have hL_eq : L = 2 := by omega
        have hstep : 0 < A_v (.inl 0) (.inl ⟨1, by omega⟩) := by
          change 0 < (A_vR (.inl 0) (.inl ⟨1, by omega⟩) : ℝ)
          simp [A_vR, subdivAdj, hL_eq]
        have hexp : L - 1 = 1 := by omega
        rw [hexp]; exact hedge _ _ hstep
    -- Walk from .inl (j + 1) to .inl (j + 2) via Z_j (length ks j):
    have hwalk_step : ∀ j : Fin r,
        0 < (A_v ^ (ks j)) (.inl ⟨j.val + 1, by omega⟩) (.inl ⟨j.val + 2, by omega⟩) := by
      intro j
      by_cases hk2 : 2 ≤ ks j
      · have hz_from : ∀ k : ℕ, (hk : k < ks j - 1) →
            0 < (A_v ^ (k + 1)) (.inl ⟨j.val + 1, by omega⟩) (.inr (.z j ⟨k, hk⟩)) := by
          intro k
          induction k with
          | zero =>
            intro hk
            apply hedge
            change 0 < (A_vR (.inl ⟨j.val + 1, by omega⟩) (.inr (.z j ⟨0, hk⟩)) : ℝ)
            simp [A_vR, subdivAdj]
          | succ k ih =>
            intro hk
            have hstep : 0 < A_v (.inr (.z j ⟨k, by omega⟩)) (.inr (.z j ⟨k + 1, hk⟩)) := by
              change 0 < (A_vR (.inr (.z j ⟨k, by omega⟩)) (.inr (.z j ⟨k + 1, hk⟩)) : ℝ)
              simp [A_vR, subdivAdj]
            exact matrix_pow_pos_mul A_v hAv_nonneg (ih (by omega)) (hedge _ _ hstep)
        have hlast : 0 < A_v (.inr (.z j ⟨ks j - 2, by omega⟩)) (.inl ⟨j.val + 2, by omega⟩) := by
          change 0 < (A_vR (.inr (.z j ⟨ks j - 2, by omega⟩)) (.inl ⟨j.val + 2, by omega⟩) : ℝ)
          dsimp [A_vR, subdivAdj]
          have h1 : ks j - 2 + 1 = ks j - 1 := by omega
          have h2 : j.val + 2 ≠ j.val + 1 := by omega
          simp [h1]
        have htot := matrix_pow_pos_mul A_v hAv_nonneg (hz_from (ks j - 2) (by omega)) (hedge _ _ hlast)
        have hexp : ks j - 2 + 1 + 1 = ks j := by omega
        rwa [hexp] at htot
      · have hk1 : ks j = 1 := by have := hks_pos j; omega
        have hstep : 0 < A_v (.inl ⟨j.val + 1, by omega⟩) (.inl ⟨j.val + 2, by omega⟩) := by
          change 0 < (A_vR (.inl ⟨j.val + 1, by omega⟩) (.inl ⟨j.val + 2, by omega⟩) : ℝ)
          dsimp [A_vR, subdivAdj]
          have hjr : j.val ≠ r := by omega
          have h5 : j.val + 2 = j.val + 1 + 1 := by omega
          simp [hjr, h5, hk1]
        rw [hk1]; exact hedge _ _ hstep
    -- Walk from .inl (r + 1) to .inl 0 (length 1, weight v0.coeff 0 > 0):
    have hwalk_R_0 : 0 < (A_v ^ 1) (.inl ⟨r + 1, by omega⟩) (.inl 0) := by
      apply hedge
      change 0 < (A_vR (.inl ⟨r + 1, by omega⟩) (.inl 0) : ℝ)
      dsimp [A_vR, subdivAdj]
      have h1 : r + 1 ≠ 0 := by omega
      have h2 : (0 : ℕ) ≠ r + 1 := by omega
      simp [v0cR, hv0_0]
    -- Spine reachability between any two base vertices i₁, i₂ : Fin (r + 2):
    have hbase_step : ∀ t : ℕ, (ht : t < r + 1) →
        ∃ m : ℕ, 1 ≤ m ∧ 0 < (A_v ^ m) (.inl ⟨t, by omega⟩) (.inl ⟨t + 1, by omega⟩) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0; exact ⟨L - 1, by omega, hwalk_0_1⟩
      · exact ⟨ks ⟨t - 1, by omega⟩, hks_pos _, by simpa [show t - 1 + 1 = t by omega, show t - 1 + 2 = t + 1 by omega] using hwalk_step ⟨t - 1, by omega⟩⟩
    have hbase_le : ∀ a b : ℕ, (ha : a ≤ b) → (hb : b < r + 2) →
        ∃ m : ℕ, (a < b → 1 ≤ m) ∧ 0 < (A_v ^ m) (.inl ⟨a, by omega⟩) (.inl ⟨b, hb⟩) := by
      intro a b ha hb
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0
        exact ⟨0, fun h => absurd rfl h.ne, by simp⟩
      | succ b ih =>
        by_cases hab : a = b + 1
        · subst hab
          exact ⟨0, fun h => absurd rfl h.ne, by simp⟩
        · rcases ih (by omega) (by omega) with ⟨m1, _, hm1⟩
          rcases hbase_step b (by omega) with ⟨m2, hm2_1, hm2⟩
          exact ⟨m1 + m2, fun _ => by omega, matrix_pow_pos_mul A_v hAv_nonneg hm1 hm2⟩
    -- Every base vertex reaches vStar = .inl (r + 1) in ≥ 1 steps, and vStar reaches every base vertex in ≥ 1 steps!
    let vStar : Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks := .inl ⟨r + 1, by omega⟩
    have hbase_to_vStar : ∀ i : Fin (r + 2), ∃ m : ℕ, 1 ≤ m ∧ 0 < (A_v ^ m) (.inl i) vStar := by
      intro i
      by_cases hiR : i.val = r + 1
      · have hieq : i = ⟨r + 1, by omega⟩ := Fin.ext hiR
        rw [hieq]
        rcases hbase_le 0 (r + 1) (Nat.zero_le _) (by omega) with ⟨m, hm1, hmpos⟩
        exact ⟨1 + m, by omega, matrix_pow_pos_mul A_v hAv_nonneg hwalk_R_0 hmpos⟩
      · rcases hbase_le i.val (r + 1) (by omega) (by omega) with ⟨m, hm1, hmpos⟩
        exact ⟨m, hm1 (by omega), hmpos⟩
    have hvStar_to_base : ∀ j : Fin (r + 2), ∃ m : ℕ, 1 ≤ m ∧ 0 < (A_v ^ m) vStar (.inl j) := by
      intro j
      rcases hbase_le 0 j.val (Nat.zero_le _) j.isLt with ⟨m, _, hmpos⟩
      exact ⟨1 + m, by omega, matrix_pow_pos_mul A_v hAv_nonneg hwalk_R_0 hmpos⟩
    -- Every vertex reaches vStar in ≥ 1 steps:
    have hall_to_vStar : ∀ s : Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks,
        ∃ m : ℕ, 1 ≤ m ∧ 0 < (A_v ^ m) s vStar := by
      intro s
      cases s with
      | inl i => exact hbase_to_vStar i
      | inr a' =>
        cases a' with
        | y m =>
          rcases hbase_to_vStar 0 with ⟨m2, hm2_1, hm2⟩
          exact ⟨(m.val + 1) + m2, by omega, matrix_pow_pos_mul A_v hAv_nonneg (hchain_y m) hm2⟩
        | x m =>
          -- Walk x m -> ... -> x (L - 3) -> base 1 -> vStar!
          have hx_to1 : ∀ d : ℕ, ∀ m : Fin (L - 2), m.val + d = L - 2 →
              0 < (A_v ^ d) (.inr (.x m)) (.inl ⟨1, by omega⟩) := by
            intro d
            induction d with
            | zero => intro m hm; have := m.isLt; omega
            | succ d ih =>
              intro m hm
              cases d with
              | zero =>
                apply hedge
                change 0 < (A_vR (.inr (.x m)) (.inl ⟨1, by omega⟩) : ℝ)
                simp [A_vR, subdivAdj, show m.val + 1 = L - 2 by omega]
              | succ d' =>
                have hstep : 0 < A_v (.inr (.x m)) (.inr (.x ⟨m.val + 1, by omega⟩)) := by
                  change 0 < (A_vR (.inr (.x m)) (.inr (.x ⟨m.val + 1, by omega⟩)) : ℝ)
                  simp [A_vR, subdivAdj]
                have hrest := ih ⟨m.val + 1, by omega⟩ (by dsimp; omega)
                have hwalk := matrix_pow_pos_mul A_v hAv_nonneg (hedge _ _ hstep) hrest
                simpa [add_comm] using hwalk
          rcases hbase_to_vStar ⟨1, by omega⟩ with ⟨m2, hm2_1, hm2⟩
          exact ⟨(L - 2 - m.val) + m2, by omega,
            matrix_pow_pos_mul A_v hAv_nonneg (hx_to1 (L - 2 - m.val) m (by have := m.isLt; omega)) hm2⟩
        | z idx m =>
          have hz_to : ∀ d : ℕ, ∀ m : Fin (ks idx - 1), m.val + d = ks idx - 1 →
              0 < (A_v ^ d) (.inr (.z idx m)) (.inl ⟨idx.val + 2, by omega⟩) := by
            intro d
            induction d with
            | zero => intro m hm; have := m.isLt; omega
            | succ d ih =>
              intro m hm
              cases d with
              | zero =>
                apply hedge
                change 0 < (A_vR (.inr (.z idx m)) (.inl ⟨idx.val + 2, by omega⟩) : ℝ)
                dsimp [A_vR, subdivAdj]
                have h1 : m.val + 1 = ks idx - 1 := by omega
                have h2 : idx.val + 2 ≠ idx.val + 1 := by omega
                simp [h1]
              | succ d' =>
                have hstep : 0 < A_v (.inr (.z idx m)) (.inr (.z idx ⟨m.val + 1, by omega⟩)) := by
                  change 0 < (A_vR (.inr (.z idx m)) (.inr (.z idx ⟨m.val + 1, by omega⟩)) : ℝ)
                  simp [A_vR, subdivAdj]
                have hrest := ih ⟨m.val + 1, by omega⟩ (by dsimp; omega)
                have hwalk := matrix_pow_pos_mul A_v hAv_nonneg (hedge _ _ hstep) hrest
                simpa [add_comm] using hwalk
          rcases hbase_to_vStar ⟨idx.val + 2, by omega⟩ with ⟨m2, hm2_1, hm2⟩
          exact ⟨(ks idx - 1 - m.val) + m2, by omega,
            matrix_pow_pos_mul A_v hAv_nonneg (hz_to (ks idx - 1 - m.val) m (by have := m.isLt; omega)) hm2⟩
        | u m =>
          exact ⟨m.val + 1, by omega, hchain_u m⟩
    -- vStar reaches every vertex in ≥ 1 steps:
    have hvStar_to_all : ∀ t : Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks,
        ∃ m : ℕ, 1 ≤ m ∧ 0 < (A_v ^ m) vStar t := by
      intro t
      cases t with
      | inl j => exact hvStar_to_base j
      | inr b =>
        cases b with
        | y m =>
          -- Enter y (M0 - 2) via h_max_edge, then walk down y (M0 - 2) -> ... -> y m!
          have hy_top : ∃ m1 : ℕ, 1 ≤ m1 ∧ 0 < (A_v ^ m1) vStar (.inr (.y ⟨M0 - 2, by omega⟩)) := by
            rcases h_max_edge with ⟨hML, ha_pos⟩ | ⟨hMd, hv0_pos⟩
            · -- From vStar -> base 0 -> y (M0 - 2) with weight a.coeff (M0 - 2 + 2) = a.coeff (L - 1) > 0!
              have hedge_y : 0 < A_v (.inl 0) (.inr (.y ⟨M0 - 2, by omega⟩)) := by
                change 0 < (A_vR (.inl 0) (.inr (.y ⟨M0 - 2, by omega⟩)) : ℝ)
                have hidx : M0 - 2 + 2 = L - 1 := by omega
                simp [A_vR, subdivAdj, acR, hidx, ha_pos]
              exact ⟨1 + 1, by omega, matrix_pow_pos_mul A_v hAv_nonneg hwalk_R_0 (hedge _ _ hedge_y)⟩
            · -- From vStar = base (r+1) -> y (M0 - 2) with weight v0.coeff (M0 - 2 + 1) = v0.coeff (dStar - 1) > 0!
              have hedge_y : 0 < A_v vStar (.inr (.y ⟨M0 - 2, by omega⟩)) := by
                change 0 < (A_vR (.inl ⟨r + 1, by omega⟩) (.inr (.y ⟨M0 - 2, by omega⟩)) : ℝ)
                have h1 : r + 1 ≠ 0 := by omega
                have hidx : M0 - 2 + 1 = dStar - 1 := by omega
                simp [A_vR, subdivAdj, v0cR, hidx, hv0_pos]
              exact ⟨1, le_rfl, hedge _ _ hedge_y⟩
          have hy_down : ∀ d : ℕ, ∀ k : ℕ, (hk : k + d < M0 - 1) →
              0 < (A_v ^ d) (.inr (.y ⟨k + d, hk⟩)) (.inr (.y ⟨k, by omega⟩)) := by
            intro d
            induction d with
            | zero => intro k hk; simp
            | succ d ih =>
              intro k hk
              have hstep : 0 < A_v (.inr (.y ⟨k + d + 1, hk⟩)) (.inr (.y ⟨k + d, by omega⟩)) := by
                change 0 < (A_vR (.inr (.y ⟨k + d + 1, hk⟩)) (.inr (.y ⟨k + d, by omega⟩)) : ℝ)
                simp [A_vR, subdivAdj]
              have hwalk := matrix_pow_pos_mul A_v hAv_nonneg (hedge _ _ hstep) (ih k (by omega))
              have hexp : 1 + d = d + 1 := Nat.add_comm 1 d
              rwa [hexp] at hwalk
          rcases hy_top with ⟨m1, hm1_1, hm1⟩
          have hd_eq : m.val + (M0 - 2 - m.val) = M0 - 2 := by have := m.isLt; omega
          have hdown := hy_down (M0 - 2 - m.val) m.val (by omega)
          have hfin : (⟨m.val + (M0 - 2 - m.val), by omega⟩ : Fin (M0 - 1)) = ⟨M0 - 2, by omega⟩ :=
            Fin.ext hd_eq
          rw [hfin] at hdown
          exact ⟨m1 + (M0 - 2 - m.val), by omega, matrix_pow_pos_mul A_v hAv_nonneg hm1 hdown⟩
        | x m =>
          have hx_from0 : ∀ k : ℕ, (hk : k < L - 2) → 0 < (A_v ^ (k + 1)) (.inl 0) (.inr (.x ⟨k, hk⟩)) := by
            intro k
            induction k with
            | zero =>
              intro hk
              apply hedge
              change 0 < (A_vR (.inl 0) (.inr (.x ⟨0, hk⟩)) : ℝ)
              simp [A_vR, subdivAdj]
            | succ k ih =>
              intro hk
              have hstep : 0 < A_v (.inr (.x ⟨k, by omega⟩)) (.inr (.x ⟨k + 1, hk⟩)) := by
                change 0 < (A_vR (.inr (.x ⟨k, by omega⟩)) (.inr (.x ⟨k + 1, hk⟩)) : ℝ)
                simp [A_vR, subdivAdj]
              exact matrix_pow_pos_mul A_v hAv_nonneg (ih (by omega)) (hedge _ _ hstep)
          exact ⟨1 + (m.val + 1), by omega,
            matrix_pow_pos_mul A_v hAv_nonneg hwalk_R_0 (hx_from0 m.val m.isLt)⟩
        | z idx m =>
          have hz_from : ∀ k : ℕ, (hk : k < ks idx - 1) →
              0 < (A_v ^ (k + 1)) (.inl ⟨idx.val + 1, by omega⟩) (.inr (.z idx ⟨k, hk⟩)) := by
            intro k
            induction k with
            | zero =>
              intro hk
              apply hedge
              change 0 < (A_vR (.inl ⟨idx.val + 1, by omega⟩) (.inr (.z idx ⟨0, hk⟩)) : ℝ)
              simp [A_vR, subdivAdj]
            | succ k ih =>
              intro hk
              have hstep : 0 < A_v (.inr (.z idx ⟨k, by omega⟩)) (.inr (.z idx ⟨k + 1, hk⟩)) := by
                change 0 < (A_vR (.inr (.z idx ⟨k, by omega⟩)) (.inr (.z idx ⟨k + 1, hk⟩)) : ℝ)
                simp [A_vR, subdivAdj]
              exact matrix_pow_pos_mul A_v hAv_nonneg (ih (by omega)) (hedge _ _ hstep)
          rcases hvStar_to_base ⟨idx.val + 1, by omega⟩ with ⟨m1, hm1_1, hm1⟩
          exact ⟨m1 + (m.val + 1), by omega,
            matrix_pow_pos_mul A_v hAv_nonneg hm1 (hz_from m.val m.isLt)⟩
        | u m =>
          -- Enter u (dStar - 2) via d0.coeff dStar > 0, then walk down to u m!
          have hu_top : 0 < (A_v ^ 1) vStar (.inr (.u ⟨dStar - 2, by omega⟩)) := by
            apply hedge
            change 0 < (A_vR (.inl ⟨r + 1, by omega⟩) (.inr (.u ⟨dStar - 2, by omega⟩)) : ℝ)
            have hidx : dStar - 2 + 2 = dStar := by omega
            simp [A_vR, subdivAdj, d0cR, hidx, hd0_top]
          have hu_down : ∀ d : ℕ, ∀ k : ℕ, (hk : k + d < dStar - 1) →
              0 < (A_v ^ d) (.inr (.u ⟨k + d, hk⟩)) (.inr (.u ⟨k, by omega⟩)) := by
            intro d
            induction d with
            | zero => intro k hk; simp
            | succ d ih =>
              intro k hk
              have hstep : 0 < A_v (.inr (.u ⟨k + d + 1, hk⟩)) (.inr (.u ⟨k + d, by omega⟩)) := by
                change 0 < (A_vR (.inr (.u ⟨k + d + 1, hk⟩)) (.inr (.u ⟨k + d, by omega⟩)) : ℝ)
                simp [A_vR, subdivAdj]
              have hwalk := matrix_pow_pos_mul A_v hAv_nonneg (hedge _ _ hstep) (ih k (by omega))
              have hexp : 1 + d = d + 1 := Nat.add_comm 1 d
              rwa [hexp] at hwalk
          have hd_eq : m.val + (dStar - 2 - m.val) = dStar - 2 := by have := m.isLt; omega
          have hdown := hu_down (dStar - 2 - m.val) m.val (by omega)
          have hfin : (⟨m.val + (dStar - 2 - m.val), by omega⟩ : Fin (dStar - 1)) = ⟨dStar - 2, by omega⟩ :=
            Fin.ext hd_eq
          rw [hfin] at hdown
          exact ⟨1 + (dStar - 2 - m.val), by omega, matrix_pow_pos_mul A_v hAv_nonneg hu_top hdown⟩
    -- Every d with d0.coeff d > 0 yields a positive return walk of length d at vStar!
    have hd0_return : ∀ d : ℕ, 0 < d0.coeff d → 1 ≤ d ∧ 0 < (A_v ^ d) vStar vStar := by
      intro d hdpos
      have hd_ne0 : d ≠ 0 := fun h => by subst h; linarith [hd0_0]
      have hd_le : d ≤ dStar := by
        by_contra hgt; push Not at hgt; linarith [hd0_deg d hgt]
      refine ⟨by omega, ?_⟩
      by_cases hd1 : d = 1
      · subst hd1
        apply hedge
        change 0 < (A_vR (.inl ⟨r + 1, by omega⟩) (.inl ⟨r + 1, by omega⟩) : ℝ)
        have h1 : r + 1 ≠ 0 := by omega
        simp [A_vR, subdivAdj, d0cR, hdpos]
      · have hd2 : 2 ≤ d := by omega
        have hstep : 0 < A_v vStar (.inr (.u ⟨d - 2, by omega⟩)) := by
          change 0 < (A_vR (.inl ⟨r + 1, by omega⟩) (.inr (.u ⟨d - 2, by omega⟩)) : ℝ)
          have hidx : d - 2 + 2 = d := by omega
          simp [A_vR, subdivAdj, d0cR, hidx, hdpos]
        have hret := matrix_pow_pos_mul A_v hAv_nonneg (hedge _ _ hstep) (hchain_u ⟨d - 2, by omega⟩)
        have hexp : 1 + (d - 2 + 1) = d := by omega
        rwa [hexp] at hret
    -- Apply isPrimitive_of_hub to A with hub e vStar!
    refine isPrimitive_of_hub (by omega) A (fun i j => hAv_nonneg _ _) (e vStar) ?_ ?_ ?_ ?_
    · intro i
      rcases hall_to_vStar (e.symm i) with ⟨m, hm1, hm⟩
      refine ⟨m, hm1, ?_⟩
      rw [← e.apply_symm_apply i, hpow_reindex]
      exact hm
    · intro j
      rcases hvStar_to_all (e.symm j) with ⟨m, hm1, hm⟩
      refine ⟨m, hm1, ?_⟩
      rw [← e.apply_symm_apply j, hpow_reindex]
      exact hm
    · rcases hd0_return dStar hd0_top with ⟨h1, hpos⟩
      exact ⟨dStar, h1, by rw [hpow_reindex]; exact hpos⟩
    · intro g hg
      apply hd0_prim g
      intro d hdpos
      rcases hd0_return d hdpos with ⟨hd1, hpos⟩
      exact hg d hd1 (by rw [hpow_reindex]; exact hpos)
  exact ⟨A, hA_R, hAv_prim, hdet_A, ⟨A_R, IB_R, hD_eq, hAR_map, hIB_map, hGL⟩, hself_loop⟩

end BoyleHandelmanGSC.Companion
