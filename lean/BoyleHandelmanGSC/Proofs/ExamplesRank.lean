/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
public import BoyleHandelmanGSC.Defs.Construction
public import BoyleHandelmanGSC.Companion.Bidiag
public import BoyleHandelmanGSC.Proofs.VertexReplace
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

namespace BoyleHandelmanGSC.Examples

open BoyleHandelmanGSC
open BoyleHandelmanGSC.Companion

/-! ### Part 1: Pure-`Int` backward recurrence for `det(bidiagIB)` (`decide +kernel`) -/

def intPolyAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: intPolyAdd xs ys

def intPolySub : List ℤ → List ℤ → List ℤ
  | [], ys => ys.map (- ·)
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: intPolySub xs ys

def intPolyScale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (c * x) :: intPolyScale c xs

def intPolyShift (s : ℕ) (p : List ℤ) : List ℤ :=
  List.replicate s 0 ++ p

def intPolyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => intPolyAdd (intPolyScale x ys) (0 :: intPolyMul xs ys)

def intPolyEqZero : List ℤ → Bool
  | [] => true
  | x :: xs => (x == 0) && intPolyEqZero xs

def intPolyEq (p q : List ℤ) : Bool :=
  intPolyEqZero (intPolySub p q)

noncomputable def intPolyToReal : List ℤ → Polynomial ℝ
  | [] => 0
  | c :: rest => Polynomial.C (c : ℝ) + Polynomial.X * intPolyToReal rest

lemma intPolyToReal_nil : intPolyToReal [] = 0 := by simp [intPolyToReal]

lemma intPolyToReal_cons (c : ℤ) (rest : List ℤ) :
    intPolyToReal (c :: rest) = Polynomial.C (c : ℝ) + Polynomial.X * intPolyToReal rest := by
  simp [intPolyToReal]

lemma intPolyToReal_add (p q : List ℤ) :
    intPolyToReal (intPolyAdd p q) = intPolyToReal p + intPolyToReal q := by
  induction p generalizing q with
  | nil => simp [intPolyAdd, intPolyToReal]
  | cons x xs ih =>
    cases q with
    | nil => simp [intPolyAdd, intPolyToReal]
    | cons y ys =>
      simp only [intPolyAdd, intPolyToReal, Int.cast_add, map_add, ih ys]
      ring

lemma intPolyToReal_neg_map (q : List ℤ) :
    intPolyToReal (q.map (- ·)) = -intPolyToReal q := by
  induction q with
  | nil => simp [intPolyToReal]
  | cons y ys ih =>
    simp only [List.map_cons, intPolyToReal, Int.cast_neg, map_neg, ih]
    ring

lemma intPolyToReal_sub (p q : List ℤ) :
    intPolyToReal (intPolySub p q) = intPolyToReal p - intPolyToReal q := by
  induction p generalizing q with
  | nil => simp [intPolySub, intPolyToReal, intPolyToReal_neg_map]
  | cons x xs ih =>
    cases q with
    | nil => simp [intPolySub, intPolyToReal]
    | cons y ys =>
      simp only [intPolySub, intPolyToReal, Int.cast_sub, map_sub, ih ys]
      ring

lemma intPolyToReal_scale (c : ℤ) (p : List ℤ) :
    intPolyToReal (intPolyScale c p) = Polynomial.C (c : ℝ) * intPolyToReal p := by
  induction p with
  | nil => simp [intPolyScale, intPolyToReal]
  | cons x xs ih =>
    simp only [intPolyScale, intPolyToReal, Int.cast_mul, map_mul, ih]
    ring

lemma intPolyToReal_shift (s : ℕ) (p : List ℤ) :
    intPolyToReal (intPolyShift s p) = Polynomial.X ^ s * intPolyToReal p := by
  unfold intPolyShift
  induction s with
  | zero => simp
  | succ s ih =>
    simp only [List.replicate_succ, List.cons_append, intPolyToReal, Int.cast_zero, map_zero,
      zero_add, ih, pow_succ']
    ring

lemma intPolyToReal_mul (p q : List ℤ) :
    intPolyToReal (intPolyMul p q) = intPolyToReal p * intPolyToReal q := by
  induction p with
  | nil => simp [intPolyMul, intPolyToReal]
  | cons x xs ih =>
    simp only [intPolyMul, intPolyToReal_add, intPolyToReal_scale, intPolyToReal,
      Int.cast_zero, map_zero, zero_add, ih]
    ring

lemma intPolyToReal_eq_zero_of_eqZero {p : List ℤ} (h : intPolyEqZero p = true) :
    intPolyToReal p = 0 := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    simp only [intPolyEqZero, Bool.and_eq_true, beq_iff_eq] at h
    simp [intPolyToReal, h.1, ih h.2]

lemma intPolyToReal_eq_of_intPolyEq {p q : List ℤ} (h : intPolyEq p q = true) :
    intPolyToReal p = intPolyToReal q := by
  have h0 := intPolyToReal_eq_zero_of_eqZero h
  rw [intPolyToReal_sub] at h0
  exact sub_eq_zero.mp h0

/-- Backward recurrence on `List (ℕ × ℤ × ℤ × List ℤ)` computing `(S_Q, Q_int, B_int)` where
`intPolyToReal Q_int = S_Q * (∏ (1 - w_j t^{k_j})) * (1 - d0)` and
`intPolyToReal B_int = (D_v * S_Q) * B_real`. -/
def bidiagRecInt (S_d0 : ℤ) (q0_int b0_int : List ℤ) :
    List (ℕ × ℤ × ℤ × List ℤ) → ℤ × List ℤ × List ℤ
  | [] => (S_d0, q0_int, b0_int)
  | (k, wn, wd, vj_int) :: rest =>
    let res := bidiagRecInt S_d0 q0_int b0_int rest
    let sq := res.1
    let q := res.2.1
    let b := res.2.2
    let b_mid := intPolyAdd (intPolyMul vj_int q) (intPolyShift k b)
    let q_new := intPolySub (intPolyScale wd q) (intPolyScale wn (intPolyShift k q))
    let b_new := intPolyScale wd b_mid
    (wd * sq, q_new, b_new)

/-- Exact real backward recurrence matching `det_bidiagIB_eq` by induction on `r`. -/
private noncomputable def bidiagRecReal :
    (r : ℕ) → (Fin r → ℕ) → (Fin r → ℝ) → (Fin r → Polynomial ℝ) →
      Polynomial ℝ → Polynomial ℝ → Polynomial ℝ × Polynomial ℝ
  | 0, _, _, _, v0, d0 => (1 - d0, v0)
  | r + 1, ks, ws, vs, v0, d0 =>
    let tail := bidiagRecReal r (fun j => ks j.succ) (fun j => ws j.succ) (fun j => vs j.succ) v0 d0
    ((1 - Polynomial.C (ws 0) * Polynomial.X ^ (ks 0)) * tail.1,
     vs 0 * tail.1 + Polynomial.X ^ (ks 0) * tail.2)

private lemma bidiagRecReal_spec : ∀ (r : ℕ) (ks : Fin r → ℕ) (ws : Fin r → ℝ)
    (vs : Fin r → Polynomial ℝ) (v0 d0 : Polynomial ℝ),
    (bidiagRecReal r ks ws vs v0 d0).1 = cyclePoly ks ws * (1 - d0) ∧
    (bidiagRecReal r ks ws vs v0 d0).2 =
      (∑ j : Fin r,
        Polynomial.X ^ (∑ s : Fin r, if s.val < j.val then ks s else 0) * vs j *
        (∏ s : Fin r, if j.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
        (1 - d0)) +
      Polynomial.X ^ (∑ s : Fin r, ks s) * v0 := by
  intro r
  induction r with
  | zero =>
    intro ks ws vs v0 d0
    simp [bidiagRecReal, cyclePoly]
  | succ r ih =>
    intro ks ws vs v0 d0
    let ks' : Fin r → ℕ := fun j => ks j.succ
    let ws' : Fin r → ℝ := fun j => ws j.succ
    let vs' : Fin r → Polynomial ℝ := fun j => vs j.succ
    obtain ⟨hQ, hB⟩ := ih ks' ws' vs' v0 d0
    constructor
    · change (1 - Polynomial.C (ws 0) * Polynomial.X ^ (ks 0)) *
          (bidiagRecReal r ks' ws' vs' v0 d0).1 = _
      rw [hQ]
      unfold cyclePoly
      rw [Fin.prod_univ_succ]
      change (1 - Polynomial.C (ws 0) * Polynomial.X ^ (ks 0)) *
          ((∏ x : Fin r, (1 - Polynomial.C (ws x.succ) * Polynomial.X ^ (ks x.succ))) * (1 - d0)) = _
      ring
    · change vs 0 * (bidiagRecReal r ks' ws' vs' v0 d0).1 +
          Polynomial.X ^ (ks 0) * (bidiagRecReal r ks' ws' vs' v0 d0).2 = _
      rw [hQ, hB, Fin.sum_univ_succ]
      have h0_sum : (∑ s : Fin (r + 1), if s.val < (0 : Fin (r + 1)).val then ks s else 0) = 0 := by
        simp
      have h0_prod : (∏ s : Fin (r + 1),
          if (0 : Fin (r + 1)).val < s.val then
            (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) =
          cyclePoly ks' ws' := by
        rw [Fin.prod_univ_succ]
        simp only [lt_irrefl, ↓reduceIte, one_mul, cyclePoly]
        refine Finset.prod_congr rfl fun s _ => by simp [ks', ws']
      have htail_sum :
          Polynomial.X ^ (ks 0) *
            (∑ j : Fin r,
              Polynomial.X ^ (∑ s : Fin r, if s.val < j.val then ks' s else 0) * vs' j *
              (∏ s : Fin r, if j.val < s.val then (1 - Polynomial.C (ws' s) * Polynomial.X ^ (ks' s)) else 1) *
              (1 - d0)) =
          ∑ j : Fin r,
            Polynomial.X ^ (∑ s : Fin (r + 1), if s.val < j.succ.val then ks s else 0) * vs j.succ *
            (∏ s : Fin (r + 1), if j.succ.val < s.val then
                1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s) else 1) *
            (1 - d0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsum_j : (∑ s : Fin (r + 1), if s.val < j.succ.val then ks s else 0) =
            ks 0 + ∑ s : Fin r, if s.val < j.val then ks' s else 0 := by
          rw [Fin.sum_univ_succ]
          simp [ks']
        have hprod_j : (∏ s : Fin (r + 1), if j.succ.val < s.val then
              1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s) else 1) =
            ∏ s : Fin r, if j.val < s.val then
              1 - Polynomial.C (ws' s) * Polynomial.X ^ (ks' s) else 1 := by
          rw [Fin.prod_univ_succ]
          have hnot0 : ¬ j.succ.val < (0 : Fin (r + 1)).val := by simp
          simp only [hnot0, ↓reduceIte, one_mul]
          refine Finset.prod_congr rfl fun s _ => by simp [ks', ws']
        rw [hsum_j, hprod_j, pow_add]
        dsimp only [vs']
        ring
      have hsum_all : (∑ s : Fin (r + 1), ks s) = ks 0 + ∑ s : Fin r, ks' s :=
        Fin.sum_univ_succ ks
      rw [h0_sum, pow_zero, one_mul, h0_prod, hsum_all, mul_add, htail_sum, pow_add]
      ring

private theorem det_bidiagIB_eq_recReal {r : ℕ} (L : ℕ) (hL : 1 ≤ L) (ks : Fin r → ℕ) (ws : Fin r → ℝ)
    (a : Polynomial ℝ) (vs : Fin r → Polynomial ℝ) (v0 d0 : Polynomial ℝ) :
    (bidiagIB L ks ws a vs v0 d0).det =
      (1 - a) * (bidiagRecReal r ks ws vs v0 d0).1 -
        Polynomial.X ^ L * (bidiagRecReal r ks ws vs v0 d0).2 := by
  rw [det_bidiagIB_eq L hL ks ws a vs v0 d0]
  obtain ⟨hQ, hB⟩ := bidiagRecReal_spec r ks ws vs v0 d0
  rw [hQ, hB, mul_add, Finset.mul_sum]
  have hsum : ∑ j : Fin r,
      Polynomial.X ^ L *
        (Polynomial.X ^ (∑ s : Fin r, if s.val < j.val then ks s else 0) * vs j *
          (∏ s : Fin r, if j.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
          (1 - d0)) =
      ∑ j : Fin r,
        Polynomial.X ^ (L + ∑ s : Fin r, if s.val < j.val then ks s else 0) * vs j *
        (∏ s : Fin r, if j.val < s.val then (1 - Polynomial.C (ws s) * Polynomial.X ^ (ks s)) else 1) *
        (1 - d0) := by
    refine Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
  rw [hsum, pow_add]
  ring

private lemma bidiagRecInt_sound (D_v S_d0 : ℤ) (q0_int b0_int : List ℤ)
    (v0 d0 : Polynomial ℝ)
    (hq0 : intPolyToReal q0_int = Polynomial.C (S_d0 : ℝ) * (1 - d0))
    (hb0 : intPolyToReal b0_int = Polynomial.C ((D_v * S_d0 : ℤ) : ℝ) * v0) :
    ∀ (r : ℕ) (rows : List (ℕ × ℤ × ℤ × List ℤ))
      (ks : Fin r → ℕ) (ws : Fin r → ℝ) (vs : Fin r → Polynomial ℝ)
      (hlen : rows.length = r),
      (∀ (j : Fin r),
        let row := rows.get (j.cast hlen.symm)
        row.1 = ks j ∧
        (row.2.2.1 : ℝ) ≠ 0 ∧
        ws j = (row.2.1 : ℝ) / (row.2.2.1 : ℝ) ∧
        intPolyToReal row.2.2.2 = Polynomial.C (D_v : ℝ) * vs j) →
      let res := bidiagRecInt S_d0 q0_int b0_int rows
      intPolyToReal res.2.1 = Polynomial.C (res.1 : ℝ) * (bidiagRecReal r ks ws vs v0 d0).1 ∧
      intPolyToReal res.2.2 = Polynomial.C ((D_v * res.1 : ℤ) : ℝ) * (bidiagRecReal r ks ws vs v0 d0).2 := by
  intro r
  induction r with
  | zero =>
    intro rows ks ws vs hlen _
    cases rows with
    | nil => exact ⟨hq0, hb0⟩
    | cons _ _ => simp at hlen
  | succ r ih =>
    intro rows ks ws vs hlen hrows
    cases rows with
    | nil => simp at hlen
    | cons hd tl =>
      rcases hd with ⟨k0, wn0, wd0, vj0⟩
      have htl_len : tl.length = r := by simpa using hlen
      have h0 := hrows 0
      simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_zero, List.getElem_cons_zero] at h0
      rcases h0 with ⟨hk0, hwd0_ne, hw0, hv0⟩
      have htl_rows : ∀ j : Fin r,
          let row := tl.get (j.cast htl_len.symm)
          row.1 = ks j.succ ∧
          (row.2.2.1 : ℝ) ≠ 0 ∧
          ws j.succ = (row.2.1 : ℝ) / (row.2.2.1 : ℝ) ∧
          intPolyToReal row.2.2.2 = Polynomial.C (D_v : ℝ) * vs j.succ := by
        intro j
        simpa [List.get_eq_getElem] using hrows j.succ
      obtain ⟨hQ_tl, hB_tl⟩ := ih tl (fun j => ks j.succ) (fun j => ws j.succ) (fun j => vs j.succ) htl_len htl_rows
      set res := bidiagRecInt S_d0 q0_int b0_int tl
      set tail := bidiagRecReal r (fun j => ks j.succ) (fun j => ws j.succ) (fun j => vs j.succ) v0 d0
      dsimp only [bidiagRecInt, bidiagRecReal]
      have hwd_w : (wd0 : ℝ) * ws 0 = (wn0 : ℝ) := by
        rw [hw0, mul_div_cancel₀ _ hwd0_ne]
      have hCwd_w : Polynomial.C (wd0 : ℝ) * Polynomial.C (ws 0) = Polynomial.C (wn0 : ℝ) := by
        rw [← map_mul, hwd_w]
      constructor
      · rw [intPolyToReal_sub, intPolyToReal_scale, intPolyToReal_scale, intPolyToReal_shift, hQ_tl, hk0]
        push_cast
        rw [map_mul]
        linear_combination (Polynomial.C (res.1 : ℝ) * Polynomial.X ^ (ks 0) * tail.1) * hCwd_w
      · rw [intPolyToReal_scale, intPolyToReal_add, intPolyToReal_mul, intPolyToReal_shift,
          hv0, hQ_tl, hB_tl, hk0]
        push_cast
        simp only [map_mul]
        ring

/-- Master kernel-verified `det(bidiagIB)` theorem via `bidiagRecInt`. -/
def checkBidiagDetInt (L : ℕ) (D_a D_v S_d0 D_tgt : ℤ)
    (oneMinusA_int q0_int b0_int tgt_int : List ℤ)
    (rows : List (ℕ × ℤ × ℤ × List ℤ)) : Bool :=
  let res := bidiagRecInt S_d0 q0_int b0_int rows
  let sq := res.1
  let det_int := intPolySub
    (intPolyScale D_v (intPolyMul oneMinusA_int res.2.1))
    (intPolyScale D_a (intPolyShift L res.2.2))
  decide (0 < D_a) && decide (0 < D_v) && decide (0 < D_tgt) && decide (0 < sq) &&
    intPolyEq (intPolyScale D_tgt det_int) (intPolyScale (D_a * D_v * sq) tgt_int)

theorem det_bidiagIB_eq_of_checkBidiagDetInt {r : ℕ} (L : ℕ) (hL : 1 ≤ L)
    (ks : Fin r → ℕ) (ws : Fin r → ℝ)
    (a : Polynomial ℝ) (vs : Fin r → Polynomial ℝ) (v0 d0 tgt : Polynomial ℝ)
    (D_a D_v S_d0 D_tgt : ℤ)
    (oneMinusA_int q0_int b0_int tgt_int : List ℤ)
    (rows : List (ℕ × ℤ × ℤ × List ℤ))
    (ha_int : intPolyToReal oneMinusA_int = Polynomial.C (D_a : ℝ) * (1 - a))
    (hq0_int : intPolyToReal q0_int = Polynomial.C (S_d0 : ℝ) * (1 - d0))
    (hb0_int : intPolyToReal b0_int = Polynomial.C ((D_v * S_d0 : ℤ) : ℝ) * v0)
    (htgt_int : intPolyToReal tgt_int = Polynomial.C (D_tgt : ℝ) * tgt)
    (hlen : rows.length = r)
    (hrows : ∀ (j : Fin r),
      let row := rows.get (j.cast hlen.symm)
      row.1 = ks j ∧
      (row.2.2.1 : ℝ) ≠ 0 ∧
      ws j = (row.2.1 : ℝ) / (row.2.2.1 : ℝ) ∧
      intPolyToReal row.2.2.2 = Polynomial.C (D_v : ℝ) * vs j)
    (hchk : checkBidiagDetInt L D_a D_v S_d0 D_tgt oneMinusA_int q0_int b0_int tgt_int rows = true) :
    (bidiagIB L ks ws a vs v0 d0).det = tgt := by
  unfold checkBidiagDetInt at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hDa_pos, hDv_pos⟩, hDtgt_pos⟩, hsq_pos⟩, hEq⟩
  obtain ⟨hQ, hB⟩ := bidiagRecInt_sound D_v S_d0 q0_int b0_int v0 d0 hq0_int hb0_int r rows ks ws vs hlen hrows
  have hpoly := intPolyToReal_eq_of_intPolyEq hEq
  rw [intPolyToReal_scale, intPolyToReal_sub, intPolyToReal_scale, intPolyToReal_mul,
    intPolyToReal_scale, intPolyToReal_shift, ha_int, hQ, hB,
    intPolyToReal_scale, htgt_int] at hpoly
  set sq := (bidiagRecInt S_d0 q0_int b0_int rows).1
  have hscale_ne : ((D_tgt : ℝ) * (D_a : ℝ) * (D_v : ℝ) * (sq : ℝ)) ≠ 0 := by
    have h1 : (0 : ℝ) < (D_a : ℝ) := by exact_mod_cast hDa_pos
    have h2 : (0 : ℝ) < (D_v : ℝ) := by exact_mod_cast hDv_pos
    have h3 : (0 : ℝ) < (D_tgt : ℝ) := by exact_mod_cast hDtgt_pos
    have h4 : (0 : ℝ) < (sq : ℝ) := by exact_mod_cast hsq_pos
    positivity
  have hC_ne : Polynomial.C ((D_tgt : ℝ) * (D_a : ℝ) * (D_v : ℝ) * (sq : ℝ)) ≠ 0 :=
    Polynomial.C_ne_zero.mpr hscale_ne
  rw [det_bidiagIB_eq_recReal L hL ks ws a vs v0 d0]
  apply mul_left_cancel₀ hC_ne
  push_cast at hpoly
  simp only [map_mul] at hpoly ⊢
  linear_combination hpoly

/-! ### Part 2: `is25Smooth` membership in `zHalfGamma (1 / 10)` -/

def is25SmoothAux : ℕ → ℕ → Bool
  | 0, n => n == 1
  | fuel + 1, n =>
    if n == 0 then false
    else if n == 1 then true
    else if n % 2 == 0 then is25SmoothAux fuel (n / 2)
    else if n % 5 == 0 then is25SmoothAux fuel (n / 5)
    else false

def is25Smooth (n : ℕ) : Bool :=
  is25SmoothAux (n.log2 + 2) n

lemma inv_two_mem_zHalfGamma_one_tenth : (1 / 2 : ℝ) ∈ zHalfGamma (1 / 10 : ℝ) :=
  Subring.subset_closure (Set.mem_insert _ _)

lemma inv_five_mem_zHalfGamma_one_tenth : (1 / 5 : ℝ) ∈ zHalfGamma (1 / 10 : ℝ) := by
  have h10 : (1 / 10 : ℝ) ∈ zHalfGamma (1 / 10 : ℝ) :=
    Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h2 : (2 : ℝ) ∈ zHalfGamma (1 / 10 : ℝ) := by
    have : (2 : ℝ) = 1 + 1 := by norm_num
    rw [this]; exact (zHalfGamma _).add_mem (zHalfGamma _).one_mem (zHalfGamma _).one_mem
  have heq : (1 / 5 : ℝ) = 2 * (1 / 10 : ℝ) := by norm_num
  rw [heq]; exact (zHalfGamma _).mul_mem h2 h10

private lemma inv_nat_mem_zHalfGamma_of_is25SmoothAux :
    ∀ (fuel n : ℕ), is25SmoothAux fuel n = true → ((n : ℝ)⁻¹) ∈ zHalfGamma (1 / 10 : ℝ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n h
    simp only [is25SmoothAux, beq_iff_eq] at h
    subst h; simp [(zHalfGamma _).one_mem]
  | succ fuel ih =>
    intro n h
    unfold is25SmoothAux at h
    by_cases hn0 : n = 0
    · simp [hn0] at h
    by_cases hn1 : n = 1
    · subst hn1; simp [(zHalfGamma _).one_mem]
    have hb0 : (n == 0) = false := beq_false_of_ne hn0
    have hb1 : (n == 1) = false := beq_false_of_ne hn1
    simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : n % 2 = 0
    · have hb2 : (n % 2 == 0) = true := beq_iff_eq.mpr h2
      simp only [hb2, ↓reduceIte] at h
      have hrec := ih (n / 2) h
      have hdiv : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by
        have : n = 2 * (n / 2) := by omega
        exact_mod_cast this
      rw [hdiv, mul_inv, show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num]
      exact (zHalfGamma _).mul_mem inv_two_mem_zHalfGamma_one_tenth hrec
    · have hb2 : (n % 2 == 0) = false := beq_false_of_ne h2
      simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h5 : n % 5 = 0
      · have hb5 : (n % 5 == 0) = true := beq_iff_eq.mpr h5
        simp only [hb5, ↓reduceIte] at h
        have hrec := ih (n / 5) h
        have hdiv : (n : ℝ) = 5 * ((n / 5 : ℕ) : ℝ) := by
          have : n = 5 * (n / 5) := by omega
          exact_mod_cast this
        rw [hdiv, mul_inv, show (5 : ℝ)⁻¹ = (1 / 5 : ℝ) by norm_num]
        exact (zHalfGamma _).mul_mem inv_five_mem_zHalfGamma_one_tenth hrec
      · have hb5 : (n % 5 == 0) = false := beq_false_of_ne h5
        simp [hb5] at h

lemma div_mem_zHalfGamma_one_tenth (num : ℤ) (den : ℕ) (hsm : is25Smooth den = true) :
    ((num : ℝ) / (den : ℝ)) ∈ zHalfGamma (1 / 10 : ℝ) := by
  rw [div_eq_mul_inv]
  exact (zHalfGamma _).mul_mem (intCast_mem _ num)
    (inv_nat_mem_zHalfGamma_of_is25SmoothAux _ den hsm)

/-! ### Part 3: Rational rank via coprime charpoly factorization & `ker(vᵀ)` block basis -/

/-- Canonical ring isomorphism `ℚ ≃+* (⊥ : Subfield ℝ)`. -/
noncomputable def ratEquivBot : ℚ ≃+* (⊥ : Subfield ℝ) :=
  RingEquiv.ofBijective (algebraMap ℚ (⊥ : Subfield ℝ))
    ⟨RingHom.injective _, fun x => by
      have hle : (⊥ : Subfield ℝ) ≤ (algebraMap ℚ ℝ).fieldRange := bot_le
      have hx : (x : ℝ) ∈ (algebraMap ℚ ℝ).fieldRange := hle x.2
      rcases hx with ⟨q, hq⟩
      exact ⟨q, Subtype.ext hq⟩⟩

lemma ratEquivBot_coe (q : ℚ) : ((ratEquivBot q : (⊥ : Subfield ℝ)) : ℝ) = (q : ℝ) := by
  change ((algebraMap ℚ (⊥ : Subfield ℝ) q : (⊥ : Subfield ℝ)) : ℝ) = (q : ℝ)
  rfl

lemma charpoly_rat_of_hasNonzeroSpectrum {D k : ℕ}
    (M : Matrix (Fin D) (Fin D) ℚ) (Λ : Fin k → ℂ) (pQ : Polynomial ℚ)
    (hspec : HasNonzeroSpectrum (M.map (algebraMap ℚ ℝ)) Λ)
    (hpQ : pQ.map (algebraMap ℚ ℂ) = pPoly Λ) :
    M.charpoly = Polynomial.X ^ (D - k) * pQ := by
  have hmap : (M.map (algebraMap ℚ ℝ)).map Complex.ofReal = M.map (algebraMap ℚ ℂ) := by
    refine Matrix.ext fun i j => by simp
  have hchar : M.charpoly.map (algebraMap ℚ ℂ) = (Polynomial.X ^ (D - k) * pQ).map (algebraMap ℚ ℂ) := by
    rw [← Matrix.charpoly_map, ← hmap, hspec.2.2, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, hpQ]
  exact Polynomial.map_injective (algebraMap ℚ ℂ) (Rat.cast_injective) hchar

lemma aeval_matrix_toLin' {F : Type*} [Field F] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) F) (p : Polynomial F) :
    Matrix.toLin' (Polynomial.aeval M p) = Polynomial.aeval (Matrix.toLin' M) p :=
  (Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := F) (n := Fin d)).toAlgHom M p).symm

/-- Helper: map `aeval M r` along `ℚ → ℂ`. -/
private lemma map_aeval_matrix_rat_complex {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) (r : Polynomial ℚ) :
    (Polynomial.aeval M r).map (algebraMap ℚ ℂ) =
      Polynomial.aeval (M.map (algebraMap ℚ ℂ)) (r.map (algebraMap ℚ ℂ)) := by
  have hpow : ∀ n : ℕ, (M ^ n).map (algebraMap ℚ ℂ) = (M.map (algebraMap ℚ ℂ)) ^ n := by
    intro n; induction n with
    | zero => refine Matrix.ext fun a b => by by_cases h : a = b <;> simp [h]
    | succ n ih =>
      rw [pow_succ, pow_succ, ← ih]
      refine Matrix.ext fun a b => by simp [Matrix.mul_apply]
  induction r using Polynomial.induction_on' with
  | add r₁ r₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.map_add, map_add, ← ih₁, ← ih₂]
    refine Matrix.ext fun i j => by simp
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul]
    refine Matrix.ext fun i j => by
      have := congrFun (congrFun (hpow n) i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
      rw [map_mul, this]

/-- Helper: every complex root of `M.charpoly` for `M ∈ M_m(ℚ)` annihilated by `r ∈ ℚ[X]`
is a root of `r.map (algebraMap ℚ ℂ)`. -/
private lemma root_charpoly_matrix_of_aeval_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ)
    (r : Polynomial ℚ) (hMr : Polynomial.aeval M r = 0) :
    ∀ z : ℂ, z ∈ (M.charpoly.map (algebraMap ℚ ℂ)).roots → (r.map (algebraMap ℚ ℂ)).eval z = 0 := by
  let MC : Matrix (Fin m) (Fin m) ℂ := M.map (algebraMap ℚ ℂ)
  let rC : Polynomial ℂ := r.map (algebraMap ℚ ℂ)
  have hMC_char : MC.charpoly = M.charpoly.map (algebraMap ℚ ℂ) := Matrix.charpoly_map M (algebraMap ℚ ℂ)
  have hMC_aeval : Polynomial.aeval MC rC = 0 := by
    rw [← map_aeval_matrix_rat_complex M r, hMr]
    refine Matrix.ext fun i j => by simp
  have haeval_eig : ∀ (p : Polynomial ℂ) (z : ℂ) (w : Fin m → ℂ),
      MC.mulVec w = z • w → (Polynomial.aeval MC p).mulVec w = (p.eval z) • w := by
    intro p z w hMw
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [map_add, Matrix.add_mulVec, Polynomial.eval_add, add_smul, ih₁, ih₂]
    | monomial n c =>
      have hpow : ∀ k : ℕ, (MC ^ k).mulVec w = (z ^ k) • w := by
        intro k; induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ihk, Matrix.mulVec_smul, hMw, smul_smul, pow_succ, mul_comm]
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_mulVec, hpow, smul_smul, Polynomial.eval_monomial]
  intro z hz
  rw [← hMC_char] at hz
  have hisroot : MC.charpoly.eval z = 0 := (Polynomial.mem_roots MC.charpoly_monic.ne_zero).mp hz
  have hdet0 : (z • (1 : Matrix (Fin m) (Fin m) ℂ) - MC).det = 0 := by
    have hev : MC.charpoly.eval z = (z • (1 : Matrix (Fin m) (Fin m) ℂ) - MC).det := by
      unfold Matrix.charpoly Matrix.charmatrix
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1; refine Matrix.ext fun i j => ?_
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom]
      by_cases hij : i = j <;> simp [hij]
    rw [← hev]; exact hisroot
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨w, hw_ne, hw_eq⟩
  have hMw : MC.mulVec w = z • w := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw_eq
    exact hw_eq.symm
  have h0 : (rC.eval z) • w = 0 := by
    have h1 := haeval_eig rC z w hMw
    rw [hMC_aeval, Matrix.zero_mulVec] at h1
    exact h1.symm
  exact (smul_eq_zero.mp h0).resolve_right hw_ne

/-- `blockDiagMat` characteristic polynomial splits as the product of block charpolys. -/
private lemma charpoly_blockDiagMat {F : Type*} [Field F] {a b n : ℕ} (h : a + b = n)
    (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F) :
    (blockDiagMat h A B).charpoly = A.charpoly * B.charpoly := by
  let e : (Fin a ⊕ Fin b) ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  have hre : blockDiagMat h A B = (Matrix.fromBlocks A 0 0 B).reindex e e := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, blockDiagMat]
    by_cases hi : i.val < a <;> by_cases hj : j.val < a
    · have hsi : e.symm i = Sum.inl ⟨i.val, hi⟩ := by apply e.injective; simp [e]
      have hsj : e.symm j = Sum.inl ⟨j.val, hj⟩ := by apply e.injective; simp [e]
      simp [hi, hj, hsi, hsj]
    · have hj' : j.val - a < b := by omega
      have hsi : e.symm i = Sum.inl ⟨i.val, hi⟩ := by apply e.injective; simp [e]
      have hsj : e.symm j = Sum.inr ⟨j.val - a, hj'⟩ := by apply e.injective; simp [e, Fin.ext_iff]; omega
      simp [hi, hj, hsi, hsj]
    · have hi' : i.val - a < b := by omega
      have hsi : e.symm i = Sum.inr ⟨i.val - a, hi'⟩ := by apply e.injective; simp [e, Fin.ext_iff]; omega
      have hsj : e.symm j = Sum.inl ⟨j.val, hj⟩ := by apply e.injective; simp [e]
      simp [hi, hj, hsi, hsj]
    · have hi' : i.val - a < b := by omega
      have hj' : j.val - a < b := by omega
      have hsi : e.symm i = Sum.inr ⟨i.val - a, hi'⟩ := by apply e.injective; simp [e, Fin.ext_iff]; omega
      have hsj : e.symm j = Sum.inr ⟨j.val - a, hj'⟩ := by apply e.injective; simp [e, Fin.ext_iff]; omega
      simp [hi, hj, hi', hj', hsi, hsj]
  rw [hre, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]

lemma rank_aeval_of_charpoly_mul_coprime {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℚ) (p q : Polynomial ℚ)
    (hchar : M.charpoly = p * q) (hcop : IsCoprime p q) (hpmon : p.Monic) :
    Matrix.rank (Polynomial.aeval M p) = d - p.natDegree := by
  let f : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ) := Matrix.toLin' M
  let P : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ) := Polynomial.aeval f p
  let Q : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ) := Polynomial.aeval f q
  have hP_eq : Matrix.toLin' (Polynomial.aeval M p) = P := aeval_matrix_toLin' M p
  have hrk_P : Matrix.rank (Polynomial.aeval M p) = Module.finrank ℚ (LinearMap.range P) := by
    rw [Matrix.rank, ← hP_eq]; rfl
  rw [hrk_P]
  have hCH : Polynomial.aeval f M.charpoly = 0 := by
    rw [← aeval_matrix_toLin', Matrix.aeval_self_charpoly, map_zero]
  have hPQ : P * Q = 0 := by
    have : Polynomial.aeval f (p * q) = 0 := by rw [← hchar]; exact hCH
    simpa [P, Q, map_mul] using this
  have hQP : Q * P = 0 := by
    have : Polynomial.aeval f (q * p) = 0 := by rw [mul_comm, ← hchar]; exact hCH
    simpa [P, Q, map_mul] using this
  rcases hcop with ⟨a, b, hab⟩
  let A : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ) := Polynomial.aeval f a
  let B : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ) := Polynomial.aeval f b
  have hBez : A * P + B * Q = 1 := by
    have := congrArg (Polynomial.aeval f) hab
    simpa [A, B, P, Q, map_add, map_mul, map_one] using this
  have hPA : P * A = A * P := by simp only [P, A, ← map_mul, mul_comm]
  have hPB : P * B = B * P := by simp only [P, B, ← map_mul, mul_comm]
  have hfP : f * P = P * f := by
    have hfX : Polynomial.aeval f (Polynomial.X : Polynomial ℚ) = f := Polynomial.aeval_X f
    rw [← hfX]; simp only [P, ← map_mul, mul_comm]
  have hrange_eq_kerQ : LinearMap.range P = LinearMap.ker Q := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      have := congrArg (fun g => g y) hQP
      simpa [Module.End.mul_apply] using this
    · intro hx
      rw [LinearMap.mem_ker] at hx
      refine ⟨A x, ?_⟩
      have h1 := congrArg (fun g => g x) hBez
      simp only [LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply] at h1
      rw [hx, map_zero, add_zero] at h1
      have h2 := congrArg (fun g => g x) hPA
      simp only [Module.End.mul_apply] at h2
      rw [h2, h1]
  have hcompl : IsCompl (LinearMap.ker P) (LinearMap.range P) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx1 hx2
      rw [hrange_eq_kerQ, LinearMap.mem_ker] at hx2
      rw [LinearMap.mem_ker] at hx1
      have h1 := congrArg (fun g => g x) hBez
      simp only [LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply] at h1
      rw [hx1, hx2, map_zero, map_zero, add_zero] at h1
      exact h1.symm
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have h1 := congrArg (fun g => g x) hBez
      simp only [LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply] at h1
      rw [← h1, add_comm]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [LinearMap.mem_ker]
        have h2 := congrArg (fun g => g (Q x)) hPB
        have h3 := congrArg (fun g => g x) hPQ
        simp only [Module.End.mul_apply, LinearMap.zero_apply] at h2 h3
        rw [h2, h3, map_zero]
      · refine ⟨A x, ?_⟩
        have h2 := congrArg (fun g => g x) hPA
        simpa [Module.End.mul_apply] using h2
  have hinv_ker : ∀ x ∈ LinearMap.ker P, f x ∈ LinearMap.ker P := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have h1 := congrArg (fun g => g x) hfP
    simp only [Module.End.mul_apply] at h1
    rw [← h1, hx, map_zero]
  have hinv_ran : ∀ x ∈ LinearMap.range P, f x ∈ LinearMap.range P := by
    rintro _ ⟨y, rfl⟩
    refine ⟨f y, ?_⟩
    have h1 := congrArg (fun g => g y) hfP
    simpa [Module.End.mul_apply] using h1.symm
  let f₁ : LinearMap.ker P →ₗ[ℚ] LinearMap.ker P := f.restrict hinv_ker
  let f₂ : LinearMap.range P →ₗ[ℚ] LinearMap.range P := f.restrict hinv_ran
  let d₁ := Module.finrank ℚ (LinearMap.ker P)
  let d₂ := Module.finrank ℚ (LinearMap.range P)
  have hd12 : d₁ + d₂ = d := by
    have hrn := LinearMap.finrank_range_add_finrank_ker P
    rw [Module.finrank_fin_fun] at hrn
    omega
  let b₁ : Module.Basis (Fin d₁) ℚ (LinearMap.ker P) := Module.finBasis ℚ (LinearMap.ker P)
  let b₂ : Module.Basis (Fin d₂) ℚ (LinearMap.range P) := Module.finBasis ℚ (LinearMap.range P)
  let M₁ : Matrix (Fin d₁) (Fin d₁) ℚ := LinearMap.toMatrix b₁ b₁ f₁
  let M₂ : Matrix (Fin d₂) (Fin d₂) ℚ := LinearMap.toMatrix b₂ b₂ f₂
  -- Combine b₁ and b₂ into an invertible change-of-basis matrix Pmat : Matrix (Fin d) (Fin d) ℚ!
  let e_compl : (LinearMap.ker P × LinearMap.range P) ≃ₗ[ℚ] (Fin d → ℚ) :=
    Submodule.prodEquivOfIsCompl (LinearMap.ker P) (LinearMap.range P) hcompl
  have he_compl_l : ∀ x : LinearMap.ker P, e_compl (x, 0) = (x : Fin d → ℚ) := fun x => by
    change (x : Fin d → ℚ) + 0 = x; simp
  have he_compl_r : ∀ y : LinearMap.range P, e_compl (0, y) = (y : Fin d → ℚ) := fun y => by
    change 0 + (y : Fin d → ℚ) = y; simp
  let e_idx : (Fin d₁ ⊕ Fin d₂) ≃ Fin d := finSumFinEquiv.trans (finCongr hd12)
  let b_all : Module.Basis (Fin d) ℚ (Fin d → ℚ) :=
    ((b₁.prod b₂).map e_compl).reindex e_idx
  let Pmat : Matrix (Fin d) (Fin d) ℚ := fun i j => b_all j i
  have hPmat_eq : Matrix.toLin' Pmat = b_all.equivFun.symm.toLinearMap := by
    refine LinearMap.ext fun c => ?_
    funext i
    change ∑ j : Fin d, Pmat i j * c j = (b_all.equivFun.symm c) i
    simp only [Module.Basis.equivFun_symm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pmat]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hPmat_unit : IsUnit Pmat.det := by
    let Qmat : Matrix (Fin d) (Fin d) ℚ := Matrix.toLin'.symm b_all.equivFun.toLinearMap
    have hQPmat : Qmat * Pmat = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, hPmat_eq]
      refine LinearMap.ext fun w => ?_
      simp [Qmat]
    exact isUnit_iff_exists_inv.mpr ⟨Qmat.det, by rw [mul_comm, ← Matrix.det_mul, hQPmat, Matrix.det_one]⟩
  -- Verify M * Pmat = Pmat * blockDiagMat hd12 M₁ M₂ column by column!
  have hMP : M * Pmat = Pmat * blockDiagMat hd12 M₁ M₂ := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
    refine LinearMap.ext fun c => ?_
    -- Check on standard basis vectors Pi.single j 1!
    have hcol : ∀ j : Fin d, (Matrix.toLin' M) ((Matrix.toLin' Pmat) (Pi.single j 1)) =
        (Matrix.toLin' Pmat) ((Matrix.toLin' (blockDiagMat hd12 M₁ M₂)) (Pi.single j 1)) := by
      intro j
      have hPj : Matrix.toLin' Pmat (Pi.single j 1) = b_all j := by
        rw [hPmat_eq]; simp [Module.Basis.equivFun_symm_apply]
      rw [hPj]
      by_cases hj : j.val < d₁
      · let j1 : Fin d₁ := ⟨j.val, hj⟩
        have hsj : e_idx.symm j = Sum.inl j1 := by apply e_idx.injective; simp [e_idx, j1]
        have hbj : b_all j = (b₁ j1 : Fin d → ℚ) := by
          simp only [b_all, Module.Basis.reindex_apply, hsj, Module.Basis.map_apply,
            Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.coe_inl, he_compl_l]
        have hLHS : (Matrix.toLin' M) (b_all j) = (f₁ (b₁ j1) : Fin d → ℚ) := by
          rw [hbj]; rfl
        rw [hLHS, ← b₁.sum_repr (f₁ (b₁ j1))]
        have hrepr : ∀ k : Fin d₁, b₁.repr (f₁ (b₁ j1)) k = M₁ k j1 := fun k => by
          simp [M₁, LinearMap.toMatrix_apply]
        have hRHS_vec : Matrix.toLin' (blockDiagMat hd12 M₁ M₂) (Pi.single j 1) =
            fun k : Fin d => if hk : k.val < d₁ then M₁ ⟨k.val, hk⟩ j1 else 0 := by
          funext k
          change ∑ x : Fin d, blockDiagMat hd12 M₁ M₂ k x * (Pi.single j (1 : ℚ) : Fin d → ℚ) x = _
          rw [Finset.sum_eq_single j]
          · simp [Pi.single_eq_same, blockDiagMat, hj, j1]
          · intro x _ hxj; simp [hxj]
          · intro hm; exact absurd (Finset.mem_univ j) hm
        rw [hRHS_vec, hPmat_eq]
        simp only [LinearEquiv.coe_toLinearMap, Module.Basis.equivFun_symm_apply,
          Submodule.coe_sum, Submodule.coe_smul]
        rw [← Equiv.sum_comp e_idx, Fintype.sum_sum_type]
        have hright0 : ∑ x : Fin d₂,
            (if h1 : (e_idx (Sum.inr x)).val < d₁ then M₁ ⟨_, h1⟩ j1 else 0) • b_all (e_idx (Sum.inr x)) = 0 :=
          Finset.sum_eq_zero fun x _ => by
            have hnot : ¬ (e_idx (Sum.inr x)).val < d₁ := by simp [e_idx]
            simp [hnot]
        rw [hright0, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hklt : (e_idx (Sum.inl k)).val < d₁ := by simp [e_idx, k.isLt]
        have hbk : b_all (e_idx (Sum.inl k)) = (b₁ k : Fin d → ℚ) := by
          simp only [b_all, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
            Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.coe_inl, he_compl_l]
        have hkeq : (⟨(e_idx (Sum.inl k)).val, hklt⟩ : Fin d₁) = k := Fin.ext (by simp [e_idx])
        simp only [hklt, ↓reduceDIte, hkeq, hbk, hrepr k]
      · have hj' : j.val - d₁ < d₂ := by omega
        let j2 : Fin d₂ := ⟨j.val - d₁, hj'⟩
        have hsj : e_idx.symm j = Sum.inr j2 := by apply e_idx.injective; simp [e_idx, j2, Fin.ext_iff]; omega
        have hbj : b_all j = (b₂ j2 : Fin d → ℚ) := by
          simp only [b_all, Module.Basis.reindex_apply, hsj, Module.Basis.map_apply,
            Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.coe_inr, he_compl_r]
        have hLHS : (Matrix.toLin' M) (b_all j) = (f₂ (b₂ j2) : Fin d → ℚ) := by
          rw [hbj]; rfl
        rw [hLHS, ← b₂.sum_repr (f₂ (b₂ j2))]
        have hrepr : ∀ k : Fin d₂, b₂.repr (f₂ (b₂ j2)) k = M₂ k j2 := fun k => by
          simp [M₂, LinearMap.toMatrix_apply]
        have hRHS_vec : Matrix.toLin' (blockDiagMat hd12 M₁ M₂) (Pi.single j 1) =
            fun k : Fin d => if hk : k.val < d₁ then 0 else if hk' : k.val - d₁ < d₂ then M₂ ⟨k.val - d₁, hk'⟩ j2 else 0 := by
          funext k
          change ∑ x : Fin d, blockDiagMat hd12 M₁ M₂ k x * (Pi.single j (1 : ℚ) : Fin d → ℚ) x = _
          rw [Finset.sum_eq_single j]
          · simp [Pi.single_eq_same, blockDiagMat, hj, hj', j2]
          · intro x _ hxj; simp [hxj]
          · intro hm; exact absurd (Finset.mem_univ j) hm
        rw [hRHS_vec, hPmat_eq]
        simp only [LinearEquiv.coe_toLinearMap, Module.Basis.equivFun_symm_apply,
          Submodule.coe_sum, Submodule.coe_smul]
        rw [← Equiv.sum_comp e_idx, Fintype.sum_sum_type]
        have hleft0 : ∑ x : Fin d₁,
            (if hk : (e_idx (Sum.inl x)).val < d₁ then 0
             else if hk' : (e_idx (Sum.inl x)).val - d₁ < d₂ then M₂ ⟨_, hk'⟩ j2 else 0) • b_all (e_idx (Sum.inl x)) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [e_idx, x.isLt]
        rw [hleft0, zero_add]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hnot : ¬ (e_idx (Sum.inr k)).val < d₁ := by simp [e_idx]
        have hk' : (e_idx (Sum.inr k)).val - d₁ < d₂ := by simp [e_idx, k.isLt]
        have hbk : b_all (e_idx (Sum.inr k)) = (b₂ k : Fin d → ℚ) := by
          simp only [b_all, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
            Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.coe_inr, he_compl_r]
        have hkeq : (⟨(e_idx (Sum.inr k)).val - d₁, hk'⟩ : Fin d₂) = k := Fin.ext (by simp [e_idx])
        simp only [hnot, hk', ↓reduceDIte, hkeq, hbk, hrepr k]
    have hc : c = ∑ j : Fin d, c j • Pi.single j (1 : ℚ) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hc]
    conv_rhs => rw [hc]
    simp only [map_sum, map_smul, LinearMap.comp_apply, hcol]
  have hchar_split : M₁.charpoly * M₂.charpoly = p * q := by
    have hsim : M = Pmat * blockDiagMat hd12 M₁ M₂ * Pmat⁻¹ := by
      calc M = (M * Pmat) * Pmat⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv Pmat hPmat_unit, Matrix.mul_one]
        _ = Pmat * blockDiagMat hd12 M₁ M₂ * Pmat⁻¹ := by rw [hMP]
    have h1 : M.charpoly = (blockDiagMat hd12 M₁ M₂).charpoly := by
      rw [hsim]
      have h2 := Matrix.charpoly_mul_comm (Pmat * blockDiagMat hd12 M₁ M₂) Pmat⁻¹
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pmat⁻¹ Pmat, Matrix.nonsing_inv_mul Pmat hPmat_unit,
        Matrix.one_mul] at h2
      simpa [Matrix.mul_assoc] using h2
    rw [← hchar, h1, charpoly_blockDiagMat hd12 M₁ M₂]
  have haeval_f1 : Polynomial.aeval f₁ p = 0 := by
    refine LinearMap.ext fun ⟨v, hv⟩ => ?_
    have hgen : ∀ (r : Polynomial ℚ) (w : LinearMap.ker P),
        ((Polynomial.aeval f₁ r) w : Fin d → ℚ) = (Polynomial.aeval f r) (w : Fin d → ℚ) := by
      intro r; induction r using Polynomial.induction_on' with
      | add r₁ r₂ ih₁ ih₂ => intro w; simp [map_add, ih₁, ih₂]
      | monomial n c =>
        have hpow : ∀ m : ℕ, ∀ w : LinearMap.ker P, ((f₁ ^ m) w : Fin d → ℚ) = (f ^ m) (w : Fin d → ℚ) := by
          intro m; induction m with
          | zero => intro w; rfl
          | succ m ihm => intro w; simp [pow_succ', Module.End.mul_apply, ihm, f₁]
        intro w
        simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow]
    rw [LinearMap.zero_apply]
    apply Subtype.ext
    rw [Submodule.coe_zero, hgen p ⟨v, hv⟩]
    exact LinearMap.mem_ker.mp hv
  have haeval_f2 : Polynomial.aeval f₂ q = 0 := by
    refine LinearMap.ext fun ⟨v, hv⟩ => ?_
    have hgen : ∀ (r : Polynomial ℚ) (w : LinearMap.range P),
        ((Polynomial.aeval f₂ r) w : Fin d → ℚ) = (Polynomial.aeval f r) (w : Fin d → ℚ) := by
      intro r; induction r using Polynomial.induction_on' with
      | add r₁ r₂ ih₁ ih₂ => intro w; simp [map_add, ih₁, ih₂]
      | monomial n c =>
        have hpow : ∀ m : ℕ, ∀ w : LinearMap.range P, ((f₂ ^ m) w : Fin d → ℚ) = (f ^ m) (w : Fin d → ℚ) := by
          intro m; induction m with
          | zero => intro w; rfl
          | succ m ihm => intro w; simp [pow_succ', Module.End.mul_apply, ihm, f₂]
        intro w
        simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow]
    rw [LinearMap.zero_apply]
    apply Subtype.ext
    rw [Submodule.coe_zero, hgen q ⟨v, hv⟩]
    rw [hrange_eq_kerQ, LinearMap.mem_ker] at hv
    exact hv
  have haeval_M1 : Polynomial.aeval M₁ p = 0 := by
    have h1 := Polynomial.aeval_algHom_apply (LinearMap.toMatrixAlgEquiv b₁).toAlgHom f₁ p
    change Polynomial.aeval M₁ p = (LinearMap.toMatrixAlgEquiv b₁) (Polynomial.aeval f₁ p) at h1
    rw [h1, haeval_f1, map_zero]
  have haeval_M2 : Polynomial.aeval M₂ q = 0 := by
    have h1 := Polynomial.aeval_algHom_apply (LinearMap.toMatrixAlgEquiv b₂).toAlgHom f₂ q
    change Polynomial.aeval M₂ q = (LinearMap.toMatrixAlgEquiv b₂) (Polynomial.aeval f₂ q) at h1
    rw [h1, haeval_f2, map_zero]
  let pC := p.map (algebraMap ℚ ℂ)
  let qC := q.map (algebraMap ℚ ℂ)
  let g₁C := M₁.charpoly.map (algebraMap ℚ ℂ)
  let g₂C := M₂.charpoly.map (algebraMap ℚ ℂ)
  have hroot_M1 := root_charpoly_matrix_of_aeval_zero M₁ p haeval_M1
  have hroot_M2 := root_charpoly_matrix_of_aeval_zero M₂ q haeval_M2
  have hdisj_pq : ∀ z : ℂ, pC.eval z = 0 → qC.eval z ≠ 0 := by
    intro z hpz hqz
    have h1 := congrArg (fun r => (r.map (algebraMap ℚ ℂ)).eval z) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at h1
    change _ * pC.eval z + _ * qC.eval z = 1 at h1
    rw [hpz, hqz, mul_zero, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  have hchar_splitC : g₁C * g₂C = pC * qC := by
    simp only [g₁C, g₂C, pC, qC, ← Polynomial.map_mul, hchar_split]
  have hne_g12 : g₁C * g₂C ≠ 0 :=
    mul_ne_zero (M₁.charpoly_monic.map (algebraMap ℚ ℂ)).ne_zero
      (M₂.charpoly_monic.map (algebraMap ℚ ℂ)).ne_zero
  have hne_pq : pC * qC ≠ 0 := hchar_splitC ▸ hne_g12
  have hroots_eq : g₁C.roots + g₂C.roots = pC.roots + qC.roots := by
    rw [← Polynomial.roots_mul hne_g12, ← Polynomial.roots_mul hne_pq, hchar_splitC]
  have hg1_roots : g₁C.roots = pC.roots := by
    ext z
    have hcnt := congrArg (Multiset.count z) hroots_eq
    simp only [Multiset.count_add] at hcnt
    by_cases hpz : pC.eval z = 0
    · have hqz : qC.eval z ≠ 0 := hdisj_pq z hpz
      have hcf2 : Multiset.count z g₂C.roots = 0 :=
        Multiset.count_eq_zero.mpr (fun h => hqz (hroot_M2 z h))
      have hcq : Multiset.count z qC.roots = 0 :=
        Multiset.count_eq_zero.mpr (fun h => hqz ((Polynomial.mem_roots (right_ne_zero_of_mul hne_pq)).mp h))
      omega
    · have hcf1 : Multiset.count z g₁C.roots = 0 :=
        Multiset.count_eq_zero.mpr (fun h => hpz (hroot_M1 z h))
      have hcp : Multiset.count z pC.roots = 0 :=
        Multiset.count_eq_zero.mpr (fun h => hpz ((Polynomial.mem_roots (hpmon.map (algebraMap ℚ ℂ)).ne_zero).mp h))
      omega
  have hd1_eq : d₁ = p.natDegree := by
    have h1 : M₁.charpoly.natDegree = d₁ := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have h2 : g₁C.natDegree = M₁.charpoly.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Rat.cast_injective _
    have h3 : pC.natDegree = p.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Rat.cast_injective _
    have h4 : g₁C.natDegree = g₁C.roots.card :=
      Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits g₁C)
    have h5 : pC.natDegree = pC.roots.card :=
      Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits pC)
    rw [← h1, ← h2, h4, hg1_roots, ← h5, h3]
  change d₂ = d - p.natDegree
  omega

lemma matrixSimilar_aeval {F : Type*} [Field F] {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) F} (hsim : MatrixSimilar A B) (p : Polynomial F) :
    MatrixSimilar (Polynomial.aeval A p) (Polynomial.aeval B p) := by
  rcases hsim with ⟨P, hP, hAP⟩
  refine ⟨P, hP, ?_⟩
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, add_mul, mul_add, ih₁, ih₂]
  | monomial n c =>
    have hpow : ∀ m : ℕ, A ^ m * P = P * B ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        calc A ^ (m + 1) * P = A ^ m * (A * P) := by rw [pow_succ, Matrix.mul_assoc]
          _ = A ^ m * (P * B) := by rw [hAP]
          _ = (A ^ m * P) * B := by rw [← Matrix.mul_assoc]
          _ = (P * B ^ m) * B := by rw [ihm]
          _ = P * B ^ (m + 1) := by rw [pow_succ, Matrix.mul_assoc]
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, hpow]

lemma matrixSimilar_rank {F : Type*} [Field F] {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) F} (hsim : MatrixSimilar A B) :
    Matrix.rank A = Matrix.rank B := by
  rcases hsim with ⟨P, hP, hAP⟩
  have hB : B = P⁻¹ * A * P := by
    calc B = (P⁻¹ * P) * B := by rw [Matrix.nonsing_inv_mul P hP, Matrix.one_mul]
      _ = P⁻¹ * (P * B) := by rw [Matrix.mul_assoc]
      _ = P⁻¹ * (A * P) := by rw [← hAP]
      _ = P⁻¹ * A * P := by rw [Matrix.mul_assoc]
  rw [hB]
  let eP : (Fin d → F) ≃ₗ[F] (Fin d → F) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin P) (Matrix.mulVecLin P⁻¹)
      (LinearMap.ext fun v => by
        change P.mulVec (P⁻¹.mulVec v) = v
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP, Matrix.one_mulVec])
      (LinearMap.ext fun v => by
        change P⁻¹.mulVec (P.mulVec v) = v
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP, Matrix.one_mulVec])
  have hmul : Matrix.mulVecLin (P⁻¹ * A * P) =
      (eP.symm.toLinearMap.comp (Matrix.mulVecLin A)).comp eP.toLinearMap := by
    refine LinearMap.ext fun v => ?_
    change (P⁻¹ * A * P).mulVec v = P⁻¹.mulVec (A.mulVec (P.mulVec v))
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [Matrix.rank, Matrix.rank, hmul]
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr eP.bijective.2),
    LinearMap.range_comp, LinearEquiv.finrank_map_eq eP.symm]

lemma blockDiagMat_aeval {F : Type*} [Field F] {a b n : ℕ} (h : a + b = n)
    (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F) (p : Polynomial F) :
    Polynomial.aeval (blockDiagMat h A B) p =
      blockDiagMat h (Polynomial.aeval A p) (Polynomial.aeval B p) := by
  have hmul : ∀ (A₁ A₂ : Matrix (Fin a) (Fin a) F) (B₁ B₂ : Matrix (Fin b) (Fin b) F),
      blockDiagMat h A₁ B₁ * blockDiagMat h A₂ B₂ = blockDiagMat h (A₁ * A₂) (B₁ * B₂) := by
    intro A₁ A₂ B₁ B₂
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply]
    let e : (Fin a ⊕ Fin b) ≃ Fin n := finSumFinEquiv.trans (finCongr h)
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hL_val : ∀ x : Fin a, (e (Sum.inl x)).val = x.val := fun x => by simp [e]
    have hR_val : ∀ x : Fin b, (e (Sum.inr x)).val = a + x.val := fun x => by simp [e]
    by_cases hi : i.val < a <;> by_cases hj : j.val < a
    · have hright0 : ∑ x : Fin b, blockDiagMat h A₁ B₁ i (e (Sum.inr x)) * blockDiagMat h A₂ B₂ (e (Sum.inr x)) j = 0 :=
        Finset.sum_eq_zero fun x _ => by
          simp [blockDiagMat, hi, hR_val x, show ¬ a + x.val < a by omega]
      rw [hright0, add_zero]
      simp only [blockDiagMat, hi, hj, ↓reduceDIte, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => by simp [hL_val x, x.isLt]
    · have h1 : ∑ x : Fin a, blockDiagMat h A₁ B₁ i (e (Sum.inl x)) * blockDiagMat h A₂ B₂ (e (Sum.inl x)) j = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [blockDiagMat, hj, hL_val x, x.isLt]
      have h2 : ∑ x : Fin b, blockDiagMat h A₁ B₁ i (e (Sum.inr x)) * blockDiagMat h A₂ B₂ (e (Sum.inr x)) j = 0 :=
        Finset.sum_eq_zero fun x _ => by
          simp [blockDiagMat, hi, hR_val x, show ¬ a + x.val < a by omega]
      rw [h1, h2, add_zero]
      simp [blockDiagMat, hi, hj]
    · have h1 : ∑ x : Fin a, blockDiagMat h A₁ B₁ i (e (Sum.inl x)) * blockDiagMat h A₂ B₂ (e (Sum.inl x)) j = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [blockDiagMat, hi, hL_val x, x.isLt]
      have h2 : ∑ x : Fin b, blockDiagMat h A₁ B₁ i (e (Sum.inr x)) * blockDiagMat h A₂ B₂ (e (Sum.inr x)) j = 0 :=
        Finset.sum_eq_zero fun x _ => by
          simp [blockDiagMat, hj, hR_val x, show ¬ a + x.val < a by omega]
      rw [h1, h2, add_zero]
      simp [blockDiagMat, hi, hj]
    · have hi' : i.val - a < b := by omega
      have hj' : j.val - a < b := by omega
      have h1 : ∑ x : Fin a, blockDiagMat h A₁ B₁ i (e (Sum.inl x)) * blockDiagMat h A₂ B₂ (e (Sum.inl x)) j = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [blockDiagMat, hi, hL_val x, x.isLt]
      rw [h1, zero_add]
      simp only [blockDiagMat, hi, hj, hi', hj', ↓reduceDIte, ↓reduceIte, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => by
        simp [hR_val x, show ¬ a + x.val < a by omega, show a + x.val - a = x.val by omega, x.isLt]
  have hone : blockDiagMat h (1 : Matrix (Fin a) (Fin a) F) (1 : Matrix (Fin b) (Fin b) F) = 1 := by
    refine Matrix.ext fun i j => ?_
    dsimp only [blockDiagMat]; rw [Matrix.one_apply]
    split_ifs <;> simp [Matrix.one_apply, Fin.ext_iff] <;> omega
  have hadd : ∀ (A₁ A₂ : Matrix (Fin a) (Fin a) F) (B₁ B₂ : Matrix (Fin b) (Fin b) F),
      blockDiagMat h A₁ B₁ + blockDiagMat h A₂ B₂ = blockDiagMat h (A₁ + A₂) (B₁ + B₂) := by
    intro A₁ A₂ B₁ B₂; refine Matrix.ext fun i j => ?_
    dsimp only [blockDiagMat, Matrix.add_apply]; split_ifs <;> simp
  have hsmul : ∀ (c : F) (A₁ : Matrix (Fin a) (Fin a) F) (B₁ : Matrix (Fin b) (Fin b) F),
      c • blockDiagMat h A₁ B₁ = blockDiagMat h (c • A₁) (c • B₁) := by
    intro c A₁ B₁; refine Matrix.ext fun i j => ?_
    dsimp only [blockDiagMat, Matrix.smul_apply]; split_ifs <;> simp
  have hpow : ∀ m : ℕ, blockDiagMat h A B ^ m = blockDiagMat h (A ^ m) (B ^ m) := by
    intro m; induction m with
    | zero => exact hone.symm
    | succ m ih => rw [pow_succ, pow_succ, pow_succ, ih, hmul]
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, hadd]
  | monomial m c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, hpow, hsmul]

lemma blockDiagMat_rank {F : Type*} [Field F] {a b n : ℕ} (h : a + b = n)
    (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F) :
    Matrix.rank (blockDiagMat h A B) = Matrix.rank A + Matrix.rank B := by
  let e : (Fin a ⊕ Fin b) ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  let eL : ((Fin a → F) × (Fin b → F)) ≃ₗ[F] (Fin n → F) :=
    { toFun := fun p i => if hi : i.val < a then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - a, by omega⟩
      invFun := fun v => (fun i => v ⟨i.val, by omega⟩, fun j => v ⟨a + j.val, by omega⟩)
      map_add' := fun p q => by funext i; simp only [Pi.add_apply]; split_ifs <;> rfl
      map_smul' := fun c p => by funext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl
      left_inv := fun ⟨u, v⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · simp [i.isLt]
        · have hnot : ¬ a + j.val < a := by omega
          simp [hnot]
      right_inv := fun v => by
        funext i; dsimp only
        by_cases hi : i.val < a
        · simp [hi]
        · simp [hi, show a + (i.val - a) = i.val by omega] }
  have hL_val : ∀ x : Fin a, (e (Sum.inl x)).val = x.val := fun x => by simp [e]
  have hR_val : ∀ x : Fin b, (e (Sum.inr x)).val = a + x.val := fun x => by simp [e]
  have hconj : eL.symm.conj (Matrix.mulVecLin (blockDiagMat h A B)) =
      LinearMap.prodMap (Matrix.mulVecLin A) (Matrix.mulVecLin B) := by
    refine LinearMap.ext fun ⟨u, v⟩ => ?_
    apply eL.injective
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.prodMap_apply,
      LinearEquiv.symm_symm, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    funext i
    change ∑ k : Fin n, blockDiagMat h A B i k * eL (u, v) k = eL (A.mulVec u, B.mulVec v) i
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have heL_inl : ∀ x : Fin a, eL (u, v) (e (Sum.inl x)) = u x := fun x => by
      simp [eL, hL_val x, x.isLt]
    have heL_inr : ∀ x : Fin b, eL (u, v) (e (Sum.inr x)) = v x := fun x => by
      simp [eL, hR_val x, show ¬ a + x.val < a by omega]
    by_cases hi : i.val < a
    · have hright : ∑ x : Fin b, blockDiagMat h A B i (e (Sum.inr x)) * eL (u, v) (e (Sum.inr x)) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          simp [blockDiagMat, hi, hR_val x, show ¬ a + x.val < a by omega]
      rw [hright, add_zero]
      have hrhs : eL (A.mulVec u, B.mulVec v) i = ∑ x : Fin a, A ⟨i.val, hi⟩ x * u x := by
        change (if hi' : i.val < a then A.mulVec u ⟨i.val, hi'⟩ else B.mulVec v ⟨i.val - a, _⟩) = _
        simp [hi, Matrix.mulVec, dotProduct]
      rw [hrhs]
      refine Finset.sum_congr rfl fun x _ => by
        rw [heL_inl x]; simp [blockDiagMat, hi, hL_val x, x.isLt]
    · have hi' : i.val - a < b := by omega
      have hleft : ∑ x : Fin a, blockDiagMat h A B i (e (Sum.inl x)) * eL (u, v) (e (Sum.inl x)) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [blockDiagMat, hi, hL_val x, x.isLt]
      rw [hleft, zero_add]
      have hrhs : eL (A.mulVec u, B.mulVec v) i = ∑ x : Fin b, B ⟨i.val - a, hi'⟩ x * v x := by
        change (if hi'' : i.val < a then A.mulVec u ⟨i.val, hi''⟩ else B.mulVec v ⟨i.val - a, _⟩) = _
        simp [hi, Matrix.mulVec, dotProduct]
      rw [hrhs]
      refine Finset.sum_congr rfl fun x _ => by
        rw [heL_inr x]
        simp [blockDiagMat, hi, hi', hR_val x, show ¬ a + x.val < a by omega,
          show a + x.val - a = x.val by omega, x.isLt]
  have hr1 : Matrix.rank (blockDiagMat h A B) =
      Module.finrank F (LinearMap.range (eL.symm.conj (Matrix.mulVecLin (blockDiagMat h A B)))) := by
    rw [Matrix.rank]
    have heq : (eL.symm.conj (Matrix.mulVecLin (blockDiagMat h A B))) =
        (eL.symm.toLinearMap.comp (Matrix.mulVecLin (blockDiagMat h A B))).comp eL.toLinearMap := rfl
    rw [heq, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr eL.bijective.2),
      LinearMap.range_comp, LinearEquiv.finrank_map_eq eL.symm]
  rw [hr1, hconj, LinearMap.range_prodMap]
  let S₁ := LinearMap.range (Matrix.mulVecLin A)
  let S₂ := LinearMap.range (Matrix.mulVecLin B)
  let eS : (S₁.prod S₂) ≃ₗ[F] (S₁ × S₂) :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [LinearEquiv.finrank_eq eS, Module.finrank_prod]
  rfl

/-- Elementary basis construction for `ker(vᵀ) ⊕ K u` whenever `A u = β u`, `vᵀ A = β vᵀ`,
`vᵀ u = 1`, and `v 0 ≠ 0`. Gives invertible `P` and `(n-1)×(n-1)` block `C` with
`A * P = P * blockDiagMat C β` and `vᵀ * col_j(P) = 0` for `j < n - 1`! -/
theorem exists_ker_block_of_left_right_eig {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (β : K) (u v : Fin n → K)
    (hright : ∀ i, ∑ t, A i t * u t = β * u i)
    (hleft : ∀ j, ∑ t, v t * A t j = β * v j)
    (hnorm : ∑ t, v t * u t = 1)
    (hv0 : v ⟨0, hn⟩ ≠ 0) :
    ∃ (hm : (n - 1) + 1 = n) (C : Matrix (Fin (n - 1)) (Fin (n - 1)) K)
      (P : Matrix (Fin n) (Fin n) K),
      IsUnit P.det ∧
      (∀ j : Fin (n - 1), ∑ t, v t * P t (Fin.cast hm j.castSucc) = 0) ∧
      A * P = P * blockDiagMat hm C (fun _ _ => β) := by
  have hm : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  let P : Matrix (Fin n) (Fin n) K := fun i j =>
    if hj : j.val < n - 1 then
      if i.val = 0 then -(v ⟨j.val + 1, by omega⟩ / v ⟨0, hn⟩)
      else if i.val = j.val + 1 then 1
      else 0
    else u i
  -- Check vᵀ * col_j(P) = 0 for j < n - 1
  have hker : ∀ j : Fin (n - 1), ∑ t : Fin n, v t * P t (Fin.cast hm j.castSucc) = 0 := by
    intro j
    let i0 : Fin n := ⟨0, hn⟩
    let ij : Fin n := ⟨j.val + 1, by omega⟩
    have hne : i0 ≠ ij := fun h => by have := congrArg Fin.val h; simp [i0, ij] at this
    rw [← Finset.sum_subset (Finset.subset_univ ({i0, ij} : Finset (Fin n)))]
    · rw [Finset.sum_pair hne]
      simp only [P, i0, ij, Fin.val_cast, Fin.val_castSucc, j.isLt, ↓reduceDIte, ↓reduceIte,
        Nat.succ_ne_zero]
      field_simp [hv0]
      ring
    · intro t _ ht
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      have ht0 : t.val ≠ 0 := fun h => ht.1 (Fin.ext h)
      have htj : t.val ≠ j.val + 1 := fun h => ht.2 (Fin.ext h)
      simp [P, ht0, htj]
  -- Check P is invertible by showing ker(toLin' P) = 0
  have hP_unit : IsUnit P.det := by
    have hinj : Function.Injective (Matrix.toLin' P) := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have hmul : ∀ i : Fin n, ∑ j : Fin n, P i j * c j = 0 := fun i => congrFun hc i
      have hvPc : ∑ i : Fin n, v i * (∑ j : Fin n, P i j * c j) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hmul i, mul_zero]
      have hswap : ∑ j : Fin n, (∑ i : Fin n, v i * P i j) * c j = 0 := by
        rw [← hvPc]
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      let lastIdx : Fin n := Fin.cast hm (Fin.last (n - 1))
      have hclast : c lastIdx = 0 := by
        rw [Finset.sum_eq_single lastIdx] at hswap
        · have hlast_not : ¬ lastIdx.val < n - 1 := by simp [lastIdx]
          have hvu : ∑ i : Fin n, v i * P i lastIdx = 1 := by
            simpa [P, hlast_not] using hnorm
          rw [hvu, one_mul] at hswap; exact hswap
        · intro j _ hne
          have hj_lt : j.val < n - 1 := by
            have : j.val ≠ n - 1 := fun hv => hne (Fin.ext (by simp [lastIdx, hv]))
            omega
          have hjeq : j = Fin.cast hm (⟨j.val, hj_lt⟩ : Fin (n - 1)).castSucc := Fin.ext rfl
          rw [hjeq, hker ⟨j.val, hj_lt⟩, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ lastIdx) hmem
      funext j
      by_cases hj : j.val < n - 1
      · have hrow := hmul ⟨j.val + 1, by omega⟩
        rw [Finset.sum_eq_single j] at hrow
        · simp only [P, hj, ↓reduceDIte, Nat.succ_ne_zero, ↓reduceIte, one_mul] at hrow
          exact hrow
        · intro k _ hkj
          by_cases hk : k.val < n - 1
          · have hne : j.val ≠ k.val := fun hv => hkj (Fin.ext hv.symm)
            simp [P, hk, hne]
          · have hklast : k = lastIdx := Fin.ext (by simp [lastIdx]; omega)
            rw [hklast, hclast, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      · have hjlast : j = lastIdx := Fin.ext (by simp [lastIdx]; omega)
        rw [hjlast, hclast]; rfl
    let eP : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
      LinearEquiv.ofBijective (Matrix.toLin' P) ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let Q : Matrix (Fin n) (Fin n) K := Matrix.toLin'.symm eP.symm.toLinearMap
    have hQP : Q * P = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      refine LinearMap.ext fun w => ?_
      simp only [Q, LinearMap.comp_apply, LinearEquiv.apply_symm_apply, LinearMap.id_apply]
      exact eP.symm_apply_apply w
    exact isUnit_iff_exists_inv.mpr ⟨Q.det, by rw [mul_comm, ← Matrix.det_mul, hQP, Matrix.det_one]⟩
  -- Define C directly as the top-left (n-1)×(n-1) block of P⁻¹ * A * P!
  let M := P⁻¹ * A * P
  let C : Matrix (Fin (n - 1)) (Fin (n - 1)) K := fun i j =>
    M (Fin.cast hm i.castSucc) (Fin.cast hm j.castSucc)
  have hAP_eq : A * P = P * blockDiagMat hm C (fun _ _ => β) := by
    have hM_def : A * P = P * M := by
      calc A * P = (P * P⁻¹) * (A * P) := by rw [Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mul]
        _ = P * (P⁻¹ * A * P) := by simp [Matrix.mul_assoc]
    rw [hM_def]
    congr 1
    let lastIdx : Fin n := Fin.cast hm (Fin.last (n - 1))
    have hlast_not : ¬ lastIdx.val < n - 1 := by simp [lastIdx]
    have hlast_sub : lastIdx.val - (n - 1) < 1 := by simp [lastIdx]
    have hM_lastcol : ∀ i : Fin n, M i lastIdx = if i = lastIdx then β else 0 := by
      have hvec : P.mulVec (fun i => M i lastIdx) = P.mulVec (fun i => if i = lastIdx then β else 0) := by
        funext r
        simp only [Matrix.mulVec, dotProduct]
        have h1 : ∑ t : Fin n, P r t * M t lastIdx = (P * M) r lastIdx := rfl
        rw [h1, ← hM_def, Matrix.mul_apply]
        have hPlast : ∀ t : Fin n, P t lastIdx = u t := fun t => by simp [P, hlast_not]
        simp_rw [hPlast, hright r]
        rw [Finset.sum_eq_single lastIdx]
        · simp [hPlast r, mul_comm]
        · intro t _ ht; simp [ht]
        · intro hmem; exact absurd (Finset.mem_univ lastIdx) hmem
      have hinv := congrArg (P⁻¹.mulVec) hvec
      simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mulVec] at hinv
      exact congrFun hinv
    have hM_lastrow : ∀ j : Fin (n - 1), M lastIdx (Fin.cast hm j.castSucc) = 0 := by
      intro j
      have h1 : ∑ i : Fin n, v i * (A * P) i (Fin.cast hm j.castSucc) = 0 := by
        simp only [Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        have h2 : ∑ x : Fin n, ∑ i : Fin n, v i * (A i x * P x (Fin.cast hm j.castSucc)) =
            ∑ x : Fin n, (∑ i : Fin n, v i * A i x) * P x (Fin.cast hm j.castSucc) := by
          refine Finset.sum_congr rfl fun x _ => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h2]
        simp_rw [hleft, mul_assoc, ← Finset.mul_sum, hker j, mul_zero]
      rw [hM_def] at h1
      simp only [Matrix.mul_apply, Finset.mul_sum] at h1
      rw [Finset.sum_comm] at h1
      have h3 : ∑ x : Fin n, (∑ i : Fin n, v i * P i x) * M x (Fin.cast hm j.castSucc) = 0 := by
        rw [← h1]
        refine Finset.sum_congr rfl fun x _ => by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [Finset.sum_eq_single lastIdx] at h3
      · have hvu : ∑ i : Fin n, v i * P i lastIdx = 1 := by simpa [P, hlast_not] using hnorm
        rw [hvu, one_mul] at h3; exact h3
      · intro x _ hx
        have hx_lt : x.val < n - 1 := by
          have : x.val ≠ n - 1 := fun hv => hx (Fin.ext (by simp [lastIdx, hv]))
          omega
        have hxeq : x = Fin.cast hm (⟨x.val, hx_lt⟩ : Fin (n - 1)).castSucc := Fin.ext rfl
        rw [hxeq, hker ⟨x.val, hx_lt⟩, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ lastIdx) hmem
    refine Matrix.ext fun i j => ?_
    dsimp only [blockDiagMat]
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · simp only [hi, hj, ↓reduceDIte, C]
      rfl
    · have hj_last : j = lastIdx := Fin.ext (by simp [lastIdx]; omega)
      have hij : i ≠ lastIdx := fun h => by subst h; exact hlast_not hi
      rw [hj_last, hM_lastcol i]
      simp only [hi, hlast_not, hij, ↓reduceDIte, ↓reduceIte]
    · have hi_last : i = lastIdx := Fin.ext (by simp [lastIdx]; omega)
      have hj_eq : j = Fin.cast hm (⟨j.val, hj⟩ : Fin (n - 1)).castSucc := Fin.ext rfl
      rw [hi_last, hj_eq, hM_lastrow ⟨j.val, hj⟩]
      simp [hlast_not, hj]
    · have hi_last : i = lastIdx := Fin.ext (by simp [lastIdx]; omega)
      have hj_last : j = lastIdx := Fin.ext (by simp [lastIdx]; omega)
      rw [hi_last, hj_last, hM_lastcol lastIdx]
      simp only [hlast_not, hlast_sub, ↓reduceDIte, ↓reduceIte]
  exact ⟨hm, C, P, hP_unit, hker, hAP_eq⟩

end BoyleHandelmanGSC.Examples

