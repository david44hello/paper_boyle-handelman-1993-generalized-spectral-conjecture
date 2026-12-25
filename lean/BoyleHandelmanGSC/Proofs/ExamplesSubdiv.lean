/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Defs.Basic
public import BoyleHandelmanGSC.Defs.Construction
public import BoyleHandelmanGSC.Companion.Bidiag
public import BoyleHandelmanGSC.Companion.Subdivision
import all BoyleHandelmanGSC.Companion.Subdivision
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

namespace BoyleHandelmanGSC.Examples

open BoyleHandelmanGSC
open BoyleHandelmanGSC.Companion


/-! ### Part 4: Kernel-friendly pure-`Bool` `T8` tree reachability checker for `nnz` & `k₀` -/

/-- 8-bit boolean address for vertices in `[0, 256)`. Zero `Nat.bitwise` in the kernel! -/
structure Addr8 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool

@[expose] def toAddr8 (n : ℕ) : Addr8 :=
  ⟨n % 2 == 1, (n / 2) % 2 == 1, (n / 4) % 2 == 1, (n / 8) % 2 == 1,
   (n / 16) % 2 == 1, (n / 32) % 2 == 1, (n / 64) % 2 == 1, (n / 128) % 2 == 1⟩

private def addr8ToNat (a : Addr8) : ℕ :=
  a.b0.toNat + 2 * a.b1.toNat + 4 * a.b2.toNat + 8 * a.b3.toNat +
  16 * a.b4.toNat + 32 * a.b5.toNat + 64 * a.b6.toNat + 128 * a.b7.toNat

private lemma beq_one_toNat (x : ℕ) (hx : x < 2) : (x == 1).toNat = x := by
  have : x = 0 ∨ x = 1 := by omega
  rcases this with rfl | rfl <;> rfl

private lemma toAddr8_toNat (n : ℕ) (hn : n < 256) : addr8ToNat (toAddr8 n) = n := by
  unfold addr8ToNat toAddr8
  rw [beq_one_toNat _ (Nat.mod_lt _ (by omega)),
      beq_one_toNat _ (Nat.mod_lt _ (by omega)),
      beq_one_toNat _ (Nat.mod_lt _ (by omega)),
      beq_one_toNat _ (Nat.mod_lt _ (by omega)),
      beq_one_toNat _ (Nat.mod_lt _ (by omega)),
      beq_one_toNat _ (Nat.mod_lt _ (by omega)),
      beq_one_toNat _ (Nat.mod_lt _ (by omega)),
      beq_one_toNat _ (Nat.mod_lt _ (by omega))]
  omega

private lemma toAddr8_eq_iff {m n : ℕ} (hm : m < 256) (hn : n < 256) :
    toAddr8 m = toAddr8 n ↔ m = n := by
  constructor
  · intro h
    have h' := congrArg addr8ToNat h
    rwa [toAddr8_toNat m hm, toAddr8_toNat n hn] at h'
  · intro h; rw [h]

/-- Complete depth-8 binary tree (`256` leaves) for `O(1)` kernel lookup without `Nat.bitwise`. -/
abbrev T1 (α : Type) := α × α
abbrev T2 (α : Type) := T1 (T1 α)
abbrev T4 (α : Type) := T2 (T2 α)
abbrev T8 (α : Type) := T4 (T4 α)

@[expose] def const1 {α : Type} (x : α) : T1 α := (x, x)
@[expose] def const2 {α : Type} (x : α) : T2 α := const1 (const1 x)
@[expose] def const4 {α : Type} (x : α) : T4 α := const2 (const2 x)
@[expose] def const8 {α : Type} (x : α) : T8 α := const4 (const4 x)

@[expose] def get1 {α : Type} (t : T1 α) (b : Bool) : α := if b then t.2 else t.1
@[expose] def get2 {α : Type} (t : T2 α) (b0 b1 : Bool) : α := get1 (get1 t b1) b0
@[expose] def get4 {α : Type} (t : T4 α) (b0 b1 b2 b3 : Bool) : α :=
  get2 (get2 t b2 b3) b0 b1
@[expose] def get8 {α : Type} (t : T8 α) (a : Addr8) : α :=
  get4 (get4 t a.b4 a.b5 a.b6 a.b7) a.b0 a.b1 a.b2 a.b3

@[expose] def set1 {α : Type} (t : T1 α) (b : Bool) (f : α → α) : T1 α :=
  if b then (t.1, f t.2) else (f t.1, t.2)
@[expose] def set2 {α : Type} (t : T2 α) (b0 b1 : Bool) (f : α → α) : T2 α :=
  set1 t b1 (fun s => set1 s b0 f)
@[expose] def set4 {α : Type} (t : T4 α) (b0 b1 b2 b3 : Bool) (f : α → α) : T4 α :=
  set2 t b2 b3 (fun s => set2 s b0 b1 f)
@[expose] def set8 {α : Type} (t : T8 α) (a : Addr8) (f : α → α) : T8 α :=
  set4 t a.b4 a.b5 a.b6 a.b7 (fun s => set4 s a.b0 a.b1 a.b2 a.b3 f)

@[expose] def map1 {α β : Type} (f : α → β) (t : T1 α) : T1 β := (f t.1, f t.2)
@[expose] def map2 {α β : Type} (f : α → β) (t : T2 α) : T2 β := map1 (map1 f) t
@[expose] def map4 {α β : Type} (f : α → β) (t : T4 α) : T4 β := map2 (map2 f) t
@[expose] def map8 {α β : Type} (f : α → β) (t : T8 α) : T8 β := map4 (map4 f) t

/-- CPS strict evaluator for `T8 Bool`: forces every leaf to literal `true`/`false` before
passing the tree to the next iteration, preventing thunk accumulation in call-by-name kernels. -/
@[expose] def force1 {α : Type} (t : T1 Bool) (k : T1 Bool → α) : α :=
  match t.1 with
  | true => match t.2 with | true => k (true, true) | false => k (true, false)
  | false => match t.2 with | true => k (false, true) | false => k (false, false)
@[expose] def force2 {α : Type} (t : T2 Bool) (k : T2 Bool → α) : α :=
  force1 t.1 fun a => force1 t.2 fun b => k (a, b)
@[expose] def force3 {α : Type} (t : T1 (T2 Bool)) (k : T1 (T2 Bool) → α) : α :=
  force2 t.1 fun a => force2 t.2 fun b => k (a, b)
@[expose] def force4 {α : Type} (t : T4 Bool) (k : T4 Bool → α) : α :=
  force3 t.1 fun a => force3 t.2 fun b => k (a, b)
@[expose] def force5 {α : Type} (t : T1 (T4 Bool)) (k : T1 (T4 Bool) → α) : α :=
  force4 t.1 fun a => force4 t.2 fun b => k (a, b)
@[expose] def force6 {α : Type} (t : T2 (T4 Bool)) (k : T2 (T4 Bool) → α) : α :=
  force5 t.1 fun a => force5 t.2 fun b => k (a, b)
@[expose] def force7 {α : Type} (t : T1 (T2 (T4 Bool))) (k : T1 (T2 (T4 Bool)) → α) : α :=
  force6 t.1 fun a => force6 t.2 fun b => k (a, b)
@[expose] def force8 {α : Type} (t : T8 Bool) (k : T8 Bool → α) : α :=
  force7 t.1 fun a => force7 t.2 fun b => k (a, b)

/-- In-neighbor adjacency tree: slot `v` stores `[toAddr8 u | (u, v) ∈ edges]`. -/
@[expose] def buildInAdj8 (edges : List (ℕ × ℕ)) : T8 (List Addr8) :=
  edges.foldl (fun acc (u, v) => set8 acc (toAddr8 v) (fun l => toAddr8 u :: l)) (const8 [])

/-- Reverse in-neighbor adjacency tree (for `Aᵀ`): slot `u` stores `[toAddr8 v | (u, v) ∈ edges]`. -/
@[expose] def buildRevInAdj8 (edges : List (ℕ × ℕ)) : T8 (List Addr8) :=
  buildInAdj8 (edges.map Prod.swap)

@[expose] def singleT8 (v : ℕ) : T8 Bool :=
  set8 (const8 false) (toAddr8 v) (fun _ => true)

@[expose] def stepT8 (inAdj : T8 (List Addr8)) (cur : T8 Bool) : T8 Bool :=
  map8 (fun nbrs => nbrs.any (fun u => get8 cur u)) inAdj

@[expose] def iterStepT8 (inAdj : T8 (List Addr8)) : ℕ → T8 Bool → T8 Bool
  | 0, cur => cur
  | n + 1, cur => force8 (stepT8 inAdj cur) (iterStepT8 inAdj n)

@[expose] def checkAllTrueT8 (D : ℕ) (cur : T8 Bool) : Bool :=
  (List.range D).all (fun i => get8 cur (toAddr8 i))

@[expose] def checkFalseT8 (cur : T8 Bool) (j : ℕ) : Bool :=
  !(get8 cur (toAddr8 j))

@[expose] def checkListNodupT8Aux (seen : T8 Bool) : List Addr8 → Bool
  | [] => true
  | a :: tl => if get8 seen a then false else checkListNodupT8Aux (set8 seen a (fun _ => true)) tl

@[expose] def checkEdgesNodupT8 (D : ℕ) (edges : List (ℕ × ℕ)) : Bool :=
  let inAdj := buildInAdj8 edges
  (List.range D).all (fun v => checkListNodupT8Aux (const8 false) (get8 inAdj (toAddr8 v)))

/-! ### Soundness of pure-`Bool` `T8` tree reachability and `O(D + nnz)` `Nodup` -/

private lemma get1_const1 {α : Type} (x : α) (b : Bool) : get1 (const1 x) b = x := by
  cases b <;> rfl
private lemma get2_const2 {α : Type} (x : α) (b0 b1 : Bool) : get2 (const2 x) b0 b1 = x := by
  simp [get2, const2, get1_const1]
private lemma get4_const4 {α : Type} (x : α) (b0 b1 b2 b3 : Bool) :
    get4 (const4 x) b0 b1 b2 b3 = x := by
  simp [get4, const4, get2_const2]
private lemma get8_const8 {α : Type} (x : α) (a : Addr8) : get8 (const8 x) a = x := by
  simp [get8, const8, get4_const4]

private lemma get1_map1 {α β : Type} (f : α → β) (t : T1 α) (b : Bool) :
    get1 (map1 f t) b = f (get1 t b) := by cases b <;> rfl
private lemma get2_map2 {α β : Type} (f : α → β) (t : T2 α) (b0 b1 : Bool) :
    get2 (map2 f t) b0 b1 = f (get2 t b0 b1) := by simp [get2, map2, get1_map1]
private lemma get4_map4 {α β : Type} (f : α → β) (t : T4 α) (b0 b1 b2 b3 : Bool) :
    get4 (map4 f t) b0 b1 b2 b3 = f (get4 t b0 b1 b2 b3) := by simp [get4, map4, get2_map2]
private lemma get8_map8 {α β : Type} (f : α → β) (t : T8 α) (a : Addr8) :
    get8 (map8 f t) a = f (get8 t a) := by simp [get8, map8, get4_map4]

private lemma get1_set1 {α : Type} (t : T1 α) (b c : Bool) (f : α → α) :
    get1 (set1 t b f) c = if c = b then f (get1 t c) else get1 t c := by
  cases b <;> cases c <;> rfl
private lemma get2_set2 {α : Type} (t : T2 α) (b0 b1 c0 c1 : Bool) (f : α → α) :
    get2 (set2 t b0 b1 f) c0 c1 =
      if c0 = b0 ∧ c1 = b1 then f (get2 t c0 c1) else get2 t c0 c1 := by
  cases b0 <;> cases b1 <;> cases c0 <;> cases c1 <;> rfl
private lemma get4_set4 {α : Type} (t : T4 α) (b0 b1 b2 b3 c0 c1 c2 c3 : Bool) (f : α → α) :
    get4 (set4 t b0 b1 b2 b3 f) c0 c1 c2 c3 =
      if (c0 = b0 ∧ c1 = b1) ∧ (c2 = b2 ∧ c3 = b3) then f (get4 t c0 c1 c2 c3)
      else get4 t c0 c1 c2 c3 := by
  unfold get4 set4
  rw [get2_set2]
  by_cases h23 : c2 = b2 ∧ c3 = b3
  · simp [h23, get2_set2]
  · simp [h23]
private lemma get8_set8_eq {α : Type} (t : T8 α) (a : Addr8) (f : α → α) :
    get8 (set8 t a f) a = f (get8 t a) := by
  rcases a with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  unfold get8 set8
  simp [get4_set4]
private lemma get8_set8_ne {α : Type} (t : T8 α) {a c : Addr8} (hne : c ≠ a) (f : α → α) :
    get8 (set8 t a f) c = get8 t c := by
  rcases a with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  rcases c with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
  unfold get8 set8
  rw [get4_set4]
  by_cases hhi : (c4 = b4 ∧ c5 = b5) ∧ (c6 = b6 ∧ c7 = b7)
  · have hlo : ¬ ((c0 = b0 ∧ c1 = b1) ∧ (c2 = b2 ∧ c3 = b3)) := by
      intro h
      apply hne
      rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rcases hhi with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rfl
    simp [hhi, get4_set4, hlo]
  · simp [hhi]

private lemma force1_eq {α : Type} (t : T1 Bool) (k : T1 Bool → α) : force1 t k = k t := by
  rcases t with ⟨a, b⟩; cases a <;> cases b <;> rfl
private lemma force2_eq {α : Type} (t : T2 Bool) (k : T2 Bool → α) : force2 t k = k t := by
  rcases t with ⟨a, b⟩; simp [force2, force1_eq]
private lemma force3_eq {α : Type} (t : T1 (T2 Bool)) (k : T1 (T2 Bool) → α) : force3 t k = k t := by
  rcases t with ⟨a, b⟩; simp [force3, force2_eq]
private lemma force4_eq {α : Type} (t : T4 Bool) (k : T4 Bool → α) : force4 t k = k t := by
  rcases t with ⟨a, b⟩; simp [force4, force3_eq]
private lemma force5_eq {α : Type} (t : T1 (T4 Bool)) (k : T1 (T4 Bool) → α) : force5 t k = k t := by
  rcases t with ⟨a, b⟩; simp [force5, force4_eq]
private lemma force6_eq {α : Type} (t : T2 (T4 Bool)) (k : T2 (T4 Bool) → α) : force6 t k = k t := by
  rcases t with ⟨a, b⟩; simp [force6, force5_eq]
private lemma force7_eq {α : Type} (t : T1 (T2 (T4 Bool))) (k : T1 (T2 (T4 Bool)) → α) :
    force7 t k = k t := by
  rcases t with ⟨a, b⟩; simp [force7, force6_eq]
private lemma force8_eq {α : Type} (t : T8 Bool) (k : T8 Bool → α) : force8 t k = k t := by
  rcases t with ⟨a, b⟩; simp [force8, force7_eq]

private lemma iterStepT8_step (inAdj : T8 (List Addr8)) (n : ℕ) (cur : T8 Bool) :
    iterStepT8 inAdj (n + 1) cur = iterStepT8 inAdj n (stepT8 inAdj cur) := by
  rw [iterStepT8]
  exact force8_eq _ _

private lemma iterStepT8_succ_eq (inAdj : T8 (List Addr8)) (t : ℕ) (init : T8 Bool) :
    iterStepT8 inAdj (t + 1) init = stepT8 inAdj (iterStepT8 inAdj t init) := by
  induction t generalizing init with
  | zero => rw [iterStepT8_step]; rfl
  | succ t ih => rw [iterStepT8_step, ih (stepT8 inAdj init), ← iterStepT8_step]

private lemma buildInAdj8_foldl_mem (es : List (ℕ × ℕ)) (acc : T8 (List Addr8))
    (hbd : ∀ p ∈ es, p.2 < 256) (a : Addr8) (v : ℕ) (hv : v < 256) :
    a ∈ get8 (es.foldl (fun t (u, w) => set8 t (toAddr8 w) (fun l => toAddr8 u :: l)) acc) (toAddr8 v) ↔
      a ∈ get8 acc (toAddr8 v) ∨ ∃ u : ℕ, a = toAddr8 u ∧ (u, v) ∈ es := by
  induction es generalizing acc with
  | nil => simp
  | cons e tl ih =>
    rcases e with ⟨u0, w0⟩
    have hw0 : w0 < 256 := hbd (u0, w0) (by simp)
    have htl : ∀ p ∈ tl, p.2 < 256 := fun p hp => hbd p (List.mem_cons_of_mem _ hp)
    dsimp only [List.foldl_cons]
    rw [ih _ htl]
    by_cases hvw : toAddr8 v = toAddr8 w0
    · have hv_eq : v = w0 := (toAddr8_eq_iff hv hw0).mp hvw
      subst hv_eq
      rw [get8_set8_eq]
      simp only [List.mem_cons]
      constructor
      · rintro ((rfl | hacc) | ⟨u, rfl, hu⟩)
        · exact Or.inr ⟨u0, rfl, Or.inl rfl⟩
        · exact Or.inl hacc
        · exact Or.inr ⟨u, rfl, Or.inr hu⟩
      · rintro (hacc | ⟨u, rfl, (heq | hu)⟩)
        · exact Or.inl (Or.inr hacc)
        · rcases Prod.mk.inj heq with ⟨rfl, _⟩
          exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨u, rfl, hu⟩
    · have hv_ne : v ≠ w0 := fun h => hvw (by rw [h])
      rw [get8_set8_ne _ hvw]
      simp only [List.mem_cons]
      constructor
      · rintro (hacc | ⟨u, rfl, hu⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨u, rfl, Or.inr hu⟩
      · rintro (hacc | ⟨u, rfl, (heq | hu)⟩)
        · exact Or.inl hacc
        · exact (hv_ne (Prod.mk.inj heq).2).elim
        · exact Or.inr ⟨u, rfl, hu⟩

private lemma buildInAdj8_mem_iff (edges : List (ℕ × ℕ)) (hbd : ∀ p ∈ edges, p.2 < 256)
    (a : Addr8) (v : ℕ) (hv : v < 256) :
    a ∈ get8 (buildInAdj8 edges) (toAddr8 v) ↔ ∃ u : ℕ, a = toAddr8 u ∧ (u, v) ∈ edges := by
  unfold buildInAdj8
  rw [buildInAdj8_foldl_mem edges (const8 []) hbd a v hv, get8_const8]
  simp

lemma matrix_pow_nonneg {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ e : ℕ, ∀ i j : Fin D, 0 ≤ (A ^ e) i j
  | 0, i, j => by by_cases h : i = j <;> simp [h]
  | e + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (matrix_pow_nonneg hA e i k) (hA k j)

private lemma iterStepT8_fwd_sound {D : ℕ} (hD : D ≤ 256) {A : Matrix (Fin D) (Fin D) ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) (edges : List (ℕ × ℕ))
    (hpos_iff : ∀ u v : Fin D, 0 < A u v ↔ (u.val, v.val) ∈ edges)
    (hbounds : ∀ p ∈ edges, p.1 < D ∧ p.2 < D)
    (v : Fin D) :
    ∀ (t : ℕ) (j : Fin D),
      get8 (iterStepT8 (buildInAdj8 edges) t (singleT8 v.val)) (toAddr8 j.val) = true →
      0 < (A ^ t) v j := by
  have hbd2 : ∀ p ∈ edges, p.2 < 256 := fun p hp => lt_of_lt_of_le (hbounds p hp).2 hD
  intro t
  induction t with
  | zero =>
    intro j hj
    dsimp only [iterStepT8, singleT8] at hj
    by_cases heq : toAddr8 j.val = toAddr8 v.val
    · have hjv : j = v := Fin.ext ((toAddr8_eq_iff (lt_of_lt_of_le j.isLt hD) (lt_of_lt_of_le v.isLt hD)).mp heq)
      subst hjv; simp
    · rw [get8_set8_ne _ heq, get8_const8] at hj
      cases hj
  | succ t ih =>
    intro j hj
    rw [iterStepT8_succ_eq] at hj
    unfold stepT8 at hj
    rw [get8_map8, List.any_eq_true] at hj
    rcases hj with ⟨a, ha_mem, ha_cur⟩
    obtain ⟨u, rfl, huv⟩ := (buildInAdj8_mem_iff edges hbd2 a j.val (lt_of_lt_of_le j.isLt hD)).mp ha_mem
    have hu_lt : u < D := (hbounds (u, j.val) huv).1
    let m : Fin D := ⟨u, hu_lt⟩
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos'
      (fun k _ => mul_nonneg (matrix_pow_nonneg hA_nn t v k) (hA_nn k j))
      ⟨m, Finset.mem_univ m, mul_pos (ih m ha_cur) ((hpos_iff m j).mpr huv)⟩

private lemma iterStepT8_fwd_upper {D : ℕ} (hD : D ≤ 256) {A : Matrix (Fin D) (Fin D) ℝ}
    (edges : List (ℕ × ℕ))
    (hne_iff : ∀ u v : Fin D, A u v ≠ 0 ↔ (u.val, v.val) ∈ edges)
    (hbounds : ∀ p ∈ edges, p.1 < D ∧ p.2 < D)
    (i : Fin D) :
    ∀ (t : ℕ) (j : Fin D),
      get8 (iterStepT8 (buildInAdj8 edges) t (singleT8 i.val)) (toAddr8 j.val) = false →
      (A ^ t) i j = 0 := by
  have hbd2 : ∀ p ∈ edges, p.2 < 256 := fun p hp => lt_of_lt_of_le (hbounds p hp).2 hD
  intro t
  induction t with
  | zero =>
    intro j hj
    dsimp only [iterStepT8, singleT8] at hj
    have hne : i ≠ j := by
      intro heq; subst heq
      rw [get8_set8_eq] at hj
      cases hj
    simp [hne]
  | succ t ih =>
    intro j hj
    rw [iterStepT8_succ_eq] at hj
    unfold stepT8 at hj
    rw [get8_map8, Bool.eq_false_iff] at hj
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    cases hk : get8 (iterStepT8 (buildInAdj8 edges) t (singleT8 i.val)) (toAddr8 k.val)
    · rw [ih k hk, zero_mul]
    · have hnot : (k.val, j.val) ∉ edges := by
        intro hmem
        have ha_mem : toAddr8 k.val ∈ get8 (buildInAdj8 edges) (toAddr8 j.val) :=
          (buildInAdj8_mem_iff edges hbd2 (toAddr8 k.val) j.val (lt_of_lt_of_le j.isLt hD)).mpr
            ⟨k.val, rfl, hmem⟩
        exact hj (List.any_eq_true.mpr ⟨toAddr8 k.val, ha_mem, hk⟩)
      have hAkj : A k j = 0 := by
        by_contra hne
        exact hnot ((hne_iff k j).mp hne)
      rw [hAkj, mul_zero]

/-- Single-hub primitivity soundness via pure-`Bool` `T8` tree reachability.
Arguments match the `decide +kernel` certificates syntactically (`hub : ℕ`, `edges`) so callers
need zero kernel unfolding during `isDefEq`. -/
theorem all_pos_of_singleHubT8 {D : ℕ} (hD : D ≤ 256) {A : Matrix (Fin D) (Fin D) ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) (edges : List (ℕ × ℕ))
    (hpos_iff : ∀ u v : Fin D, 0 < A u v ↔ (u.val, v.val) ∈ edges)
    (hbounds : ∀ p ∈ edges, p.1 < D ∧ p.2 < D)
    (hub : ℕ) (hhub : hub < D) (tRev tFwd k0 : ℕ) (hsum : tRev + tFwd = k0)
    (hrevFull : checkAllTrueT8 D (iterStepT8 (buildRevInAdj8 edges) tRev (singleT8 hub)) = true)
    (hfwdFull : checkAllTrueT8 D (iterStepT8 (buildInAdj8 edges) tFwd (singleT8 hub)) = true) :
    ∀ i j : Fin D, 0 < (A ^ k0) i j := by
  have hrev_edges_pos : ∀ u v : Fin D, 0 < A.transpose u v ↔ (u.val, v.val) ∈ edges.map Prod.swap := by
    intro u v
    change 0 < A v u ↔ _
    rw [hpos_iff v u, List.mem_map]
    constructor
    · intro h; exact ⟨(v.val, u.val), h, rfl⟩
    · rintro ⟨⟨a, b⟩, hab, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hab
  have hrev_bounds : ∀ p ∈ edges.map Prod.swap, p.1 < D ∧ p.2 < D := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨⟨a, b⟩, hab, rfl⟩
    exact ⟨(hbounds (a, b) hab).2, (hbounds (a, b) hab).1⟩
  have hrev_all : ∀ i : Fin D,
      get8 (iterStepT8 (buildRevInAdj8 edges) tRev (singleT8 hub)) (toAddr8 i.val) = true := by
    intro i
    unfold checkAllTrueT8 at hrevFull
    rw [List.all_eq_true] at hrevFull
    exact hrevFull i.val (List.mem_range.mpr i.isLt)
  have hfwd_all : ∀ j : Fin D,
      get8 (iterStepT8 (buildInAdj8 edges) tFwd (singleT8 hub)) (toAddr8 j.val) = true := by
    intro j
    unfold checkAllTrueT8 at hfwdFull
    rw [List.all_eq_true] at hfwdFull
    exact hfwdFull j.val (List.mem_range.mpr j.isLt)
  let hubFin : Fin D := ⟨hub, hhub⟩
  intro i j
  have hiT : 0 < (A.transpose ^ tRev) hubFin i :=
    iterStepT8_fwd_sound hD (fun a b => hA_nn b a) (edges.map Prod.swap)
      hrev_edges_pos hrev_bounds hubFin tRev i (hrev_all i)
  have hi : 0 < (A ^ tRev) i hubFin := by
    have hpowT : (A.transpose ^ tRev) hubFin i = (A ^ tRev) i hubFin := by
      have : A.transpose ^ tRev = (A ^ tRev).transpose := (Matrix.transpose_pow A tRev).symm
      rw [this]; rfl
    rwa [hpowT] at hiT
  have hj : 0 < (A ^ tFwd) hubFin j :=
    iterStepT8_fwd_sound hD hA_nn edges hpos_iff hbounds hubFin tFwd j (hfwd_all j)
  rw [← hsum, pow_add, Matrix.mul_apply]
  exact Finset.sum_pos'
    (fun m _ => mul_nonneg (matrix_pow_nonneg hA_nn tRev i m) (matrix_pow_nonneg hA_nn tFwd m j))
    ⟨hubFin, Finset.mem_univ hubFin, mul_pos hi hj⟩

/-- Zero-entry soundness via pure-`Bool` `T8` tree reachability.
Arguments match the `decide +kernel` certificate syntactically (`e i j : ℕ`, `edges`). -/
theorem zero_entry_of_checkFalseT8 {D : ℕ} (hD : D ≤ 256) {A : Matrix (Fin D) (Fin D) ℝ}
    (edges : List (ℕ × ℕ))
    (hne_iff : ∀ u v : Fin D, A u v ≠ 0 ↔ (u.val, v.val) ∈ edges)
    (hbounds : ∀ p ∈ edges, p.1 < D ∧ p.2 < D)
    (e i j : ℕ) (hi : i < D) (hj : j < D)
    (hchk : checkFalseT8 (iterStepT8 (buildInAdj8 edges) e (singleT8 i)) j = true) :
    (A ^ e) ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
  unfold checkFalseT8 at hchk
  have hf : get8 (iterStepT8 (buildInAdj8 edges) e (singleT8 i)) (toAddr8 j) = false := by
    cases h : get8 (iterStepT8 (buildInAdj8 edges) e (singleT8 i)) (toAddr8 j)
    · rfl
    · rw [h] at hchk; cases hchk
  exact iterStepT8_fwd_upper hD edges hne_iff hbounds ⟨i, hi⟩ e ⟨j, hj⟩ hf

private lemma checkListNodupT8Aux_sound : ∀ (l : List Addr8) (seen : T8 Bool),
    checkListNodupT8Aux seen l = true → l.Nodup ∧ ∀ a ∈ l, get8 seen a = false
  | [], _, _ => ⟨List.nodup_nil, fun _ h => by cases h⟩
  | a :: tl, seen, h => by
    unfold checkListNodupT8Aux at h
    cases ha : get8 seen a with
    | true => simp [ha] at h
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨htl_nd, htl_seen⟩ := checkListNodupT8Aux_sound tl (set8 seen a (fun _ => true)) h
      have ha_not : a ∉ tl := by
        intro hmem
        have hfalse := htl_seen a hmem
        rw [get8_set8_eq] at hfalse
        cases hfalse
      refine ⟨List.nodup_cons.mpr ⟨ha_not, htl_nd⟩, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hbtl
      · exact ha
      · have hne : b ≠ a := fun heq => ha_not (heq ▸ hbtl)
        have hfalse := htl_seen b hbtl
        rwa [get8_set8_ne _ hne] at hfalse

private lemma buildInAdj8_foldl_eq (es : List (ℕ × ℕ)) (acc : T8 (List Addr8))
    (hbd : ∀ p ∈ es, p.2 < 256) (v : ℕ) (hv : v < 256) :
    get8 (es.foldl (fun t (u, w) => set8 t (toAddr8 w) (fun l => toAddr8 u :: l)) acc) (toAddr8 v) =
      ((es.filter (fun p => p.2 == v)).map (fun p => toAddr8 p.1)).reverse ++ get8 acc (toAddr8 v) := by
  induction es generalizing acc with
  | nil => simp
  | cons e tl ih =>
    rcases e with ⟨u0, w0⟩
    have hw0 : w0 < 256 := hbd (u0, w0) (by simp)
    have htl : ∀ p ∈ tl, p.2 < 256 := fun p hp => hbd p (List.mem_cons_of_mem _ hp)
    dsimp only [List.foldl_cons]
    rw [ih _ htl]
    by_cases hvw : w0 = v
    · subst hvw
      rw [get8_set8_eq]
      simp [List.map_cons, List.reverse_cons, List.append_assoc]
    · have hne : toAddr8 v ≠ toAddr8 w0 := fun h => hvw ((toAddr8_eq_iff hv hw0).mp h).symm
      rw [get8_set8_ne _ hne]
      have hbf : (w0 == v) = false := beq_false_of_ne hvw
      simp [hbf]

private lemma nodup_of_filter_snd_nodup : ∀ (es : List (ℕ × ℕ)),
    (∀ v : ℕ, (es.filter (fun p => p.2 == v)).Nodup) → es.Nodup
  | [], _ => List.nodup_nil
  | p :: tl, h => by
    refine List.nodup_cons.mpr ⟨fun hp => ?_, nodup_of_filter_snd_nodup tl fun v => ?_⟩
    · have hv := h p.2
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.nodup_cons] at hv
      exact hv.1 (List.mem_filter.mpr ⟨hp, beq_self_eq_true p.2⟩)
    · have hv := h v
      rw [List.filter_cons] at hv
      by_cases hEq : (p.2 == v) = true
      · simp only [hEq, ↓reduceIte, List.nodup_cons] at hv
        exact hv.2
      · simp only [hEq] at hv
        exact hv

/-- `O(D + nnz)` `List.Nodup` proof via pure-`Bool` `T8` bucket duplicate check. -/
theorem edges_nodup_of_checkEdgesNodupT8 {D : ℕ} (hD : D ≤ 256) (edges : List (ℕ × ℕ))
    (hbounds : ∀ p ∈ edges, p.1 < D ∧ p.2 < D)
    (hchk : checkEdgesNodupT8 D edges = true) :
    edges.Nodup := by
  have hbd2 : ∀ p ∈ edges, p.2 < 256 := fun p hp => lt_of_lt_of_le (hbounds p hp).2 hD
  unfold checkEdgesNodupT8 at hchk
  rw [List.all_eq_true] at hchk
  refine nodup_of_filter_snd_nodup edges fun v => ?_
  by_cases hv : v < D
  · have hstep := (checkListNodupT8Aux_sound _ _ (hchk v (List.mem_range.mpr hv))).1
    have heq : get8 (buildInAdj8 edges) (toAddr8 v) =
        ((edges.filter (fun p => p.2 == v)).map (fun p => toAddr8 p.1)).reverse := by
      unfold buildInAdj8
      rw [buildInAdj8_foldl_eq edges (const8 []) hbd2 v (lt_of_lt_of_le hv hD),
          get8_const8, List.append_nil]
    rw [heq, List.nodup_reverse] at hstep
    exact List.Nodup.of_map _ hstep
  · have hemp : edges.filter (fun p => p.2 == v) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro p hp
      have hp2 : p.2 < D := (hbounds p hp).2
      have hne : p.2 ≠ v := by omega
      simp [beq_false_of_ne hne]
    rw [hemp]
    exact List.nodup_nil

/-- Exact `matrixNnz` from a duplicate-free edge list matching `A u v ≠ 0`. -/
theorem matrixNnz_eq_of_edgeList {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (edges : List (ℕ × ℕ))
    (h_iff : ∀ u v : Fin D, A u v ≠ 0 ↔ (u.val, v.val) ∈ edges)
    (h_bounds : ∀ p ∈ edges, p.1 < D ∧ p.2 < D)
    (h_nodup : edges.Nodup) :
    matrixNnz A = edges.length := by
  unfold matrixNnz
  have hbij : (Finset.univ.filter (fun p : Fin D × Fin D => A p.1 p.2 ≠ 0)).card =
      edges.toFinset.card := by
    refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact List.mem_toFinset.mpr ((h_iff p.1 p.2).mp hp.2)
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
    · intro q hq
      have hmem : q ∈ edges := List.mem_toFinset.mp hq
      obtain ⟨h1, h2⟩ := h_bounds q hmem
      refine ⟨(⟨q.1, h1⟩, ⟨q.2, h2⟩), ?_, by ext <;> rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (h_iff ⟨q.1, h1⟩ ⟨q.2, h2⟩).mpr hmem⟩
  convert hbij.trans (List.toFinset_card_of_nodup h_nodup)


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



/-! ### Part 2: Exact `subdivAdj` Schur determinant & JSON vertex bijection (`1 ≤ ks j`) -/

theorem det_charMatRecip_subdivAdj_reindex (R : Subring ℝ)
    {r D : ℕ} (L M0 dStar : ℕ) (hL : 2 ≤ L) (hdStar : 2 ≤ dStar)
    (hM0_L : L - 1 ≤ M0) (hM0_d : dStar ≤ M0)
    (ks : Fin r → ℕ) (hks1 : ∀ j, 1 ≤ ks j) (hks_d : ∀ j, ks j ≤ dStar)
    (ws : Fin r → R) (ac : ℕ → R) (vsc : Fin r → ℕ → R) (v0c d0c : ℕ → R)
    (a : Polynomial ℝ) (vs : Fin r → Polynomial ℝ) (v0 d0 : Polynomial ℝ)
    (ha_0 : ac 0 = 0) (ha_deg : ∀ k, L ≤ k → ac k = 0)
    (hvs_deg : ∀ j k, ks j ≤ k → vsc j k = 0)
    (hv0_deg : ∀ k, dStar ≤ k → v0c k = 0)
    (hd0_0 : d0c 0 = 0) (hd0_deg : ∀ k, dStar < k → d0c k = 0)
    (ha_eq : a = ∑ k ∈ Finset.range L, Polynomial.C (ac k : ℝ) * Polynomial.X ^ k)
    (hvs_eq : ∀ j, vs j = ∑ k ∈ Finset.range (ks j), Polynomial.C (vsc j k : ℝ) * Polynomial.X ^ k)
    (hv0_eq : v0 = ∑ k ∈ Finset.range dStar, Polynomial.C (v0c k : ℝ) * Polynomial.X ^ k)
    (hd0_eq : d0 = ∑ k ∈ Finset.range (dStar + 1), Polynomial.C (d0c k : ℝ) * Polynomial.X ^ k)
    (e : (Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks) ≃ Fin D) :
    let A : Matrix (Fin D) (Fin D) ℝ :=
      ((subdivAdj (R := R) L M0 dStar ks ws ac vsc v0c d0c).map R.subtype).reindex e e
    (charMatRecip A).det = (bidiagIB L ks (fun j => (ws j : ℝ)) a vs v0 d0).det := by
  intro A
  let A_vR := subdivAdj (R := R) L M0 dStar ks ws ac vsc v0c d0c
  let M_V : Matrix (Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks)
      (Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks) (Polynomial R) :=
    (1 : Matrix _ _ (Polynomial R)) - (Polynomial.X : Polynomial R) • A_vR.map Polynomial.C
  let M00 : Matrix (Fin (r + 2)) (Fin (r + 2)) (Polynomial R) := fun i j => M_V (.inl i) (.inl j)
  let M01 : Matrix (Fin (r + 2)) (AuxVertex r L M0 dStar ks) (Polynomial R) := fun i b => M_V (.inl i) (.inr b)
  let M10 : Matrix (AuxVertex r L M0 dStar ks) (Fin (r + 2)) (Polynomial R) := fun a j => M_V (.inr a) (.inl j)
  let M11 : Matrix (AuxVertex r L M0 dStar ks) (AuxVertex r L M0 dStar ks) (Polynomial R) :=
    fun a b => M_V (.inr a) (.inr b)
  let N11 := auxInv (R := R) L M0 dStar ks
  have hM11_def : M11 = fun a b => (if a = b then 1 else 0) - Polynomial.X * Polynomial.C (A_vR (.inr a) (.inr b)) := by
    refine Matrix.ext fun a b => by simp [M11, M_V, Matrix.one_apply]
  have hM11_N11 : M11 * N11 = 1 := by
    rw [hM11_def]; exact aux_M11_mul_N11 L M0 dStar ks ws ac vsc v0c d0c
  have hM11_det : M11.det = 1 := by
    rw [hM11_def]; exact (aux_M11_det_eq_one L M0 dStar ks ws ac vsc v0c d0c).1
  have hschur := schur_complement_eq_bidiagIB L M0 dStar hL hdStar hM0_L hM0_d ks hks1 hks_d
    ws ac vsc v0c d0c ha_0 ha_deg hvs_deg hv0_deg hd0_0 hd0_deg
  -- Compute M_V.det = (M00 - M01 * N11 * M10).det via block elimination
  let E : Matrix (Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks)
      (Fin (r + 2) ⊕ AuxVertex r L M0 dStar ks) (Polynomial R) :=
    Matrix.fromBlocks 1 0 (-(N11 * M10)) 1
  have hE_det : E.det = 1 := by
    simp [E, Matrix.det_fromBlocks_zero₁₂]
  have hMV_blocks : M_V = Matrix.fromBlocks M00 M01 M10 M11 := by
    refine Matrix.ext fun x y => by cases x <;> cases y <;> rfl
  have hprod : M_V * E = Matrix.fromBlocks (M00 - M01 * N11 * M10) M01 0 M11 := by
    rw [hMV_blocks]
    dsimp only [E]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.mul_neg, zero_add]
    congr 1
    · rw [← Matrix.mul_assoc, sub_eq_add_neg]
    · rw [← Matrix.mul_assoc, hM11_N11, Matrix.one_mul, add_neg_cancel]
  have hMV_det : M_V.det = (M00 - M01 * N11 * M10).det := by
    calc M_V.det = M_V.det * E.det := by rw [hE_det, mul_one]
      _ = (M_V * E).det := (Matrix.det_mul M_V E).symm
      _ = (M00 - M01 * N11 * M10).det * M11.det := by rw [hprod, Matrix.det_fromBlocks_zero₂₁]
      _ = (M00 - M01 * N11 * M10).det := by rw [hM11_det, mul_one]
  -- Map M_V from Polynomial R to Polynomial ℝ via Polynomial.mapRingHom R.subtype
  let φ : Polynomial R →+* Polynomial ℝ := Polynomial.mapRingHom R.subtype
  have hchar_eq : charMatRecip A = (M_V.map φ).reindex e e := by
    refine Matrix.ext fun i j => ?_
    simp only [charMatRecip, A, M_V, φ, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      EmbeddingLike.apply_eq_iff_eq, Polynomial.coe_mapRingHom, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C]
    split_ifs <;> simp [A_vR]
  rw [hchar_eq, Matrix.det_reindex_self]
  have hdet_map : (M_V.map φ).det = φ M_V.det := by
    simpa [RingHom.mapMatrix_apply] using (RingHom.map_det φ M_V).symm
  have hdet_map2 : φ (M00 - M01 * N11 * M10).det = ((M00 - M01 * N11 * M10).map φ).det := by
    simpa [RingHom.mapMatrix_apply] using RingHom.map_det φ (M00 - M01 * N11 * M10)
  rw [hdet_map, hMV_det, hdet_map2]
  congr 1
  refine Matrix.ext fun i j => ?_
  have h1 := hschur i j
  let M00' : Matrix (Fin (r + 2)) (Fin (r + 2)) (Polynomial R) :=
    fun i j => (if i = j then 1 else 0) - Polynomial.X * Polynomial.C (A_vR (.inl i) (.inl j))
  let M01' : Matrix (Fin (r + 2)) (AuxVertex r L M0 dStar ks) (Polynomial R) :=
    fun i b => -Polynomial.X * Polynomial.C (A_vR (.inl i) (.inr b))
  let M10' : Matrix (AuxVertex r L M0 dStar ks) (Fin (r + 2)) (Polynomial R) :=
    fun a j => -Polynomial.X * Polynomial.C (A_vR (.inr a) (.inl j))
  have hS_eq : (M00 - M01 * N11 * M10) i j = (M00' - M01' * N11 * M10') i j := by
    have h00 : M00 = M00' := Matrix.ext fun x y => by simp [M00, M00', M_V, Matrix.one_apply]
    have h01 : M01 = M01' := Matrix.ext fun x b => by simp [M01, M01', M_V]; ring
    have h10 : M10 = M10' := Matrix.ext fun a y => by simp [M10, M10', M_V]; ring
    rw [h00, h01, h10]
  rw [Matrix.map_apply, hS_eq]
  change φ ((M00' - M01' * N11 * M10') i j) = _
  rw [h1]
  simp only [bidiagIB, φ, Polynomial.coe_mapRingHom]
  split_ifs <;> simp [ha_eq, hvs_eq, hv0_eq, hd0_eq, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
    Polynomial.map_sum]

/-- Cumulative offset of `z`-chains for `1 ≤ ks j`. -/
def zOffsetGen {r : ℕ} (ks : Fin r → ℕ) (j : Fin r) : ℕ :=
  ∑ i : Fin r, if i.val < j.val then ks i - 1 else 0

/-- Exact `Nat` index of `Fin (r + 2) ⊕ AuxVertex r L (L - 1) dStar ks` matching Ex 6.1 & 6.2 JSONs! -/
def subdivToNatGen {r : ℕ} (L dStar : ℕ) (ks : Fin r → ℕ) :
    Fin (r + 2) ⊕ AuxVertex r L (L - 1) dStar ks → ℕ
  | Sum.inl i => i.val
  | Sum.inr (.y m) => (r + 2) + m.val
  | Sum.inr (.x m) => (r + L) + m.val
  | Sum.inr (.z j m) => (r + 2 * L - 2) + zOffsetGen ks j + m.val
  | Sum.inr (.u m) => ((∑ j : Fin r, ks j) + 2 * L - 2) + m.val

private lemma zOffsetGen_lt_sum {r : ℕ} (ks : Fin r → ℕ) (j : Fin r) (p : Fin (ks j - 1)) :
    zOffsetGen ks j + p.val < ∑ i : Fin r, (ks i - 1) := by
  unfold zOffsetGen
  have hle : (∑ i : Fin r, if i.val < j.val then ks i - 1 else 0) + (ks j - 1) ≤
      ∑ i : Fin r, (ks i - 1) := by
    rw [← Finset.add_sum_erase (s := Finset.univ) (a := j) (f := fun i : Fin r => ks i - 1) (Finset.mem_univ j)]
    have hsplit : ∑ i : Fin r, (if i.val < j.val then ks i - 1 else 0) =
        ∑ i ∈ Finset.univ.erase j, (if i.val < j.val then ks i - 1 else 0) := by
      rw [← Finset.add_sum_erase (s := Finset.univ) (a := j)
        (f := fun i : Fin r => if i.val < j.val then ks i - 1 else 0) (Finset.mem_univ j)]
      simp
    rw [hsplit, add_comm]
    refine Nat.add_le_add_left (Finset.sum_le_sum fun i _ => by split_ifs <;> omega) _
  omega

private lemma sum_ks_sub_one_gen {r : ℕ} (ks : Fin r → ℕ) (hks : ∀ j, 1 ≤ ks j) :
    r + ∑ i : Fin r, (ks i - 1) = ∑ i : Fin r, ks i := by
  have h1 : ∑ i : Fin r, (1 + (ks i - 1)) = ∑ i : Fin r, ks i :=
    Finset.sum_congr rfl fun i _ => by have := hks i; omega
  rw [Finset.sum_add_distrib] at h1
  simpa using h1

private lemma subdivToNatGen_lt {r : ℕ} (L dStar : ℕ) (hL : 3 ≤ L) (hdStar : 2 ≤ dStar)
    (ks : Fin r → ℕ) (hks : ∀ j, 1 ≤ ks j) (v : Fin (r + 2) ⊕ AuxVertex r L (L - 1) dStar ks) :
    subdivToNatGen L dStar ks v < (∑ j : Fin r, ks j) + 2 * L + dStar - 3 := by
  have hS := sum_ks_sub_one_gen ks hks
  rcases v with i | (m | m | ⟨j, m⟩ | m)
  · simp only [subdivToNatGen]; omega
  · simp only [subdivToNatGen]; omega
  · simp only [subdivToNatGen]; omega
  · simp only [subdivToNatGen]; have := zOffsetGen_lt_sum ks j m; omega
  · simp only [subdivToNatGen]; omega

private lemma subdivToNatGen_injective {r : ℕ} (L dStar : ℕ) (hL : 3 ≤ L)
    (ks : Fin r → ℕ) (hks : ∀ j, 1 ≤ ks j) :
    Function.Injective (subdivToNatGen L dStar ks) := by
  have hS := sum_ks_sub_one_gen ks hks
  have hz_ord : ∀ (j₁ j₂ : Fin r) (p₁ : Fin (ks j₁ - 1)) (p₂ : Fin (ks j₂ - 1)),
      j₁.val < j₂.val → zOffsetGen ks j₁ + p₁.val < zOffsetGen ks j₂ := by
    intro j₁ j₂ p₁ p₂ hlt
    have hle : zOffsetGen ks j₁ + (ks j₁ - 1) ≤ zOffsetGen ks j₂ := by
      unfold zOffsetGen
      rw [← Finset.add_sum_erase (s := Finset.univ) (a := j₁)
        (f := fun i => if i.val < j₂.val then ks i - 1 else 0) (Finset.mem_univ j₁)]
      simp only [hlt, ↓reduceIte]
      rw [add_comm (ks j₁ - 1)]
      refine Nat.add_le_add_right ?_ _
      rw [← Finset.add_sum_erase (s := Finset.univ) (a := j₁)
        (f := fun i => if i.val < j₁.val then ks i - 1 else 0) (Finset.mem_univ j₁)]
      simp only [lt_irrefl, ↓reduceIte, zero_add]
      refine Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    omega
  intro x y hxy
  rcases x with i | (p | p | ⟨j, p⟩ | p) <;> rcases y with i' | (q | q | ⟨j', q⟩ | q)
  all_goals simp only [subdivToNatGen] at hxy
  · congr 1; exact Fin.ext hxy
  · omega
  · omega
  · have := zOffsetGen_lt_sum ks j' q; omega
  · omega
  · omega
  · congr 1; congr 1; exact Fin.ext (by omega)
  · omega
  · have := zOffsetGen_lt_sum ks j' q; omega
  · omega
  · omega
  · omega
  · congr 1; congr 1; exact Fin.ext (by omega)
  · have := zOffsetGen_lt_sum ks j' q; omega
  · omega
  · have := zOffsetGen_lt_sum ks j p; omega
  · have := zOffsetGen_lt_sum ks j p; omega
  · have := zOffsetGen_lt_sum ks j p; omega
  · by_cases hjj : j = j'
    · subst hjj; congr 1; congr 1; exact Fin.ext (by omega)
    · rcases lt_or_gt_of_ne (fun h => hjj (Fin.ext h)) with hlt | hgt
      · have := hz_ord j j' p q hlt; omega
      · have := hz_ord j' j q p hgt; omega
  · have := zOffsetGen_lt_sum ks j p; omega
  · omega
  · omega
  · omega
  · have := zOffsetGen_lt_sum ks j' q; omega
  · congr 1; congr 1; exact Fin.ext (by omega)

/-- Explicit bijection `(Fin (r + 2) ⊕ AuxVertex r L (L - 1) dStar ks) ≃ Fin D` for `1 ≤ ks j`. -/
noncomputable def subdivEquivGen {r : ℕ} (L dStar : ℕ) (hL : 3 ≤ L) (hdStar : 2 ≤ dStar)
    (ks : Fin r → ℕ) (hks : ∀ j, 1 ≤ ks j) :
    (Fin (r + 2) ⊕ AuxVertex r L (L - 1) dStar ks) ≃
      Fin ((∑ j : Fin r, ks j) + 2 * L + dStar - 3) := by
  let f : Fin (r + 2) ⊕ AuxVertex r L (L - 1) dStar ks → Fin ((∑ j : Fin r, ks j) + 2 * L + dStar - 3) :=
    fun v => ⟨subdivToNatGen L dStar ks v, subdivToNatGen_lt L dStar hL hdStar ks hks v⟩
  have hfinj : Function.Injective f := fun x y h =>
    subdivToNatGen_injective L dStar hL ks hks (congrArg Fin.val h)
  have hcard : Fintype.card (Fin (r + 2) ⊕ AuxVertex r L (L - 1) dStar ks) =
      Fintype.card (Fin ((∑ j : Fin r, ks j) + 2 * L + dStar - 3)) := by
    rw [Fintype.card_sum, card_auxVertex, Fintype.card_fin, Fintype.card_fin]
    have hS := sum_ks_sub_one_gen ks hks
    omega
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩)

/-! ### Part 3: Fast kernel 1-pass sparse matrix-vector accumulator for `A1 * u = β u`, `vᵀ A1 = β vᵀ` -/

def accumMatVec (D : ℕ) (edges : List (ℕ × ℕ × ℤ)) (u : Array ℤ) : Array ℤ :=
  edges.foldl (fun acc e =>
    if h : e.1 < acc.size then acc.set e.1 (acc[e.1] + e.2.2 * u.getD e.2.1 0) h else acc)
    (Array.replicate D 0)

lemma accumMatVec_size (D : ℕ) (edges : List (ℕ × ℕ × ℤ)) (u : Array ℤ) :
    (accumMatVec D edges u).size = D := by
  unfold accumMatVec
  suffices ∀ (es : List (ℕ × ℕ × ℤ)) (acc : Array ℕ → Unit) (a : Array ℤ), a.size = D →
      (es.foldl (fun acc e => if h : e.1 < acc.size then acc.set e.1 (acc[e.1] + e.2.2 * u.getD e.2.1 0) h else acc) a).size = D by
    exact this edges (fun _ => ()) (Array.replicate D 0) Array.size_replicate
  intro es _
  induction es with
  | nil => intro a h; exact h
  | cons e tl ih =>
    intro a h
    dsimp only [List.foldl_cons]
    split_ifs with he
    · exact ih _ (by simp [h])
    · exact ih _ h

lemma accumMatVec_getD (D : ℕ) (edges : List (ℕ × ℕ × ℤ)) (u : Array ℤ) (i : ℕ) (hi : i < D) :
    (accumMatVec D edges u).getD i 0 =
      ((edges.filter (fun e => e.1 == i)).map (fun e => e.2.2 * u.getD e.2.1 0)).sum := by
  unfold accumMatVec
  suffices ∀ (es : List (ℕ × ℕ × ℤ)) (a : Array ℤ), a.size = D →
      (es.foldl (fun acc e => if h : e.1 < acc.size then acc.set e.1 (acc[e.1] + e.2.2 * u.getD e.2.1 0) h else acc) a).getD i 0 =
        a.getD i 0 + ((es.filter (fun e => e.1 == i)).map (fun e => e.2.2 * u.getD e.2.1 0)).sum by
    have h := this edges (Array.replicate D 0) Array.size_replicate
    simpa [Array.getD, hi] using h
  intro es
  induction es with
  | nil => intro a _; simp
  | cons e tl ih =>
    intro a ha
    dsimp only [List.foldl_cons]
    by_cases he : e.1 < a.size
    · simp only [he, ↓reduceDIte]
      have ha' : (a.set e.1 (a[e.1] + e.2.2 * u.getD e.2.1 0) he).size = D := by simp [ha]
      rw [ih _ ha']
      by_cases hei : e.1 = i
      · subst hei
        have hlt : e.1 < a.size := he
        have hget : (a.set e.1 (a[e.1] + e.2.2 * u.getD e.2.1 0) he).getD e.1 0 =
            a.getD e.1 0 + e.2.2 * u.getD e.2.1 0 := by simp [Array.getD, hlt]
        rw [hget]
        simp [add_assoc]
      · have hlt : i < a.size := by omega
        have hget : (a.set e.1 (a[e.1] + e.2.2 * u.getD e.2.1 0) he).getD i 0 = a.getD i 0 := by
          simp [Array.getD, hlt, hei]
        have hbeq : (e.1 == i) = false := beq_false_of_ne hei
        rw [hget]
        simp [hbeq]
    · simp only [he, ↓reduceDIte]
      rw [ih a ha]
      have hne : e.1 ≠ i := fun h => he (by omega)
      have hbeq : (e.1 == i) = false := beq_false_of_ne hne
      simp [hbeq]

end BoyleHandelmanGSC.Examples
