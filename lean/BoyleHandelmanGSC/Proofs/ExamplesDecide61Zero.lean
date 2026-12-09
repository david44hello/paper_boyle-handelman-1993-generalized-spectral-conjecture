/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Proofs.ExamplesSubdiv
import all BoyleHandelmanGSC.Proofs.ExamplesSubdiv
public import BoyleHandelmanGSC.Proofs.ExamplesDecide61
import all BoyleHandelmanGSC.Proofs.ExamplesDecide61

@[expose] public section

namespace BoyleHandelmanGSC.Examples

private lemma iterStepT8_add (inAdj : T8 (List Addr8)) (m n : ℕ) (cur : T8 Bool) :
    iterStepT8 inAdj (m + n) cur = iterStepT8 inAdj n (iterStepT8 inAdj m cur) := by
  induction m generalizing cur with
  | zero => simp [iterStepT8]
  | succ m ih =>
    rw [Nat.succ_add, iterStepT8_step, iterStepT8_step]
    exact ih (stepT8 inAdj cur)

private def eq1 (a b : T1 Bool) : Bool := (a.1 == b.1) && (a.2 == b.2)
private def eq2 (a b : T2 Bool) : Bool := eq1 a.1 b.1 && eq1 a.2 b.2
private def eq3 (a b : T1 (T2 Bool)) : Bool := eq2 a.1 b.1 && eq2 a.2 b.2
private def eq4 (a b : T4 Bool) : Bool := eq3 a.1 b.1 && eq3 a.2 b.2
private def eq5 (a b : T1 (T4 Bool)) : Bool := eq4 a.1 b.1 && eq4 a.2 b.2
private def eq6 (a b : T2 (T4 Bool)) : Bool := eq5 a.1 b.1 && eq5 a.2 b.2
private def eq7 (a b : T1 (T2 (T4 Bool))) : Bool := eq6 a.1 b.1 && eq6 a.2 b.2
private def eq8 (a b : T8 Bool) : Bool := eq7 a.1 b.1 && eq7 a.2 b.2

private lemma eq_of_eq1 {a b : T1 Bool} (h : eq1 a b = true) : a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [eq1, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
private lemma eq_of_eq2 {a b : T2 Bool} (h : eq2 a b = true) : a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [eq2, Bool.and_eq_true] at h; rw [eq_of_eq1 h.1, eq_of_eq1 h.2]
private lemma eq_of_eq3 {a b : T1 (T2 Bool)} (h : eq3 a b = true) : a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [eq3, Bool.and_eq_true] at h; rw [eq_of_eq2 h.1, eq_of_eq2 h.2]
private lemma eq_of_eq4 {a b : T4 Bool} (h : eq4 a b = true) : a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [eq4, Bool.and_eq_true] at h; rw [eq_of_eq3 h.1, eq_of_eq3 h.2]
private lemma eq_of_eq5 {a b : T1 (T4 Bool)} (h : eq5 a b = true) : a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [eq5, Bool.and_eq_true] at h; rw [eq_of_eq4 h.1, eq_of_eq4 h.2]
private lemma eq_of_eq6 {a b : T2 (T4 Bool)} (h : eq6 a b = true) : a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [eq6, Bool.and_eq_true] at h; rw [eq_of_eq5 h.1, eq_of_eq5 h.2]
private lemma eq_of_eq7 {a b : T1 (T2 (T4 Bool))} (h : eq7 a b = true) : a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [eq7, Bool.and_eq_true] at h; rw [eq_of_eq6 h.1, eq_of_eq6 h.2]
private lemma eq_of_eq8 {a b : T8 Bool} (h : eq8 a b = true) : a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [eq8, Bool.and_eq_true] at h; rw [eq_of_eq7 h.1, eq_of_eq7 h.2]

private def ofListT8 (vs : List ℕ) : T8 Bool :=
  vs.foldl (fun acc v => set8 acc (toAddr8 v) (fun _ => true)) (const8 false)

private def ex61ZeroCk2 : T8 Bool :=
  ofListT8 (0 :: 136 :: (List.range 103).map (· + 21))

private def ex61ZeroCk3 : T8 Bool :=
  ofListT8 (List.range 16 ++ (List.range 161).map (· + 21))

private lemma ex61_zero_step1_chk :
    eq8 (iterStepT8 (buildInAdj8 ex61Edges) 58 (singleT8 78)) (singleT8 0) = true := by
  decide +kernel

private lemma ex61_zero_step2_chk :
    eq8 (iterStepT8 (buildInAdj8 ex61Edges) 58 (singleT8 0)) ex61ZeroCk2 = true := by
  decide +kernel

private lemma ex61_zero_step3_chk :
    eq8 (iterStepT8 (buildInAdj8 ex61Edges) 58 ex61ZeroCk2) ex61ZeroCk3 = true := by
  decide +kernel

private lemma ex61_zero_step4 :
    checkFalseT8 (iterStepT8 (buildInAdj8 ex61Edges) 58 ex61ZeroCk3) 224 = true := by
  decide +kernel

lemma ex61_zero_wit :
    checkFalseT8 (iterStepT8 (buildInAdj8 ex61Edges) 232 (singleT8 78)) 224 = true := by
  have h1 : (232 : ℕ) = 58 + (58 + (58 + 58)) := rfl
  rw [h1, iterStepT8_add, eq_of_eq8 ex61_zero_step1_chk, iterStepT8_add,
      eq_of_eq8 ex61_zero_step2_chk, iterStepT8_add, eq_of_eq8 ex61_zero_step3_chk]
  exact ex61_zero_step4

end BoyleHandelmanGSC.Examples
