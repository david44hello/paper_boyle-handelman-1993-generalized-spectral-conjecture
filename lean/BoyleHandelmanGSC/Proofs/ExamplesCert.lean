/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Proofs.ExamplesDecide
public import BoyleHandelmanGSC.Proofs.ExamplesCert61
public import BoyleHandelmanGSC.Proofs.ExamplesCert62

public section

namespace BoyleHandelmanGSC

theorem example_6_1_laffey_meehan_cert_proved :
    let Λ : Fin 5 → ℂ := ![(31 / 10 : ℂ), (29 / 10 : ℂ), -2, -2, -2]
    ∃ A : Matrix (Fin 247) (Fin 247) ℚ,
      MatrixOverRNonneg (zHalfGamma (1 / 10 : ℝ)) (A.map (algebraMap ℚ ℝ)) ∧
      matrixNnz (A.map (algebraMap ℚ ℝ)) = 457 ∧
      IsPrimitive (A.map (algebraMap ℚ ℝ)) ∧
      HasExactPrimitivityExp (A.map (algebraMap ℚ ℝ)) 233 ∧
      HasNonzeroSpectrum (A.map (algebraMap ℚ ℝ)) Λ ∧
      Matrix.rank (A + (2 : ℚ) • (1 : Matrix (Fin 247) (Fin 247) ℚ)) = 244 :=
  Examples.example_6_1_laffey_meehan_cert_proved

theorem example_6_2_complex_cert_proved :
    let Λ : Fin 5 → ℂ := ![(21 / 10 : ℂ), Complex.I, -Complex.I, Complex.I, -Complex.I]
    ∃ A : Matrix (Fin 204) (Fin 204) ℚ,
      (∀ i j : Fin 204, 0 ≤ A i j) ∧
      matrixNnz (A.map (algebraMap ℚ ℝ)) = 723 ∧
      IsPrimitive (A.map (algebraMap ℚ ℝ)) ∧
      HasExactPrimitivityExp (A.map (algebraMap ℚ ℝ)) 97 ∧
      HasNonzeroSpectrum (A.map (algebraMap ℚ ℝ)) Λ ∧
      Matrix.rank (A ^ 2 + (1 : Matrix (Fin 204) (Fin 204) ℚ)) = 200 :=
  Examples.example_6_2_complex_cert_proved

end BoyleHandelmanGSC
