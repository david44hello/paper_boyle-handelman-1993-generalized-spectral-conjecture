/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import RegistrySolution

/-!
# Axiom Verification for Palomar Flagship Theorems

Run `lake env lean PrintAxioms.lean` to verify that every Palomar flagship theorem in
`RegistrySolution` depends solely on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero unfinished proofs.
-/

#check @BoyleHandelmanGSC.Registry.theorem_1_cyclic_cokernel_gsc
#print axioms BoyleHandelmanGSC.Registry.theorem_1_cyclic_cokernel_gsc

#check @BoyleHandelmanGSC.Registry.theorem_2_derogatory_subfield_gsc
#print axioms BoyleHandelmanGSC.Registry.theorem_2_derogatory_subfield_gsc

#check @BoyleHandelmanGSC.Registry.theorem_3_prepeeled_derogatory_gsc
#print axioms BoyleHandelmanGSC.Registry.theorem_3_prepeeled_derogatory_gsc

#check @BoyleHandelmanGSC.Registry.corollary_4_6_large_perron_derogatory
#print axioms BoyleHandelmanGSC.Registry.corollary_4_6_large_perron_derogatory

#check @BoyleHandelmanGSC.Registry.theorem_4_2_principal_scaled_nonunital
#print axioms BoyleHandelmanGSC.Registry.theorem_4_2_principal_scaled_nonunital

#check @BoyleHandelmanGSC.Registry.theorem_4_3_dense_nonunital_realization
#print axioms BoyleHandelmanGSC.Registry.theorem_4_3_dense_nonunital_realization
