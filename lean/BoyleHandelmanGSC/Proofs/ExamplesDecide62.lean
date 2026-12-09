/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BoyleHandelmanGSC.Proofs.ExamplesData
public import BoyleHandelmanGSC.Proofs.ExamplesSubdiv
import all BoyleHandelmanGSC.Proofs.ExamplesSubdiv
public import BoyleHandelmanGSC.Proofs.ExamplesRank
import all BoyleHandelmanGSC.Proofs.ExamplesRank
public import BoyleHandelmanGSC.Proofs.ExamplesSpec
import all BoyleHandelmanGSC.Proofs.ExamplesSpec

@[expose] public section

namespace BoyleHandelmanGSC.Examples

open BoyleHandelmanGSC.ExamplesData

/-! ### Example 6.2 (`D = 204, nnz = 723, k₀ = 97`) kernel-decided certificates -/

def ex62HostSpec : SubdivCertSpec where
  r := ex62HostR
  L := ex62HostL
  dStar := ex62HostDStar
  aMin := 9
  d0Min := 9
  ks := ex62HostKs
  wsNum := ex62HostWsNum
  wsDen := ex62HostWsDen
  aDen := ex62HostADen
  aNum := ex62HostANum
  d0Den := ex62HostD0Den
  d0Num := ex62HostD0Num
  vDen := ex62HostVDen
  vsNum := ex62HostVsNum
  vRNum := ex62HostVRNum

def ex62BlockSpec : SubdivCertSpec where
  r := ex62BlockR
  L := ex62BlockL
  dStar := ex62BlockDStar
  aMin := 7
  d0Min := 7
  ks := ex62BlockKs
  wsNum := ex62BlockWsNum
  wsDen := ex62BlockWsDen
  aDen := ex62BlockADen
  aNum := ex62BlockANum
  d0Den := ex62BlockD0Den
  d0Num := ex62BlockD0Num
  vDen := ex62BlockVDen
  vsNum := ex62BlockVsNum
  vRNum := ex62BlockVRNum

lemma ex62HostSpec_valid : ex62HostSpec.valid = true := by decide +kernel
lemma ex62HostSpec_dim : ex62HostSpec.dim = 105 := by decide +kernel
lemma ex62BlockSpec_valid : ex62BlockSpec.valid = true := by decide +kernel
lemma ex62BlockSpec_dim : ex62BlockSpec.dim = 100 := by decide +kernel

lemma ex62HostSpec_det_chk : ex62HostSpec.checkDet 10 [10, -21, 10, -21] = true := by
  decide +kernel
lemma ex62BlockSpec_det_chk : ex62BlockSpec.checkDet 2 [2, -3, 2, -3] = true := by
  decide +kernel
lemma ex62HostEdges_bounds :
    (subdivEdgeListThr ex62HostSpec.r ex62HostSpec.L ex62HostSpec.dStar
      ex62HostSpec.aMin ex62HostSpec.d0Min ex62HostSpec.ks).all
      (fun p => decide (p.1 < 105) && decide (p.2 < 105)) = true := by
  decide +kernel
lemma ex62BlockEdges_bounds :
    (subdivEdgeListThr ex62BlockSpec.r ex62BlockSpec.L ex62BlockSpec.dStar
      ex62BlockSpec.aMin ex62BlockSpec.d0Min ex62BlockSpec.ks).all
      (fun p => decide (p.1 < 100) && decide (p.2 < 100)) = true := by
  decide +kernel

lemma ex62U1_valid :
    (ex62U1Num.length == 100) && decide (0 < ex62U1Den) && checkAllPos ex62U1Num = true := by
  decide +kernel
lemma ex62V1_valid :
    (ex62V1Num.length == 100) && decide (0 < ex62V1Den) && checkAllPos ex62V1Num = true := by
  decide +kernel
lemma ex62Block_right_eig_chk :
    checkSubdivRightEig ex62BlockSpec 3 2 ex62U1Num.toArray = true := by
  decide +kernel
lemma ex62Block_left_eig_chk :
    checkSubdivLeftEig ex62BlockSpec 3 2 ex62V1Num.toArray = true := by
  decide +kernel
lemma ex62Block_dot_chk :
    checkDotOne 100 ex62U1Num.toArray ex62V1Num.toArray ex62U1Den ex62V1Den = true := by
  decide +kernel

/-- Exact edge list of Example 6.2 (`204×204`, `723` edges). -/
def ex62RepList (u : ℕ) : List ℕ :=
  if u == 0 then [0]
  else if u == 1 then (List.finRange 100).map (fun a => 1 + a.val)
  else [u + 99]

def ex62Edges : List (ℕ × ℕ) :=
  let hostEdges := subdivEdgeListThr ex62HostSpec.r ex62HostSpec.L ex62HostSpec.dStar
    ex62HostSpec.aMin ex62HostSpec.d0Min ex62HostSpec.ks
  let blockEdges := subdivEdgeListThr ex62BlockSpec.r ex62BlockSpec.L ex62BlockSpec.dStar
    ex62BlockSpec.aMin ex62BlockSpec.d0Min ex62BlockSpec.ks
  let off := hostEdges.flatMap fun (u, v) =>
    if u == v then
      if u == 1 then [] else (ex62RepList u).map (fun a => (a, a))
    else
      (ex62RepList u).flatMap fun a => (ex62RepList v).map fun b => (a, b)
  off ++ blockEdges.map (fun (a, b) => (1 + a, 1 + b))

lemma ex62Edges_len : ex62Edges.length = 723 := by decide +kernel
lemma ex62Edges_nodup_chk : checkEdgesNodupT8 204 ex62Edges = true := by decide +kernel
lemma ex62Edges_bounds : ex62Edges.all (fun p => decide (p.1 < 204) && decide (p.2 < 204)) = true := by
  decide +kernel
lemma ex62_hub_rev :
    checkAllTrueT8 204 (iterStepT8 (buildRevInAdj8 ex62Edges) 45 (singleT8 1)) = true := by
  decide +kernel
lemma ex62_hub_fwd :
    checkAllTrueT8 204 (iterStepT8 (buildInAdj8 ex62Edges) 52 (singleT8 1)) = true := by
  decide +kernel

end BoyleHandelmanGSC.Examples
