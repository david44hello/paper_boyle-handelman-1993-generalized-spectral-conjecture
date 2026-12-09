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

/-! ### Example 6.1 (`D = 247, nnz = 457, k₀ = 233`) kernel-decided certificates -/

def ex61Spec : SubdivCertSpec where
  r := ex61HostR
  L := ex61HostL
  dStar := ex61HostDStar
  aMin := 13
  d0Min := 13
  ks := ex61HostKs
  wsNum := ex61HostWsNum
  wsDen := ex61HostWsDen
  aDen := ex61HostADen
  aNum := ex61HostANum
  d0Den := ex61HostD0Den
  d0Num := ex61HostD0Num
  vDen := ex61HostVDen
  vsNum := ex61HostVsNum
  vRNum := ex61HostVRNum

lemma ex61Spec_valid : ex61Spec.valid = true := by decide +kernel
lemma ex61Spec_dim : ex61Spec.dim = 245 := by decide +kernel
lemma ex61Spec_25smooth :
    is25Smooth ex61Spec.aDen.toNat && is25Smooth ex61Spec.d0Den.toNat &&
    is25Smooth ex61Spec.vDen.toNat && ex61Spec.wsDen.all (fun d => is25Smooth d.toNat) = true := by
  decide +kernel
lemma ex61Spec_det_chk : ex61Spec.checkDet 100 [100, -400, -301, 1798] = true := by
  decide +kernel
lemma ex61HostEdges_bounds :
    (subdivEdgeListThr ex61Spec.r ex61Spec.L ex61Spec.dStar ex61Spec.aMin ex61Spec.d0Min ex61Spec.ks).all
      (fun p => decide (p.1 < 245) && decide (p.2 < 245)) = true := by
  decide +kernel

/-- Exact edge list of Example 6.1 (`247×247`, `457` edges) built from `ex61Spec` host edges. -/
def ex61RepList (u : ℕ) : List ℕ :=
  if u == 0 then [0] else if u == 1 then [1, 2] else if u == 2 then [3, 4] else [u + 2]

def ex61Edges : List (ℕ × ℕ) :=
  let hostEdges := subdivEdgeListThr ex61Spec.r ex61Spec.L ex61Spec.dStar ex61Spec.aMin ex61Spec.d0Min ex61Spec.ks
  let off := hostEdges.flatMap fun (u, v) =>
    if u == v then
      if u == 1 || u == 2 then [] else (ex61RepList u).map (fun a => (a, a))
    else
      (ex61RepList u).flatMap fun a => (ex61RepList v).map fun b => (a, b)
  off ++ [(1, 2), (2, 1), (3, 4), (4, 3)]

lemma ex61Edges_len : ex61Edges.length = 457 := by decide +kernel
lemma ex61Edges_nodup_chk : checkEdgesNodupT8 247 ex61Edges = true := by decide +kernel
lemma ex61Edges_bounds : ex61Edges.all (fun p => decide (p.1 < 247) && decide (p.2 < 247)) = true := by
  decide +kernel
lemma ex61_hub_rev :
    checkAllTrueT8 247 (iterStepT8 (buildRevInAdj8 ex61Edges) 117 (singleT8 1)) = true := by
  decide +kernel
lemma ex61_hub_fwd :
    checkAllTrueT8 247 (iterStepT8 (buildInAdj8 ex61Edges) 116 (singleT8 1)) = true := by
  decide +kernel

end BoyleHandelmanGSC.Examples
