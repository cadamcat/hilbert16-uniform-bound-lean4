import Lean.Elab.Term
import Hilbert16.OneRateLayers.Pending.WeightedDefectIndependent
/-! # Reusing the Gevrey tail and polarization estimates -/

open Lean Elab Term Meta in
elab "analyticKernel%" n:ident : term => do
  let name := mkPrivateNameCore `Hilbert16.OneRateLayers.Pending.WeightedDefectIndependent
    (`Hilbert16.OneRateLayers ++ n.getId)
  mkConstWithFreshMVarLevels name

open Lean Elab Term Meta in
elab "roomKernel%" n:ident : term => do
  let name := mkPrivateNameCore `Hilbert16.OneRateLayers.Pending.WeightedDefectIndependent.RoomInputs
    (`Hilbert16.OneRateLayers ++ n.getId)
  mkConstWithFreshMVarLevels name
