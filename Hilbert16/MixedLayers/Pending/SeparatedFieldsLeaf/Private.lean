import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.MixedLayers.Pending.MixedSepRooms
open Lean Elab Term in
/-- Refer to an imported private declaration by its existing kernel name. -/
elab "existing% " decl:ident " from " mod:ident : term => do
  let name := mkPrivateNameCore mod.getId decl.getId
  let _ ← getConstInfo name
  Meta.mkConstWithFreshMVarLevels name
