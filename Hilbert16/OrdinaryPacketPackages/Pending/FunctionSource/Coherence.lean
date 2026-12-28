import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Retype
/-! # Coherence of ordinary function evaluations -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The unchanged flag atoms can be evaluated on the retyped base tests. -/
private def flagAtomToCore {P : RealPacketField Tag F n b} {I : Input n b}
    {S Q : PacketRequest m n k b} {T : PacketTest F n b (S.overlay Q)}
    (E : PacketFlagAtomEvaluation (I.core P) T) :
    PacketFlagAtomEvaluation P.core (retypeTest T) where
  lift := E.lift
  root_lifts := E.root_lifts
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw := E.backgroundRaw
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value := E.background_zero_value

private theorem function_identifies_flag (P : RealPacketField Tag F n b) (I : Input n b) :
    PacketFlagCoherence (I.core P) P.data.coherenceOrder (I.plan P) := by
  intro R R' ι ι' A A' E E' hA hA'
  let basePlan := P.data.plan (I.prepare (I.preplan P R).working)
  let basePlan' := P.data.plan (I.prepare (I.preplan P R').working)
  let A0 : ControlledPacketTests F b basePlan.working ι := retypeFamily A
  let A0' : ControlledPacketTests F b basePlan'.working ι' := retypeFamily A'
  have hcov : A0.Covers basePlan.comparisons := hA
  have hcov' : A0'.Covers basePlan'.comparisons := hA'
  obtain ⟨H, H', hH, hH', hid⟩ := P.data.coherence.identifies_flag
    (I.prepare (I.preplan P R).working)
    (I.prepare (I.preplan P R').working)
    ι ι' A0 A0' (fun i => flagAtomToCore (E i)) (fun i => flagAtomToCore (E' i)) hcov hcov'
  refine ⟨H, H', hH, hH', ?_⟩
  intro i i' z a ho ho' hre hre' hjet hprim hz hz' hr hr' r r'
  cases a with
  | backgroundRaw l sign α =>
    exact hid i i' z (.backgroundRaw l sign α) ho ho' hre hre' hjet hprim hz hz' hr hr' r r'
  | background sign band node =>
    exact hid i i' z (.background sign band node) ho ho' hre hre' hjet hprim hz hz' hr hr' r r'
  | logarithm sign band node =>
    exact hid i i' z (.logarithm sign band node) ho ho' hre hre' hjet hprim hz hz' hr hr' r r'
  | cutoff c =>
    exact hid i i' z (.cutoff c) ho ho' hre hre' hjet hprim hz hz' hr hr' r r'

/-- Coherence of the retained flag atoms comes from the actual base plans.
The raw value functions are independent of the retained representative.
Source: 04-calculus.tex:223–241,663–694. -/
theorem function_coherence (P : RealPacketField Tag F n b) (I : Input n b) :
    PacketCoherence (I.core P) P.data.coherenceOrder (I.plan P) := by
  refine ⟨?_, function_identifies_flag P I⟩
  intro R R' ι ι' A A' E E' hA hA'
  obtain ⟨H, H', hH, hH', hid⟩ := function_identifies_flag P I R R' ι ι' A A'
    (fun i => (E i).flagAtoms) (fun i => (E' i).flagAtoms) hA hA'
  refine ⟨H, H', hH, hH', ?_⟩
  intro i i' z a ho ho' hre hre' hjet hprim hz hz' hr hr' r r'
  cases a with
  | raw _ _ => exact Filter.EventuallyEq.rfl
  | backgroundRaw l sign α =>
    exact hid i i' z (.backgroundRaw l sign α) ho ho' hre hre' hjet hprim hz hz' hr hr' r r'
  | background sign band node =>
    exact hid i i' z (.background sign band node) ho ho' hre hre' hjet hprim hz hz' hr hr' r r'
  | logarithm sign band node =>
    exact hid i i' z (.logarithm sign band node) ho ho' hre hre' hjet hprim hz hz' hr hr' r r'
  | cutoff c =>
    exact hid i i' z (.cutoff c) ho ho' hre hre' hjet hprim hz hz' hr hr' r r'

end Hilbert16.OrdinaryPacketPackages.FunctionSource
