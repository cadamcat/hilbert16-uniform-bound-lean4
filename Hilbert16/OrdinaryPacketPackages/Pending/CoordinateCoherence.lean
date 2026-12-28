import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
/-! # Coherence of the coordinate leaf -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- An overlay test is a test of the base request: the overlay keeps the base
ordinary room and the base numerical controls. -/
private def retypeTest {S Q : PacketRequest m n k b}
    (T : PacketTest F n b (S.overlay Q)) : PacketTest F n b Q where
  path := T.path
  ordinary := T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := T.side_weight_guard
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range := T.full_ordinary_range
  backstep_room := T.backstep_room
  path_backstep := T.path_backstep
  geometry_backstep := T.geometry_backstep

/-- Retype a controlled family across an overlay. Thresholds, rooms and the
ordinary jets are those of the original family. -/
private def retypeFamily {S Q : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b (S.overlay Q) ι) : ControlledPacketTests F b Q ι where
  test := fun i => retypeTest (A.test i)
  ordinary_forward_strip := A.ordinary_forward_strip
  ordinary_room_width := A.ordinary_room_width
  anchorFloor := A.anchorFloor
  anchor_floor := A.anchor_floor
  startFloor := A.startFloor
  start_floor := A.start_floor
  polylogBound := A.polylogBound
  polylog_bound := A.polylog_bound
  bufferBound := A.bufferBound
  buffer_bound := A.buffer_bound
  free_rules := A.free_rules
  cap_control := A.cap_control
  commonBound := A.commonBound
  commonBound_positive := A.commonBound_positive
  smallJets := A.smallJets
  threshold := A.threshold
  logarithm_comparisons := A.logarithm_comparisons
  speed_comparisons := A.speed_comparisons
  gap_comparisons := A.gap_comparisons
  speed_gap_comparisons := A.speed_gap_comparisons
  comparisons_diverge := A.comparisons_diverge
  ordinary_jet_bound := A.ordinary_jet_bound
  positive_jet_small := A.positive_jet_small
  backgroundControl := A.backgroundControl
  background_domain := A.background_domain
  background_value := A.background_value
  background_reference := A.background_reference
  background_bound := A.background_bound
  geometry_bound := A.geometry_bound
  geometry_error := A.geometry_error
  geometry_error_bound := A.geometry_error_bound
  individual_return := A.individual_return
  ordinary_derivative_taylor := A.ordinary_derivative_taylor
  ordinary_room_growth := let ⟨K, hK⟩ := A.ordinary_room_growth; ⟨K, fun i => hK i⟩
  ordinary_room_drift := let ⟨C, hC⟩ := A.ordinary_room_drift; ⟨C, fun i => hC i⟩

/-- The coordinate core keeps the backgrounds, logarithms, cutoffs and
background raws of `P`, so a flag-atom evaluation on an overlay test is one
of `P` on the retyped test. -/
private def flagAtomToCore {P : RealPacketField Tag F n b} {j : Fin n}
    {S Q : PacketRequest m n k b} {T : PacketTest F n b (S.overlay Q)}
    (E : PacketFlagAtomEvaluation (coordinateCore P j) T) :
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

/-- Flag atoms of the coordinate leaf are the flag atoms of `P` on the base
plans. The families retype because a coordinate plan is an overlay of the
base plan, and the overlay keeps the base controls, rooms and comparisons. -/
private theorem coordinate_identifies_flag (P : RealPacketField Tag F n b) (j : Fin n) :
    PacketFlagCoherence (coordinateCore P j) P.data.coherenceOrder (coordinatePlan P j) := by
  intro R R' ι ι' A A' E E' hA hA'
  let basePlan := P.data.plan (coordinatePrepare (coordinatePreplan P j R).working)
  let basePlan' := P.data.plan (coordinatePrepare (coordinatePreplan P j R').working)
  let A0 : ControlledPacketTests F b basePlan.working ι := retypeFamily A
  let A0' : ControlledPacketTests F b basePlan'.working ι' := retypeFamily A'
  have hcov : A0.Covers basePlan.comparisons := hA
  have hcov' : A0'.Covers basePlan'.comparisons := hA'
  obtain ⟨H, H', hH, hH', hid⟩ := P.data.coherence.identifies_flag
    (coordinatePrepare (coordinatePreplan P j R).working)
    (coordinatePrepare (coordinatePreplan P j R').working)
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

/-- The coordinate leaf has the coherence order of `P` on its plans.
Retype both test families to the base plans using `coordinatePlan_working`
and `coordinatePlan_comparisons`, retaining controls, rooms and thresholds.
For a raw atom, both representatives have the common value function
`coordinateValue k j α`, so their germs at a common input agree.
For the other atoms, pass the flag-atom parts of the evaluations to
`P.data.coherence.identifies_flag`. The backgrounds, logarithms, cutoffs
and background raws are those of `P`; a field copy supplies the required
`PacketFlagAtomEvaluation` on the retyped tests. The same argument proves
the output's `identifies_flag` directly from flag-atom evaluations.
No evaluation of the raw labels of `P` is required.
Source: 04-calculus.tex:223–241,663–694,927–939. -/
theorem coordinate_coherence (P : RealPacketField Tag F n b) (j : Fin n) :
    PacketCoherence (coordinateCore P j) P.data.coherenceOrder (coordinatePlan P j) := by
  refine ⟨?_, coordinate_identifies_flag P j⟩
  intro R R' ι ι' A A' E E' hA hA'
  obtain ⟨H, H', hH, hH', hid⟩ := coordinate_identifies_flag P j R R' ι ι' A A'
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

end Hilbert16.OrdinaryPacketPackages
