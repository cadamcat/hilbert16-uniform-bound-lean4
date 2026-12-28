import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

/-- Reassign the ordinary room of an existing finite test when its actual
angular values lie in the new larger box. All functions, domains, angular
geometry and anchors are retained.
Source: 03-separation.tex:91–112;04-calculus.tex:46–77. -/
def passiveTestWithOrdinaryRoom
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (O : OrdinaryRoom n b)
    (values : ∀ sign j z, z ∈ (T.geometry.room sign j).domain →
      T.ordinary.value z ∈ O.larger) : PacketTest F n b (R.withRoom O) where
  path := T.path
  ordinary := T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := T.side_weight_guard
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range := fun sign j z hz _ =>
    ⟨(T.room_ordinary_range hz).1, values sign j z hz⟩
  backstep_room := T.backstep_room
  path_backstep := T.path_backstep
  geometry_backstep := T.geometry_backstep

/-- Reassign the ordinary room of a controlled family, retaining every
common finite control and each member's individual returns.
Source: 03-separation.tex:91–112;04-calculus.tex:46–77. -/
def passiveFamilyWithOrdinaryRoom
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (O : OrdinaryRoom n b)
    (values : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      (A.test i).ordinary.value z ∈ O.larger) :
    ControlledPacketTests F b (R.withRoom O) ι where
  test := fun i => passiveTestWithOrdinaryRoom (A.test i) O (values i)
  ordinary_forward_strip := A.ordinary_forward_strip
  ordinary_room_width := A.ordinary_room_width
  startFloor := A.startFloor
  start_floor := A.start_floor
  anchorFloor := A.anchorFloor
  anchor_floor := A.anchor_floor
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
  ordinary_room_growth := A.ordinary_room_growth
  ordinary_room_drift := A.ordinary_room_drift

/-- Reassign the ordinary room of an evaluation without changing any
actual domain, local representative, jet or lift.
Source: 03-separation.tex:106–109;04-calculus.tex:93–127. -/
def passiveEvaluationWithOrdinaryRoom
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (O : OrdinaryRoom n b)
    (values : ∀ sign j z, z ∈ (T.geometry.room sign j).domain →
      T.ordinary.value z ∈ O.larger) (E : PacketEvaluation C T) :
    PacketEvaluation C (passiveTestWithOrdinaryRoom T O values) where
  domain := E.domain
  domain_open := E.domain_open
  raw := E.raw
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := E.requested_band
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := E.raw_lift
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw := E.backgroundRaw
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  raw_terminal_lift := E.raw_terminal_lift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value := E.background_zero_value
  requested_domains := E.requested_domains
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff

end Hilbert16.OrdinaryPacketPackages
