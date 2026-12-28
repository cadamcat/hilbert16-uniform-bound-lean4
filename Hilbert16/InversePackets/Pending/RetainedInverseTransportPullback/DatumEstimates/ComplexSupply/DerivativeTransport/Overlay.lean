import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Pointwise reading of overlay tests at the base request -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- An overlay keeps the base ordinary function, free path and angular rooms.
Reading a test at the base request retains them literally.
Source: 04-calculus.tex:46–52,356–402. -/
def datumOverlayTest {S' Q' : PacketRequest m n k b}
    (T : PacketTest F n b (S'.overlay Q')) : PacketTest F n b Q' where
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

/-- A controlled test family read at the base request of an overlay. -/
def datumOverlayFamily {S' Q' : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b (S'.overlay Q') ι) :
    ControlledPacketTests F b Q' ι where
  test := fun i => datumOverlayTest (A.test i)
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
  comparisons_diverge := fun i e he => A.comparisons_diverge i e he
  ordinary_jet_bound := fun i j a ha u hu => A.ordinary_jet_bound i j a ha u hu
  positive_jet_small := fun i j a ha0 ha u hu => A.positive_jet_small i j a ha0 ha u hu
  backgroundControl := fun i sign j l => A.backgroundControl i sign j l
  background_domain := fun i sign j l => A.background_domain i sign j l
  background_value := fun i sign j l => A.background_value i sign j l
  background_reference := fun i sign j l u => A.background_reference i sign j l u
  background_bound := fun i sign j l => A.background_bound i sign j l
  geometry_bound := fun i => A.geometry_bound i
  geometry_error := A.geometry_error
  geometry_error_bound := fun i u => A.geometry_error_bound i u
  individual_return := fun W hW hb i => A.individual_return W hW hb i
  ordinary_derivative_taylor := A.ordinary_derivative_taylor
  ordinary_room_growth := let ⟨K, hK⟩ := A.ordinary_room_growth; ⟨K, fun i => hK i⟩
  ordinary_room_drift := let ⟨C, hC⟩ := A.ordinary_room_drift; ⟨C, fun i => hC i⟩


/-- The same ordinary functions, angular rooms, anchors, backstep and Taylor
order carry the original Taylor controls to the base family without changing
its constant or vanishing modulus. Source: 04-calculus.tex:46–57,356–402. -/
def datumOverlayTaylorControl {S Q : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b (S.overlay Q) ι)
    (H : OrdinaryTaylorControl A (S.overlay Q).taylorOrder) :
    OrdinaryTaylorControl (datumOverlayFamily A) Q.taylorOrder := H

end Hilbert16.InversePackets.DatumEstimates
