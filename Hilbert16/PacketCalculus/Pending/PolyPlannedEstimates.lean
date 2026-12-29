import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Rebase
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Probes
import Hilbert16.Blueprint.Pending.GrowthTransportShape
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Background
/-!
# Planned estimates of the polynomial packet

Every controlled family of a polynomial plan, seeded by retained determinations,
has a narrowed response with polynomial bounds at the plan truncations and the
polynomial request-level growth.
-/

noncomputable section

set_option maxHeartbeats 1600000

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- A packet test read at the base request of an overlay: the overlay keeps the
base request's numerical guards and ordinary room, and a test reads only those
together with its own path, geometry and ordinary value. -/
private def polyTestRetype {S Q : PacketRequest m n k b}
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

/-- A controlled test family read at the base request of an overlay. -/
def polyTestsRetype {S Q : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b (S.overlay Q) ι) :
    ControlledPacketTests F b Q ι where
  test := fun i => polyTestRetype (A.test i)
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

/-- The base request keeps the earlier and reading backsteps of the overlay. -/
theorem polyTestsRetype_admitted {S Q : PacketRequest m n k b} {ι : Type}
    (carrier : FamilyCarrier C) {reserve : ℝ}
    {A : ControlledPacketTests F b (S.overlay Q) ι}
    (admission : FamilyAdmittedAt carrier A reserve) :
    FamilyAdmittedAt carrier (polyTestsRetype A) reserve := by
  obtain ⟨angular, carried, nonnegative, ⟨earlier⟩⟩ := admission
  let long := Q.familyAdmission reserve nonnegative
  let B := polyTestsRetype (S := S) (Q := long) earlier.reference
  have held := earlier.admitted.2
  refine ⟨angular, ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩,
    nonnegative, ⟨⟨B, ⟨earlier.admitted.1, ⟨held.tuned, held.side_power, held.references, held.taylor⟩⟩, ?_⟩⟩⟩
  intro i
  exact congrArg (polyTestRetype (S := S) (Q := Q)) (earlier.reads i)

section Plan

variable (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
  (p : PacketPolynomial s) (D : PacketData C)

end Plan

end Hilbert16.PacketCalculus
