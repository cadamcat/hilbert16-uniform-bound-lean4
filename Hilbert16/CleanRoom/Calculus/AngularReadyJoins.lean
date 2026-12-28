import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The retained joins of an angular preparation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Refinement and preservation together force the actual working epsilon to
equal the request's epsilon at each retained join.
Source: `03-separation.tex:132–147,191–204`. -/
theorem WorkingRequest.retained_epsilon {R W : PacketRequest m n k b}
    (h : WorkingRequest R W) (j : Fin m) (held : j ∈ R.retainedJoins) :
    W.maximumJoinEpsilon j = R.maximumJoinEpsilon j :=
  le_antisymm (h.1.1.2.2.2.2.2.1 j) (h.1.2.1 j held)

/-- Require a smaller epsilon when admitting a request for interpolation.
The interpolants and all responses are inherited from the given continuation.
This exhibits the additional retained-join requirement of angular preparation.
Source: `03-separation.tex:132–147`; `04-calculus.tex:695–713`. -/
def restrictReadyEpsilon (V : RoomComplexPathSupply C D) : RoomComplexPathSupply C D where
  rooms := V.rooms
  evaluations := V.evaluations
  ready R Q := V.ready R Q ∧ ∀ j, Q.maximumJoinEpsilon j ≤ R.maximumJoinEpsilon j / 2
  ready_exists R := by
    obtain ⟨Q, hQ⟩ := V.ready_exists R
    let smaller : PacketRequest m n k b := { Q with
      maximumJoinEpsilon := fun j => min (Q.maximumJoinEpsilon j) (R.maximumJoinEpsilon j / 2)
      maximumJoinEpsilon_positive := fun j => lt_min (Q.maximumJoinEpsilon_positive j)
        (half_pos (R.maximumJoinEpsilon_positive j)) }
    have refineRequest : Q.Refines smaller :=
      ⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, fun _ h => h, le_rfl,
        fun _ => min_le_left _ _, fun _ h => h, Finset.Subset.rfl, le_rfl, le_rfl, le_rfl,
        Set.Subset.rfl, Set.Subset.rfl, fun _ h => h⟩
    exact ⟨smaller, V.ready_enlarge R Q smaller hQ refineRequest rfl (fun _ h => h) le_rfl le_rfl,
      fun _ => min_le_right _ _⟩
  ready_enlarge R Q Q' h hQQ' joins buffers safe collar :=
    ⟨V.ready_enlarge R Q Q' h.1 hQQ' joins buffers safe collar,
      fun j => (hQQ'.2.2.2.2.2.1 j).trans (h.2 j)⟩
  refines R Q h := V.refines R Q h.1
  retained_joins R Q h := V.retained_joins R Q h.1
  buffer_requests R Q h := V.buffer_requests R Q h.1
  safe_interval R Q h := V.safe_interval R Q h.1
  collar_window R Q h := V.collar_window R Q h.1
  order R Q h := V.order R Q h.1
  planned R Q h := V.planned R Q h.1
  controlled_response R Q h := V.controlled_response R Q h.1
  lifts R Q h := V.lifts R Q h.1

/-- A continuation with the preceding readiness restriction cannot be used
as the chosen angular continuation in positive depth. The required equality
of epsilons fails before any original test family is supplied. -/
theorem not_targetAngularPacketEstimatesAt_restrictReadyEpsilon
    (V : RoomComplexPathSupply C D) (seed : PacketRequest m n k b) (j : Fin m) :
    ¬ TargetAngularPacketEstimatesAt C D (restrictReadyEpsilon V) := by
  let R : PacketRequest m n k b := { seed with retainedJoins := {j}, ordinaryDomainRequirements := [] }
  intro law
  obtain ⟨demand, prepared, _, refineDemand, ready, working, _⟩ := law R (by simp [OrdinaryRequirementsAtGerm, R])
  have equal := WorkingRequest.retained_epsilon working j (by simp [R])
  have small := (D.plan prepared).refines.2.2.2.2.2.1 j
  have step := ready.2 j
  have bound := refineDemand.2.2.2.2.2.1 j
  linarith [R.maximumJoinEpsilon_positive j]

#print axioms WorkingRequest.retained_epsilon
#print axioms not_targetAngularPacketEstimatesAt_restrictReadyEpsilon

end Hilbert16.CleanRoom
