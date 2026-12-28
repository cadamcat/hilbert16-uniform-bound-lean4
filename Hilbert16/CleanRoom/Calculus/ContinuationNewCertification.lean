import Hilbert16.Blueprint.Controls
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
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.PreparedRetainedRetarget
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Reusing a continuation with another certification of its paths -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Choose the histories that certify the same planned responses, with their
original growth prices. Source: `03-separation.tex:91–112,1236–1299`;
`04-calculus.tex:42–77,223–241`. -/
def _root_.Hilbert16.Blueprint.PacketData.withPathProduction (D : PacketData C)
    {availability : PacketAvailability C D.plan}
    (production : UniformForwardAnchorProduction C D.plan availability)
    (growth : production.growthBound = D.uniform_forward_anchors.growthBound) : PacketData C :=
  { D with
    availability := availability
    uniform_forward_anchors := production
    planned_growth := fun R ι A cover room E L ext => by
      rw [growth]
      exact D.planned_growth R ι A cover room E L ext }

variable {availability : PacketAvailability C D.plan}

/-- The same rooms, evaluations and interpolation paths serve the chosen
certification. Each lift keeps its own histories, read against the same plan.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,663–817`. -/
def _root_.Hilbert16.InversePackets.DatumEstimates.RoomComplexPathSupply.withPathProduction
    (S : RoomComplexPathSupply C D) (production : UniformForwardAnchorProduction C D.plan availability)
    (growth : production.growthBound = D.uniform_forward_anchors.growthBound) :
    RoomComplexPathSupply C (D.withPathProduction production growth) where
  rooms := ⟨S.rooms.holds, S.rooms.family_of, S.rooms.selected_angular⟩
  evaluations := ⟨S.evaluations.accepts⟩
  ready := S.ready
  ready_exists := S.ready_exists
  ready_enlarge := S.ready_enlarge
  refines := S.refines
  retained_joins := S.retained_joins
  buffer_requests := S.buffer_requests
  safe_interval := S.safe_interval
  collar_window := S.collar_window
  order := S.order
  planned := S.planned
  controlled_response := by
    intro R Q ready ι A seed cover room taylor
    obtain ⟨O, accepted, roomO, taylorO, ordinary, anchor, cuts, grows, joins⟩ :=
      S.controlled_response R Q ready ι A seed cover room taylor
    exact ⟨O, accepted, roomO, taylorO, ordinary, anchor, cuts, fun L ext => growth.symm ▸ grows L ext, joins⟩
  lifts := by
    intro R Q ready ι A E accepted cover room taylor atoms order μ
    obtain ⟨K, H, threshold, lift⟩ := S.lifts R Q ready ι A E accepted cover room taylor atoms order μ
    refine ⟨K, H, threshold, fun points anchor jets far domain occursDomain occurs nonreal incident ordinary => ?_⟩
    obtain ⟨L, req, roomL, acceptedL, lifted, zero, affine⟩ :=
      lift points anchor jets far domain occursDomain occurs nonreal incident ordinary
    let L' : ComplexPacketLiftFamily (D := D.withPathProduction production growth) (R := Q) A E atoms points K :=
      { L with }
    exact ⟨L', req, roomL, acceptedL, ⟨growth.symm ▸ lifted.growth, lifted.bands⟩, zero, affine⟩

variable {selected : UniformForwardAnchorProduction C D.plan availability}
  {sameGrowth : selected.growthBound = D.uniform_forward_anchors.growthBound}

/-- The same controlled families and planned responses retain their full-domain estimates. -/
theorem FullForwardData.withPathProduction (forward : FullForwardData D) :
    FullForwardData (D.withPathProduction selected sameGrowth) :=
  forward

/-- The selection of prepared requests reads the same plan and readiness. -/
theorem PreparedRetainedReplyInputsInClasses.withPathProduction {S : RoomComplexPathSupply C D}
    (prepared : PreparedRetainedReplyInputsInClasses D S) :
    PreparedRetainedReplyInputsInClasses (D.withPathProduction selected sameGrowth)
      (S.withPathProduction selected sameGrowth) :=
  PreparedRetainedReplyInputsWith.of_commonPlan prepared rfl sameGrowth (fun _ _ h => h)

/-- The bounds of the forward response do not depend on which families are certified. -/
theorem ForwardContinuation.withPathProduction {S : RoomComplexPathSupply C D}
    (forward : ForwardContinuation D S) :
    ForwardContinuation (D.withPathProduction selected sameGrowth)
      (S.withPathProduction selected sameGrowth) := by
  intro R Q ready ι A seed cover room taylor rates
  obtain ⟨O, joins, accepted, roomO, ratesO, taylorO, ordinary, anchors, cuts, grows, labelGrowth, targets, losses⟩ :=
    forward R Q ready ι A seed cover room taylor rates
  exact ⟨O, joins, accepted, roomO, ratesO, taylorO, ordinary, anchors, cuts,
    fun L ext => sameGrowth.symm ▸ grows L ext,
    fun L labels uses words transitions => sameGrowth.symm ▸ labelGrowth L labels uses words transitions,
    targets, losses⟩

/-- Replace the production of certified families over the same plan and path supply. -/
def _root_.Hilbert16.Blueprint.PacketData.withAnchorProduction (D : PacketData C)
    (production : UniformForwardAnchorProduction C D.plan D.availability)
    (growth : production.growthBound = D.uniform_forward_anchors.growthBound) : PacketData C :=
  D.withPathProduction production growth

/-- The original continuation over its own path supply. -/
def _root_.Hilbert16.InversePackets.DatumEstimates.RoomComplexPathSupply.withAnchorProduction
    (S : RoomComplexPathSupply C D) (production : UniformForwardAnchorProduction C D.plan D.availability)
    (growth : production.growthBound = D.uniform_forward_anchors.growthBound) :
    RoomComplexPathSupply C (D.withAnchorProduction production growth) :=
  S.withPathProduction production growth

variable {production : UniformForwardAnchorProduction C D.plan D.availability}
  {growth : production.growthBound = D.uniform_forward_anchors.growthBound}

/-- The selected angle preparation reuses readiness on the same continuation. -/
theorem PreparedRetainedReplyInputsByClass.withAnchorProduction {S : RoomComplexPathSupply C D}
    (prepared : PreparedRetainedReplyInputsByClass D S) :
    PreparedRetainedReplyInputsByClass (D.withAnchorProduction production growth)
      (S.withAnchorProduction production growth) :=
  prepared.of_commonPlan rfl growth (fun _ _ h => h)

/-- Full forward continuation over the original path supply. -/
theorem ForwardContinuation.withAnchorProduction {S : RoomComplexPathSupply C D}
    (forward : ForwardContinuation D S) :
    ForwardContinuation (D.withAnchorProduction production growth) (S.withAnchorProduction production growth) :=
  forward.withPathProduction

#print axioms Hilbert16.InversePackets.DatumEstimates.RoomComplexPathSupply.withPathProduction
#print axioms FullForwardData.withPathProduction
#print axioms PreparedRetainedReplyInputsInClasses.withPathProduction
#print axioms ForwardContinuation.withPathProduction
#print axioms Hilbert16.InversePackets.DatumEstimates.RoomComplexPathSupply.withAnchorProduction
#print axioms PreparedRetainedReplyInputsByClass.withAnchorProduction
#print axioms ForwardContinuation.withAnchorProduction

end Hilbert16.CleanRoom
