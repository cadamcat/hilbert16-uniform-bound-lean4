import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.ItemGuardAnchorCopy
import Hilbert16.FramePolynomial.PayloadCommonProduction
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadRequestAvailability
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.CutPayloadUniformForward
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FramePolyPlanned
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Atoms
import Hilbert16.FramePolynomial.Pending.PayloadStructure
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Complete packet data for retained polynomial payloads

Source: 03-separation.tex:78–112,174–205,1211–1287,1335–1374;
04-calculus.tex:34–77,95–158,245–313,407–452.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

variable {C : PacketCore Tag F n b} (D : PacketData C)
  (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
    (D.availability.state h).request = (D.plan R₀).working)
  {β : Type} (Src : β → SeededFrameAtom C)
  (prepare : PacketRequest m n k b → PacketRequest m n k b)
  (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
  {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
  (prepareWords : PreparationReadsWords prepare)
  (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
  (p : PacketPolynomial s) (Z : ItemDomainLists m n b)

local notation "Q" => (fun R => frameContextSourceRequest C
  (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R))
local notation "g" => framePolyGrowthBound A p (fun e => L.growthBound (index e)) L.contextGrowthBound
local notation "joint" => framePolyCanonicalCutJoint A p (fun e => L.growthBound (index e))
  (fun e => L.growthBound_sameShape (index e)) L.contextGrowthBound L.contextGrowthBound_sameShape
local notation "V" => framePolyPayloadRequestAvailability D hstates Src prepare refines W L
  A index hindex p Z Q g joint.2.1 joint.2.2.1
  (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
  (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
    L.contextGrowthBound prepareWords)
  (frameJointRequest_cutPlannedSourceGuard D A p prepare g
    (fun e => L.growthBound (index e)) L.contextGrowthBound)
  (frameJointRequest_cutSourceGuard D A p prepare g
    (fun e => L.growthBound (index e)) L.contextGrowthBound) joint.2.2.2

/-- The chart of the context, read by the polynomial with its payload lists.
Source: 04-calculus.tex:36–57,223–241,245–313. -/
private def payloadCarrier : FamilyCarrier (framePolyPayloadCore A p Z) :=
  ItemGuard.carrier (framePolyGuardedCore A p) (framePolyPayloadLists A p Z)
    (ItemGuard.carrier (framePolyCore A p) (framePolyInitialSourceDomains A p)
      (D.carrier.transfer (framePolyCore A p) (PacketCalculus.polyRealDomain_subset A)
        (fun _ _ => rfl) fun _ _ => rfl))

include L in
private theorem payloadRooms_angular (R : PacketRequest m n k b) (κ : Type)
    (T : ControlledPacketTests F b (framePolyPayloadPlan A p Z D prepare refines Q joint.2.1 R).working κ)
    (admission : FamilyAdmittedAt (payloadCarrier D A p Z) T
      (D.familyReserve (framePolyBase prepare (Q (framePolyControlPlan A p D R).working) R)))
    (E : ∀ i, PacketFlagEvaluation (framePolyPayloadCore A p Z) (T.test i)) :
    framePolyFamilyRooms D prepare refines A p Q joint.2.1 R κ T :=
  have guarded := ItemGuard.carrier_admitted (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) _ admission
  have original := ItemGuard.carrier_admitted (framePolyCore A p) (framePolyInitialSourceDomains A p) _ guarded
  framePolyFamilyRooms_angular D prepare refines A p Q joint.2.1 R κ T original
    (fun i => PayloadPlannedEstimates.originalFlag A p Z (E i))

/-- Complete data on the same payload plan and histories. Planned responses
come from the original library's seeds, retaining both prescribed finite
truncations and the same request growth as the forward anchor production.
The controlled-family room predicate is the original product rule's one.
Source: 03-separation.tex:78–112,174–205,1211–1287,1335–1374;
04-calculus.tex:34–77,95–158,245–313,407–452. -/
def framePolyCutPayloadData
    (hfitSupplier : FramePolyPayloadLaterFit prepare A p Z
      (fun e => L.growthBound (index e)) L.contextGrowthBound) :
    PacketData (framePolyPayloadCore A p Z) := by
  classical
  let h := framePolyPayloadPlannedEstimates_exists
    D Src prepare refines L.plannedSeeds W L A index hindex p Z Q g joint.2.1 joint.2.2.2
  let resp := Classical.choose h
  have hp := Classical.choose_spec h
  refine {
    regime := framePolyPayloadRegime D A p Z
    plan := framePolyPayloadPlan A p Z D prepare refines Q joint.2.1
    coherenceOrder := polyCoherenceOrder A p D
    coherence := framePolyPayloadCoherence A p D Z _
    availability := V
    uniform_forward_anchors := framePolyCutPayloadUniformForward D hstates Src prepare refines W L prepareWords
      A index hindex p Z hfitSupplier
    ordinary_room := framePolyPayloadPlan_ordinaryRoom A p Z D prepare refines Q joint.2.1
    independent_tests := fun R targets => by
      obtain ⟨I, _⟩ := (V).through_anchors R targets
      exact ⟨I⟩
    familyRooms := framePolyFamilyRooms D prepare refines A p Q joint.2.1
    carrier := payloadCarrier D A p Z
    familyReserve := fun R' => D.familyReserve (framePolyBase prepare (Q (framePolyControlPlan A p D R').working) R')
    familyReserve_nonnegative := fun R' => D.familyReserve_nonnegative
      (framePolyBase prepare (Q (framePolyControlPlan A p D R').working) R')
    familyRooms_angular := fun R' ι' A' admission E =>
      payloadRooms_angular D Src prepare refines W L A index p Z R' ι' A' admission E
    planned_response := resp
    planned_transition := hp.1
    planned_background := hp.2.1
    planned_growth := ?_ }
  intro R κ T h hr E J hJ
  change PacketLabelGrowth _ _ J (g J)
  exact hp.2.2 R κ T h hr E J hJ

end Hilbert16.FramePolynomial
