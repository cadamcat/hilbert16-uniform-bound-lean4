import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DataPlan
import Hilbert16.IndependentDerivatives.Pending.DerivPlannedEstimates
import Hilbert16.IndependentDerivatives.RestrictedCarrier
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardRooms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RestrictionBounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceIntersection
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceResponseBounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Derivative data retaining the domains of their actual sources

Source: 03-separation.tex:78–112; 04-calculus.tex:95–127,223–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- Install the full source-restricted evaluations and bounds in the actual
response, retaining its complete tests and all numerical controls.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
def derivativeSourceRestrictedResponse (D : PacketData C)
    (K : DerivativeConstruction C S slot) (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) (hbg : DerivativeBackgroundDomains K)
    (hcut : DerivativeCutoffSources K)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (derivPlan D K R).working ι)
    (h : A.Covers (derivPlan D K R).comparisons) (hr : derivFamilyRooms D K R ι A)
    (E : ∀ i, PacketFlagEvaluation K.core (A.test i)) : FlagPacketResponse A E :=
  let source := derivPlannedBaseResponse D K R ι A h hr E
  let old := derivativeForwardResponse D K hcover hcut (derivativeForwardBounds K) R ι A h hr E
  { family := old.family
    evaluation := derivativeSourceRestrictedResponseEvaluation D K R ι A h hr E
    bounds := derivativeSourceRestrictedResponseBounds D K hcover hbg hcut R ι A h hr E
    same_inputs := old.same_inputs
    domain_subset := old.domain_subset
    side_weight := old.side_weight
    side_power := old.side_power
    epsilon := old.epsilon
    contours := old.contours
    side_defining := old.side_defining
    cutoff_overlap := old.cutoff_overlap
    threshold := old.threshold
    threshold_expressions := old.threshold_expressions
    seed_coverage := fun i z time =>
      derivativeSourceIntersection_coverAt
        (PacketRequest.overlay_refines_right
          ((K.evaluationMap.refines _).trans (derivativeForward_refines D K R)))
        (source.evaluation i) (K.evaluationMap.evaluateOverlay
          (derivativeForward_refines D K R) (source.evaluation i))
        ((source.seed_coverage i z time).weaken _) (old.seed_coverage i z time)
    retained_threshold_expressions := old.retained_threshold_expressions
    family_threshold_expressions := old.family_threshold_expressions
    family_ready := old.family_ready
    family_logarithm := old.family_logarithm
    full_forward_ray := old.full_forward_ray
    lifts := old.lifts }

/-- Full canonical derivative data with the original identifying order and
source-restricted responses. Its source-domain certificate is supplied by
the concrete derivative producer.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
def derivativeSourceRestrictedData (D : PacketData C)
    (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) (hbg : DerivativeBackgroundDomains K)
    (hcut : DerivativeCutoffSources K) :
    PacketData K.core where
  regime := (derivativeForwardData D K reads hcover hcut).regime
  plan := derivPlan D K
  coherenceOrder := D.coherenceOrder
  coherence := (derivativeForwardData D K reads hcover hcut).coherence
  availability := (derivativeForwardData D K reads hcover hcut).availability
  uniform_forward_anchors := (derivativeForwardData D K reads hcover hcut).uniform_forward_anchors
  ordinary_room := (derivativeForwardData D K reads hcover hcut).ordinary_room
  independent_tests := (derivativeForwardData D K reads hcover hcut).independent_tests
  familyRooms := derivFamilyRooms D K
  carrier := D.carrier.restrict K.restriction
  familyReserve R := D.familyReserve (derivBaseRequest D K R)
  familyReserve_nonnegative R := D.familyReserve_nonnegative (derivBaseRequest D K R)
  familyRooms_angular := derivFamilyRooms_angular D K
  planned_response := derivativeSourceRestrictedResponse D K hcover hbg hcut
  planned_transition := (derivativeForwardData D K reads hcover hcut).planned_transition
  planned_background := (derivativeForwardData D K reads hcover hcut).planned_background
  planned_growth := by
    intro R ι A h hr E L hL
    let source := derivPlannedBaseResponse D K R ι A h hr E
    let hO := PacketRequest.overlay_refines_right
      ((K.evaluationMap.refines _).trans (derivativeForward_refines D K R))
    let mapped := fun i => K.evaluationMap.evaluateOverlay
      (derivativeForward_refines D K R) (source.evaluation i)
    exact derivativeSourceIntersection_growth hO rfl source.family source.evaluation mapped L
      ((derivativeForwardData D K reads hcover hcut).uniform_forward_anchors.growthBound L)
      ((derivativeForwardData D K reads hcover hcut).planned_growth R ι A h hr E L hL)

/-- The same literal old tests determine the rooms of the restricted datum.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
theorem derivativeSourceRestrictedData_room_transport (D : PacketData C)
    (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) (hbg : DerivativeBackgroundDomains K)
    (hcut : DerivativeCutoffSources K) :
    DatumRoomTransport D (derivativeSourceRestrictedData D K reads hcover hbg hcut) :=
  derivativeForwardData_room_transport D K reads hcover hcut

/-- Testwise rooms remain the original datum's predicates on complete tests.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
def derivativeSourceRestrictedData_testwise (D : PacketData C)
    (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) (hbg : DerivativeBackgroundDomains K)
    (hcut : DerivativeCutoffSources K)
    (V : RoomComplexPathSupply C D) :
    SupplyRooms K.core (derivativeSourceRestrictedData D K reads hcover hbg hcut) where
  holds := (derivativeForwardData_testwise D K reads hcover hcut V).holds
  family_of := (derivativeForwardData_testwise D K reads hcover hcut V).family_of
  selected_angular := (derivativeForwardData_testwise D K reads hcover hcut V).selected_angular

/-- Strong admission keeps a full admitted old source and covers every new
raw sample at the same label, including arbitrary background labels.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
def derivativeSourceRestrictedData_evaluationRooms (D : PacketData C)
    (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) (hbg : DerivativeBackgroundDomains K)
    (hcut : DerivativeCutoffSources K)
    (V : RoomComplexPathSupply C D) :
    DatumEvaluationRooms K.core (derivativeSourceRestrictedData D K reads hcover hbg hcut) where
  accepts R ι A E :=
    ∃ (sourceA : ControlledPacketTests F b (D.plan (derivBaseRequest D K R)).working ι)
      (sourceE : ∀ i, PacketEvaluation C (sourceA.test i)),
      V.evaluations.accepts (derivBaseRequest D K R) ι sourceA sourceE ∧
      A = sourceA.weaken (PacketRequest.overlay_refines_right
        ((K.evaluationMap.refines _).trans (derivativeForward_refines D K R))) rfl ∧
      (∀ i, (E i).lift = (sourceE i).lift) ∧
      (∀ i, (E i).terminalLift = (sourceE i).terminalLift) ∧
      (∀ i sign α, (E i).domain sign α ⊆ (sourceE i).domain sign α) ∧
      ∀ i l sign α, (E i).backgroundRawDomain l sign α ⊆
        (sourceE i).backgroundRawDomain l sign α

end Hilbert16.InversePackets.DatumEstimates
