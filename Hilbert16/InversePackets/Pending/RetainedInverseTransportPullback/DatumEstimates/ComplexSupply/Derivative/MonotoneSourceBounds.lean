import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneResponseInput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RestrictedDifferentiatedBounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceIntersection
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceResponseBounds
/-! # Source-restricted bounds on monotone derivative responses

Source: 03-separation.tex:91–112; 04-calculus.tex:93–127,223–241,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- The actual response factory supplies the full evaluations with retained
source domains. Its existing estimates are not projected to these evaluations
until their domain-restriction transport has been proved. -/
def derivativeMonotoneSourceRestrictedResponseEvaluation (D : PacketData C)
    (K : DerivativeConstruction C S slot) (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (derivativeMonotonePlan D K R).working ι)
    (h : A.Covers (derivativeMonotonePlan D K R).comparisons) (hr : derivativeMonotoneFamilyRooms D K R ι A)
    (E : ∀ i, PacketFlagEvaluation K.core (A.test i)) :
    ∀ i, PacketEvaluation K.core
      (((derivativeMonotoneBaseResponse D K R ι A h hr E).family.test i).weaken
        (PacketRequest.overlay_refines_right
          ((K.evaluationMap.refines _).trans (derivativeMonotoneForward_refines D K R)))) :=
  let source := derivativeMonotoneBaseResponse D K R ι A h hr E
  fun i => derivativeSourceIntersection
    (PacketRequest.overlay_refines_right
      ((K.evaluationMap.refines _).trans (derivativeMonotoneForward_refines D K R)))
    (source.evaluation i)
    (K.evaluationMap.evaluateOverlay (derivativeMonotoneForward_refines D K R) (source.evaluation i))

/-- The selected tests and their raw evaluations are fixed before any
cutoff comparison. Source: 04-calculus.tex:95–109,356–402. -/
def derivativeMonotoneSourcePair (D : PacketData C)
    (K : DerivativeConstruction C S slot) (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (derivativeMonotonePlan D K R).working ι)
    (h : A.Covers (derivativeMonotonePlan D K R).comparisons) (hr : derivativeMonotoneFamilyRooms D K R ι A)
    (E : ∀ i, PacketFlagEvaluation K.core (A.test i)) :
    Σ U : ControlledPacketTests F b (derivativeMonotonePlan D K R).working ι,
      ∀ i, PacketEvaluation K.core (U.test i) :=
  let source := derivativeMonotoneBaseResponse D K R ι A h hr E
  let weak := PacketRequest.overlay_refines_right
    ((K.evaluationMap.refines _).trans (derivativeMonotoneForward_refines D K R))
  ⟨source.family.weaken weak rfl, derivativeMonotoneSourceRestrictedResponseEvaluation D K R ι A h hr E⟩

/-- Each main transition atom is demanded at the same point: parents are requested
band labels and children are explicit fringe uses of the actual output plan.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
theorem derivativeMonotoneSourceResponse_transition_domains (D : PacketData C)
    (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) (hcut : DerivativeCutoffSources K) (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (derivativeMonotonePlan D K R).working ι)
    (h : A.Covers (derivativeMonotonePlan D K R).comparisons) (hr : derivativeMonotoneFamilyRooms D K R ι A)
    (E : ∀ i, PacketFlagEvaluation K.core (A.test i))
    (t : TransitionRequest m) (ht : t ∈ (derivativeMonotonePlan D K R).working.transitions)
    (i : ι) (sign : Bool) (α : PacketLabel m)
    (ha : PacketAtom.raw sign α ∈ (PacketFormula.transition (C := K.core) t.sign t.band t.prefixValues
      (((derivativeMonotoneData D K reads hcover hcut).planned_response R ι A h hr E).bounds.transition t ht).truncation.terms.toList).atoms) :
    ∀ z ∈
    ((((derivativeMonotoneData D K reads hcover hcut).planned_response R ι A h hr E).family.test i).geometry.room
      t.sign t.band).fringe,
        (((derivativeMonotoneData D K reads hcover hcut).planned_response R ι A h hr E).family.test i).MainDemandAt
    (derivativeMonotonePlan D K R).working sign α z := by
  rw [(derivativeMonotoneData D K reads hcover hcut).planned_transition R ι A h hr E t ht] at ha
  rcases (derivativeResponse_raw_transition t.sign sign t.band t.prefixValues α _).mp ha with
    ⟨rfl, rfl⟩ | ⟨a, hterm, rfl, rfl⟩
  · have hp : (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈
        (derivativeMonotonePlan D K R).working.labels :=
      (buildInitialSourcePlan K.core R).parent_requested t ht
    exact fun _ hz => Or.inl ⟨_, _, rfl, hp, BandRoom.fringe_subset_belowSide _ hz⟩
  · have hu := (derivativeMonotonePlan D K R).child_use t ht a (Finset.mem_toList.mp hterm)
    exact fun _ hz => Or.inr ⟨_, hu, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hz⟩

/-- Full differentiated bounds on the actual source-intersected response.
The background certificate is produced by the same concrete derivative
construction; the main-atom coverage is discharged by the actual plan.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
def derivativeMonotoneSourceRestrictedResponseBounds (D : PacketData C)
    (K : DerivativeConstruction C S slot) (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) (hbg : DerivativeBackgroundDomains K)
    (hcut : DerivativeCutoffSources K)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (derivativeMonotonePlan D K R).working ι)
    (h : A.Covers (derivativeMonotonePlan D K R).comparisons) (hr : derivativeMonotoneFamilyRooms D K R ι A)
    (E : ∀ i, PacketFlagEvaluation K.core (A.test i)) :
    DifferentiatedPacketBounds
      ((derivativeMonotoneData D K reads hcover hcut).planned_response R ι A h hr E).family
      (derivativeMonotoneSourceRestrictedResponseEvaluation D K R ι A h hr E) := by
  let source := derivativeMonotoneBaseResponse D K R ι A h hr E
  let hO := PacketRequest.overlay_refines_right
    ((K.evaluationMap.refines _).trans (derivativeMonotoneForward_refines D K R))
  let mapped := fun i => K.evaluationMap.evaluateOverlay
    (derivativeMonotoneForward_refines D K R) (source.evaluation i)
  have hBG : ∀ i l sign α, (mapped i).backgroundRawDomain l sign α ⊆
      (source.evaluation i).backgroundRawDomain l sign α := by
    intro i l sign α
    exact (hbg _ _ (derivativeMonotoneForward_refines D K R) _ (source.evaluation i) l sign α).le
  exact derivativeSourceIntersection_bounds hO rfl source.family source.evaluation mapped hBG
    ((derivativeMonotoneData D K reads hcover hcut).planned_response R ι A h hr E).bounds
    source.bounds.threshold source.bounds.threshold_expressions source.bounds.coverage
    (fun t ht i sign α mem z hz =>
      derivativeMonotoneSourceResponse_transition_domains D K reads hcover hcut R ι A h hr E t ht i sign α mem z
        (by
          change z ∈ (((source.family.test i).weaken hO).geometry.room t.sign t.band).fringe
          rwa [(source.family.test i).weaken_room_of_backstep hO rfl]))

end Hilbert16.InversePackets.DatumEstimates
