import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourceTuples
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DerivHistories
import Hilbert16.IndependentDerivatives.RestrictedCarrier
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneAvailability
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneEstimates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAnchors
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneResponseInput
/-! # Full derivative data on monotone source plans

Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,95–127,223–241,245–313,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- Full canonical derivative data with the original identifying order and
with the literal source-retaining response installed.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
def derivativeMonotoneData (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (hcut : DerivativeCutoffSources K) :
    PacketData K.core where
  regime := derivRegimeWitness D K
  plan := derivativeMonotonePlan D K
  coherenceOrder := D.coherenceOrder
  coherence := PacketCoherence.ofPrimitiveLiftInjective K.core D.coherenceOrder
    (derivativeMonotonePlan D K) K.primitiveLift_injective
  availability := derivativeMonotoneAvailability D K reads hcover
  uniform_forward_anchors := derivativeMonotoneUniformForwardAnchors D K reads hcover
  ordinary_room := derivativeMonotonePlan_ordinaryRoom D K
  independent_tests R T := by
    obtain ⟨I, _⟩ := (derivativeMonotoneUniformForwardAnchors D K reads hcover).produce R T
    exact ⟨I⟩
  familyRooms := derivativeMonotoneFamilyRooms D K
  carrier := D.carrier.restrict K.restriction
  familyReserve R := D.familyReserve (derivativeMonotoneBaseRequest D K R)
  familyReserve_nonnegative R := D.familyReserve_nonnegative (derivativeMonotoneBaseRequest D K R)
  familyRooms_angular := derivativeMonotoneFamilyRooms_angular D K
  planned_response := derivativeMonotoneForwardResponse D K hcover hcut (derivativeForwardBounds K)
  planned_transition :=
    (derivativeMonotoneForwardResponse_estimates D K hcover hcut _ (derivativeForwardBounds_spec K)).1
  planned_background :=
    (derivativeMonotoneForwardResponse_estimates D K hcover hcut _ (derivativeForwardBounds_spec K)).2.1
  planned_growth :=
    (derivativeMonotoneForwardResponse_estimates D K hcover hcut _ (derivativeForwardBounds_spec K)).2.2

end Hilbert16.InversePackets.DatumEstimates
