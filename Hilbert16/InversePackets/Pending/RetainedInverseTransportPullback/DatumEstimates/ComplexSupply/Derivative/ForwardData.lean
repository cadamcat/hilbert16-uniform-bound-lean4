import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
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
import Hilbert16.IndependentDerivatives.Data
import Hilbert16.IndependentDerivatives.DataPlan
import Hilbert16.IndependentDerivatives.DerivHistories
import Hilbert16.IndependentDerivatives.EvalSpec
import Hilbert16.IndependentDerivatives.Pending.DerivAvailability
import Hilbert16.IndependentDerivatives.Pending.DerivIndependentTests
import Hilbert16.IndependentDerivatives.Pending.DerivPlannedEstimates
import Hilbert16.IndependentDerivatives.RestrictedCarrier
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardEstimates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardResponse
/-! # Full derivative data with the literal source response installed

Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,95–127,223–241,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- Select differentiated bounds on the actual forward evaluation. -/
def derivativeForwardBounds (K : DerivativeConstruction C S slot) :
    DerivBoundsSelection K :=
  fun ι R O hPO A E κ B hG hside =>
    Classical.choose (K.source_bounds ι R O hPO A E κ B hG hside)

/-- The selected bounds have both exact truncations and the output controls. -/
theorem derivativeForwardBounds_spec (K : DerivativeConstruction C S slot) :
    DerivBoundsSelectionSpec K (derivativeForwardBounds K) := by
  intro ι R O hPO A E κ B hG hside
  exact Classical.choose_spec (K.source_bounds ι R O hPO A E κ B hG hside)

/-- Full canonical derivative data with the original identifying order and
with the literal source-retaining response installed.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
def derivativeForwardData (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (hcut : DerivativeCutoffSources K) :
    PacketData K.core where
  regime := derivRegimeWitness D K
  plan := derivPlan D K
  coherenceOrder := D.coherenceOrder
  coherence := PacketCoherence.ofPrimitiveLiftInjective K.core D.coherenceOrder
    (derivPlan D K) K.primitiveLift_injective
  availability := derivAvailability_def D K reads
  uniform_forward_anchors := derivUniformForwardAnchors D K reads
  ordinary_room := derivPlan_ordinaryRoom D K
  independent_tests := derivIndependentTests D K
  familyRooms := derivFamilyRooms D K
  carrier := D.carrier.restrict K.restriction
  familyReserve R := D.familyReserve (derivBaseRequest D K R)
  familyReserve_nonnegative R := D.familyReserve_nonnegative (derivBaseRequest D K R)
  familyRooms_angular := derivFamilyRooms_angular D K
  planned_response := derivativeForwardResponse D K hcover hcut (derivativeForwardBounds K)
  planned_transition :=
    (derivativeForwardResponse_estimates D K hcover hcut _ (derivativeForwardBounds_spec K)).1
  planned_background :=
    (derivativeForwardResponse_estimates D K hcover hcut _ (derivativeForwardBounds_spec K)).2.1
  planned_growth :=
    (derivativeForwardResponse_estimates D K hcover hcut _ (derivativeForwardBounds_spec K)).2.2

end Hilbert16.InversePackets.DatumEstimates
