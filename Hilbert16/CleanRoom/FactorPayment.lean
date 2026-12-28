import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.FactorAtoms
import Hilbert16.CleanRoom.FactorContinuation
import Hilbert16.CleanRoom.FactorDatum
import Hilbert16.CleanRoom.FactorDomain
import Hilbert16.CleanRoom.FactorRequest
import Hilbert16.CleanRoom.FactorRestriction
import Hilbert16.CleanRoom.Operations
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneLiftReadiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneSourceData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The finite operands on the selected derivative plan -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))

/-- The selected derivative is equipped with its actual monotone
source plan based on the source datum prepared for its factors.
Source: `04-calculus.tex:95–109,223–241,356–402`. -/
def derivativeDatum : PacketData (derivativeConstruction C law i).core :=
  derivativeMonotoneSourceRestrictedData (factorDatum C law i)
    (derivativeConstruction C law i) (derivative_prepared_words C law i)
    (derivative_prepared_coverage C law i) (derivative_background C law i) (derivative_cutoff C law i)

def derivativeDemand (R : PacketRequest m n k b) :=
  derivativeMonotoneBaseRequest (factorDatum C law i) (derivativeConstruction C law i) R

def operandPlan (R : PacketRequest m n k b) :=
  (factorDatum C law i).plan (derivativeDemand C law i R)

theorem derivative_paid (R : PacketRequest m n k b) :
    (factorRequest C law i (derivativeDemand C law i R)).Refines (operandPlan C law i R).working :=
  (law.choose.plan _).refines

theorem derivative_inputs (R : PacketRequest m n k b) :
    ((derivativeDatum C law i).plan R).working.Refines (operandPlan C law i R).working :=
  PacketRequest.overlay_refines_right
    (derivativeMonotoneBase_refines (factorDatum C law i) (derivativeConstruction C law i) R)

theorem control_demand (R : PacketRequest m n k b) :
    (derivativeMonotoneControlPlan (derivativeConstruction C law i) R).working.Refines
      (derivativeDemand C law i R) :=
  ((derivativeConstruction C law i).evaluationMap.refines _).trans
    (PacketRequest.growthExtension_raiseSideWeight _ _).refines

/-- All the factors are covered on every requested region because
the demand of the outer calculation contains its working labels
and uses. The same intersection also handles samples at unrequested
labels when a later interpolation asks for them.
Source: `04-calculus.tex:95–109,128–133,245–268,356–402`. -/
def paidEvaluation (R : PacketRequest m n k b)
    {t : PacketTest F n b (operandPlan C law i R).working}
    (source : PacketEvaluation C t)
    (E : PacketEvaluation (derivativeConstruction C law i).core
      (t.weaken (derivative_inputs C law i R))) :
    PacketEvaluation (derivativeConstruction C law i).core
      (t.weaken (derivative_inputs C law i R)) :=
  restrictFactors law i (derivative_inputs C law i R) source E
    (derivative_paid C law i R) (control_demand C law i R).1
      (control_demand C law i R).2.2.2.1

theorem paidEvaluation_samples (R : PacketRequest m n k b)
    {t : PacketTest F n b (operandPlan C law i R).working}
    (source : PacketEvaluation C t)
    (E : PacketEvaluation (derivativeConstruction C law i).core
      (t.weaken (derivative_inputs C law i R))) (sign : Bool) (α : PacketLabel m) {z : ℂ}
    (hz : z ∈ (paidEvaluation C law i R source E).domain sign α) :
    ∀ a ∈ derivativeAtoms C law i sign α, z ∈ a.domain source :=
  hz.2

#print axioms derivativeDatum
#print axioms paidEvaluation_samples

end Hilbert16.CleanRoom.Calculation
