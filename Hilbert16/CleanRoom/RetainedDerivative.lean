import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeAdmission
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.DerivativeLiftSample
import Hilbert16.CleanRoom.FactorDatum
import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.CleanRoom.FactorRestriction
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PaidRestriction
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.Pending.DerivEvaluate
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.CutoffAdmission
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.CutoffSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.LiftSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RawSaturation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RetainedLiftEvaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceIntersection
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceResponseBounds
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.PacketCalculus.LiftedDerivatives
/-! # The retained derivative at the interpolated points -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))
  (R : PacketRequest m n k b) {t : PacketTest F n b (operandPlan C law i R).working}
  (source : PacketEvaluation C t)

/-- At the root retain the full original evaluation for the
differentiated source. Elsewhere use the original label and the
evaluation on the lifted chart.
Source: `04-calculus.tex:95–109,223–241,356–402,692–705`. -/
def retainedDerivative :=
  derivativeRetainedLiftEvaluation (derivativeConstruction C law i)
    (derivative_root C law i) (derivative_cutoff C law i)
    (derivativeMonotoneForward_refines (factorDatum C law i) (derivativeConstruction C law i) R)
    source

def retainedEvaluation :=
  paidEvaluation C law i R source (retainedDerivative C law i R source)

theorem retained_paid : paidAt C law i source (retainedEvaluation C law i R source) := by
  classical
  let K := derivativeConstruction C law i
  have h := derivativeMonotoneForward_refines (factorDatum C law i) K R
  let out := retainedDerivative C law i R source
  apply paidEvaluation_agrees
  intro a
  refine ⟨derivativeSourceAtom_domain K (derivative_inputs C law i R) source out ?_ ?_ ?_ a,
    derivativeRetainedLiftEvaluation_atom_lift K (derivative_root C law i)
      (derivative_cutoff C law i) h source a⟩
  · intro s α
    simp only [out,retainedDerivative,derivativeRetainedLiftEvaluation]
    split
    · exact Subset.rfl
    · exact inter_subset_right
  · intro l s α
    exact (derivative_background C law i _ _ h t source l s α).subset
  · intro c
    exact (derivativeForward_cutoff_source K (derivative_cutoff C law i) h source c).1.subset

theorem retained_atom_lift (a : PacketAtom (derivativeConstruction C law i).core) :
    (a.evaluation (retainedEvaluation C law i R source)).lift =
      (a.evaluation (retainedDerivative C law i R source)).lift :=
  restrictFactors_lift law i (derivative_inputs C law i R) source
    (retainedDerivative C law i R source) (derivative_paid C law i R)
    (control_demand C law i R).1 (control_demand C law i R).2.2.2.1 a

#print axioms retained_paid
#print axioms retained_atom_lift

end Hilbert16.CleanRoom.Calculation
