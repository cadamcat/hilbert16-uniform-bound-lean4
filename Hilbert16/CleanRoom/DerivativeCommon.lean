import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.CleanRoom.DerivativeRawBounds
/-! # The common derivative and operand domains for a response -/

noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))
  (R : PacketRequest m n k b) {ι : Type}

section

variable {t : PacketTest F n b (operandPlan C law i R).working}
    (source : PacketEvaluation C t)

def commonDerivative :=
  derivativeSourceIntersection (derivative_inputs C law i R) source
    (derivativeEvaluation C law i R source)

/-- The derivative response reads the actual source on the same
domain as every listed operand. Source: `04-calculus.tex:95–109,
128–133,223–241,356–402`. -/
def responseEvaluation :=
  intersectedEvaluation C law i R source (commonDerivative C law i R source)

/-- The selected source covers the derivative and each of its
finite factors at that same point, before any threshold is changed.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,245–268,356–402. -/
theorem responseEvaluation_coverAt {z : ℂ}
    (covered : t.CoverAt source.domain source.backgroundRawDomain z) :
    let V := responseEvaluation C law i R source
    (t.weaken (derivative_inputs C law i R)).CoverAt V.domain V.backgroundRawDomain z := by
  let input := derivative_inputs C law i R
  let h := derivativeMonotoneForward_refines (factorDatum C law i) (derivativeConstruction C law i) R
  let common := commonDerivative C law i R source
  have hc : (t.weaken input).CoverAt common.domain common.backgroundRawDomain z :=
    derivativeSourceIntersection_coverAt input source (derivativeEvaluation C law i R source)
      (covered.weaken input)
      (coverAt_preparedOverlayEvaluation (derivative_prepared_coverage C law i) h source covered)
  have pay := restrictFactors_coverAt law i input source common
    (derivative_paid C law i R) (control_demand C law i R).1
    (control_demand C law i R).2.2.2.1 covered hc
  exact derivativeSourceIntersection_coverAt (derivativePlan C law i R).working.refines_refl
    (paidEvaluation C law i R source common) common pay hc

theorem response_paid : paidAt C law i source (responseEvaluation C law i R source) := by
  let D := factorDatum C law i
  let K := derivativeConstruction C law i
  let h := derivativeMonotoneForward_refines D K R
  let input := derivative_inputs C law i R
  have cut := derivativeForward_cutoff_source K (derivative_cutoff C law i) h source
  apply intersected_agrees
  intro a
  exact ⟨derivativeSourceAtom_domain K input source (commonDerivative C law i R source)
      (fun _ _ => inter_subset_right) (fun _ _ _ => inter_subset_right)
      (fun c => (cut c).1.subset) a,
    derivativeSourceAtom_lift K input source (commonDerivative C law i R source)
      (K.evaluationMap.evaluateOverlay_lift h source)
      (derivativeForward_terminalLift K h source) (fun c => (cut c).2) a⟩

end

variable {A : ControlledPacketTests F b (operandPlan C law i R).working ι}
  {seed : ∀ q, PacketFlagEvaluation C (A.test q)} (response : FlagPacketResponse A seed)

theorem response_growth (growth : HasSourceGrowth C law i R response)
    (L : PacketRequest m n k b) (le : L.GrowthExtension R) :
    PacketLabelGrowth (response.family.weaken (derivative_inputs C law i R) rfl)
      (fun q => responseEvaluation C law i R (response.evaluation q)) L
      ((derivativeDatum C law i).uniform_forward_anchors.growthBound L) := by
  let input := derivative_inputs C law i R
  have first := derivativeSourceIntersection_growth input rfl response.family
    response.evaluation (fun q => derivativeEvaluation C law i R (response.evaluation q))
    L _ (derivativeEvaluation_growth C law i R response growth L le)
  let common := fun q => commonDerivative C law i R (response.evaluation q)
  exact derivativeSourceIntersection_growth (derivativePlan C law i R).working.refines_refl rfl
    (response.family.weaken input rfl)
    (fun q => paidEvaluation C law i R (response.evaluation q) (common q))
    common L _ first

end Hilbert16.CleanRoom.Calculation
