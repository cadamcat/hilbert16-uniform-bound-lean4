import Hilbert16.CleanRoom.DerivativeTransitions
import Hilbert16.CleanRoom.PaidRestriction
/-! # Planned derivative truncations on the controlled source response -/

noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))
  (R : PacketRequest m n k b) {ι : Type}

/-- Use the overlay of the selected derivative at the raised
working request. Source: `04-calculus.tex:95–109,245–313,356–402`. -/
def derivativeEvaluation {t : PacketTest F n b (operandPlan C law i R).working}
    (source : PacketEvaluation C t) :
    PacketEvaluation (derivativeConstruction C law i).core (t.weaken (derivative_inputs C law i R)) :=
  (derivativeConstruction C law i).evaluationMap.evaluateOverlay
    (derivativeMonotoneForward_refines (factorDatum C law i) (derivativeConstruction C law i) R)
    source

variable {A : ControlledPacketTests F b (operandPlan C law i R).working ι}
  {seed : ∀ q, PacketFlagEvaluation C (A.test q)} (response : FlagPacketResponse A seed)

def HasSourceGrowth : Prop :=
  ∀ L : PacketRequest m n k b, L.GrowthExtension (derivativeDemand C law i R) →
    PacketLabelGrowth response.family response.evaluation L
      ((factorDatum C law i).uniform_forward_anchors.growthBound L)

/-- The input response may be any actual response of the selected
continuation with its prescribed cuts and growth constants. The
calculation retains its exact truncations for the background.
Source: `03-separation.tex:91–112,132–147`, `04-calculus.tex:356–402`. -/
theorem derivativeEvaluation_bounds (cuts : PlannedCuts (operandPlan C law i R) response)
    (growth : HasSourceGrowth C law i R response) :
    ∃ B : DifferentiatedPacketBounds (response.family.weaken (derivative_inputs C law i R) rfl)
        (fun q => derivativeEvaluation C law i R (response.evaluation q)),
      (∀ t ht, (B.transition t ht).truncation = (derivativePlan C law i R).truncation t ht) ∧
      ∀ l s j t ht matchAt, (B.background_transition l s j t ht matchAt).truncation =
        (derivativePlan C law i R).backgroundTruncation l s j t ht matchAt := by
  let D := factorDatum C law i
  let K := derivativeConstruction C law i
  let M := K.evaluationMap
  let W := derivativeMonotoneSrc K R
  let X := derivativeMonotoneRaised D K R
  let κ := D.uniform_forward_anchors.growthBound (M.prepare W)
  have pay : (M.prepare W).GrowthExtension (derivativeDemand C law i R) :=
    PacketRequest.growthExtension_raiseSideWeight _ _
  have hx : M.prepare X = derivativeDemand C law i R := derivativeMonotoneRaisedPrep_eq D K R
  have full : PacketLabelGrowth response.family response.evaluation (M.prepare X) κ := by
    rw [hx]
    exact PacketLabelGrowth.raiseSideWeight (growth _ pay)
  have side : M.sideNeed X κ ≤ X.minimumSideWeight := by
    change M.sideNeed (W.raiseSideWeight (M.sideNeed W κ)) κ ≤ max W.minimumSideWeight _
    rw [M.sideNeed_raiseSideWeight]
    exact le_max_right _ _
  have h := derivativeMonotoneForward_refines D K R
  have spec := derivativeForwardBounds_spec K ι X _ h response.family response.evaluation κ
    response.bounds full side
  refine ⟨derivativeForwardBounds K ι X _ h response.family response.evaluation κ
    response.bounds full side, spec.2.1, ?_⟩
  intro l s j t ht matchAt
  apply derivativeMonotoneForward_truncation_ext
  exact (spec.2.2 l s j t ht matchAt).trans (congrArg (fun t => t.cutoff)
    (cuts.2 l s j t (((M.refines X).trans h).2.2.2.2.2.2.1 t ht) matchAt))

theorem derivativeEvaluation_growth (growth : HasSourceGrowth C law i R response)
    (L : PacketRequest m n k b) (le : L.GrowthExtension R) :
    PacketLabelGrowth (response.family.weaken (derivative_inputs C law i R) rfl)
      (fun q => derivativeEvaluation C law i R (response.evaluation q))
      L ((derivativeDatum C law i).uniform_forward_anchors.growthBound L) := by
  let D := factorDatum C law i
  let K := derivativeConstruction C law i
  let M := K.evaluationMap
  let X := derivativeMonotoneRaised D K R
  have raised := le.trans (derivativeMonotoneRaised_growthExtension D K R)
  have prep : (M.prepare L).GrowthExtension (derivativeDemand C law i R) := by
    have pay := M.prepare_growthExtension L X raised
    rw [show M.prepare X = derivativeDemand C law i R from derivativeMonotoneRaisedPrep_eq D K R] at pay
    exact pay
  exact M.growthOfBase ι X _ (derivativeMonotoneForward_refines D K R)
    response.family response.evaluation L _ raised (growth _ prep)

end Hilbert16.CleanRoom.Calculation
