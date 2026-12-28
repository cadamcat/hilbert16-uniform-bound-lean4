import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeAdmission
import Hilbert16.CleanRoom.DerivativeCommon
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.DerivativeRawBounds
import Hilbert16.CleanRoom.DerivativeResponseBounds
import Hilbert16.CleanRoom.DerivativeTransitions
import Hilbert16.CleanRoom.FactorDatum
import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.CleanRoom.Operations
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.CutoffAdmission
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneResponseInput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
/-! # The calculated derivative on the accepted source response -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))
  (R : PacketRequest m n k b) {ι : Type}
  (A : ControlledPacketTests F b (derivativePlan C law i R).working ι)
  (seed : ∀ q, PacketFlagEvaluation (derivativeConstruction C law i).core (A.test q))

private theorem back_cast {α β : Type} (eq : α = β) (c : α) : cast eq.symm (cast eq c) = c := by
  cases eq
  rfl

/-- Keep the source response's entire selected family. The only
new evaluations are the differentiated ones, restricted first to
the source and then to all the calculated factors. The prescribed
ordinary rooms, contour data, determinations and working starts
are unchanged. Source: `04-calculus.tex:46–77,95–109,223–241,356–402`. -/
theorem derivative_response
    (response : FlagPacketResponse
      (derivativeMonotoneBaseFamily (factorDatum C law i) (derivativeConstruction C law i) R A)
      (derivativeMonotoneBaseEvaluation (factorDatum C law i) (derivativeConstruction C law i) R A seed))
    (admitSource : (factorEvaluations C law i).accepts (derivativeDemand C law i R) ι
      response.family response.evaluation)
    (cuts : PlannedCuts (operandPlan C law i R) response)
    (growth : HasSourceGrowth C law i R response) (keeps : response.KeepsJoins) :
    ∃ B : FlagPacketResponse A seed,
      (derivativeAdmission C law i).accepts R ι B.family B.evaluation ∧
      B.family = response.family.weaken (derivative_inputs C law i R) rfl ∧
      PlannedCuts (derivativePlan C law i R) B ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth B.family B.evaluation L
          ((derivativeDatum C law i).uniform_forward_anchors.growthBound L)) ∧ B.KeepsJoins := by
  let D := factorDatum C law i
  let K := derivativeConstruction C law i
  let X := derivativeMonotoneRaised D K R
  let input := derivative_inputs C law i R
  let baseSeed := derivativeMonotoneBaseEvaluation D K R A seed
  have h := derivativeMonotoneForward_refines D K R
  obtain ⟨B,main,background⟩ := response_bounds C law i R response cuts growth
  let raised : FlagPacketResponse A seed := {
    family := response.family.weaken input rfl
    evaluation := fun q => responseEvaluation C law i R (response.evaluation q)
    bounds := B
    same_inputs := fun q => response.same_inputs q
    domain_subset := fun q s j _ hz => response.domain_subset q s j
      ((response.family.test q).weaken_domain_subset input hz)
    side_weight := fun q => response.side_weight q
    side_power := fun q => response.side_power q
    epsilon := fun q j => response.epsilon q j
    contours := fun q s j u hu hv => response.contours q s j u
      (by rw [(response.family.test q).geometry.common_start]; exact
        ((response.family.test q).commonStart_le_weakenCut input).trans_lt hu) hv
    side_defining := fun q s j z hz => response.side_defining q s j z
      ((response.family.test q).weaken_domain_subset input hz)
    cutoff_overlap := by
      intro q c word z hz hz'
      have cut := K.cutoffJets_of_lifts (derivative_cutoff C law i)
        X _ h (response.family.test q) (response.evaluation q) c
      have inside : z ∈ (response.evaluation q).cutoffDomain (cast K.cutoffType c) := by
        have h0 : z ∈ (K.evaluationMap.evaluateOverlay h (response.evaluation q)).cutoffDomain c := hz
        rw [(derivativeForward_cutoff_source K (derivative_cutoff C law i) h
          (response.evaluation q) c).1] at h0
        exact h0
      have original : z ∈ (baseSeed q).cutoffDomain (cast K.cutoffType c) := by
        change z ∈ (seed q).cutoffDomain (cast K.cutoffType.symm (cast K.cutoffType c))
        rw [back_cast]
        exact hz'
      have old := response.cutoff_overlap q (cast K.cutoffType c) word z inside original
      have agree : ((baseSeed q).cutoff (cast K.cutoffType c)).jet word z =
          ((seed q).cutoff (cast K.cutoffType.symm (cast K.cutoffType c))).jet word z := rfl
      rw [agree,back_cast] at old
      exact (cut.2 word z hz).trans old
    threshold := response.threshold
    threshold_expressions := response.threshold_expressions
    seed_coverage := fun q z time =>
      responseEvaluation_coverAt C law i R (response.evaluation q) (response.seed_coverage q z time)
    retained_threshold_expressions := response.retained_threshold_expressions
    family_threshold_expressions := response.family_threshold_expressions
    family_ready := response.family_ready
    family_logarithm := fun q s j z hz => response.family_logarithm q s j z
      ((response.family.test q).weaken_domain_subset input hz)
    full_forward_ray := by
      intro q u hu ready s
      have first : K.core.firstBand = C.firstBand :=
        Fin.ext (by rw [K.core.firstBand_zero,C.firstBand_zero])
      rw [first]
      exact (response.family.test q).mem_weaken_domain_of_backstep input rfl
        (response.full_forward_ray q u hu ready s)
    lifts := fun q s j =>
      (congrFun (congrFun (K.evaluationMap.evaluateOverlay_lift h (response.evaluation q)) s) j).trans
        (response.lifts q s j) }
  exact ⟨raised,⟨response.family,response.evaluation,admitSource,rfl,
    fun q => response_paid C law i R (response.evaluation q)⟩,rfl,
    ⟨main,background⟩,response_growth C law i R response growth,
    ⟨fun q j => keeps.1 q j, fun q s j u hu hv => keeps.2 q s j u
      (by rw [(response.family.test q).geometry.common_start]; exact
        ((response.family.test q).commonStart_le_weakenCut input).trans_lt hu) hv⟩⟩

#print axioms derivative_response

end Hilbert16.CleanRoom.Calculation
