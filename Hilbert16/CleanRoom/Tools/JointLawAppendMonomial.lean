import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameGrowthControl
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.ExponentialDatum
import Hilbert16.CleanRoom.ExponentialFamilies
import Hilbert16.CleanRoom.ExponentialLaw
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawOperationResponse
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedDeepenedBudget
import Hilbert16.ExponentialMonomial.Pending.DisplayedFactorLabelGrowth
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesLeft
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedPlannedEstimates
import Hilbert16.ExponentialMonomial.SourceControls.PacketData
import Hilbert16.ExponentialMonomial.SourceControls.ResponseControls
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.GrowthTransfer
/-! # Rate and gap comparisons of the displayed monomial plan -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.ExponentialMonomial
open Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open Hilbert16.FramePolynomial Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The native monomial datum reads the growth of the finite factor demand
on the selected input datum.
Source: 04-calculus.tex:291–306,315–354. -/
theorem monomial_datum_growth (D : PacketData C) (γ : Space m) :
    (Calculation.Exponential.datumOn C γ D).uniform_forward_anchors.growthBound =
      fun R => displayedGrowthTransport F C γ (Calculation.Exponential.coeff C) R
        (D.uniform_forward_anchors.growthBound (displayedFactorDemand C γ R)) := rfl

/-- The finite factor demand and the deeper transition preparation have
different growth shapes when a transition is requested. -/
theorem monomial_growth_shapes_ne (γ : Space m) (R : PacketRequest m n k b)
    (transitions : R.transitions ≠ []) :
    ¬ (displayedFactorDemand C γ R).SameGrowthShape
      (displayedSourceRequest F C γ (Calculation.Exponential.coeff C)
        (Calculation.Exponential.rep C) R) := by
  intro shape
  have lengths := congrArg List.length shape.2.2.1
  change R.transitions.length = ((displayedSourceTransitions C γ R) ++
    R.transitions.flatMap (displayedFactorTransitions C γ)).length at lengths
  simp only [displayedSourceTransitions, List.length_append, List.length_map] at lengths
  have positive : 0 < R.transitions.length := List.length_pos_iff.mpr transitions
  omega

/-- The source asks beyond the largest output transition budget, so a member
plan preparing the source cannot be fitted into the output overlay.
Source: 04-calculus.tex:291–307,315–346. -/
theorem monomial_source_requests_cannot_fit_overlay {t : ℕ} {Y : Fin t → FrameAtom C}
    {D : JointGrowth.DatumFamily Y} (member : Fin t) (γ : Space m)
    {R : PacketRequest m n k b} (nonempty : R.transitions ≠ [])
    (P : JointGrowth.RequestSelection D (JointGrowth.monomialSource D member γ R)) (e : Fin t) :
    ¬ ((D e).plan (P.requests e)).working.Refines (R.frameOverlay P.working) := by
  classical
  let budgets := (R.transitions.map TransitionRequest.budget).toFinset
  have inhab : budgets.Nonempty := by
    obtain ⟨tr, mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨tr.budget, List.mem_toFinset.mpr (List.mem_map.mpr ⟨tr, mem, rfl⟩)⟩
  obtain ⟨tr, mem, largest⟩ := List.mem_map.mp (List.mem_toFinset.mp (budgets.max'_mem inhab))
  let deeper := displayedDeepened (Y member).core γ tr
  have requested : deeper ∈ (JointGrowth.monomialSource D member γ R).transitions := by
    change deeper ∈ displayedSourceTransitions (Y member).core γ R ++
      R.transitions.flatMap (displayedFactorTransitions (Y member).core γ)
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨tr, mem, rfl⟩))
  intro fit
  have h := (P.asks e).trans (((D e).plan (P.requests e)).refines.trans fit)
  have inside : deeper ∈ R.transitions := h.2.2.2.2.2.2.1 deeper requested
  have bound := budgets.le_max' deeper.budget
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨deeper, inside, rfl⟩))
  rw [← largest] at bound
  exact (not_le_of_gt (displayedDeepened_budget_gt (Y member).core γ tr)) bound

/-- Every factor of a subrequest of the target overlay is paid on the raised
source overlay. Source: 04-calculus.tex:291–306,315–354. -/
theorem monomial_factor_refines_overlay (X : FrameAtom C) (γ : Space m)
    (G : PacketRequest m n k b → ℝ) {R W L : PacketRequest m n k b}
    (source : ((JointGrowth.monomialMap X γ).prepare
      ((JointGrowth.monomialMap X γ).raised G R)).Refines W)
    (read : L.Refines (R.frameOverlay W)) :
    (displayedFactorDemand X.core γ L).Refines
      (((JointGrowth.monomialMap X γ).prepare ((JointGrowth.monomialMap X γ).raised G R)).frameOverlay W) := by
  let M := JointGrowth.monomialMap X γ
  let K := M.raised G R
  let Q := (M.prepare K).frameOverlay W
  have paid : (M.prepare K).Refines Q := frameOverlay_refines_left (PacketRequest.refines_refl _) source
  have refines := displayedMergeRequest_refines_left F X.core γ (Calculation.Exponential.coeff X.core)
    (Calculation.Exponential.rep X.core) K Q paid
  have norm : (M.prepare K).normalizations = R.normalizations := (M.controlsSame K).normalizations
  have overlay : (R.frameOverlay W).Refines
      (displayedMergeRequest F X.core γ (Calculation.Exponential.coeff X.core)
        (Calculation.Exponential.rep X.core) K Q) := by
    refine ⟨refines.1, Set.Subset.rfl, refines.2.2.1, refines.2.2.2.1, le_rfl, fun _ => le_rfl,
      fun _ h => h, ?_, le_rfl, le_rfl, le_rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h⟩
    intro r hr
    change r ∈ (M.prepare K).normalizations
    rwa [norm]
  exact Calculation.Exponential.factor_refines X.core γ paid (read.trans overlay)

/-- The monomial evaluation on the prepared source overlay grows at the
native factor-demand constant. The same source can use the deep requests for
its transition and differentiated source bounds.
Source: 04-calculus.tex:291–307,315–354. -/
theorem monomial_factor_growth_on_overlay (X : FrameAtom C) (γ : Space m)
    (G : PacketRequest m n k b → ℝ) {R W : PacketRequest m n k b} {ι : Type}
    (source : ((JointGrowth.monomialMap X γ).prepare
      ((JointGrowth.monomialMap X γ).raised G R)).Refines W)
    (A : ControlledPacketTests F b
      (((JointGrowth.monomialMap X γ).prepare ((JointGrowth.monomialMap X γ).raised G R)).frameOverlay W) ι)
    (E : ∀ i, PacketEvaluation X.core (A.test i))
    (growth : ∀ L, L.Refines
      (((JointGrowth.monomialMap X γ).prepare ((JointGrowth.monomialMap X γ).raised G R)).frameOverlay W) →
        PacketLabelGrowth A E L (G L))
    (L : PacketRequest m n k b) (read : L.Refines (R.frameOverlay W)) :
    let M := JointGrowth.monomialMap X γ
    let K := M.raised G R
    let paid := frameOverlay_refines_left (PacketRequest.refines_refl (M.prepare K)) source
    let fit := PacketRequest.overlay_refines_right ((M.refines K).trans paid)
    PacketLabelGrowth (A.weaken fit rfl)
      (fun i => preparedOverlayEvaluation M.prepare M.refines M.evaluateOn paid (E i)) L
      (M.growthTransport L (G (displayedFactorDemand X.core γ L))) := by
  let M := JointGrowth.monomialMap X γ
  let K := M.raised G R
  let Q := (M.prepare K).frameOverlay W
  have paid : (M.prepare K).Refines Q := frameOverlay_refines_left (PacketRequest.refines_refl _) source
  let coeff := Calculation.Exponential.coeff X.core
  let rep := Calculation.Exponential.rep X.core
  have labels : L.labels ⊆ (displayedMergeRequest F X.core γ coeff rep K Q).labels :=
    read.1.trans (displayedMergeRequest_refines_left F X.core γ coeff rep K Q paid).1
  have base := growth _ (monomial_factor_refines_overlay X γ G source read)
  have hMerge := displayedMergeRequest_refines_right F X.core γ coeff rep K Q paid
  exact PacketLabelGrowth.transferAgreement A hMerge
    (PacketRequest.overlay_refines_right ((M.refines K).trans paid)) rfl rfl rfl _ _
    (fun i => displayedOverlay_agreement F X.core γ coeff rep paid (E i))
    (displayedLabelGrowth_ofFactorDemand F X.core γ coeff rep paid ι A E _ L labels base)

/-- The monomial keeps the complex path and history properties on the datum
built from the selected input.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:223–241,315–354. -/
theorem monomial_datum_complex (D : PacketData C) (γ : Space m)
    (old : JointGrowth.DatumReceipts D) :
    let M := Calculation.Exponential.datumOn C γ D
    Nonempty (RoomComplexPathSupply (Calculation.currentCore C γ) M) ∧
      CertifiedFamilyStartRestrictions M.uniform_forward_anchors ∧
      CertifiedFamilyRebaseDomains M.uniform_forward_anchors ∧
      AvailabilityLabelGrowth M.availability M.uniform_forward_anchors.growthBound := by
  let source : Calculation.Exponential.SourceDatum C :=
    ⟨D, old.1.some, old.2.1, old.2.2.1, old.2.2.2.1⟩
  exact ⟨⟨Calculation.Exponential.continuationOn C source γ⟩,
    Calculation.Exponential.datum_starts C source γ,
    Calculation.Exponential.datum_rebase C source γ,
    Calculation.Exponential.datum_growth C source γ⟩

/-- The stored monomial response obeys the numerical forward clauses on
families described by rate and gap comparisons.
Source: 04-calculus.tex:59–77,110–122,315–354. -/
theorem monomial_datum_forward_of_rate_family (D : PacketData C) (γ : Space m)
    (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b ((Calculation.Exponential.datumOn C γ D).plan R).working ι)
    (covers : A.Covers ((Calculation.Exponential.datumOn C γ D).plan R).comparisons)
    (rooms : (Calculation.Exponential.datumOn C γ D).familyRooms R ι A)
    (seed : ∀ i, PacketFlagEvaluation (Calculation.currentCore C γ) (A.test i))
    (rates : CommonFar A A.threshold) :
    let O := (Calculation.Exponential.datumOn C γ D).planned_response R ι A covers rooms seed
    ∃ H, CommonFar A H ∧ ResponseAtTargets O H ∧ ResponseSourceLosses O :=
  JointGrowth.response_forward_of_rate_family _ rates

/-- Full-forward transport for the precise monomial datum, including families
whose comparisons also use the anchor clock.
Source: 04-calculus.tex:46–77,110–127,315–354. -/
def MonomialForwardTransport (D : PacketData C) (γ : Space m) : Prop :=
  FullForwardData D → FullForwardData (Calculation.Exponential.datumOn C γ D)

/-- The monomial plan uses the rate and gap comparisons of the selected
input datum at the prepared demand. -/
theorem monomial_datum_planRateGap (D : PacketData C) (γ : Space m)
    (full : FullForwardData D) (R : PacketRequest m n k b) :
    PlanRateGap ((Calculation.Exponential.datumOn C γ D).plan R).toQuantitativePacketPlan :=
  full.1 (Calculation.Exponential.demandOn C γ D R)

/-- Full-forward source losses of the selected input apply to the actual
stored monomial response, on every admitted family of its plan.
Source: 04-calculus.tex:59–72,110–122,315–354,407–429. -/
theorem monomial_datum_sourceLosses (D : PacketData C) (γ : Space m)
    (full : FullForwardData D) (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b ((Calculation.Exponential.datumOn C γ D).plan R).working ι)
    (covers : A.Covers ((Calculation.Exponential.datumOn C γ D).plan R).comparisons)
    (rooms : (Calculation.Exponential.datumOn C γ D).familyRooms R ι A)
    (seed : ∀ i, PacketFlagEvaluation (Calculation.currentCore C γ) (A.test i))
    (taylor : Nonempty (OrdinaryTaylorControl A ((Calculation.Exponential.datumOn C γ D).plan R).working.taylorOrder)) :
    ResponseSourceLosses ((Calculation.Exponential.datumOn C γ D).planned_response R ι A covers rooms seed) := by
  let coeff := Calculation.Exponential.coeff C
  let rep := Calculation.Exponential.rep C
  let S := Calculation.Exponential.demandOn C γ D R
  let A₀ := displayedRetypeControlledPacketTests C γ coeff rep R (D.plan S).working A
  have base : ∃ far, CommonFar A₀ far ∧ ResponseAtTargets
      (displayedPlannedBaseResponse C D γ coeff rep R ι A covers rooms seed) far ∧
      ResponseSourceLosses (displayedPlannedBaseResponse C D γ coeff rep R ι A covers rooms seed) := by
    unfold displayedPlannedBaseResponse
    exact full.2 S ι A₀ _ rooms _ A₀.cap_control taylor
  exact displayedSourcePacketData_sourceLosses C D γ coeff rep R ι A covers rooms seed base.choose_spec.2.2

/-- The monomial's stored bounds and narrowed starts are ready after a
common numerical rate and gap threshold on the original forward domain.
Source: 04-calculus.tex:46–77,110–122,291–354. -/
def MonomialTargetTransport (D : PacketData C) (γ : Space m) : Prop :=
  FullForwardData D →
    ∀ (R : PacketRequest m n k b) (ι : Type)
      (A : ControlledPacketTests F b ((Calculation.Exponential.datumOn C γ D).plan R).working ι)
      (covers : A.Covers ((Calculation.Exponential.datumOn C γ D).plan R).comparisons)
      (rooms : (Calculation.Exponential.datumOn C γ D).familyRooms R ι A)
      (seed : ∀ i, PacketFlagEvaluation (Calculation.currentCore C γ) (A.test i)),
      FamilyCapControl A.test →
      Nonempty (OrdinaryTaylorControl A ((Calculation.Exponential.datumOn C γ D).plan R).working.taylorOrder) →
      ∃ far, CommonFar A far ∧
        ResponseAtTargets ((Calculation.Exponential.datumOn C γ D).planned_response R ι A covers rooms seed) far

theorem monomialForwardTransport_of_targets (D : PacketData C) (γ : Space m)
    (targets : MonomialTargetTransport D γ) : MonomialForwardTransport D γ := by
  intro full
  refine ⟨monomial_datum_planRateGap D γ full, ?_⟩
  intro R ι A covers rooms seed cap taylor
  obtain ⟨far, numerical, ready⟩ := targets full R ι A covers rooms seed cap taylor
  exact ⟨far, numerical, ready, monomial_datum_sourceLosses D γ full R ι A covers rooms seed taylor⟩

/-- The displayed monomial requests the numerical comparisons of its chosen source plan. -/
theorem monomial_planRateGap (law : ComplexDatumLaw C) (γ : Space m)
    (source : ∀ R, PlanRateGap (law.choose.plan R).toQuantitativePacketPlan)
    (R : PacketRequest m n k b) :
    PlanRateGap ((Calculation.Exponential.datum C law γ).plan R).toQuantitativePacketPlan :=
  source (Calculation.Exponential.demand C law γ R)

#print axioms monomial_planRateGap
#print axioms monomial_datum_growth
#print axioms monomial_growth_shapes_ne
#print axioms monomial_source_requests_cannot_fit_overlay
#print axioms monomial_factor_refines_overlay
#print axioms monomial_factor_growth_on_overlay
#print axioms monomial_datum_complex
#print axioms monomial_datum_forward_of_rate_family
#print axioms monomial_datum_planRateGap
#print axioms monomial_datum_sourceLosses
#print axioms monomialForwardTransport_of_targets
#print axioms Calculation.Exponential.current_law
#print axioms displayedSourcePacketData_controls

end Hilbert16.CleanRoom
