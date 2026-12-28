import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.StartRestrictedGeometry
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.MonomialOutputBounds
import Hilbert16.ExponentialMonomial.MonomialSkeleton
import Hilbert16.ExponentialMonomial.Pending.DisplayedFactorDemandSourceGrowth
import Hilbert16.ExponentialMonomial.Pending.DisplayedFactorLabelGrowth
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesLeft
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedPlannedEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputConstants
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputOrigins
import Hilbert16.ExponentialMonomial.SourceControls.NumericalLosses
import Hilbert16.ExponentialMonomial.SourceControls.Pending.BoundsCommonPrecision
import Hilbert16.ExponentialMonomial.SourceControls.Pending.BoundsSourceFactors
import Hilbert16.ExponentialMonomial.SourceControls.ResponseControls
import Hilbert16.ExponentialMonomial.SourceControls.ResponsePrecisionControls
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Displayed planned estimates retaining source factors and common precision

Source: 03-separation.tex:78–105,174–204; 04-calculus.tex:46–77,288–354,407–452.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem merge_geometry {R Q : PacketRequest m n k b}
    (T : PacketTest F n b Q) (h : R.Refines Q) (hb : R.backstep = Q.backstep) :
    (T.weaken h).geometry = T.geometry := by
  have eq (G : AngularGeometry T.path) (s : ℝ) (hs : G.commonStart ≤ s)
      (e : s = G.commonStart) : G.restrictStart s hs = G := by
    have hr : restrictedRoom G s hs = G.room := by
      funext sign j
      exact restrictBandRoom_eq_self _ _ _ (by rw [G.common_start, e])
    cases G
    unfold AngularGeometry.restrictStart restrictAngularGeometry
    congr 1 <;> first | exact hr | exact e
  exact eq T.geometry _ (T.commonStart_le_weakenCut h)
    (by rw [hb, T.geometry_backstep])

/-- The numerical remainder requirement for the exact planned source reply
and every transition of the displayed request.
Source: 04-calculus.tex:46–77,288–354. -/
def DisplayedPlannedNumericalTransitions (C : PacketCore Tag F n b) (D : PacketData C)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b ((displayedPlan F C γ scaleCoeff scaleRep D) R).working ι)
    (covers : A.Covers ((displayedPlan F C γ scaleCoeff scaleRep D) R).comparisons)
    (rooms : displayedFamilyRooms C D γ scaleCoeff scaleRep R ι A)
    (E : ∀ i, PacketFlagEvaluation (displayedCore F C γ scaleCoeff scaleRep) (A.test i)) : Prop :=
  let base := displayedPlannedBaseResponse C D γ scaleCoeff scaleRep R ι A covers rooms E
  let paid := (displayedSourceRequest_growthExtension_base F C γ scaleCoeff scaleRep D R).refines.trans
    (D.plan (displayedBaseRequest F C γ scaleCoeff scaleRep D R)).refines
  DisplayedNumericalTransitions F C γ scaleCoeff scaleRep paid ι base.family base.evaluation base.bounds

/-- Select one base response and one certified displayed raw input. The same
output response retains transition, growth, source factors and stored common precision. -/
theorem displayedPlannedEstimates_with_numerical_losses (C : PacketCore Tag F n b) (D : PacketData C)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    ∃ resp : ∀ (R : PacketRequest m n k b) (ι : Type)
        (A : ControlledPacketTests F b ((displayedPlan F C γ scaleCoeff scaleRep D) R).working ι),
        A.Covers ((displayedPlan F C γ scaleCoeff scaleRep D) R).comparisons →
        displayedFamilyRooms C D γ scaleCoeff scaleRep R ι A →
        ∀ E : ∀ i, PacketFlagEvaluation (displayedCore F C γ scaleCoeff scaleRep) (A.test i),
          FlagPacketResponse A E,
      (∀ R ι A h hr E t ht, ((resp R ι A h hr E).bounds.transition t ht).truncation =
        ((displayedPlan F C γ scaleCoeff scaleRep D) R).truncation t ht) ∧
      (∀ R ι A h hr E l sign j t ht matchAt,
        ((resp R ι A h hr E).bounds.background_transition l sign j t ht matchAt).truncation =
          ((displayedPlan F C γ scaleCoeff scaleRep D) R).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ R ι A h hr E (L : PacketRequest m n k b), L.GrowthExtension R →
        PacketLabelGrowth (resp R ι A h hr E).family (resp R ι A h hr E).evaluation L
          ((monomialUniformForwardAnchors C D γ scaleCoeff scaleRep).growthBound L)) ∧
      (∀ R ι A h hr E, DisplayedResponsePrecisionControls
        (displayedPlannedBaseResponse C D γ scaleCoeff scaleRep R ι A h hr E)
        (resp R ι A h hr E)) ∧
      (∀ R ι A h hr E i,
        (resp R ι A h hr E).family.test i =
          (((displayedPlannedBaseResponse C D γ scaleCoeff scaleRep R ι A h hr E).family).weaken
            (displayedPlan_refines_base F C γ scaleCoeff scaleRep D R) rfl).test i) ∧
      (∀ R ι A h hr E,
        ResponseSourceLosses (displayedPlannedBaseResponse C D γ scaleCoeff scaleRep R ι A h hr E) →
        ResponseSourceLosses (resp R ι A h hr E)) ∧
      (∀ R ι A h hr E,
        let base := displayedPlannedBaseResponse C D γ scaleCoeff scaleRep R ι A h hr E
        ResponseSourceLosses base → DisplayedPlannedNumericalTransitions C D γ scaleCoeff scaleRep R ι A h hr E →
          PaidByNumericalTail base.family base.bounds.threshold (resp R ι A h hr E).bounds.threshold) := by
  classical
  let result : ∀ (R : PacketRequest m n k b) (ι : Type)
      (A : ControlledPacketTests F b ((displayedPlan F C γ scaleCoeff scaleRep D) R).working ι)
      (hA : A.Covers ((displayedPlan F C γ scaleCoeff scaleRep D) R).comparisons)
      (hr : displayedFamilyRooms C D γ scaleCoeff scaleRep R ι A)
      (E : ∀ i, PacketFlagEvaluation (displayedCore F C γ scaleCoeff scaleRep) (A.test i)),
      {resp : FlagPacketResponse A E //
        (∀ (t : TransitionRequest m)
            (ht : t ∈ ((displayedPlan F C γ scaleCoeff scaleRep D) R).working.transitions),
          (resp.bounds.transition t ht).truncation =
            ((displayedPlan F C γ scaleCoeff scaleRep D) R).truncation t ht) ∧
        (∀ (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
            (ht : t ∈ ((displayedPlan F C γ scaleCoeff scaleRep D) R).working.transitions) (matchAt : t.Matches sign j 0),
          (resp.bounds.background_transition l sign j t ht matchAt).truncation =
            ((displayedPlan F C γ scaleCoeff scaleRep D) R).backgroundTruncation l sign j t ht matchAt) ∧
        (∀ (L : PacketRequest m n k b), L.GrowthExtension R →
          PacketLabelGrowth resp.family resp.evaluation L
            ((monomialUniformForwardAnchors C D γ scaleCoeff scaleRep).growthBound L)) ∧
        DisplayedResponsePrecisionControls
          (displayedPlannedBaseResponse C D γ scaleCoeff scaleRep R ι A hA hr E) resp ∧
        (∀ i, resp.family.test i =
          (((displayedPlannedBaseResponse C D γ scaleCoeff scaleRep R ι A hA hr E).family).weaken
            (displayedPlan_refines_base F C γ scaleCoeff scaleRep D R) rfl).test i) ∧
        (ResponseSourceLosses (displayedPlannedBaseResponse C D γ scaleCoeff scaleRep R ι A hA hr E) →
          ResponseSourceLosses resp) ∧
        (let base := displayedPlannedBaseResponse C D γ scaleCoeff scaleRep R ι A hA hr E;
          ResponseSourceLosses base →
          DisplayedPlannedNumericalTransitions C D γ scaleCoeff scaleRep R ι A hA hr E →
            PaidByNumericalTail base.family base.bounds.threshold resp.bounds.threshold)} :=
    fun R ι A hA hr E => by
      let Rsrc := displayedBaseRequest F C γ scaleCoeff scaleRep D R
      let P := D.plan Rsrc
      let W := (displayedPlan F C γ scaleCoeff scaleRep D) R
      have hsrc : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines P.working :=
        (displayedSourceRequest_growthExtension_base F C γ scaleCoeff scaleRep D R).refines.trans
          P.refines
      let hMerge := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R P.working hsrc
      let A0 := displayedRetypeControlledPacketTests C γ scaleCoeff scaleRep R P.working A
      have hCov : A0.Covers P.comparisons := by
        change A.Covers P.comparisons
        simpa [P, displayedPlan] using hA
      let E0 : ∀ i, PacketFlagEvaluation C (A0.test i) := fun i => {
        lift := (E i).lift
        root_lifts := (E i).root_lifts
        background := fun sign j l => (E i).background sign j l
        logarithm := fun sign j l => (E i).logarithm sign j l
        background_lift := (E i).background_lift
        logarithm_lift := (E i).logarithm_lift
        background_identity := (E i).background_identity
        logarithm_identity := (E i).logarithm_identity
        cutoffDomain := (E i).cutoffDomain
        cutoff := (E i).cutoff }
      let base := displayedPlannedBaseResponse C D γ scaleCoeff scaleRep R ι A hA hr E
      let K := D.uniform_forward_anchors.growthBound
        (displayedSourceRequest F C γ scaleCoeff scaleRep R)
      have hG := D.planned_growth Rsrc ι A0 hCov hr E0
        (displayedSourceRequest F C γ scaleCoeff scaleRep R)
        (displayedSourceRequest_growthExtension_base F C γ scaleCoeff scaleRep D R)
      have hside : displayedSideNeed F C γ scaleCoeff R K ≤ P.working.minimumSideWeight :=
        (displayedSideNeed_le_base F C γ scaleCoeff scaleRep D R).trans P.refines.2.2.2.2.1
      let Hstrong := Classical.choice (displayedBaseRawInput_with_constants C γ scaleCoeff scaleRep hsrc
        ι base.family base.evaluation base.bounds K hG hside)
      let H := Hstrong.toDisplayedBaseRawInput
      let Bdisp := displayedDifferentiatedBoundsOfBase F C γ scaleCoeff scaleRep hsrc
        ι base.family base.evaluation base.bounds 0 H
      let family := base.family.weaken hMerge rfl
      let evaluation := fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep hsrc
        (base.evaluation i)
      let resp : FlagPacketResponse A E := {
        family := family
        evaluation := evaluation
        bounds := Bdisp
        same_inputs := fun i => by
          simpa [PacketTest.SameInputs, PacketTest.weaken, ControlledPacketTests.weaken,
            OrdinaryTest.weaken, family, A0, displayedRetypeControlledPacketTests, displayedRetypeTest] using
              base.same_inputs i
        domain_subset := fun i sign j _ hz =>
            base.domain_subset i sign j
          ((base.family.test i).weaken_domain_subset hMerge hz)
        side_weight := base.side_weight
        side_power := base.side_power
        epsilon := base.epsilon
        contours := fun i sign j u hfu hau =>
            base.contours i sign j u
          (by
            rw [(base.family.test i).geometry.common_start]
            exact ((base.family.test i).commonStart_le_weakenCut hMerge).trans_lt hfu) hau
        side_defining := fun i sign j z hz =>
            base.side_defining i sign j z
          ((base.family.test i).weaken_domain_subset hMerge hz)
        cutoff_overlap := fun i c word z he hs =>
            base.cutoff_overlap i c word z he hs
        seed_coverage := fun i z time =>
          displayedEvaluationOfBase_coverAt F C γ scaleCoeff scaleRep hsrc
            (base.evaluation i) (base.seed_coverage i z time)
        threshold := base.threshold
        threshold_expressions := base.threshold_expressions
        retained_threshold_expressions := base.retained_threshold_expressions
        family_threshold_expressions := base.family_threshold_expressions
        family_ready := base.family_ready
        family_logarithm := fun i sign j z hz => base.family_logarithm i sign j z
          ((base.family.test i).weaken_domain_subset hMerge hz)
        full_forward_ray := fun i u hu hr sign =>
          (base.family.test i).mem_weaken_domain_of_backstep hMerge rfl
            (base.full_forward_ray i u hu hr sign)
        lifts := fun i sign j => by
          simpa [evaluation, E0, A0, displayedRetypeControlledPacketTests] using
            base.lifts i sign j }
      refine ⟨resp, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t ht
        change (Bdisp.transition t ht).truncation =
          (W.truncation t ht)
        rfl
      · intro l sign j t ht matchAt
        let htBase := displayedPlan_base_transition F C γ scaleCoeff scaleRep D R ht
        change (base.bounds.background_transition l sign j t htBase matchAt).truncation =
          P.backgroundTruncation l sign j t htBase matchAt
        exact D.planned_background Rsrc ι A0 hCov hr E0 l sign j t htBase matchAt
      · intro L hL
        let KL := D.uniform_forward_anchors.growthBound
          (displayedFactorDemand C γ L)
        have hbase : PacketLabelGrowth base.family base.evaluation
            (displayedFactorDemand C γ L)
            KL :=
          D.planned_growth Rsrc ι A0 hCov hr E0
            (displayedFactorDemand C γ L)
            ((displayedFactorDemand_growthExtension_source F C γ scaleCoeff scaleRep L).trans
              ((displayedSourceRequest_growthExtension F C γ scaleCoeff scaleRep hL).trans
                (displayedSourceRequest_growthExtension_base F C γ scaleCoeff scaleRep D R)))
        change PacketLabelGrowth family evaluation L (displayedGrowthTransport F C γ scaleCoeff L KL)
        exact displayedLabelGrowth_ofFactorDemand F C γ scaleCoeff scaleRep hsrc ι
          base.family base.evaluation KL L
          (hL.refines.1.trans
            (displayedMergeRequest_refines_left F C γ scaleCoeff scaleRep R P.working hsrc).1) hbase
      · change DisplayedResponsePrecisionControls base resp
        exact {
          transport := displayedDifferentiatedBoundsOfBase_output F C γ scaleCoeff scaleRep hsrc
            ι base.family base.evaluation base.bounds 0 H
          join_precision := rfl
          join_weight := rfl
          join_reserve := H.joinReserve_base
          factors := displayedBounds_source_factors C γ scaleCoeff scaleRep hsrc
            ι base.family base.evaluation base.bounds 0 Hstrong.toDisplayedBaseRawInputWithOrigins
          path := fun _ => rfl
          geometry := fun i => heq_of_eq (merge_geometry (base.family.test i) hMerge rfl)
          common_precision := displayedBounds_common_precision C γ scaleCoeff scaleRep hsrc
            ι base.family base.evaluation base.bounds 0 Hstrong }
      · intro i
        rfl
      · intro numerical
        exact displayedSourceLosses_of_base γ scaleCoeff scaleRep hsrc base.bounds 0 H numerical
      · change ResponseSourceLosses base →
          DisplayedPlannedNumericalTransitions C D γ scaleCoeff scaleRep R ι A hA hr E →
            PaidByNumericalTail base.family base.bounds.threshold resp.bounds.threshold
        intro numerical estimates
        exact displayedMergedThreshold_paidBy base.bounds 0 (Hstrong.rawThreshold_ready numerical estimates)
  refine ⟨fun R ι A h hr E => (result R ι A h hr E).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R ι A h hr E t ht
    exact (result R ι A h hr E).2.1 t ht
  · intro R ι A h hr E l sign j t ht matchAt
    exact (result R ι A h hr E).2.2.1 l sign j t ht matchAt
  · intro R ι A h hr E L hL
    exact (result R ι A h hr E).2.2.2.1 L hL
  · intro R ι A h hr E
    exact (result R ι A h hr E).2.2.2.2.1
  · intro R ι A h hr E i
    exact (result R ι A h hr E).2.2.2.2.2.1 i
  · intro R ι A h hr E
    exact (result R ι A h hr E).2.2.2.2.2.2.1
  · intro R ι A h hr E
    exact (result R ι A h hr E).2.2.2.2.2.2.2

/-- Keep each selected member test as well as the response precision controls. -/
theorem displayedPlannedEstimates_with_retained_tests (C : PacketCore Tag F n b) (D : PacketData C)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    ∃ resp : ∀ (R : PacketRequest m n k b) (ι : Type)
        (A : ControlledPacketTests F b ((displayedPlan F C γ scaleCoeff scaleRep D) R).working ι),
        A.Covers ((displayedPlan F C γ scaleCoeff scaleRep D) R).comparisons →
        displayedFamilyRooms C D γ scaleCoeff scaleRep R ι A →
        ∀ E : ∀ i, PacketFlagEvaluation (displayedCore F C γ scaleCoeff scaleRep) (A.test i),
          FlagPacketResponse A E,
      (∀ R ι A h hr E t ht, ((resp R ι A h hr E).bounds.transition t ht).truncation =
        ((displayedPlan F C γ scaleCoeff scaleRep D) R).truncation t ht) ∧
      (∀ R ι A h hr E l sign j t ht matchAt,
        ((resp R ι A h hr E).bounds.background_transition l sign j t ht matchAt).truncation =
          ((displayedPlan F C γ scaleCoeff scaleRep D) R).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ R ι A h hr E (L : PacketRequest m n k b), L.GrowthExtension R →
        PacketLabelGrowth (resp R ι A h hr E).family (resp R ι A h hr E).evaluation L
          ((monomialUniformForwardAnchors C D γ scaleCoeff scaleRep).growthBound L)) ∧
      (∀ R ι A h hr E, DisplayedResponsePrecisionControls
        (displayedPlannedBaseResponse C D γ scaleCoeff scaleRep R ι A h hr E)
        (resp R ι A h hr E)) ∧
      (∀ R ι A h hr E i,
        (resp R ι A h hr E).family.test i =
          (((displayedPlannedBaseResponse C D γ scaleCoeff scaleRep R ι A h hr E).family).weaken
            (displayedPlan_refines_base F C γ scaleCoeff scaleRep D R) rfl).test i) := by
  obtain ⟨resp, transitions, background, growth, precision, tests, _⟩ :=
    displayedPlannedEstimates_with_numerical_losses C D γ scaleCoeff scaleRep
  exact ⟨resp, transitions, background, growth, precision, tests⟩

/-- Project the original source-control interface from the construction
that also retains complete member tests. Source: 04-calculus.tex:46–77,288–354. -/
theorem displayedPlannedEstimates_with_precision_controls (C : PacketCore Tag F n b) (D : PacketData C)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    ∃ resp : ∀ (R : PacketRequest m n k b) (ι : Type)
        (A : ControlledPacketTests F b ((displayedPlan F C γ scaleCoeff scaleRep D) R).working ι),
        A.Covers ((displayedPlan F C γ scaleCoeff scaleRep D) R).comparisons →
        displayedFamilyRooms C D γ scaleCoeff scaleRep R ι A →
        ∀ E : ∀ i, PacketFlagEvaluation (displayedCore F C γ scaleCoeff scaleRep) (A.test i),
          FlagPacketResponse A E,
      (∀ R ι A h hr E t ht, ((resp R ι A h hr E).bounds.transition t ht).truncation =
        ((displayedPlan F C γ scaleCoeff scaleRep D) R).truncation t ht) ∧
      (∀ R ι A h hr E l sign j t ht matchAt,
        ((resp R ι A h hr E).bounds.background_transition l sign j t ht matchAt).truncation =
          ((displayedPlan F C γ scaleCoeff scaleRep D) R).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ R ι A h hr E (L : PacketRequest m n k b), L.GrowthExtension R →
        PacketLabelGrowth (resp R ι A h hr E).family (resp R ι A h hr E).evaluation L
          ((monomialUniformForwardAnchors C D γ scaleCoeff scaleRep).growthBound L)) ∧
      (∀ R ι A h hr E, DisplayedResponsePrecisionControls
        (displayedPlannedBaseResponse C D γ scaleCoeff scaleRep R ι A h hr E)
        (resp R ι A h hr E)) := by
  obtain ⟨response, transition, background, growth, controls, _⟩ :=
    displayedPlannedEstimates_with_retained_tests C D γ scaleCoeff scaleRep
  exact ⟨response, transition, background, growth, controls⟩

#print axioms displayedPlannedEstimates_with_numerical_losses

end Hilbert16.ExponentialMonomial
