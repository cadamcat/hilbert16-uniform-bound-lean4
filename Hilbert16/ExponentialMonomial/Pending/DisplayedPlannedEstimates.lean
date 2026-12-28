import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.MonomialOutputBounds
import Hilbert16.ExponentialMonomial.MonomialSkeleton
import Hilbert16.ExponentialMonomial.Pending.DisplayedFactorDemandSourceGrowth
import Hilbert16.ExponentialMonomial.Pending.DisplayedFactorLabelGrowth
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesLeft
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.RequestRooms.AngularRooms
/-!
# Planned estimates of the displayed monomial

Every controlled family of a displayed plan, seeded by retained determinations,
has a narrowed response with displayed bounds at the plan truncations and the
displayed request-level growth.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}


/-- A displayed test retains the base request's numerical controls. -/
def displayedRetypeTest {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R Q : PacketRequest m n k b)
    (T : PacketTest F n b (displayedMergeRequest F C γ scaleCoeff scaleRep R Q)) : PacketTest F n b Q where
  path := T.path
  ordinary := T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := T.side_weight_guard
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range := T.full_ordinary_range
  backstep_room := T.backstep_room
  path_backstep := T.path_backstep
  geometry_backstep := T.geometry_backstep

def displayedRetypeControlledPacketTests {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {ι : Type}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R Q : PacketRequest m n k b)
    (A : ControlledPacketTests F b (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) ι) :
    ControlledPacketTests F b Q ι where
    test := fun i => displayedRetypeTest C γ scaleCoeff scaleRep R Q (A.test i)
    ordinary_forward_strip := A.ordinary_forward_strip
    ordinary_room_width := A.ordinary_room_width
    anchorFloor := A.anchorFloor
    anchor_floor := A.anchor_floor
    startFloor := A.startFloor
    start_floor := A.start_floor
    polylogBound := A.polylogBound
    polylog_bound := A.polylog_bound
    bufferBound := A.bufferBound
    buffer_bound := A.buffer_bound
    free_rules := A.free_rules
    cap_control := A.cap_control
    commonBound := A.commonBound
    commonBound_positive := A.commonBound_positive
    smallJets := A.smallJets
    threshold := A.threshold
    logarithm_comparisons := A.logarithm_comparisons
    speed_comparisons := A.speed_comparisons
    gap_comparisons := A.gap_comparisons
    speed_gap_comparisons := A.speed_gap_comparisons
    comparisons_diverge := A.comparisons_diverge
    ordinary_jet_bound := A.ordinary_jet_bound
    positive_jet_small := A.positive_jet_small
    backgroundControl := A.backgroundControl
    background_domain := A.background_domain
    background_value := A.background_value
    background_reference := A.background_reference
    background_bound := A.background_bound
    geometry_bound := A.geometry_bound
    geometry_error := A.geometry_error
    geometry_error_bound := A.geometry_error_bound
    individual_return := A.individual_return
    ordinary_derivative_taylor := A.ordinary_derivative_taylor
    ordinary_room_growth := let ⟨K, hK⟩ := A.ordinary_room_growth; ⟨K, fun i => hK i⟩
    ordinary_room_drift := let ⟨C, hC⟩ := A.ordinary_room_drift; ⟨C, fun i => hC i⟩


/-- Retyping both sides of the literal cut preserves the displayed admission. -/
theorem displayedRetype_admitted (C : PacketCore Tag F n b) (carrier : FamilyCarrier C)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R Q : PacketRequest m n k b) {ι : Type} {reserve : ℝ}
    {A : ControlledPacketTests F b (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) ι}
    (admission : FamilyAdmittedAt carrier A reserve) :
    FamilyAdmittedAt carrier (displayedRetypeControlledPacketTests C γ scaleCoeff scaleRep R Q A) reserve := by
  obtain ⟨angular, carried, nonnegative, ⟨earlier⟩⟩ := admission
  let long := Q.familyAdmission reserve nonnegative
  let B := displayedRetypeControlledPacketTests C γ scaleCoeff scaleRep R long earlier.reference
  have held := earlier.admitted.2
  refine ⟨angular, ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩,
    nonnegative, ⟨⟨B, ⟨earlier.admitted.1, ⟨held.tuned, held.side_power, held.references, held.taylor⟩⟩, ?_⟩⟩⟩
  intro i
  exact congrArg (displayedRetypeTest C γ scaleCoeff scaleRep R Q) (earlier.reads i)

#print axioms displayedRetype_admitted

/-- The families of a displayed plan on which planned responses are asked: those whose base family
(the same tests on the base plan of the displayed base request) the base data asks.
Source: 04-calculus.tex:46–52. -/
def displayedFamilyRooms (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b ((displayedPlan F C γ scaleCoeff scaleRep D) R).working ι) :
    Prop :=
  D.familyRooms (displayedBaseRequest F C γ scaleCoeff scaleRep D R) ι
    (displayedRetypeControlledPacketTests C γ scaleCoeff scaleRep R
      (D.plan (displayedBaseRequest F C γ scaleCoeff scaleRep D R)).working A)

/-- The displayed plan asks its responses on every family in the angular rooms of its request
that the displayed core evaluates: the base datum asks them on the same tests, with the same
backgrounds, logarithms and cutoffs.
Source: `04-calculus.tex:34–52`; `03-separation.tex:91–99`. -/
theorem displayedFamilyRooms_angular (C : PacketCore Tag F n b) (D : PacketData C)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b ((displayedPlan F C γ scaleCoeff scaleRep D) R).working ι)
    (admission : FamilyAdmittedAt D.carrier A (D.familyReserve (displayedBaseRequest F C γ scaleCoeff scaleRep D R)))
    (E : ∀ i, PacketFlagEvaluation (displayedCore F C γ scaleCoeff scaleRep) (A.test i)) :
    displayedFamilyRooms C D γ scaleCoeff scaleRep R ι A :=
  D.familyRooms_angular (displayedBaseRequest F C γ scaleCoeff scaleRep D R) ι _
    (displayedRetype_admitted C D.carrier γ scaleCoeff scaleRep R _ admission)
    (fun i => {
      lift := (E i).lift
      root_lifts := (E i).root_lifts
      background := fun sign j l => (E i).background sign j l
      logarithm := fun sign j l => (E i).logarithm sign j l
      background_lift := (E i).background_lift
      logarithm_lift := (E i).logarithm_lift
      background_identity := (E i).background_identity
      logarithm_identity := (E i).logarithm_identity
      cutoffDomain := (E i).cutoffDomain
      cutoff := (E i).cutoff })

/-- Leaf: the planned estimates of the displayed monomial, uniform on every
covering controlled family of displayed tests with every displayed evaluation
(04-calculus.tex:46–77,228–231). The displayed evaluation retains the base
background, logarithm and cutoff flags needed by the base planned estimates;
the displayed raw bounds are transported from the base response.
Source: 04-calculus.tex:46–77,228–231,288–354. -/
theorem displayedPlannedEstimates_exists (C : PacketCore Tag F n b) (D : PacketData C)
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
          ((monomialUniformForwardAnchors C D γ scaleCoeff scaleRep).growthBound L)) := by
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
            ((monomialUniformForwardAnchors C D γ scaleCoeff scaleRep).growthBound L))} :=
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
      let base := D.planned_response Rsrc ι A0 hCov hr E0
      let K := D.uniform_forward_anchors.growthBound
        (displayedSourceRequest F C γ scaleCoeff scaleRep R)
      have hG := D.planned_growth Rsrc ι A0 hCov hr E0
        (displayedSourceRequest F C γ scaleCoeff scaleRep R)
        (displayedSourceRequest_growthExtension_base F C γ scaleCoeff scaleRep D R)
      have hside : displayedSideNeed F C γ scaleCoeff R K ≤ P.working.minimumSideWeight :=
        (displayedSideNeed_le_base F C γ scaleCoeff scaleRep D R).trans P.refines.2.2.2.2.1
      let H := Classical.choice (displayedBaseRawInput_exists C γ scaleCoeff scaleRep hsrc
        ι base.family base.evaluation base.bounds K hG hside)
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
      refine ⟨?_, ?_, ?_⟩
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
  refine ⟨fun R ι A h hr E => (result R ι A h hr E).1, ?_, ?_, ?_⟩
  · intro R ι A h hr E t ht
    exact (result R ι A h hr E).2.1 t ht
  · intro R ι A h hr E l sign j t ht matchAt
    exact (result R ι A h hr E).2.2.1 l sign j t ht matchAt
  · intro R ι A h hr E L hL
    exact (result R ι A h hr E).2.2.2 L hL

#print axioms displayedPlannedEstimates_exists

end Hilbert16.ExponentialMonomial
