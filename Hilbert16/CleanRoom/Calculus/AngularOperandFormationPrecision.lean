import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularOperandPrecisionTransport
import Hilbert16.CleanRoom.Calculus.AngularPreciseMember
import Hilbert16.CleanRoom.Calculus.AngularRestrictionPrecision
import Hilbert16.CleanRoom.Calculus.ListedLawRules
import Hilbert16.CleanRoom.Calculus.PreciseListExtension
import Hilbert16.CleanRoom.Calculus.SelectedAnswerPrecision
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawCoordinateBoundsTransport
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMonomialRule
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.MonomialSkeleton
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesLeft
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputConstants
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputOrigins
import Hilbert16.FrameMaps.Pending.DisplayedFactorTransport
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Evaluate
import Hilbert16.OrdinaryPacketPackages.Coordinate.Overlay
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateGrowth
/-! # Precise coordinate and monomial formation

An ordinary coordinate keeps its frame's source and join rates.
A pure scale monomial keeps the join rate and at least half the source rate.
Source: 03-separation.tex:91–112,174–205;
04-calculus.tex:223–241,249–285,315–354,407–452.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial Hilbert16.FrameMaps
  Hilbert16.OrdinaryPacketPackages Hilbert16.PacketCalculus

open private scaleCoeffs scaleReps from Hilbert16.CleanRoom.Tools.JointLawMonomialRule

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart C}

/-- The real coordinate contributes no source loss of its own. -/
theorem coordinateOperandMap_with_precision (P : RealPacketField Tag F n b) (j : Fin n) :
    (coordinateOperandMap P j).EstimatesWithPrecision
      (fun _ _ source join source' join' => 1 * source ≤ source' ∧ join' = join) := by
  intro ι R O paid A E size B grows _
  obtain ⟨B', output, join, source, _, _, _, _, _, cross, cuts, background⟩ :=
    coordinate_boundsOfBase_transport P j ι R O paid A E B
  exact ⟨fun i => coordinateOverlayEvaluation P j paid (E i), B',
    ⟨(one_mul B.sourcePrecision).le.trans source.ge, join⟩,
    { lift := fun _ => rfl
      safe := output.safe_columns
      sources := output.sources
      joins := output.joins
      cross := cross
      transition := cuts
      background := background },
    fun i c => ⟨Set.Subset.rfl, fun _ _ _ => rfl⟩,
    fun Q K extension grown => coordinate_growthOfBase P j ι R O paid A E Q K extension grown⟩

/-- The displayed monomial construction keeps the chosen numerical rates on the requested tests. -/
theorem monomialOperandMap_with_precision (P : FrameAtom C) (γ : Space m) :
    (monomialOperandMap P γ).EstimatesWithPrecision
      (fun _ _ source join source' join' => (1 / 2 : ℝ) * source ≤ source' ∧ join' = join) := by
  intro ι R O paid A E size B grows side
  have whole : R.Refines O := (displayedSourceRequest_refines F P.core γ (scaleCoeffs P) (scaleReps P) R).trans paid
  have merged := displayedMergeRequest_refines_right F P.core γ (scaleCoeffs P) (scaleReps P) R O paid
  have source := displayedMergeRequest_refines_left F P.core γ (scaleCoeffs P) (scaleReps P) R O paid
  obtain ⟨H⟩ := displayedBaseRawInput_with_constants P.core γ (scaleCoeffs P) (scaleReps P) paid ι A E B size grows
    (side.trans whole.2.2.2.2.1)
  let B₁ := displayedDifferentiatedBoundsOfBase F P.core γ (scaleCoeffs P) (scaleReps P) paid ι A E B 0 H.toDisplayedBaseRawInput
  have precision : (1 / 2 : ℝ) * B.sourcePrecision ≤ B₁.sourcePrecision := by
    change _ ≤ min B.sourcePrecision H.rawSourcePrecision
    rw [H.raw_precision_eq]
    refine le_min (mul_le_of_le_one_left B.sourcePrecision_positive.le (by norm_num)) ?_
    have half : (1 / 2 : ℝ) ≤ (B.joinReserve + 1) / 2 := by linarith [B.joinReserve_positive]
    exact mul_le_mul_of_nonneg_right half B.sourcePrecision_positive.le
  have prepared := displayedDifferentiatedBoundsOfBase_output F P.core γ (scaleCoeffs P) (scaleReps P) paid ι A E B 0
    H.toDisplayedBaseRawInput
  have out : OperandOutput (P := P) (Z := monomialAtom P γ) B B₁ := {
    lift := fun _ => rfl
    safe := prepared.safe_columns
    sources := prepared.sources
    joins := prepared.joins
    cross := displayedFactorTransport P.core γ (scaleCoeffs P) (scaleReps P) paid A E B.toUniformPacketBounds B.fixedSourceLossData
      B₁.toUniformPacketBounds B₁.fixedSourceLossData
    transition := fun _ _ => rfl
    background := fun _ _ _ _ _ _ _ => rfl }
  have inner : (R.overlay O).Refines (displayedMergeRequest F P.core γ (scaleCoeffs P) (scaleReps P) R O) :=
    ⟨source.1, Set.Subset.rfl, Set.Subset.rfl, source.2.2.2.1, le_rfl, fun _ => le_rfl, fun _ h => h, Set.Subset.rfl, le_rfl,
      le_rfl, le_rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h⟩
  obtain ⟨E₂, B₂, reads, sourceKept, joinsKept⟩ :=
    restrictsTo_inner_with_precision (K := (monomialAtom P γ).core) A merged rfl
      (PacketRequest.overlay_refines_right whole) inner rfl rfl rfl rfl
      (fun i => displayedEvaluationOfBase F P.core γ (scaleCoeffs P) (scaleReps P) paid (E i)) B₁
  refine ⟨E₂, B₂, ⟨precision.trans_eq sourceKept.symm, joinsKept⟩,
    out.read reads (fun _ h => h), fun i c => ⟨(reads.cutoffDomain i c).subset, fun word z _ => reads.cutoff i c word z⟩,
    fun S size' extension grown => reads.growth S _
      (displayedLabelGrowth_ofBase F P.core γ (scaleCoeffs P) (scaleReps P) paid ι A E size' S extension grown)⟩

/-- Append a one-operand formation to the actual precise answers. -/
def PreciseNativeMember.appendOperand (P : PreciseNativeMember V K) (x : Fin P.size) {Z : FrameAtom C}
    (f : OperandMap (P.atoms x) Z) (factor : PacketRequest m n k b → PacketRequest m n k b → ℝ)
    (positive : ∀ R O, 0 < factor R O)
    (estimates : f.EstimatesWithPrecision (fun R O source join source' join' =>
      factor R O * source ≤ source' ∧ join' = join)) :
    PreciseNativeMember V Z.core := by
  let rule := f.rule (V := V) P.growth (P.shapes x)
  let place : Fin (P.size + 1) ≃ Option (Fin P.size) := finSuccEquivLast
  refine {
    size := P.size + 1
    atoms := fun e => extendedList P.atoms Z (place e)
    selected := Fin.last P.size
    core := by simp only [place, finSuccEquivLast_last, extendedList]
    growth := fun e => extendedGrowth P.growth (f.growth (P.growth x)) (place e)
    shapes := ?_
    answers := rule.extend P.answers place place.injective
    precision := fun a angles h => f.precise_rule_extend P.answers (P.shapes x) factor positive estimates
      P.precision place place.injective a angles h }
  intro e R Q same
  rcases place e with _ | o
  · exact f.growth_sameShape (P.shapes x) R Q same
  · exact P.shapes o R Q same

/-- The coordinate of the frame is a precise selected member. -/
def PreciseNativeMember.appendCoordinate {P : RealPacketField Tag F n b} {V : ServedChart P.core}
    (S : PreciseNativeMember V K) (x : Fin S.size) (isFrame : (S.atoms x).core = P.core) (j : Fin n) :
    PreciseNativeMember V (coordinateAtom P j).core := by
  let transport (Z : FrameAtom P.core) (same : Z = FrameAtom.context P.core) :
      { f : OperandMap Z (coordinateAtom P j) //
        f.EstimatesWithPrecision (fun _ _ source join source' join' => 1 * source ≤ source' ∧ join' = join) } := by
    subst Z
    exact ⟨coordinateOperandMap P j, coordinateOperandMap_with_precision P j⟩
  let formed := transport (S.atoms x) (atom_eq_context (S.atoms x) isFrame)
  exact S.appendOperand x formed.1 (fun _ _ => 1) (fun _ _ => one_pos) formed.2

/-- The monomial of a member is a precise selected member. -/
def PreciseNativeMember.appendMonomial (P : PreciseNativeMember V K) (x : Fin P.size) (γ : Space m) :
    PreciseNativeMember V (monomialAtom (P.atoms x) γ).core :=
  P.appendOperand x (monomialOperandMap (P.atoms x) γ) (fun _ _ => 1 / 2)
    (fun _ _ => by norm_num) (monomialOperandMap_with_precision (P.atoms x) γ)

#print axioms PreciseNativeMember.appendCoordinate
#print axioms PreciseNativeMember.appendMonomial

end Hilbert16.CleanRoom.JointGrowth
