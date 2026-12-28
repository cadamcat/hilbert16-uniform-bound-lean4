import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PrunedMembers
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMarkGerms
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.DisplayedHistoryHeldCuts
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.MonomialSkeleton
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesLeft
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies
import Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies.SourceLabelsMergeSubset
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputConstants
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputOrigins
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.FrameMaps.Pending.DisplayedFactorTransport
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.Retest.FormalArray
/-! # The law of a list with an exponential monomial in the scales

An exponential monomial has the frame, the scales and the cutoffs of its operand. Its later raw functions are Taylor
polynomials in the background raw functions of the operand. The operand is therefore asked for the factors of these
polynomials and for deeper background transitions.
Source: `03-separation.tex:91–112,132–205,1107–1115`; `04-calculus.tex:34–77,95–158,288–354,407–452`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.FrameMaps Hilbert16.PacketCalculus

open private forwardMerge_roomFit from Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}

section Column

variable (C : PacketCore Tag F n b) (γ : Space m)
  (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
  {R Q : PacketRequest m n k b} (paid : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q) {ι : Type}
  (A : ControlledPacketTests F b Q ι) (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)

/-- The raw functions of the monomial have no exceptional growth where the background raw functions of its operand have
none. Source: `03-separation.tex:149–172`; `04-calculus.tex:95–109,288–354`. -/
theorem displayed_columnGrowth (c : ℝ) : ∃ c' : ℝ, ∀ i z, (A.test i).workingAnchor - Q.backstep ≤ z.re →
    (⟨B.threshold.comparisons ++ (displayedGrowthThreshold A).comparisons⟩ : RateThreshold m).Ready
      (A.test i).path z.re → ColumnGrowth Q (E i) c z →
        ColumnGrowth (displayedMergeRequest F C γ scaleCoeff scaleRep R Q)
          (displayedEvaluationOfBase F C γ scaleCoeff scaleRep paid (E i)) c' z := by
  classical
  let W := displayedMergeRequest F C γ scaleCoeff scaleRep R Q
  have small : W.Refines Q := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q paid
  let D := displayedRequestConst F C γ (displayedFactorKeys W.labels W.domainUses).toFinset W.derivatives
  have hD : 0 ≤ D := displayedRequestConst_nonneg F C γ _ _
  refine ⟨max c (D * (|c| + 2)), fun i z after ready grows => ⟨fun sign j α word hw here demand inside => ?_,
    fun sign j α l asked word hw here demand inside => ?_⟩⟩
  · have base : z ∈ ((A.test i).geometry.room sign j).belowSide := by
      have h := displayed_demand_below F demand
      rwa [(A.test i).weaken_room_of_backstep small rfl] at h
    have late : (displayedGrowthThreshold A).Ready (A.test i).path z.re :=
      fun d hd => ready d (List.mem_append_right _ hd)
    have listed := List.mem_toFinset.mpr (mem_displayedFactorKeys demand.requestedMainLabel)
    have one := (displayedGrowth_point A i base late).1
    have covered := (B.coverage i z ⟨after, fun d hd => ready d (List.mem_append_left _ hd)⟩).2
    have pay (f : Fin m × Space j.val) (hf : f ∈ termFactors (displayedTerms C γ sign j α) ∨ f.2 = 0)
        (word' : List (ComplexDerivativeSlot (n + k))) (sub : word'.Sublist word) :
        logPlusNorm (((E i).backgroundRaw f.1 sign ⟨j.castSucc, f.2⟩).jet word' z) ≤
          |c| * (((A.test i).geometry.determination sign j).scale j z).re := by
      have there := displayed_background_at_occurrence F C γ scaleCoeff scaleRep paid
        ((A.test i).ownerRegion_weaken_subset small) demand hf
      obtain ⟨use, hu, hs, hb, hl, ho, region⟩ := there
      have domain : z ∈ (E i).backgroundRawDomain f.1 sign ⟨j.castSucc, f.2⟩ := by
        have h := covered use hu f.1 hb ho region
        rwa [hs, hl] at h
      exact (grows.background sign j f.2 f.1 ⟨use, hu, hs, hb, hl, ho⟩ word' (Q.derivatives_sublist word (small.2.2.1 hw) _ sub)
        base ⟨use, hu, hs, hb, hl, ho, region⟩ domain).trans
          (mul_le_mul_of_nonneg_right (le_abs_self c) (zero_le_one.trans one))
    have h := displayedRaw_logPlusNorm_le F C γ scaleCoeff scaleRep paid A E i sign j α word base late
      (mul_nonneg (abs_nonneg c) (zero_le_one.trans one)) (fun f hf word' sub => pay f (Or.inl hf) word' sub)
      fun l word' sub => pay (l, 0) (Or.inr rfl) word' sub
    refine h.trans ?_
    have term := displayedTermConst_le_request F C γ (n := n) (k := k) listed hw
    have positive := abs_nonneg c
    change _ ≤ max c (D * (|c| + 2)) * (((A.test i).geometry.determination sign j).scale j z).re
    generalize (((A.test i).geometry.determination sign j).scale j z).re = s at one
    calc _ ≤ D * (|c| * s + s + 1) := mul_le_mul_of_nonneg_right term (by nlinarith)
      _ ≤ D * ((|c| + 2) * s) := mul_le_mul_of_nonneg_left (by nlinarith) hD
      _ = D * (|c| + 2) * s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans one)
  · rw [(A.test i).weaken_room_of_backstep small rfl] at here
    obtain ⟨use, hu, hs, hb, hl⟩ := asked
    obtain ⟨use', hu', hs', hb', hl', ho', region⟩ := demand
    have h := grows.background sign j α l ⟨use, small.2.2.2.1 use hu, hs, hb, hl⟩ word (small.2.2.1 hw) here
      ⟨use', small.2.2.2.1 use' hu', hs', hb', hl', ho',
        (A.test i).ownerRegion_weaken_subset small _ _ _ region⟩ inside
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      ((A.test i).geometry.scale_re_positive le_rfl here.1).le)

end Column

variable {C : PacketCore Tag F n b}

/-- The scales of the operand, as germs. -/
private abbrev scaleCoeffs (P : FrameAtom C) (sign : Bool) (j : Fin m) (i : LaterRate j) : ComplexOrdinaryGerm b :=
  Calculation.scaleGerm P.core sign i.val

/-- The scales of the operand on their domains. -/
private abbrev scaleReps (P : FrameAtom C) (sign : Bool) (j : Fin m) (i : LaterRate j) :
    OrdinaryCoefficient n b (scaleCoeffs P sign j i) :=
  Calculation.scaleRepresentative P.core sign i.val

/-- The closure of the demands on a monomial: the children of its transitions, their factors and the parents.
Source: `03-separation.tex:91–98,132–147,1146–1162`; `04-calculus.tex:46–77,141–158,315–354`. -/
def monomialClosure (P : FrameAtom C) (γ : Space m) : DemandClosure (monomialAtom P γ).core where
  next R := displayedMergeRequest F P.core γ (scaleCoeffs P) (scaleReps P) R R
  Closed R := displayedOutputLabels F P.core γ (scaleCoeffs P) R ⊆ R.labels ∧
    ∀ u ∈ displayedSourceUses F P.core γ (scaleCoeffs P) R, u ∈ R.domainUses
  next_pays R := by
    have h := displayedSourceRequest_refines F P.core γ (scaleCoeffs P) (scaleReps P) R
    classical
    exact ⟨⟨Finset.subset_union_left.trans Finset.subset_union_left, subset_rfl, subset_rfl, h.2.2.2.1,
      le_rfl, fun _ => le_rfl, fun _ h => h, subset_rfl, le_rfl, le_rfl,
      le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩, fun _ h => h, le_rfl, le_rfl⟩
  next_transitions _ := rfl
  next_normalizations _ := rfl
  next_ordinary _ := rfl
  next_joins _ := rfl
  next_ceilings _ := rfl
  next_keeps _ := ⟨Finset.Subset.rfl, le_rfl, le_rfl⟩
  next_words h := h
  next_items {R R'} h := by
    cases R
    cases R'
    obtain ⟨labels, joins, uses, transitions, normalizations, room, named⟩ := h
    dsimp only at labels joins uses transitions normalizations room named
    subst labels joins uses transitions normalizations room named
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  next_listItems {R R'} h := by
    cases R
    cases R'
    obtain ⟨labels, joins, uses, transitions, normalizations, named⟩ := h
    dsimp only at labels joins uses transitions normalizations named
    subst labels joins uses transitions normalizations named
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  next_before {R R'} h := by
    cases R
    cases R'
    obtain ⟨labels, joins, uses, words, transitions, normalizations, jet, taylor, buffers, safe, collar, room, named⟩ := h
    dsimp only at labels joins uses words transitions normalizations jet taylor buffers safe collar room named
    subst labels joins uses words transitions normalizations jet taylor buffers safe collar room named
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  next_closed R _ := ⟨(displayedOutputLabels_merge F P.core γ (scaleCoeffs P) (scaleReps P) R R).subset,
    displayedSourceUses_merge_subset F P.core γ (scaleCoeffs P) (scaleReps P) R R⟩
  children {R} closed :=
    ⟨fun _ ht _ ha => closed.2 _ (mem_sourceUses_of_base F P.core γ (scaleCoeffs P) (scaleReps P) R
        (child_mem_baseUses F P.core γ (scaleCoeffs P) R ht ha)),
      fun l sign j _ ht matched _ ha => closed.2 _ (mem_sourceUses_of_base F P.core γ (scaleCoeffs P) (scaleReps P) R
        (backgroundChild_mem_baseUses F P.core γ (scaleCoeffs P) R ht l sign j matched ha))⟩
  next_fits {R S room} closed fit :=
    forwardMerge_roomFit F P.core γ (scaleCoeffs P) (scaleReps P) R S S room closed.1 closed.2 fit fit.2.1

set_option maxHeartbeats 800000 in
/-- An exponential monomial is computed from its operand.
Source: `03-separation.tex:91–112,132–205`; `04-calculus.tex:95–158,288–354,407–452`. -/
def monomialOperandMap (P : FrameAtom C) (γ : Space m) : OperandMap P (monomialAtom P γ) where
  toDemandClosure := monomialClosure P γ
  map := (monomialMap P γ).toLoose
  prepare_items {R R'} h := by
    cases R
    cases R'
    obtain ⟨labels, joins, uses, transitions, normalizations, room, named⟩ := h
    dsimp only at labels joins uses transitions normalizations room named
    subst labels joins uses transitions normalizations room named
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  prepare_listItems {R R'} h words := ⟨by
    cases R
    cases R'
    obtain ⟨labels, joins, uses, transitions, normalizations, named⟩ := h
    dsimp only at labels joins uses transitions normalizations named
    subst labels joins uses transitions normalizations named
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, words⟩
  prepare_before {R R'} h := by
    cases R
    cases R'
    obtain ⟨labels, joins, uses, words, transitions, normalizations, jet, taylor, buffers, safe, collar, room, named⟩ := h
    dsimp only at labels joins uses words transitions normalizations jet taylor buffers safe collar room named
    subst labels joins uses words transitions normalizations jet taylor buffers safe collar room named
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  prepare_orders _ := ⟨le_rfl, le_rfl⟩
  cutoffs := Equiv.refl _
  cutoff_same _ := rfl
  ordinary := subset_rfl
  estimates {ι} R O paid A E size B grows side := by
    have whole : R.Refines O := (displayedSourceRequest_refines F P.core γ (scaleCoeffs P) (scaleReps P) R).trans paid
    have merged := displayedMergeRequest_refines_right F P.core γ (scaleCoeffs P) (scaleReps P) R O paid
    have source := displayedMergeRequest_refines_left F P.core γ (scaleCoeffs P) (scaleReps P) R O paid
    obtain ⟨H⟩ := displayedBaseRawInput_with_constants P.core γ (scaleCoeffs P) (scaleReps P) paid ι A E B size grows
      (side.trans whole.2.2.2.2.1)
    let B₁ := displayedDifferentiatedBoundsOfBase F P.core γ (scaleCoeffs P) (scaleReps P) paid ι A E B 0 H.toDisplayedBaseRawInput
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
      ⟨source.1, subset_rfl, subset_rfl, source.2.2.2.1, le_rfl, fun _ => le_rfl, fun _ h => h, subset_rfl, le_rfl,
        le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩
    obtain ⟨E₂, B₂, reads⟩ := restrictsTo_inner (K := (monomialAtom P γ).core) A merged rfl
      (PacketRequest.overlay_refines_right whole) inner rfl rfl rfl rfl
      (fun i => displayedEvaluationOfBase F P.core γ (scaleCoeffs P) (scaleReps P) paid (E i)) B₁
    refine ⟨E₂, B₂, out.read reads fun _ h => h, fun i c => ⟨(reads.cutoffDomain i c).subset, fun word z _ =>
      reads.cutoff i c word z⟩, fun S size' extension grown => reads.growth S _
        (displayedLabelGrowth_ofBase F P.core γ (scaleCoeffs P) (scaleReps P) paid ι A E size' S extension grown)⟩

theorem monomial_terminalMarksFree (P : FrameAtom C) (γ : Space m) :
    TerminalMarksFree (monomialAtom P γ).core.toPacketAtlas := by
  intro sign ν r t
  have positive : m ≠ 0 := fun h => absurd C.firstBand.isLt (by omega)
  have eq := displayedRaw_of_leaf F P.core γ (scaleCoeffs P) (scaleReps P) sign (PacketLabel.leaf m ν) rfl positive
  have marks : ∀ (g : LiftedFunction Tag (n + k)) {c : ComplexOrdinaryGerm b} (A : OrdinaryCoefficient n b c),
      g = ordinaryLifted Tag k A → ∀ r : g.Representative,
        ∃ r' : g.Representative, g.tag r' = t ∧ g.domain r' = g.domain r ∧ g.value r' = g.value r := by
    rintro g c A rfl r
    exact ⟨t, rfl, rfl, rfl⟩
  exact marks _ _ eq r

/-- The law of a finite list passes to an exponential monomial in the scales of one of its members.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,223–241,288–354,407–432`. -/
theorem FiniteListLaw.monomial {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ} {Y : Fin v → FrameAtom C}
    (law : FiniteListLaw V near order Y) (x : Fin v) (γ : Space m) :
    FiniteListLaw V near order (Fin.snoc (α := fun _ => FrameAtom C) Y (monomialAtom (Y x) γ)) :=
  law.operand (monomialOperandMap (Y x) γ) (monomial_terminalMarksFree (Y x) γ)
    (fun _ _ _ _ _ frame h => SameGerms.of_raw h fun α at_j =>
      displayedRaw_sameGerm γ (scaleCoeffs (Y x)) (scaleReps (Y x)) (frame.of_frame (Y x)) h α at_j)
    Function.injective_id subset_rfl (monomialAtom_zeroPrefixPruned (Y x) γ)

#print axioms displayed_columnGrowth
#print axioms monomialOperandMap
#print axioms FiniteListLaw.monomial

end Hilbert16.CleanRoom.JointGrowth
