import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.PrunedMembers
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMarkGerms
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
/-! # The law of a list with an exponential monomial in the scales

An exponential monomial has the frame, the scales and the cutoffs of its operand. Its later raw functions are Taylor
polynomials in the background raw functions of the operand. The operand is therefore asked for the factors of these
polynomials and for deeper background transitions.
Source: `03-separation.tex:91–112,132–205,1107–1115`; `04-calculus.tex:34–77,95–158,288–354,407–452`. -/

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

end Hilbert16.CleanRoom.JointGrowth
