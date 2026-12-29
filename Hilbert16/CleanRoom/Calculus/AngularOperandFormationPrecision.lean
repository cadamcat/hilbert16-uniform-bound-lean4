import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.Calculus.AngularOperandPrecisionTransport
import Hilbert16.CleanRoom.Calculus.ListedLawRules
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Calculus.OperandRulePrecision
/-! # Precise coordinate and monomial formation

An ordinary coordinate keeps its frame's source and join rates.
A pure scale monomial keeps the join rate and at least half the source rate.
Source: 03-separation.tex:91–112,174–205;
04-calculus.tex:223–241,249–285,315–354,407–452.
-/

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

end Hilbert16.CleanRoom.JointGrowth
