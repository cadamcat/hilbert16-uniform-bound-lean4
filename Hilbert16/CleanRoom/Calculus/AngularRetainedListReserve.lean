import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.CleanRoom.Calculus.OperandRulePrecision
import Hilbert16.CleanRoom.Calculus.AngularOwningSymbolReserve
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Calculus.RetainedWordFrame
import Hilbert16.CleanRoom.Calculus.AngularRetainedPacketReserve
import Hilbert16.CleanRoom.Calculus.RetainedDependentListItems
/-! # Common source and seam rates for retained derivative answers

The original answer supplies the source and seam rates. Every fixed word
uses the original retained preparation, but can spend an arbitrarily small
fraction of its source rate at each derivative. The seam rate is unchanged.
Source: 03-separation.tex:91–112,142–147,174–205; 04-calculus.tex:407–429,494–537.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.RetestCompatibility.DerivativePassive
open Hilbert16.IndependentDerivatives Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart C}

/-- The operand map of the actual retained derivative pays any specified
fraction below one on the same supported estimates. -/
theorem DerivativeRule.retainedOperandMap_with_reserve {P : FrameAtom C} {D : PacketData P.core}
    {slot : ComplexDerivativeSlot (n+k)} (dependent : DependentListItemsRead P.core D)
    {theta : ℝ} (theta0 : 0 ≤ theta) (theta1 : theta < 1) :
    (retainedOperandMap (slot := slot) dependent).EstimatesWithPrecision
      (fun _ _ source join source' join' => theta * source ≤ source' ∧ join' = join) := by
  obtain ⟨depth, symbols⟩ := retainedSymbols_hasReserve P.core D slot
  intro ι R O paid A E growth B grows side
  let hm := bands_positive P
  let G := retainedKept hm P.core D slot
  let spec := (keptEvaluate_spec P.core D hm (retainedSymbols P.core D) slot
    (retainedSymbolSources P.core D slot)).1
  obtain ⟨B', precision, _, _, out, transitions, backgrounds, joins, normal⟩ :=
    retainedKept_bounds_with_reserved_rate hm D slot depth symbols theta0 theta1 paid A E
      growth B le_rfl le_rfl grows side
  refine ⟨_, B', ⟨precision, joins⟩, {
    lift := fun i => spec.1 R O paid (A.test i) (E i)
    safe := out.safe_columns
    sources := out.sources
    joins := out.joins
    cross := crossFactorTransport_of_boundsOutput ((G.evaluationMap.refines R).trans paid) hm out normal
    transition := transitions
    background := fun l sign j t ht _ matchAt => PrefixTruncation.ext_cutoff
      ((backgrounds l sign j t ht matchAt).trans (moveCut_cutoff (sameAtlas P (retainedStepAtom P D slot)) _).symm) },
    fun i c' => ⟨(spec.2.2.2.2 R O paid (A.test i) (E i) c').1.subset,
      fun word z _ => (spec.2.2.2.2 R O paid (A.test i) (E i) c').2 word z⟩,
    fun Q g extension grown => G.evaluationMap.growthOfBase ι R O paid A E Q g extension grown⟩

end Hilbert16.CleanRoom.JointGrowth
