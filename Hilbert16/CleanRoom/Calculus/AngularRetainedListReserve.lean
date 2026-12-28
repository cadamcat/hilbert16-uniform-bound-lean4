import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularListPrecision
import Hilbert16.CleanRoom.Calculus.AngularOperandPrecisionTransport
import Hilbert16.CleanRoom.Calculus.AngularOwningSymbolReserve
import Hilbert16.CleanRoom.Calculus.AngularPreciseMember
import Hilbert16.CleanRoom.Calculus.AngularRetainedJoinFloor
import Hilbert16.CleanRoom.Calculus.AngularRetainedPacketReserve
import Hilbert16.CleanRoom.Calculus.AngularSourceReserve
import Hilbert16.CleanRoom.Calculus.AngularTailReserveTransport
import Hilbert16.CleanRoom.Calculus.DerivativeKept
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Calculus.OperandRulePrecision
import Hilbert16.CleanRoom.Calculus.PreciseListExtension
import Hilbert16.CleanRoom.Calculus.PreciseRetainedWordNativeLists
import Hilbert16.CleanRoom.Calculus.RetainedDependentListItems
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsListItems
import Hilbert16.CleanRoom.Calculus.SelectedAnswerPrecision
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.EvalSpec
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # Common source and seam rates for retained derivative answers

The original answer supplies the source and seam rates. Every fixed word
uses the original retained preparation, but can spend an arbitrarily small
fraction of its source rate at each derivative. The seam rate is unchanged.
Source: 03-separation.tex:91–112,142–147,174–205; 04-calculus.tex:407–429,494–537.
-/

set_option autoImplicit false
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

/-- Adjoining the actual derivative spends the prescribed fraction of the
source floor, keeping the same seam floor in the whole extended list. -/
theorem PreciseNativeMember.appendRetained_with_rateFloors (P : PreciseNativeMember V K)
    (D : PacketData K) (hm : 0 < m) (slot : ComplexDerivativeSlot (n+k))
    (a : (P.appendRetained D hm slot).answers.Answer) (angles : Fin m → ℝ)
    {theta sourceFloor joinFloor : ℝ} (theta0 : 0 ≤ theta) (theta1 : theta < 1)
    (source join : Fin P.size → ℝ) (sourcePaid : ∀ e, sourceFloor ≤ source e)
    (sourceNonneg : 0 ≤ sourceFloor) (joinPaid : ∀ e, joinFloor ≤ join e)
    (paid : P.answers.PreciseAt (P.retainedParentAnswer D hm slot a) angles source join) :
    ∃ source' join' : Fin (P.appendRetained D hm slot).size → ℝ,
      (∀ e, theta * sourceFloor ≤ source' e) ∧ (∀ e, joinFloor ≤ join' e) ∧
      (P.appendRetained D hm slot).answers.PreciseAt a angles source' join' := by
  let x := P.selected
  let Dz := P.dataAtMember D
  let dependent := retainedDependent_listItemsRead (P.atoms x).core Dz
  let operand := DerivativeRule.retainedOperandMap (slot := slot) dependent
  let rule := operand.rule (V := V) P.growth (P.shapes x)
  let rates : rule.ReplyPrecision := fun _ _ source join => (theta * source (), join ())
  have estimates : operand.EstimatesWithPrecision (fun _ _ source join source' join' =>
      theta * source ≤ source' ∧ join' = join) :=
    DerivativeRule.retainedOperandMap_with_reserve (slot := slot) dependent theta0 theta1
  have reply : rule.ReplyWithPrecision rates :=
    operand.rule_replyWithPrecision P.growth (P.shapes x) (fun _ _ => theta) (fun _ _ => theta0) (@estimates)
  let a' : LongAnswer P.answers (P.size + 1) := a
  let advance e := rule.occurrencePrecision a'.inner rates (finSuccEquivLast e) (a'.items e) source join
  refine ⟨fun e => (advance e).1, fun e => (advance e).2, ?_, ?_,
    rule.preciseAt_extend P.answers finSuccEquivLast finSuccEquivLast.injective (precision := rates)
      (@reply) a' angles source join paid⟩
  · intro e
    rcases located : finSuccEquivLast e with _ | old
    · simp only [advance, ListRule.occurrencePrecision, located]
      exact mul_le_mul_of_nonneg_left (sourcePaid x) theta0
    · simpa only [advance, ListRule.occurrencePrecision, located] using
        (mul_le_of_le_one_left sourceNonneg theta1.le).trans (sourcePaid old)
  · intro e
    rcases located : finSuccEquivLast e with _ | old
    · simp only [advance, ListRule.occurrencePrecision, located]
      exact joinPaid x
    · simpa only [advance, ListRule.occurrencePrecision, located] using joinPaid old

/-- Fixed donor rates survive a retained word on the same answered
occurrences. The input reply can be any donor answer at the matching
angles. The construction spends the reserve at the finite word only. -/
theorem PreciseNativeMember.retainedWord_preserves_rateFloors (P : PreciseNativeMember V C) (D : PacketData C)
    (hm : 0 < m) (w : List (ComplexDerivativeSlot (n+k)))
    (a : (retainedPreciseNativeMember hm D P w).answers.Answer) (angles : Fin m → ℝ)
    {fraction source join : ℝ} (fraction1 : fraction < 1) (hs : 0 ≤ source)
    (s j : Fin P.size → ℝ) (sourcePaid : ∀ e, source ≤ s e) (joinPaid : ∀ e, join ≤ j e)
    (paid : P.answers.PreciseAt (retainedNativeRootAnswer hm D P w a) angles s j) :
    ∃ s' j' : Fin (retainedPreciseNativeMember hm D P w).size → ℝ,
      (∀ e, fraction * source ≤ s' e) ∧ (∀ e, join ≤ j' e) ∧
      (retainedPreciseNativeMember hm D P w).answers.PreciseAt a angles s' j' := by
  obtain ⟨theta, theta0, theta1, lowers⟩ := exists_source_retention w.length fraction1
  have step :
      ∃ s' j' : Fin (retainedPreciseNativeMember hm D P w).size → ℝ,
        (∀ e, theta ^ w.length * source ≤ s' e) ∧ (∀ e, join ≤ j' e) ∧
        (retainedPreciseNativeMember hm D P w).answers.PreciseAt a angles s' j' := by
    clear lowers
    induction w with
    | nil =>
      exact ⟨s, j, fun e => by rw [List.length_nil, pow_zero, one_mul]; exact sourcePaid e, joinPaid, paid⟩
    | cons slot w ih =>
      let prev := retainedPreciseNativeMember hm D P w
      let data := (retainedWordPacket hm C D w).2
      let old := prev.retainedParentAnswer data hm slot a
      obtain ⟨s', j', ps, pj, hit⟩ := ih old paid
      obtain ⟨s'', j'', ps', pj', hit'⟩ := prev.appendRetained_with_rateFloors data hm slot a angles theta0.le theta1
        s' j' ps (mul_nonneg (pow_nonneg theta0.le _) hs) pj hit
      refine ⟨s'', j'', fun e => ?_, pj', hit'⟩
      rw [List.length_cons, pow_succ]
      nlinarith [ps' e]
  obtain ⟨s', j', hs', hj', precise'⟩ := step
  exact ⟨s', j', fun e => (mul_le_mul_of_nonneg_right lowers hs).trans (hs' e), hj', precise'⟩

/-- One source floor and one seam floor of a selected answered member
serve every word continuing that answer. Its original angles are used
throughout. The reserve spent on the word can be chosen after the word,
with no dependence of either output floor on its length. -/
theorem PreciseNativeMember.retainedWord_rateFloors (P : PreciseNativeMember V C) (D : PacketData C)
    (hm : 0 < m) (root : P.answers.Answer) (angles : Fin m → ℝ) (angles0 : ∀ j, 0 < angles j) :
    ∃ sourceRate joinRate : ℝ, 0 < sourceRate ∧ 0 < joinRate ∧
      ∀ (w : List (ComplexDerivativeSlot (n+k))) (a : (retainedPreciseNativeMember hm D P w).answers.Answer),
        retainedNativeRootAnswer hm D P w a = root →
        ∃ source join : Fin (retainedPreciseNativeMember hm D P w).size → ℝ,
          (∀ e, sourceRate ≤ source e) ∧ (∀ e, joinRate ≤ join e) ∧
          (retainedPreciseNativeMember hm D P w).answers.PreciseAt a angles source join := by
  classical
  obtain ⟨s, j, positive, precise⟩ := P.precision root angles angles0
  let I : Finset (Fin P.size) := Finset.univ
  have inhabited : I.Nonempty := ⟨P.selected, Finset.mem_univ _⟩
  let source := I.inf' inhabited s
  let join := I.inf' inhabited j
  have hs : 0 < source := (Finset.lt_inf'_iff _).mpr (fun e _ => (positive e).1)
  have hj : 0 < join := (Finset.lt_inf'_iff _).mpr (fun e _ => (positive e).2)
  exact ⟨(1 / 2 : ℝ) * source, join, mul_pos (by norm_num) hs, hj, fun w a eq =>
    P.retainedWord_preserves_rateFloors D hm w a angles (by norm_num : (1 / 2 : ℝ) < 1) hs.le s j
      (fun e => Finset.inf'_le s (Finset.mem_univ e)) (fun e => Finset.inf'_le j (Finset.mem_univ e))
      (eq.symm ▸ precise)⟩

#print axioms DerivativeRule.retainedOperandMap_with_reserve
#print axioms PreciseNativeMember.appendRetained_with_rateFloors
#print axioms PreciseNativeMember.retainedWord_preserves_rateFloors
#print axioms PreciseNativeMember.retainedWord_rateFloors

end Hilbert16.CleanRoom.JointGrowth
