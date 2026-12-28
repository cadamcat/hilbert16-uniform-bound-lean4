import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularListPrecision
import Hilbert16.CleanRoom.Calculus.AngularOperandPrecisionTransport
import Hilbert16.CleanRoom.Calculus.AngularPreciseMember
import Hilbert16.CleanRoom.Calculus.AngularRetainedDerivativeRule
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Calculus.OperandRulePrecision
import Hilbert16.CleanRoom.Calculus.PreciseListExtension
import Hilbert16.CleanRoom.Calculus.PreciseRetainedWordNativeLists
import Hilbert16.CleanRoom.Calculus.RetainedDependentListItems
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePrecision
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsListItems
import Hilbert16.CleanRoom.Calculus.SelectedAnswerPrecision
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The seam precision of all retained derivatives

A retained word keeps the numerical seam estimate of the original answer.
The ordinary and supported-source estimates still use the finite demands
of each individual derivative. Source: 03-separation.tex:142–147,174–205;
04-calculus.tex:407–429,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart C}

/-- The selected word answers already contain their parent answer. -/
def PreciseNativeMember.retainedParentAnswer (P : PreciseNativeMember V K) (D : PacketData K)
    (hm : 0 < m) (slot : ComplexDerivativeSlot (n + k))
    (a : (P.appendRetained D hm slot).answers.Answer) : P.answers.Answer :=
  (show LongAnswer P.answers (P.size + 1) from a).inner

/-- Appending an actual retained derivative leaves a common seam rate of
all list members in force at the same angles. -/
theorem PreciseNativeMember.appendRetained_with_joinFloor (P : PreciseNativeMember V K)
    (D : PacketData K) (hm : 0 < m) (slot : ComplexDerivativeSlot (n + k))
    (a : (P.appendRetained D hm slot).answers.Answer) (angles : Fin m → ℝ)
    {rate : ℝ} (source join : Fin P.size → ℝ) (positive : ∀ e, 0 < source e)
    (floor : ∀ e, rate ≤ join e)
    (paid : P.answers.PreciseAt (P.retainedParentAnswer D hm slot a) angles source join) :
    ∃ source' join' : Fin (P.appendRetained D hm slot).size → ℝ,
      (∀ e, 0 < source' e) ∧ (∀ e, rate ≤ join' e) ∧
      (P.appendRetained D hm slot).answers.PreciseAt a angles source' join' := by
  let x := P.selected
  let Dz := P.dataAtMember D
  let dependent := retainedDependent_listItemsRead (P.atoms x).core Dz
  let operand := DerivativeRule.retainedOperandMap (slot := slot) dependent
  let rule := operand.rule (V := V) P.growth (P.shapes x)
  let factor := retainedDerivativeFactor (DerivativeRule.bands_positive (P.atoms x)) Dz slot
  let rates : rule.ReplyPrecision := fun R W source join => (factor (raisedDemand operand.map (P.growth x) R) (W ()) * source (), join ())
  have estimates : operand.EstimatesWithPrecision (fun R O source join source' join' =>
      factor R O * source ≤ source' ∧ join' = join) :=
    DerivativeRule.retainedOperandMap_with_precision (slot := slot) dependent
  have exactReply : rule.ReplyWithPrecision rates :=
    operand.rule_replyWithPrecision P.growth (P.shapes x) factor
      (fun R O => (retainedDerivativeFactor_positive _ Dz slot R O).le)
      (@estimates)
  let a' : LongAnswer P.answers (P.size + 1) := a
  let take e := rule.occurrencePrecision a'.inner rates (finSuccEquivLast e) (a'.items e) source join
  refine ⟨fun e => (take e).1, fun e => (take e).2, ?_, ?_,
    rule.preciseAt_extend P.answers finSuccEquivLast finSuccEquivLast.injective (precision := rates)
      (@exactReply) a' angles source join paid⟩
  · intro e
    rcases located : finSuccEquivLast e with _ | old
    · simp only [take, ListRule.occurrencePrecision, located]
      exact mul_pos (retainedDerivativeFactor_positive _ Dz slot _ _) (positive x)
    · simpa only [take, ListRule.occurrencePrecision, located] using positive old
  · intro e
    rcases located : finSuccEquivLast e with _ | old
    · simp only [take, ListRule.occurrencePrecision, located]
      exact floor x
    · simpa only [take, ListRule.occurrencePrecision, located] using floor old

/-- The root of the actual finite word reply is an answer of the original list. -/
def retainedNativeRootAnswer (hm : 0 < m) (D : PacketData C) (P : PreciseNativeMember V C) :
    ∀ w : List (ComplexDerivativeSlot (n + k)),
      (retainedPreciseNativeMember hm D P w).answers.Answer → P.answers.Answer
  | [], a => a
  | slot :: w, a =>
    let parent := retainedPreciseNativeMember hm D P w
    retainedNativeRootAnswer hm D P w (parent.retainedParentAnswer (retainedWordPacket hm C D w).2 hm slot a)

/-- One positive seam rate is read at the original answer before any
retained word. All derivatives continuing that answer retain it on the
same controlled families and selected occurrences. -/
theorem PreciseNativeMember.retainedWord_joinFloor (P : PreciseNativeMember V C) (D : PacketData C)
    (hm : 0 < m) (root : P.answers.Answer) (angles : Fin m → ℝ) (angles0 : ∀ j, 0 < angles j) :
    ∃ rate : ℝ, 0 < rate ∧
      ∀ (w : List (ComplexDerivativeSlot (n + k))) (a : (retainedPreciseNativeMember hm D P w).answers.Answer),
        retainedNativeRootAnswer hm D P w a = root →
        ∃ source join : Fin (retainedPreciseNativeMember hm D P w).size → ℝ,
          (∀ e, 0 < source e) ∧ (∀ e, rate ≤ join e) ∧
          (retainedPreciseNativeMember hm D P w).answers.PreciseAt a angles source join := by
  classical
  obtain ⟨source, join, both, precise⟩ := P.precision root angles angles0
  let I : Finset (Fin P.size) := Finset.univ
  have inhabited : I.Nonempty := ⟨P.selected, Finset.mem_univ _⟩
  let rate := I.inf' inhabited join
  have rate0 : 0 < rate := (Finset.lt_inf'_iff _).mpr (fun e _ => (both e).2)
  refine ⟨rate, rate0, ?_⟩
  intro w
  induction w with
  | nil =>
    intro a parent
    change a = root at parent
    subst a
    exact ⟨source, join, fun e => (both e).1, fun e => Finset.inf'_le _ (Finset.mem_univ e), precise⟩
  | cons slot w ih =>
    intro a parent
    let prev := retainedPreciseNativeMember hm D P w
    let data := (retainedWordPacket hm C D w).2
    let b := prev.retainedParentAnswer data hm slot a
    obtain ⟨source, join, positive, floor, paid⟩ := ih b parent
    exact prev.appendRetained_with_joinFloor data hm slot a angles source join positive floor paid

#print axioms PreciseNativeMember.appendRetained_with_joinFloor
#print axioms PreciseNativeMember.retainedWord_joinFloor

end Hilbert16.CleanRoom.JointGrowth
