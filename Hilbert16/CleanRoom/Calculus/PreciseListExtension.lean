import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularListPrecision
import Hilbert16.CleanRoom.Calculus.AngularOperandPrecisionTransport
import Hilbert16.CleanRoom.Calculus.AngularRetainedDerivativeRule
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Calculus.OperandRulePrecision
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePrecision
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsListItems
import Hilbert16.CleanRoom.Calculus.SelectedAnswerPrecision
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.RequestRooms.AngularRooms
/-! # Precision of the longer list at its actual answers

The rates are read at the working request of the old answer and at the
items of the longer list, with the angles fixed before its family.
Source: `03-separation.tex:91–112,174–205`; `04-calculus.tex:223–241,356–402`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.RateFamilyPreparation

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C} {Z : FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {g : PacketRequest m n k b → ℝ}

/-- The extension reads the precision of the original answer at the same angles. -/
theorem ListRule.preciseAt_extend (rule : ListRule V Y G Z g) (S : ListAnswers V Y G)
    (place : Fin w → Option (Fin v)) (injective : Function.Injective place)
    {precision : rule.ReplyPrecision} (reply : rule.ReplyWithPrecision precision)
    (a : LongAnswer S w) (angles : Fin m → ℝ) (source join : Fin v → ℝ)
    (old : S.PreciseAt a.inner angles source join) :
    (rule.extend S place injective).PreciseAt a angles
      (fun e => (rule.occurrencePrecision a.inner precision (place e) (a.items e) source join).1)
      (fun e => (rule.occurrencePrecision a.inner precision (place e) (a.items e) source join).2) := by
  intro u index on ι T angular carried fixed seed lifts δ hδ
  have single (e : Fin (u + 1)) := on.2 (index e) (mem_range_self e)
  obtain ⟨threshold, rates, regular⟩ :=
    rateGapOrdinaryGrowth_of_first_vertical T (firstVerticalComparison_of_derivativeTaylor T)
  let A := rateGapInput T threshold rates regular
  have oldReply : S.ReplyWithPrecisionOn a.inner A source join := by
    intro t selected serves chosen align tolerance positive
    exact old selected serves ι A angular ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
      fixed chosen align tolerance positive
  exact (rule.extendedReply_of_rates_with_precision S (precision := precision) (@reply) source join a.inner
    (fun e => place (index e)) (fun e => a.items (index e)) (fun e => (single e).1) (fun e => (single e).2.2)
    (S.on_subset _ _ _ (ListRule.reads_index index) on.1) A angular
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩ (rateGapInput_rates T rates regular)
    oldReply seed lifts _ (fun e => rule.cuts_chosen S a.inner (a.items (index e)) (place (index e)) _ _ _) δ hδ).of_rates

/-- The actual new member has a positive share of the old member's source rate. -/
theorem OperandMap.precise_rule_extend {x : Fin v} (f : OperandMap (Y x) Z) (S : ListAnswers V Y G)
    (shape : ∀ Q Q', Q.SameGrowthShape Q' → G x Q = G x Q')
    (factor : PacketRequest m n k b → PacketRequest m n k b → ℝ)
    (factorPositive : ∀ R O, 0 < factor R O)
    (estimates : f.EstimatesWithPrecision (fun R O source join source' join' =>
      factor R O * source ≤ source' ∧ join' = join))
    (old : ∀ (a : S.Answer) (angles : Fin m → ℝ), (∀ j, 0 < angles j) →
      ∃ source join : Fin v → ℝ, (∀ e, 0 < source e ∧ 0 < join e) ∧ S.PreciseAt a angles source join)
    (place : Fin w → Option (Fin v)) (injective : Function.Injective place) (a : LongAnswer S w)
    (angles : Fin m → ℝ) (positive : ∀ j, 0 < angles j) :
    ∃ source join : Fin w → ℝ, (∀ e, 0 < source e ∧ 0 < join e) ∧
      ((f.rule (V := V) G shape).extend S place injective).PreciseAt a angles source join := by
  let rule := f.rule (V := V) G shape
  let precision : rule.ReplyPrecision := fun R working source join =>
    (factor (raisedDemand f.map (G x) R) (working ()) * source (), join ())
  have reply : rule.ReplyWithPrecision precision :=
    f.rule_replyWithPrecision G shape factor (fun R O => (factorPositive R O).le) (@estimates)
  obtain ⟨source, join, both, precise⟩ := old a.inner angles positive
  let advance (e : Fin w) := rule.occurrencePrecision a.inner precision (place e) (a.items e) source join
  refine ⟨fun e => (advance e).1, fun e => (advance e).2, ?_,
    rule.preciseAt_extend S place injective (precision := precision) (@reply) a angles source join precise⟩
  intro e
  rcases located : place e with _ | y
  · simp only [advance, ListRule.occurrencePrecision, located]
    exact ⟨mul_pos (factorPositive _ _) (both x).1, (both x).2⟩
  · simpa only [advance, ListRule.occurrencePrecision, located] using both y

/-- The precise extension obtained by adjoining the actual retained derivative. -/
theorem DerivativeRule.precise_retained_extend {x : Fin v} (D : PacketData (Y x).core)
    (slot : ComplexDerivativeSlot (n + k))
    (dependent : Hilbert16.RetestCompatibility.DerivativePassive.DependentListItemsRead (Y x).core D)
    (S : ListAnswers V Y G)
    (shape : ∀ Q Q', Q.SameGrowthShape Q' → G x Q = G x Q')
    (old : ∀ (a : S.Answer) (angles : Fin m → ℝ), (∀ j, 0 < angles j) →
      ∃ source join : Fin v → ℝ, (∀ e, 0 < source e ∧ 0 < join e) ∧ S.PreciseAt a angles source join)
    (a : LongAnswer S (v + 1)) (angles : Fin m → ℝ) (positive : ∀ j, 0 < angles j) :
    let rule := (DerivativeRule.retainedOperandMap (slot := slot) dependent).rule (V := V) G shape
    ∃ source join : Fin (v + 1) → ℝ, (∀ e, 0 < source e ∧ 0 < join e) ∧
      (rule.extend S finSuccEquivLast finSuccEquivLast.injective).PreciseAt a angles source join := by
  let operand := DerivativeRule.retainedOperandMap (slot := slot) dependent
  let factor := retainedDerivativeFactor (DerivativeRule.bands_positive (Y x)) D slot
  have estimates : operand.EstimatesWithPrecision (fun R O source join source' join' =>
      factor R O * source ≤ source' ∧ join' = join) :=
    DerivativeRule.retainedOperandMap_with_precision (slot := slot) dependent
  exact operand.precise_rule_extend S shape factor
    (retainedDerivativeFactor_positive (DerivativeRule.bands_positive (Y x)) D slot) (@estimates)
    old finSuccEquivLast finSuccEquivLast.injective a angles positive

#print axioms ListRule.preciseAt_extend
#print axioms DerivativeRule.precise_retained_extend

end Hilbert16.CleanRoom.JointGrowth
