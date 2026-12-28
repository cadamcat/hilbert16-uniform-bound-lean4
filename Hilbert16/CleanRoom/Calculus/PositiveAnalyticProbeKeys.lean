import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.AngularListPrecision
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedAppend
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawListRule
/-! # Coverage by finitely many analytic operand probe keys -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ e, ZeroCoefficientData (T.core e)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {G : Fin v → PacketRequest m n k b → ℝ}
  (c₀ : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)
  (free : rm.free = C.freeDomain)

/-- Each analytic occurrence reads the finite probe keys of its operands.
The keys cover the held joins, derivative words and cleanup cuts of the
actual working request. -/
abbrev AnalyticProbeKeysFit {Key : Type} (keys : Finset (Fin s × Key))
    (nominal : Fin s × Key → PacketRequest m n k b) (O Q : PacketRequest m n k b) : Prop :=
  ∃ key : Fin s → Key,
    (∀ e, (e, key e) ∈ keys) ∧
    (∀ e, (nominal (e, key e)).retainedJoins = O.retainedJoins) ∧
    (∀ e, (memberDemand H O Q).derivatives ⊆ (nominal (e, key e)).derivatives) ∧
    ∀ e t, t ∈ (memberDemand H O Q).transitions → t ∈ (nominal (e, key e)).transitions

/-- The same reserved keys cover another working request at the same
held joins and with the same output items and derivative words.
Source: `03-separation.tex:91–147` and `04-calculus.tex:34–77,245–313`. -/
theorem AnalyticProbeKeysFit.of_sameListItems {Key : Type} {keys : Finset (Fin s × Key)}
    {nominal : Fin s × Key → PacketRequest m n k b} {O O' Q Q' : PacketRequest m n k b}
    (covered : AnalyticProbeKeysFit H keys nominal O Q) (joins : O'.retainedJoins = O.retainedJoins)
    (items : Q.SameListItems Q') (words : Q'.derivatives = Q.derivatives) :
    AnalyticProbeKeysFit H keys nominal O' Q' := by
  obtain ⟨key, reserved, nominalJoins, nominalWords, nominalCuts⟩ := covered
  obtain ⟨same, demandWords⟩ := memberDemand_listItems H joins items words
  refine ⟨key, reserved, fun e => (nominalJoins e).trans joins.symm, ?_, ?_⟩
  · intro e word present
    rw [demandWords] at present
    exact nominalWords e present
  · intro e t present
    rw [same.transitions] at present
    exact nominalCuts e t present

/-- The initial keys can be reserved using the asked room before the
fitted room is chosen. The initial analytic items have the same words
and cuts at that fitted room. -/
theorem AnalyticProbeKeysFit.initial {Key : Type} {keys : Finset (Fin s × Key)}
    {nominal : Fin s × Key → PacketRequest m n k b} {R O : PacketRequest m n k b}
    (covered : AnalyticProbeKeysFit H keys nominal R (analyticInitialItems (Y := Y) H rm R R.ordinary))
    (joins : O.retainedJoins = R.retainedJoins) (room : OrdinaryRoom n b) :
    AnalyticProbeKeysFit H keys nominal O (analyticInitialItems (Y := Y) H rm R room) :=
  covered.of_sameListItems H joins ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl

/-- A later analytic occurrence can use the keys of its baseline ask
when the actual ask keeps its items and selected joins. -/
theorem AnalyticProbeKeysFit.later {Key : Type} {keys : Finset (Fin s × Key)}
    {nominal : Fin s × Key → PacketRequest m n k b} {w : ℕ} {R₀ R : ListRequest m n k w b}
    {O : PacketRequest m n k b} (e : Fin w)
    (covered : AnalyticProbeKeysFit H keys nominal R₀.controls ((analyticClosure H rm).next (R₀.member e)))
    (joins : R.controls.retainedJoins = R₀.controls.retainedJoins)
    (workingJoins : O.retainedJoins = R.controls.retainedJoins) (items : R.items e = R₀.items e) :
    AnalyticProbeKeysFit H keys nominal O ((analyticClosure H rm).next (R.member e)) := by
  have same : (R₀.member e).SameListItems (R.member e) := by
    rw [ListRequest.member, ListRequest.member, items]
    exact PacketRequest.withItems_sameListItems joins
  have words : (R.member e).derivatives = (R₀.member e).derivatives := by
    change (R.items e).derivatives = (R₀.items e).derivatives
    rw [items]
  have nextWords : ((analyticClosure H rm).next (R.member e)).derivatives =
      ((analyticClosure H rm).next (R₀.member e)).derivatives :=
    Finset.Subset.antisymm ((analyticClosure H rm).next_words words.subset)
      ((analyticClosure H rm).next_words words.symm.subset)
  exact covered.of_sameListItems H (workingJoins.trans joins) ((analyticClosure H rm).next_listItems same) nextWords

#print axioms AnalyticProbeKeysFit.of_sameListItems
#print axioms AnalyticProbeKeysFit.initial
#print axioms AnalyticProbeKeysFit.later

end Hilbert16.CleanRoom.PositiveAnalytic
