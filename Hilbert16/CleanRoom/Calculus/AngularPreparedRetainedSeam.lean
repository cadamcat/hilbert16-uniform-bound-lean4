import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularLabelCharges
import Hilbert16.CleanRoom.Calculus.AngularListPrecision
import Hilbert16.CleanRoom.Calculus.AngularOperandPrecisionTransport
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargedExtension
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargedList
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargedRule
import Hilbert16.CleanRoom.Calculus.AngularRetainedListReserve
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Calculus.OperandRulePrecision
import Hilbert16.CleanRoom.Calculus.PreparedListExtension
import Hilbert16.CleanRoom.Calculus.RetainedDependentListItems
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsListItems
import Hilbert16.CleanRoom.Calculus.SelectedSharedPreparedList
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedListRule
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
import Hilbert16.Retest.FormalArray
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The seam precision of prepared retained derivatives

Differentiating a selected member preserves the precision of its seam on
the actual prepared reply. The earlier occurrences keep their physical
source bounds. Source: 03-separation.tex:142–147,174–205;
04-calculus.tex:407–429,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.OwningSymbols
  Hilbert16.PacketCalculus Hilbert16.RetestCompatibility.DerivativePassive
open ReserveDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart C}
  {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
  {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}

/-- The prepared rule at reserve zero reads the same seam receipt as
the underlying rule. Its old physical charges are available unchanged. -/
theorem ListRule.ReplyWithPrecision.to_preparedReplyAtJoin
    {rule : ListRule V Y G Z g} {precision : rule.ReplyPrecision}
    (reply : rule.ReplyWithPrecision precision)
    (oldCharge : ∀ e, PacketAtom (Y e).core → ℝ) (oldJoin : Fin v → ℝ)
    {join : ℝ} (kept : ∀ R (W : rule.Slot → PacketRequest m n k b), join ≤
      (precision R W (fun _ => 0) (oldJoin ∘ rule.operand)).2) :
    (listRule_zero rule).ReplyAtCharges oldCharge oldJoin (fun _ => 0) join := by
  intro u W ι S reference angular carried
  dsimp only
  intro side angles E
  let fit := refines_replyReference W.controls (reserve := 0) le_rfl
  let A := reference.weaken fit rfl
  obtain ⟨src, lifts, read⟩ := reply A
    (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular)
    (CarriedFamily.weaken carried fit (fun _ => rfl)) S side angles E
  refine ⟨src, lifts, ?_⟩
  intro L B place same rates sameLift liftE growth growths keptGrowth paid agree truncates domains _ joins
  obtain ⟨cut, M, far, rate, names, mark, agreement, truncation, backgrounds⟩ :=
    read L B place same rates sameLift liftE growth growths keptGrowth paid agree truncates domains
      (fun _ => 0) (oldJoin ∘ rule.operand) (fun o => ⟨(B.bounds (place o)).sourcePrecision_positive.le, joins o⟩)
  refine ⟨cut, M, far, fun q => mul_nonneg q.term.precision_positive.le q.term.costLower_positive.le,
    (kept _ _).trans rate.2, names, mark, agreement, truncation, ?_⟩
  cases h : rule.backgrounds <;> simpa only [listRule_zero, h] using backgrounds

namespace SelectedPreparedMember

/-- The selected derivative answer records its actual earlier answer. -/
def retainedParentAnswer (P : SelectedPreparedMember V K) (D : PacketData K)
    (hm : 0 < m) (slot : ComplexDerivativeSlot (n + k))
    (a : (P.appendRetained D hm slot).answers.Answer) : P.answers.Answer :=
  (show PreparedLongAnswer P.answers (P.size + 1) from a).inner

/-- Appending the actual prepared derivative preserves a common seam rate. -/
theorem appendRetained_with_chargedSeam (P : SelectedPreparedMember V K) (D : PacketData K)
    (hm : 0 < m) (slot : ComplexDerivativeSlot (n + k))
    (a : (P.appendRetained D hm slot).answers.Answer)
    (angles : Fin m → ℝ) (rate : ℝ)
    (charge : ∀ e, PacketAtom (P.atoms e).core → ℝ)
    (base : P.answers.PreciseAtWithCharges (P.retainedParentAnswer D hm slot a)
      angles (fun _ => 0) (fun _ => rate) charge) :
    ∃ charge' : ∀ e, PacketAtom ((P.appendRetained D hm slot).atoms e).core → ℝ,
      (P.appendRetained D hm slot).answers.PreciseAtWithCharges a angles (fun _ => 0) (fun _ => rate) charge' := by
  let x := P.selected
  let data := P.dataAtMember D
  let dependent := retainedDependent_listItemsRead (P.atoms x).core data
  let operand := DerivativeRule.retainedOperandMap (slot := slot) dependent
  let rule := operand.rule (V := V) P.growth (P.shapes x)
  let precision : rule.ReplyPrecision := fun _ _ source join => (0 * source (), join ())
  have estimates : operand.EstimatesWithPrecision (fun _ _ source join source' join' =>
      0 * source ≤ source' ∧ join' = join) :=
    DerivativeRule.retainedOperandMap_with_reserve (slot := slot) dependent le_rfl zero_lt_one
  have reply : rule.ReplyWithPrecision precision :=
    operand.rule_replyWithPrecision (V := V) P.growth (P.shapes x) (fun _ _ => 0) (fun _ _ => le_rfl) (@estimates)
  have production : (listRule_zero rule).ReplyAtCharges charge (fun _ => rate) (fun _ => 0) rate :=
    reply.to_preparedReplyAtJoin charge (fun _ => rate) (fun _ _ => le_rfl)
  let a' : PreparedLongAnswer P.answers (P.size + 1) := a
  have base' : P.answers.PreciseAtWithCharges a'.inner angles (fun _ => 0) (fun _ => rate) charge := @base
  have asRead := @ListRule.extendPrepared_preciseAtWithCharges _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rule P.answers finSuccEquivLast finSuccEquivLast.injective a' angles charge (fun _ => rate)
    (fun _ => 0) rate production (@base')
  have sameJoin :
      (fun e => PreparedListRule.occurrenceJoin (fun _ : Fin P.size => rate) rate (finSuccEquivLast e)) =
        fun _ : Fin (P.size + 1) => rate := by
    funext e
    cases finSuccEquivLast e <;> rfl
  rw [sameJoin] at asRead
  let newCharge : ∀ e, PacketAtom ((P.appendRetained D hm slot).atoms e).core → ℝ :=
    fun e => PreparedListRule.occurrenceCharge charge (fun _ => 0) (finSuccEquivLast e)
  exact ⟨newCharge, @asRead⟩

end SelectedPreparedMember

/-- The actual prepared list of each retained word on the original frame. -/
def retainedPreparedMember {Frame : PacketCore Tag F n b} {V : ServedChart Frame}
    (hm : 0 < m) (D : PacketData C) (root : SelectedPreparedMember V C) :
    ∀ word : List (ComplexDerivativeSlot (n + k)), SelectedPreparedMember V (retainedWordPacket hm C D word).1
  | [] => root
  | slot :: word =>
    (retainedPreparedMember hm D root word).appendRetained (retainedWordPacket hm C D word).2 hm slot

/-- The root answer stored by the selected prepared word. -/
def retainedPreparedRootAnswer (hm : 0 < m) (D : PacketData C) (P : SelectedPreparedMember V C) :
    ∀ w : List (ComplexDerivativeSlot (n + k)),
      (retainedPreparedMember hm D P w).answers.Answer → P.answers.Answer
  | [], a => a
  | slot :: w, a =>
    let parent := retainedPreparedMember hm D P w
    retainedPreparedRootAnswer hm D P w
      (parent.retainedParentAnswer (retainedWordPacket hm C D w).2 hm slot a)

/-- The seam of the original prepared answer works for every retained word
which continues it at the same angles. -/
theorem SelectedPreparedMember.retainedWord_preserves_seam (P : SelectedPreparedMember V C)
    (D : PacketData C) (hm : 0 < m) (root : P.answers.Answer) (angles : Fin m → ℝ) (rate : ℝ)
    (baseCharge : ∀ e, PacketAtom (P.atoms e).core → ℝ)
    (base : P.answers.PreciseAtWithCharges root angles (fun _ => 0) (fun _ => rate) baseCharge) :
    ∀ w (a : (retainedPreparedMember hm D P w).answers.Answer), retainedPreparedRootAnswer hm D P w a = root →
      ∃ charge : ∀ e, PacketAtom ((retainedPreparedMember hm D P w).atoms e).core → ℝ,
        (retainedPreparedMember hm D P w).answers.PreciseAtWithCharges a angles (fun _ => 0) (fun _ => rate) charge := by
  intro w
  induction w with
  | nil =>
    intro a same
    change a = root at same
    subst a
    exact ⟨baseCharge, base⟩
  | cons slot w ih =>
    intro a same
    let P' := retainedPreparedMember hm D P w
    let D' := (retainedWordPacket hm C D w).2
    let a' := P'.retainedParentAnswer D' hm slot a
    obtain ⟨charge, paid⟩ := ih a' same
    exact P'.appendRetained_with_chargedSeam D' hm slot a angles rate charge paid

#print axioms SelectedPreparedMember.appendRetained_with_chargedSeam
#print axioms SelectedPreparedMember.retainedWord_preserves_seam

end Hilbert16.CleanRoom.JointGrowth
