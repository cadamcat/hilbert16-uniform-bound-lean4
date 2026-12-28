import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationInitialSelection
import Hilbert16.CleanRoom.Calculus.FormationLaterAsk
import Hilbert16.CleanRoom.Calculus.FormationLaterBounds
import Hilbert16.CleanRoom.Calculus.FormationLaterSelection
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
/-! # Selection of the earlier answer in a reserved formation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft (PreparedListAnswers)

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C} {Z : FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {g : PacketRequest m n k b → ℝ}
  {LaterAsk : PacketRequest m n k b → PacketRequest m n k b → Prop}

/-- The selected operand answer and the literal demands it pays for the
formed list. -/
structure FormationAnswer (S : PreparedListAnswers V Y G LaterAsk) (w : ℕ) where
  inner : S.Answer
  items : Fin w → PacketRequest m n k b

variable {S : PreparedListAnswers V Y G LaterAsk}
  (rule : ListRule V Y G Z g) (place : Fin w → Option (Fin v))

/-- The formed list uses the selected operand's working controls. -/
def FormationAnswer.working (A : FormationAnswer S w) : ListRequest m n k w b :=
  ⟨(S.working A.inner).controls, A.items⟩

/-- The selected formed occurrences have paid, fitted and controlled
items on their actual operand answer. -/
def FormationOn (A : FormationAnswer S w) (P : Set (Fin w)) : Prop :=
  S.On A.inner (rule.reads place P) ∧ ∀ e ∈ P,
    rule.PaidAt (S.working A.inner) (A.items e) (place e) ∧
      rule.FittedAt (S.working A.inner) (S.On A.inner) (S.cuts A.inner) (place e) (A.items e) ∧
      rule.ControlledAt (S.working A.inner) (place e) (A.items e)

/-- The exact initial selector of the formed list, over the retained
operand answer. Source: `04-calculus.tex:34–77,223–241,291–313`. -/
theorem formationInitial (R : PacketRequest m n k b) :
    ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ Rw : PacketRequest m n k b, R.SameItems Rw →
        ∃ room : Set (ComplexSpace n), IsOpen room ∧ Hilbert16.Blueprint.complexify b ∈ room ∧ ∃ bound : ℕ,
          ∃ W₀ : PacketRequest m n k b,
            ∀ R', Rw.SameBeforeCeiling R' → (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) →
              ∃ (A : FormationAnswer S w) (W : PacketRequest m n k b), rule.FormationOn place A univ ∧
                (∀ e, A.working.member e = W) ∧ LaterRequestExtension R' W ∧ W.retainedJoins = R'.retainedJoins ∧
                room ⊆ W.ordinary.larger ∧ W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ W₀.SameBeforeCeiling W := by
  obtain ⟨ceiling, positive, serveAll⟩ := rule.initialFromOperands S.working S.On S.cuts S.initial R
  refine ⟨ceiling, positive, fun Rw alikeW => ?_⟩
  obtain ⟨room, opened, center, bound, W₀, serve⟩ := serveAll Rw alikeW
  refine ⟨room, opened, center, bound, W₀, fun R' alike below => ?_⟩
  obtain ⟨a, items, on, own, later, joins, wide, jet, taylor⟩ := serve R' alike below
  exact ⟨⟨a, fun _ => items⟩, _, ⟨S.on_subset _ _ _ (subset_univ _) on, fun e _ => own (place e)⟩,
    fun _ => rfl, later, joins, wide, jet, taylor⟩

/-- The ordinary room chosen for the actual later pullback. -/
def formationLaterRoom (injective : Function.Injective place)
    {A : FormationAnswer S w} {P : Set (Fin w)} {R : ListRequest m n k w b}
    (active : P.Nonempty) (on : rule.FormationOn place A P)
    (extension : ∀ e ∈ P, LaterRequestExtension (A.working.member e) (R.member e)) :
    {room : OrdinaryRoom n b // rule.FitsLaterOperandRoom place (S.working A.inner) A.items P R room} :=
  let fit := rule.exists_laterOperandRoom place injective S.working S.On S.cuts A.inner A.items P R active
    (fun e he => (on.2 e he).1) (fun e he => (on.2 e he).2.1) extension
  ⟨fit.choose, fit.choose_spec⟩

/-- Select the actual later answer using authorization at the operand
request in the room selected for this edge. Source:
`03-separation.tex:91–112,1211–1254`; `04-calculus.tex:34–77,223–241,291–313,409–429`. -/
theorem formationLater (injective : Function.Injective place)
    {A : FormationAnswer S w} {P : Set (Fin w)} {R : ListRequest m n k w b}
    (active : P.Nonempty) (on : rule.FormationOn place A P)
    (extension : ∀ e ∈ P, LaterRequestExtension (A.working.member e) (R.member e))
    (pulls : rule.PreservesLaterAsk LaterAsk place (S.working A.inner) A.items P R
      (rule.formationLaterRoom place injective active on extension).val)
    (allowed : ∀ e ∈ P, LaterAsk (A.working.member e) (R.member e)) :
    ∃ B : FormationAnswer S w, rule.FormationOn place B P ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) (B.working.member e) ∧
        LaterRequestExtension (A.working.member e) (B.working.member e)) ∧
      B.working.controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits (extendedList Y Z (place e)).core
          ((A.working.member e).withRoom R.controls.ordinary) (R.member e)) →
        R.controls.ordinary.larger ⊆ B.working.controls.ordinary.larger ∧ ∀ e ∈ P,
          OrdinaryRoomFits (extendedList Y Z (place e)).core
            ((A.working.member e).withRoom R.controls.ordinary) (B.working.member e)) := by
  let fitting := rule.formationLaterRoom place injective active on extension
  obtain ⟨e, he⟩ := active
  have operands : (rule.reads place P).Nonempty := ⟨_, mem_reads (rule := rule) he rfl rule.top⟩
  obtain ⟨inner, items, on', own, paid, joins, room, -⟩ := rule.laterFromOperandsAt place S.working S.On
    S.on_subset S.cuts (fun a x h => (S.fits a x h).1) A.inner A.items P R ⟨e, he⟩
    (fun e he => (on.2 e he).1) (fun e he => (on.2 e he).2.1) (fun e he => (on.2 e he).2.2)
    extension fitting.val fitting.property (fun _ => True) (fun advance => by
      obtain ⟨a, reads, paid, joins, fits⟩ :=
        S.later A.inner (rule.reads place P) _ operands on.1 advance (pulls allowed)
      exact ⟨a, reads, paid, joins, fits, trivial⟩)
  exact ⟨⟨inner, items⟩, ⟨on', own⟩, paid, joins, room⟩

/-- At a joinless parent the selected items admit an order bound for the
entire pullback, using the operand's joinless bounded selector. Source:
`03-separation.tex:91–112,191–205`; `04-calculus.tex:34–77,223–241`. -/
theorem formationLaterBounded (injective : Function.Injective place)
    {A : FormationAnswer S w} {P : Set (Fin w)} (active : P.Nonempty) (on : rule.FormationOn place A P)
    (joinless : A.working.controls.retainedJoins = ∅) (R₀ : ListRequest m n k w b) (T : ℕ) :
    ∃ bound : ℕ, ∀ R : ListRequest m n k w b, R.controls.retainedJoins = R₀.controls.retainedJoins →
      (∀ e ∈ P, R.items e = R₀.items e) → R.controls.jetOrder ≤ T → R.controls.taylorOrder ≤ T →
      (∀ e ∈ P, LaterRequestExtension (A.working.member e) (R.member e)) →
      ∃ B : FormationAnswer S w, rule.FormationOn place B P ∧
        (∀ e ∈ P, PaysFiniteRequest (R.member e) (B.working.member e) ∧
          LaterRequestExtension (A.working.member e) (B.working.member e)) ∧
        B.working.controls.retainedJoins = R.controls.retainedJoins ∧
        ((∀ e ∈ P, OrdinaryRoomFits (extendedList Y Z (place e)).core
            ((A.working.member e).withRoom R.controls.ordinary) (R.member e)) →
          R.controls.ordinary.larger ⊆ B.working.controls.ordinary.larger ∧ ∀ e ∈ P,
            OrdinaryRoomFits (extendedList Y Z (place e)).core
              ((A.working.member e).withRoom R.controls.ordinary) (B.working.member e)) ∧
        B.working.controls.jetOrder ≤ bound ∧ B.working.controls.taylorOrder ≤ bound := by
  obtain ⟨e, he⟩ := active
  have operands : (rule.reads place P).Nonempty := ⟨_, mem_reads (rule := rule) he rfl rule.top⟩
  let asks₀ := rule.laterOperandRequest place (S.working A.inner) P R₀ R₀.controls.ordinary
  obtain ⟨bound, serve⟩ := S.later_bounded A.inner (rule.reads place P) operands on.1 joinless asks₀ (T + w * T)
  refine ⟨bound, fun R joins items jet taylor advance => ?_⟩
  let fitting := rule.formationLaterRoom place injective ⟨e, he⟩ on advance
  let asks := rule.laterOperandRequest place (S.working A.inner) P R fitting.val
  have pulledJoins : asks.controls.retainedJoins = asks₀.controls.retainedJoins := joins
  have pulledItems (x : Fin v) : asks.items x = asks₀.items x :=
    rule.laterOperandRequest_items_eq place (S.working A.inner) P R R₀ fitting.val R₀.controls.ordinary joins items x
  have pulledOrders := rule.laterOperandRequest_orders place (S.working A.inner) P R fitting.val jet taylor
  obtain ⟨inner, next, on', own, paid, held, room, jet', taylor'⟩ := rule.laterFromOperandsAt place S.working S.On
    S.on_subset S.cuts (fun a x h => (S.fits a x h).1) A.inner A.items P R ⟨e, he⟩
    (fun e he => (on.2 e he).1) (fun e he => (on.2 e he).2.1) (fun e he => (on.2 e he).2.2)
    advance fitting.val fitting.property
    (fun a => (S.working a).controls.jetOrder ≤ bound ∧ (S.working a).controls.taylorOrder ≤ bound)
    (serve asks pulledJoins (fun x _ => pulledItems x) pulledOrders.1 pulledOrders.2)
  exact ⟨⟨inner, next⟩, ⟨on', own⟩, paid, held, room, jet', taylor'⟩

#print axioms formationInitial
#print axioms formationLater
#print axioms formationLaterBounded

end Hilbert16.CleanRoom.JointGrowth.ListRule
