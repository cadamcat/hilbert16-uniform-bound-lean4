import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.CleanRoom.Calculus.PreparedFittedInitial
import Hilbert16.CleanRoom.Calculus.SelectedFittedLaterRoom
/-! # The later selector of a prepared fitted solve -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : PreparedListAnswers (V.restrict frameCut) old g)
  (services : PreparedListAnswerData (V.restrict frameCut) old g) {G : LiftedImplicitGraph S R B}
  {C' : PacketCore G.Lift F n b} (X : SolvedMembers G old C') (V' : ServedChart C')
  (g' : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v)

local notation "lists" => solvedLists (X.withOperandRoot true) kept
local notation "Answer" => SelectedNativeFittedAnswer law X V' g' kept

/-- Settle the later reply of the actual selected old answer. The kept
and shrunk-room cases use the same reserve, member cuts and old answer.
Source: `03-separation.tex:91–112`; `04-calculus.tex:42–77,223–241`. -/
theorem settle_nativeFittedLaterTrialRoomWithReceipt
    (marginOf : ∀ {near}, ScheduledFittedAnswer services X V' g' kept near → ℝ)
    {near U : Set (ComplexSpace n)}
    {oldAnswer : services.Answer} {side reserve : ℝ} {jets : ℕ} {c : PacketRequest m n k b}
    (items : Fin v → PacketRequest m n k b) (part : Set (Fin v))
    (receipt : ScheduledFittedAnswer services X V' g' kept near → Prop)
    (serve : ∀ c : PacketRequest m n k b, FollowsControls G near (services.working oldAnswer).controls side jets c →
      c.backstep + 13 ≤ (services.working oldAnswer).controls.backstep →
      (∀ e ∈ part, ClosedItems ((X.withOperandRoot true).atom lists e).core (items e)) →
      (∀ e ∈ part, ∀ t : Space n, Blueprint.complexify t ∈ c.ordinary.larger → t ∈ ((X.withOperandRoot true).atom lists e).core.ordinaryDomain) →
      (∀ e ∈ part, OrdinaryRoomFits ((X.withOperandRoot true).atom lists e).core (PacketRequest.empty c.ordinary)
        { c.withItems (items e) with ordinaryDomainRequirements := [] }) →
      (∀ e ∈ part, RoomInRequirements (c.withItems (items e))) → services.On oldAnswer univ →
      (services.working oldAnswer).controls.retainedJoins = c.retainedJoins →
      (∀ x I, kept.Asked items part x I → I.In ((services.working oldAnswer).items x)) →
      ∃ a : ScheduledFittedAnswer services X V' g' kept near,
        a.old = oldAnswer ∧ a.working = ⟨c, items⟩ ∧ a.part = part ∧ marginOf a = reserve ∧ receipt a)
    (follows : FollowsControls G U (services.working oldAnswer).controls side jets c)
    (clock : c.backstep + 13 ≤ (services.working oldAnswer).controls.backstep)
    {keep : Prop} (opened : IsOpen near) (germ : Blueprint.complexify b ∈ near)
    (coverage : keep → closure c.ordinary.larger ⊆ near)
    (closed : ∀ e ∈ part, ClosedItems ((X.withOperandRoot true).atom lists e).core (items e))
    (ordinary : ∀ e ∈ part, ∀ t : Space n, Blueprint.complexify t ∈ c.ordinary.larger →
      t ∈ ((X.withOperandRoot true).atom lists e).core.ordinaryDomain)
    (fits : ∀ e ∈ part, OrdinaryRoomFits ((X.withOperandRoot true).atom lists e).core (PacketRequest.empty c.ordinary)
      { c.withItems (items e) with ordinaryDomainRequirements := [] })
    (roomIn : ∀ e ∈ part, RoomInRequirements (c.withItems (items e))) (on : services.On oldAnswer univ)
    (joins : (services.working oldAnswer).controls.retainedJoins = c.retainedJoins)
    (asked : ∀ x I, kept.Asked items part x I → I.In ((services.working oldAnswer).items x)) :
    ∃ (next : ScheduledFittedAnswer services X V' g' kept near) (room : OrdinaryRoom n b),
      next.old = oldAnswer ∧ next.working = ⟨c.withRoom room, items⟩ ∧ next.part = part ∧ marginOf next = reserve ∧
      room.smaller ⊆ c.ordinary.smaller ∧ room.larger ⊆ c.ordinary.larger ∧ (keep → room = c.ordinary) ∧ receipt next := by
  obtain ⟨room, smaller, larger, keepRoom, followsRoom⟩ :=
    exists_fittedLaterTrialRoom follows opened germ coverage
  let c' := c.withRoom room
  have fitRoom (e : Fin v) (he : e ∈ part) :
      OrdinaryRoomFits ((X.withOperandRoot true).atom lists e).core (PacketRequest.empty c'.ordinary)
        { c'.withItems (items e) with ordinaryDomainRequirements := [] } := by
    refine ⟨fun sign α ht new => (closure_mono larger).trans ((fits e he).1 sign α ht new), ?_,
      fun U new => (closure_mono larger).trans ((fits e he).2.2 U new)⟩
    intro U mem
    exact (List.not_mem_nil mem).elim
  have named (e : Fin v) (he : e ∈ part) : RoomInRequirements (c'.withItems (items e)) :=
    fun U mem atGerm => (closure_mono larger).trans (roomIn e he U mem atGerm)
  obtain ⟨next, sameOld, working, samePart, sameReserve, keptReceipt⟩ :=
    serve c' followsRoom clock closed (fun e he t ht => ordinary e he t (larger ht)) fitRoom named on joins asked
  exact ⟨next, room, sameOld, working, samePart, sameReserve, smaller, larger, keepRoom, keptReceipt⟩

end Hilbert16.CleanRoom.Series
