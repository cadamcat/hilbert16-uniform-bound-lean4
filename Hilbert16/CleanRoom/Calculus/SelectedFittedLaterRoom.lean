import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedReservedAnswer
import Hilbert16.CleanRoom.Calculus.SolvedReservedPlanning
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.Retest.FormalArray
/-! # Fitting the later solved request in its selected trial room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

/-- Fit a selected later reply into its trial neighbourhood at its chosen
working controls. When the reserved neighbourhood covers the caller's fitted
room, the construction keeps the caller's room.
Source: `03-separation.tex:91–112`; `04-calculus.tex:42–77`. -/
theorem exists_fittedLaterTrialRoom {U near : Set (ComplexSpace n)} {keep : Prop}
    {O : PacketRequest m (n + q) k (Fin.append b u)} {side : ℝ} {jets : ℕ} {c : PacketRequest m n k b}
    (fit : FollowsControls G U O side jets c) (opened : IsOpen near) (germ : Blueprint.complexify b ∈ near)
    (coverage : keep → closure c.ordinary.larger ⊆ near) :
    ∃ small : OrdinaryRoom n b, small.smaller ⊆ c.ordinary.smaller ∧ small.larger ⊆ c.ordinary.larger ∧
      (keep → small = c.ordinary) ∧ FollowsControls G near O side jets (c.withRoom small) := by
  classical
  by_cases kept : keep
  · exact ⟨c.ordinary, subset_rfl, subset_rfl, fun _ => rfl, { fit with close := coverage kept }⟩
  · obtain ⟨small, inner, outer, closed, _⟩ :=
      exists_room_within ([] : List (PacketCore Tag F n b)) c c.ordinary opened germ
    obtain ⟨r, positive, ball, room⟩ := fit.room
    exact ⟨small, inner, outer, fun h => (kept h).elim, { fit with
      close := closed
      room := ⟨r, positive, ball, fun t ht => room t (closure_mono outer ht)⟩ }⟩

variable
  {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} {D : ListAnswers (V.restrict frameCut) old g}
  {C' : PacketCore G.Lift F n b} {X : SolvedMembers G old C'} {central : Bool}
  {near U : Set (ComplexSpace n)} {kept : KeptItems m v}

/-- Finite successor planning can use a larger neighbourhood. The original
fitted answer continues to supply the actual reply at its own room. -/
def RootSolvedAnswerPlan.expandNeighbourhood (a : RootSolvedAnswerPlan D X central near kept)
    (sub : near ⊆ U) : RootSolvedAnswerPlan D X central U kept :=
  { a with follows := { a.follows with close := a.follows.close.trans sub } }

/-- Settle the later reply of the actual selected old answer. The kept
and shrunk-room cases use the same reserve, member cuts and old answer.
Source: `03-separation.tex:91–112`; `04-calculus.tex:42–77,223–241`. -/
theorem settle_fittedLaterTrialRoom
    {V' : ServedChart C'} {atoms : (Fin v → ItemDomainLists m n b) → Fin v → FrameAtom C'}
    {g' : Fin v → PacketRequest m n k b → ℝ} {lists : Fin v → ItemDomainLists m n b}
    {oldAnswer : D.Answer} {side reserve : ℝ} {jets : ℕ} {c : PacketRequest m n k b}
    (items : Fin v → PacketRequest m n k b) (part : Set (Fin v))
    (serve : ∀ c : PacketRequest m n k b, FollowsControls G near (D.working oldAnswer).controls side jets c →
      c.backstep + 13 ≤ (D.working oldAnswer).controls.backstep →
      (∀ e ∈ part, ClosedItems (atoms lists e).core (items e)) →
      (∀ e ∈ part, ∀ t : Space n, Blueprint.complexify t ∈ c.ordinary.larger → t ∈ (atoms lists e).core.ordinaryDomain) →
      (∀ e ∈ part, OrdinaryRoomFits (atoms lists e).core (PacketRequest.empty c.ordinary)
        { c.withItems (items e) with ordinaryDomainRequirements := [] }) →
      (∀ e ∈ part, RoomInRequirements (c.withItems (items e))) → D.On oldAnswer univ →
      (D.working oldAnswer).controls.retainedJoins = c.retainedJoins →
      (∀ x I, kept.Asked items part x I → I.In ((D.working oldAnswer).items x)) →
      ∃ a : SolvedReservedAnswer D atoms V' g' lists near kept,
        a.old = oldAnswer ∧ a.working = ⟨c, items⟩ ∧ a.part = part ∧ a.reserve = reserve)
    (follows : FollowsControls G U (D.working oldAnswer).controls side jets c)
    (clock : c.backstep + 13 ≤ (D.working oldAnswer).controls.backstep)
    {keep : Prop} (opened : IsOpen near) (germ : Blueprint.complexify b ∈ near)
    (coverage : keep → closure c.ordinary.larger ⊆ near)
    (closed : ∀ e ∈ part, ClosedItems (atoms lists e).core (items e))
    (ordinary : ∀ e ∈ part, ∀ t : Space n, Blueprint.complexify t ∈ c.ordinary.larger →
      t ∈ (atoms lists e).core.ordinaryDomain)
    (fits : ∀ e ∈ part, OrdinaryRoomFits (atoms lists e).core (PacketRequest.empty c.ordinary)
      { c.withItems (items e) with ordinaryDomainRequirements := [] })
    (roomIn : ∀ e ∈ part, RoomInRequirements (c.withItems (items e))) (on : D.On oldAnswer univ)
    (joins : (D.working oldAnswer).controls.retainedJoins = c.retainedJoins)
    (asked : ∀ x I, kept.Asked items part x I → I.In ((D.working oldAnswer).items x)) :
    ∃ (next : SolvedReservedAnswer D atoms V' g' lists near kept) (room : OrdinaryRoom n b),
      next.old = oldAnswer ∧ next.working = ⟨c.withRoom room, items⟩ ∧ next.part = part ∧ next.reserve = reserve ∧
      room.smaller ⊆ c.ordinary.smaller ∧ room.larger ⊆ c.ordinary.larger ∧ (keep → room = c.ordinary) := by
  obtain ⟨room, smaller, larger, keepRoom, followsRoom⟩ :=
    exists_fittedLaterTrialRoom follows opened germ coverage
  let c' := c.withRoom room
  have fitRoom (e : Fin v) (he : e ∈ part) :
      OrdinaryRoomFits (atoms lists e).core (PacketRequest.empty c'.ordinary)
        { c'.withItems (items e) with ordinaryDomainRequirements := [] } := by
    refine ⟨fun sign α ht new => (closure_mono larger).trans ((fits e he).1 sign α ht new), ?_,
      fun U new => (closure_mono larger).trans ((fits e he).2.2 U new)⟩
    intro U mem
    exact (List.not_mem_nil mem).elim
  have named (e : Fin v) (he : e ∈ part) : RoomInRequirements (c'.withItems (items e)) :=
    fun U mem atGerm => (closure_mono larger).trans (roomIn e he U mem atGerm)
  obtain ⟨next, sameOld, working, samePart, sameReserve⟩ :=
    serve c' followsRoom clock closed (fun e he t ht => ordinary e he t (larger ht)) fitRoom named on joins asked
  exact ⟨next, room, sameOld, working, samePart, sameReserve, smaller, larger, keepRoom⟩

#print axioms settle_fittedLaterTrialRoom

#print axioms exists_fittedLaterTrialRoom
#print axioms RootSolvedAnswerPlan.expandNeighbourhood

end Hilbert16.CleanRoom.Series
