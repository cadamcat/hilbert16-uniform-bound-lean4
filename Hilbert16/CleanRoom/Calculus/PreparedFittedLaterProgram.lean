import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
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
import Hilbert16.CleanRoom.Calculus.MatchingPrefixCuts
import Hilbert16.CleanRoom.Calculus.PreparedFittedInitial
import Hilbert16.CleanRoom.Calculus.PreparedFittedSolvedAnswer
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.SelectedFittedLaterRoom
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.Retest.FormalArray
/-! # The later selector of a prepared fitted solve -/

set_option autoImplicit false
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

/-- The selected old answer pays the finite working demands of one part of
the solved list. The near room, angle bound and jet orders belong to the
working class. -/
def NativeFittedCentralWorkingConstructionAt
    (marginOf : ∀ {near}, PreparedFittedSolvedAnswer law X V' g' kept near → ℝ)
    (part : Set (Fin v)) : Prop :=
  ∀ items : Fin v → PacketRequest m n k b,
  ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ),
    (∀ x, kept.Holds items part x (need x)) ∧
    ∀ (bound : ℕ) (model : PacketRequest m (n + q) k (Fin.append b u)),
      ∃ (near : Set (ComplexSpace n)) (jets : ℕ) (cap : Fin m → ℝ) (reserve : ℝ),
        IsOpen near ∧ Blueprint.complexify b ∈ near ∧ (∀ j, 0 < cap j) ∧ 13 ≤ reserve ∧
        ∀ a₀ : law.Answer, law.On a₀ univ → Contains (law.working a₀) need univ level powers →
          (law.working a₀).controls.jetOrder ≤ bound → (law.working a₀).controls.taylorOrder ≤ bound →
          model.SameBeforeCeiling ((law.working a₀).controls.withItems model) →
          (law.working a₀).controls.safeIntervalLength ≤ 1 →
          (∀ j, (law.working a₀).controls.maximumJoinEpsilon j ≤ cap j) →
          ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G near (law.working a₀).controls side jets c →
            c.backstep + 13 ≤ (law.working a₀).controls.backstep →
            ∀ (_ : ∀ e ∈ part, ClosedItems ((X.withOperandRoot true).atom lists e).core (items e))
              (_ : ∀ e ∈ part, ∀ t : Space n, Blueprint.complexify t ∈ c.ordinary.larger →
                t ∈ ((X.withOperandRoot true).atom lists e).core.ordinaryDomain)
              (_ : ∀ e ∈ part, OrdinaryRoomFits ((X.withOperandRoot true).atom lists e).core (PacketRequest.empty c.ordinary)
                { c.withItems (items e) with ordinaryDomainRequirements := [] })
              (_ : ∀ e ∈ part, RoomInRequirements (c.withItems (items e))) (_ : law.On a₀ univ)
              (_ : (law.working a₀).controls.retainedJoins = c.retainedJoins)
              (_ : ∀ x I, kept.Asked items part x I → I.In ((law.working a₀).items x)),
            ∃ a : PreparedFittedSolvedAnswer law X V' g' kept near,
              a.old = a₀ ∧ a.working = ⟨c, items⟩ ∧ a.part = part ∧ marginOf a = reserve

/-- The selected class fixes the whole outgoing admission reserve. -/
def NativeFittedCentralWorkingConstruction (part : Set (Fin v)) : Prop :=
  NativeFittedCentralWorkingConstructionAt law X V' g' kept (fun a => a.reserve) part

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

/-- The selected later trial settles on its fitted caller room. -/
theorem settle_nativeFittedLaterTrialRoom
    (marginOf : ∀ {near}, PreparedFittedSolvedAnswer law X V' g' kept near → ℝ)
    {near U : Set (ComplexSpace n)}
    {oldAnswer : law.Answer} {side reserve : ℝ} {jets : ℕ} {c : PacketRequest m n k b}
    (items : Fin v → PacketRequest m n k b) (part : Set (Fin v))
    (serve : ∀ c : PacketRequest m n k b, FollowsControls G near (law.working oldAnswer).controls side jets c →
      c.backstep + 13 ≤ (law.working oldAnswer).controls.backstep →
      (∀ e ∈ part, ClosedItems ((X.withOperandRoot true).atom lists e).core (items e)) →
      (∀ e ∈ part, ∀ t : Space n, Blueprint.complexify t ∈ c.ordinary.larger → t ∈ ((X.withOperandRoot true).atom lists e).core.ordinaryDomain) →
      (∀ e ∈ part, OrdinaryRoomFits ((X.withOperandRoot true).atom lists e).core (PacketRequest.empty c.ordinary)
        { c.withItems (items e) with ordinaryDomainRequirements := [] }) →
      (∀ e ∈ part, RoomInRequirements (c.withItems (items e))) → law.On oldAnswer univ →
      (law.working oldAnswer).controls.retainedJoins = c.retainedJoins →
      (∀ x I, kept.Asked items part x I → I.In ((law.working oldAnswer).items x)) →
      ∃ a : PreparedFittedSolvedAnswer law X V' g' kept near,
        a.old = oldAnswer ∧ a.working = ⟨c, items⟩ ∧ a.part = part ∧ marginOf a = reserve)
    (follows : FollowsControls G U (law.working oldAnswer).controls side jets c)
    (clock : c.backstep + 13 ≤ (law.working oldAnswer).controls.backstep)
    {keep : Prop} (opened : IsOpen near) (germ : Blueprint.complexify b ∈ near)
    (coverage : keep → closure c.ordinary.larger ⊆ near)
    (closed : ∀ e ∈ part, ClosedItems ((X.withOperandRoot true).atom lists e).core (items e))
    (ordinary : ∀ e ∈ part, ∀ t : Space n, Blueprint.complexify t ∈ c.ordinary.larger →
      t ∈ ((X.withOperandRoot true).atom lists e).core.ordinaryDomain)
    (fits : ∀ e ∈ part, OrdinaryRoomFits ((X.withOperandRoot true).atom lists e).core (PacketRequest.empty c.ordinary)
      { c.withItems (items e) with ordinaryDomainRequirements := [] })
    (roomIn : ∀ e ∈ part, RoomInRequirements (c.withItems (items e))) (on : law.On oldAnswer univ)
    (joins : (law.working oldAnswer).controls.retainedJoins = c.retainedJoins)
    (asked : ∀ x I, kept.Asked items part x I → I.In ((law.working oldAnswer).items x)) :
    ∃ (next : PreparedFittedSolvedAnswer law X V' g' kept near) (room : OrdinaryRoom n b),
      next.old = oldAnswer ∧ next.working = ⟨c.withRoom room, items⟩ ∧ next.part = part ∧ marginOf next = reserve ∧
      room.smaller ⊆ c.ordinary.smaller ∧ room.larger ⊆ c.ordinary.larger ∧ (keep → room = c.ordinary) := by
  obtain ⟨next, room, sameOld, working, samePart, sameReserve, smaller, larger, keepRoom, _⟩ :=
    settle_nativeFittedLaterTrialRoomWithReceipt law.answerData X V' g' kept marginOf items part (fun _ => True)
      (fun c follows clock closed ordinary fits roomIn on joins asked => by
        obtain ⟨a, oldEq, workingEq, partEq, reserveEq⟩ :=
          serve c follows clock closed ordinary fits roomIn on joins asked
        exact ⟨a, oldEq, workingEq, partEq, reserveEq, trivial⟩)
      follows clock opened germ coverage closed ordinary fits roomIn on joins asked
  exact ⟨next, room, sameOld, working, samePart, sameReserve, smaller, larger, keepRoom⟩

/-- Use the old list's later selector and construct the selected fitted
successor on the same core. The needed ceiling belongs to the old selected
class, and trial-room coverage is used only when the caller's room fits.
The numerical backstep is paid through the fixed trial margin.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77,223–241`. -/
theorem exists_nativeFittedCentralLaterProgramWithMargin
    (marginOf : ∀ {near}, PreparedFittedSolvedAnswer law X V' g' kept near → ℝ)
    (a : Answer) (part : Set (Fin v))
    (Q : ListRequest m n k v b) (nonempty : part.Nonempty) (on : part ⊆ a.2.part)
    (later : ∀ e ∈ part, LaterRequestExtension (a.2.working.member e) (Q.member e))
    (build : NativeFittedCentralWorkingConstructionAt law X V' g' kept marginOf part) :
    ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u))
      (near : law.Answer → Set (ComplexSpace n)) (cap : law.Answer → Fin m → ℝ),
      (∀ a₀, IsOpen (near a₀) ∧ Blueprint.complexify b ∈ near a₀ ∧ ∀ j, 0 < cap a₀ j) ∧
      ((∀ (Q₀ : ListRequest m (n + q) k v (Fin.append b u)),
        (∀ x, DemandsIn (need x) (Q₀.items x)) →
        (∀ x, LaterRequestExtension ((law.working a.2.old).member x) (Q₀.member x)) →
        ∃ a₀ : law.Answer, law.On a₀ univ ∧
          (∀ x, PaysFiniteRequest (Q₀.member x) ((law.working a₀).member x) ∧
            LaterRequestExtension ((law.working a.2.old).member x) ((law.working a₀).member x)) ∧
          (law.working a₀).controls.retainedJoins = Q₀.controls.retainedJoins ∧
          ((∀ x, OrdinaryRoomFits (old x).core
            (((law.working a.2.old).member x).withRoom Q₀.controls.ordinary) (Q₀.member x)) →
            Q₀.controls.ordinary.larger ⊆ (law.working a₀).controls.ordinary.larger ∧
              ∀ x, OrdinaryRoomFits (old x).core (((law.working a.2.old).member x).withRoom Q₀.controls.ordinary)
                ((law.working a₀).member x)) ∧
          (∀ j, (law.working a₀).controls.maximumJoinEpsilon j ≤ cap a₀ j) ∧
          ((∀ e ∈ part, OrdinaryRoomFits ((X.withOperandRoot true).atom lists e).core
            ((a.2.working.member e).withRoom Q.controls.ordinary) (Q.member e)) →
            closure Q.controls.ordinary.larger ⊆ near a₀)) →
      ∃ (next : Answer), part ⊆ next.2.part ∧
        (∀ e ∈ part, PaysFiniteRequest (Q.member e) (next.2.working.member e) ∧
          LaterRequestExtension (a.2.working.member e) (next.2.working.member e)) ∧
        next.2.working.controls.retainedJoins = Q.controls.retainedJoins ∧
        ((∀ e ∈ part, OrdinaryRoomFits ((X.withOperandRoot true).atom lists e).core
          ((a.2.working.member e).withRoom Q.controls.ordinary) (Q.member e)) →
          Q.controls.ordinary.larger ⊆ next.2.working.controls.ordinary.larger ∧
          ∀ e ∈ part, OrdinaryRoomFits ((X.withOperandRoot true).atom lists e).core
            ((a.2.working.member e).withRoom Q.controls.ordinary) (next.2.working.member e)) ∧
        next.2.working.controls.backstep = Q.controls.backstep ∧
        Q.controls.backstep + 13 < (law.working next.2.old).controls.backstep) := by
  classical
  let items (e : Fin v) := closeChildren ((X.withOperandRoot true).atom lists e).core (Q.items e)
  obtain ⟨need, level, powers, holds, prepare⟩ := build items
  let B (a₀ : law.Answer) := max (law.working a₀).controls.jetOrder (law.working a₀).controls.taylorOrder
  choose near jets cap reserve opened germ cap0 reserveEnough select using
    fun a₀ : law.Answer => prepare (B a₀) (law.working a₀).controls
  refine ⟨need, near, cap, fun a₀ => ⟨opened a₀, germ a₀, cap0 a₀⟩, ?_⟩
  intro oldAt
  let chosen (a₀ : law.Answer) :=
    (∀ j, (law.working a₀).controls.maximumJoinEpsilon j ≤ cap a₀ j) ∧
    ((∀ e ∈ part, OrdinaryRoomFits ((X.withOperandRoot true).atom lists e).core
      ((a.2.working.member e).withRoom Q.controls.ordinary) (Q.member e)) →
      closure Q.controls.ordinary.larger ⊆ near a₀)
  let plan (a : Answer) : RootSolvedAnswerPlanFor X law.working law.On true univ kept :=
    { a.2.toRootSolvedAnswerPlanFor with follows := { a.2.follows with close := fun _ _ => mem_univ _ } }
  obtain ⟨next, onNext, paid, joins, room, _, _, _, clock, time, _⟩ :=
    solved_laterAt_rootClock_for_oldControls X law.working law.On true plan (plan a) part Q nonempty on later items
      (fun _ _ => rfl) need level powers holds 13 (by norm_num) jets B chosen
      (fun a₀ verified admitted contains orderJ orderT safe => by
        have same : (law.working a₀).controls.SameBeforeCeiling
            ((law.working a₀).controls.withItems (law.working a₀).controls) :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨side, settle⟩ := select a₀ a₀ admitted contains orderJ orderT same safe verified.1
        refine ⟨side, fun c follows clock keepClosed closed ordinary fits roomIn onU join asked => ?_⟩
        obtain ⟨next, room, sameOld, working, samePart, _, smaller, larger, keep⟩ :=
          settle_nativeFittedLaterTrialRoom law X V' g' kept marginOf items part settle follows clock.le (opened a₀) (germ a₀)
            (fun h => by rw [keepClosed h]; exact verified.2 h) closed ordinary fits roomIn onU join asked
        exact ⟨⟨⟨near a₀, opened a₀, germ a₀⟩, next⟩, room, sameOld, working, samePart, smaller, larger, keep⟩)
      (fun Q₀ _ shape _ _ laterOld => by
        have needs (x : Fin v) : DemandsIn (need x) (Q₀.items x) := by
          rw [shape]
          exact demands_join_left _ _
        obtain ⟨a₀, on₀, pays, joins, keeps, capPaid, coverage⟩ :=
          oldAt Q₀ needs (fun x => laterOld x (mem_univ _))
        exact ⟨a₀, ⟨capPaid, coverage⟩, on₀, fun x _ => pays x, joins,
          fun fit => by
            obtain ⟨room, domains⟩ := keeps (fun x => fit x (mem_univ _))
            exact ⟨room, fun x _ => domains x⟩,
          le_max_left _ _, le_max_right _ _⟩)
  exact ⟨next, onNext, paid, joins, room, clock, time⟩

/-- Use the old list's later selector and construct the selected fitted
successor on the same core. The needed ceiling belongs to the old selected
class, and trial-room coverage is used only when the caller's room fits.
The numerical backstep is paid through the fixed trial margin.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77,223–241`. -/
theorem exists_nativeFittedCentralLaterProgram (a : Answer) (part : Set (Fin v))
    (Q : ListRequest m n k v b) (nonempty : part.Nonempty) (on : part ⊆ a.2.part)
    (later : ∀ e ∈ part, LaterRequestExtension (a.2.working.member e) (Q.member e))
    (build : NativeFittedCentralWorkingConstruction law X V' g' kept part) :
    ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u))
      (near : law.Answer → Set (ComplexSpace n)) (cap : law.Answer → Fin m → ℝ),
      (∀ a₀, IsOpen (near a₀) ∧ Blueprint.complexify b ∈ near a₀ ∧ ∀ j, 0 < cap a₀ j) ∧
      ((∀ (Q₀ : ListRequest m (n + q) k v (Fin.append b u)),
        (∀ x, DemandsIn (need x) (Q₀.items x)) →
        (∀ x, LaterRequestExtension ((law.working a.2.old).member x) (Q₀.member x)) →
        ∃ a₀ : law.Answer, law.On a₀ univ ∧
          (∀ x, PaysFiniteRequest (Q₀.member x) ((law.working a₀).member x) ∧
            LaterRequestExtension ((law.working a.2.old).member x) ((law.working a₀).member x)) ∧
          (law.working a₀).controls.retainedJoins = Q₀.controls.retainedJoins ∧
          ((∀ x, OrdinaryRoomFits (old x).core
            (((law.working a.2.old).member x).withRoom Q₀.controls.ordinary) (Q₀.member x)) →
            Q₀.controls.ordinary.larger ⊆ (law.working a₀).controls.ordinary.larger ∧
              ∀ x, OrdinaryRoomFits (old x).core (((law.working a.2.old).member x).withRoom Q₀.controls.ordinary)
                ((law.working a₀).member x)) ∧
          (∀ j, (law.working a₀).controls.maximumJoinEpsilon j ≤ cap a₀ j) ∧
          ((∀ e ∈ part, OrdinaryRoomFits ((X.withOperandRoot true).atom lists e).core
            ((a.2.working.member e).withRoom Q.controls.ordinary) (Q.member e)) →
            closure Q.controls.ordinary.larger ⊆ near a₀)) →
      ∃ (next : Answer), part ⊆ next.2.part ∧
        (∀ e ∈ part, PaysFiniteRequest (Q.member e) (next.2.working.member e) ∧
          LaterRequestExtension (a.2.working.member e) (next.2.working.member e)) ∧
        next.2.working.controls.retainedJoins = Q.controls.retainedJoins ∧
        ((∀ e ∈ part, OrdinaryRoomFits ((X.withOperandRoot true).atom lists e).core
          ((a.2.working.member e).withRoom Q.controls.ordinary) (Q.member e)) →
          Q.controls.ordinary.larger ⊆ next.2.working.controls.ordinary.larger ∧
          ∀ e ∈ part, OrdinaryRoomFits ((X.withOperandRoot true).atom lists e).core
            ((a.2.working.member e).withRoom Q.controls.ordinary) (next.2.working.member e)) ∧
        next.2.working.controls.backstep = Q.controls.backstep ∧
        Q.controls.backstep + 13 < (law.working next.2.old).controls.backstep) :=
  exists_nativeFittedCentralLaterProgramWithMargin law X V' g' kept (fun a => a.reserve)
    a part Q nonempty on later build

#print axioms settle_nativeFittedLaterTrialRoomWithReceipt
#print axioms exists_nativeFittedCentralLaterProgramWithMargin
#print axioms exists_nativeFittedCentralLaterProgram

end Hilbert16.CleanRoom.Series
