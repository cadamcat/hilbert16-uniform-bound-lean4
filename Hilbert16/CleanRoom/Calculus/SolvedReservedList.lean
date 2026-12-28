import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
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
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedReservedAnswer
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # Reserved list answers from the chosen solved requests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
  Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {growth : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (oldAnswers : ListAnswers (V.restrict frameCut) old growth)
  {C : PacketCore G.Lift F n b} {operands : Fin v → FrameAtom Ko}
  (members : SolvedMembers G operands C) (chart : ServedChart C)
  {g : Fin v → PacketRequest m n k b → ℝ} (kept : KeptItems m v)

local notation "lists" => solvedLists members kept
local notation "SelectedAnswer" =>
  (Σ near : Set (ComplexSpace n), SolvedReservedAnswer oldAnswers members.atom chart g lists near kept)

/-- The initial selection for the fitted solved list. -/
def SolvedReservedList.Initial : Prop :=
  ∀ Q : PacketRequest m n k b, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
    ∀ Qw : PacketRequest m n k b, Q.SameItems Qw → ∃ room : Set (ComplexSpace n), IsOpen room ∧
    Blueprint.complexify b ∈ room ∧ ∃ bound : ℕ, ∃ W₀ : PacketRequest m n k b,
      ∀ Q', Qw.SameBeforeCeiling Q' → (∀ j ∈ Q'.retainedJoins, Q'.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ (a : SelectedAnswer) (W : PacketRequest m n k b), univ ⊆ a.2.part ∧ (∀ e, a.2.working.member e = W) ∧ LaterRequestExtension Q' W ∧
          W.retainedJoins = Q'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧
          W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ W₀.SameBeforeCeiling W

/-- The later selection from a fitted solved answer. -/
def SolvedReservedList.Later : Prop :=
  ∀ (a : SelectedAnswer) (part : Set (Fin v)) (Q : ListRequest m n k v b), part.Nonempty → part ⊆ a.2.part →
    (∀ e ∈ part, LaterRequestExtension (a.2.working.member e) (Q.member e)) → ∃ a' : SelectedAnswer, part ⊆ a'.2.part ∧
      (∀ e ∈ part, PaysFiniteRequest (Q.member e) (a'.2.working.member e) ∧
        LaterRequestExtension (a.2.working.member e) (a'.2.working.member e)) ∧
      a'.2.working.controls.retainedJoins = Q.controls.retainedJoins ∧
      ((∀ e ∈ part, OrdinaryRoomFits (members.atom lists e).core ((a.2.working.member e).withRoom Q.controls.ordinary)
        (Q.member e)) → Q.controls.ordinary.larger ⊆ a'.2.working.controls.ordinary.larger ∧
        ∀ e ∈ part, OrdinaryRoomFits (members.atom lists e).core ((a.2.working.member e).withRoom Q.controls.ordinary)
          (a'.2.working.member e))

/-- The bounded later selection from a joinless fitted answer. -/
def SolvedReservedList.LaterBounded : Prop :=
  ∀ (a : SelectedAnswer) (part : Set (Fin v)), part.Nonempty → part ⊆ a.2.part → a.2.working.controls.retainedJoins = ∅ →
    ∀ (Q₀ : ListRequest m n k v b) (T : ℕ), ∃ bound : ℕ,
      ∀ Q : ListRequest m n k v b, Q.controls.retainedJoins = Q₀.controls.retainedJoins →
        (∀ e ∈ part, Q.items e = Q₀.items e) → Q.controls.jetOrder ≤ T → Q.controls.taylorOrder ≤ T →
        (∀ e ∈ part, LaterRequestExtension (a.2.working.member e) (Q.member e)) → ∃ a' : SelectedAnswer, part ⊆ a'.2.part ∧
          (∀ e ∈ part, PaysFiniteRequest (Q.member e) (a'.2.working.member e) ∧
            LaterRequestExtension (a.2.working.member e) (a'.2.working.member e)) ∧
          a'.2.working.controls.retainedJoins = Q.controls.retainedJoins ∧
          ((∀ e ∈ part, OrdinaryRoomFits (members.atom lists e).core ((a.2.working.member e).withRoom Q.controls.ordinary)
            (Q.member e)) → Q.controls.ordinary.larger ⊆ a'.2.working.controls.ordinary.larger ∧
            ∀ e ∈ part, OrdinaryRoomFits (members.atom lists e).core ((a.2.working.member e).withRoom Q.controls.ordinary)
              (a'.2.working.member e)) ∧
          a'.2.working.controls.jetOrder ≤ bound ∧ a'.2.working.controls.taylorOrder ≤ bound

/-- The selected solved answers and their selectors give the list law and
its short windows. Both replies use the same cuts, sweeps and earlier family.
Source: `03-separation.tex:91–112,142–172,187–205`;
`04-calculus.tex:42–77,101–127,223–241,280–313`. -/
def solvedReservedList
    (initial : SolvedReservedList.Initial oldAnswers members chart (g := g) kept)
    (later : SolvedReservedList.Later oldAnswers members chart (g := g) kept)
    (laterBounded : SolvedReservedList.LaterBounded oldAnswers members chart (g := g) kept) :
    {answers : PreparedListAnswers chart (members.atom lists) g // answers.ShortWindows} := by
  let answers : PreparedListAnswers chart (members.atom lists) g := {
    Answer := SelectedAnswer
    working := fun a => a.2.working
    On := fun a part => part ⊆ a.2.part
    on_subset := fun _ _ _ sub on => sub.trans on
    cuts := fun a e on => (a.2.closed e (on (mem_singleton e))).cuts a.2.working.controls
    cuts_canonical := fun _ _ _ _ _ => rfl
    ordinary := fun a e on => a.2.ordinary e (on (mem_singleton e))
    fits := fun a e on => by
      have member := on (mem_singleton e)
      exact ⟨a.2.fits e member,
        solvedLists_background_fits members kept e a.2.working.controls (a.2.working.items e) (a.2.fits e member),
        a.2.roomIn e member⟩
    initial := initial
    later := later
    later_bounded := laterBounded
    good := fun a => ⟨(oldAnswers.good a.2.old).index, (oldAnswers.good a.2.old).finite, a.2.sweeps⟩
    reserve := fun a => a.2.reserve
    reserve_nonnegative := fun a => a.2.nonnegative
    reply := by
      intro a _ index on ι reference angular carried
      dsimp only
      intro seed lifts δ positive
      have reply := SolvedReservedAnswer.replyAtEarlier (A₀ := oldAnswers) (atoms := members.atom) (V' := chart)
        (a := a.2) index on ι (refines_replyReference a.2.working.controls a.2.nonnegative)
        reference angular carried seed lifts δ positive
      apply reply.full
      change a.2.working.controls.safeIntervalLength / 3 ≤ a.2.working.controls.safeIntervalLength
      linarith [a.2.working.controls.safeIntervalLength_positive] }
  refine ⟨answers, ?_⟩
  refine ⟨fun a => (SolvedReservedAnswer.sweeps_fit oldAnswers members.atom chart a.2).1,
    fun a => (SolvedReservedAnswer.sweeps_fit oldAnswers members.atom chart a.2).2, ?_⟩
  intro a _ index on ι reference angular carried
  exact SolvedReservedAnswer.replyAtEarlier (A₀ := oldAnswers) (atoms := members.atom) (V' := chart)
    (a := a.2) index on ι (refines_replyReference a.2.working.controls a.2.nonnegative) reference angular carried

#print axioms solvedReservedList

end Hilbert16.CleanRoom.Series
