import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedFittedInitial
/-! # Native prepared answers from the selected fitted solve -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft

section Scheduled

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {R : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R.problem}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko}
  {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : PreparedListAnswerData (V.restrict frameCut) old g) {G : LiftedImplicitGraph S R branch}
  {C' : PacketCore G.Lift F n b} (X : SolvedMembers G old C') (V' : ServedChart C')
  (g' : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v)

local notation "solvedAtoms" =>
  SolvedMembers.atom (SolvedMembers.withOperandRoot X true) (solvedLists (SolvedMembers.withOperandRoot X true) kept)
abbrev ScheduledFittedSelection :=
  Σ near : {U : Set (ComplexSpace n) // IsOpen U ∧ Blueprint.complexify b ∈ U},
    ScheduledFittedAnswer law X V' g' kept near.1
local notation "NativeAnswer" => ScheduledFittedSelection law X V' g' kept

/-- The native solved answers retain the literal fitted cuts, ordinary
rooms and admission reserves on their selected chart.
Source: `04-calculus.tex:42–77,101–127,223–241,1068–1087`. -/
def scheduledSolvedAnswerData : PreparedListAnswerData V' solvedAtoms g' where
  Answer := NativeAnswer
  working a := a.2.working
  On a part := part ⊆ a.2.part
  on_subset _ _ _ small on := small.trans on
  cuts a e on := (a.2.closed e (on (mem_singleton e))).cuts a.2.working.controls
  cuts_canonical _ _ _ _ _ := rfl
  ordinary a e on := a.2.ordinary e (on (mem_singleton e))
  fits a e on := by
    have member := on (mem_singleton e)
    exact ⟨a.2.fits e member,
      solvedLists_background_fits (X.withOperandRoot true) kept e
        a.2.working.controls (a.2.working.items e) (a.2.fits e member),
      a.2.roomIn e member⟩
  good a := a.2.good
  reserve a := a.2.reserve
  reserve_nonnegative a := a.2.nonnegative
  reply a _ index on ι reference angular carried seed lifts δ positive :=
    (a.2.replyAtEarlier index on ι reference angular carried seed lifts δ positive).full
      (by
        change a.2.working.controls.safeIntervalLength / 3 ≤ a.2.working.controls.safeIntervalLength
        linarith [a.2.working.controls.safeIntervalLength_positive])

/-- The short-window replies use the chosen answer's own pulled sweeps. -/
theorem scheduledSolvedAnswerData_shortWindows :
    (scheduledSolvedAnswerData law X V' g' kept).ShortWindows where
  fits a := (a.2.sweeps_fit).1
  orders a := (a.2.sweeps_fit).2
  reply a _ index on ι reference angular carried :=
    a.2.replyAtEarlier index on ι reference angular carried

/-- The native reply uses the solved estimates at the selected cut,
with any announced floor they pay and the admitted side power.
Source: `04-calculus.tex:42–77,223–241,1068–1087`. -/
theorem scheduledSolvedAnswerData_repliesAtControls
    (a : NativeAnswer) (part : Set (Fin v)) (controls : ScheduledReplyControls V')
    (floor : controls.sourcePrecision ≤ a.2.sourceFloor) :
    ∀ family, (scheduledSolvedAnswerData law X V' g' kept).RepliesAtControls a part family controls := by
  intro family w index on _ ι reference _ angular carried
  intro A seed lifts δ positive
  have onPart : range index ⊆ a.2.part := on
  obtain ⟨estimates, floorPaid, read⟩ := a.2.replyAtEarlierWithFloor index onPart ι reference angular
    (V'.carries_of_atPower controls.power_gt_two controls.power_le carried) seed lifts δ positive
  exact ⟨estimates, fun e => floor.trans (floorPaid e), read⟩

end Scheduled

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {R : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R.problem}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko}
  {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : PreparedListAnswers (V.restrict frameCut) old g) {G : LiftedImplicitGraph S R branch}
  {C' : PacketCore G.Lift F n b} (X : SolvedMembers G old C') (V' : ServedChart C')
  (g' : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v)

local notation "solvedAtoms" =>
  SolvedMembers.atom (SolvedMembers.withOperandRoot X true) (solvedLists (SolvedMembers.withOperandRoot X true) kept)
local notation "NativeAnswer" => SelectedNativeFittedAnswer law X V' g' kept

end Hilbert16.CleanRoom.Series
