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
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedFittedInitial
import Hilbert16.CleanRoom.Calculus.PreparedFittedSolvedAnswer
import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # Native prepared answers from the selected fitted solve -/

set_option autoImplicit false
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

#print axioms scheduledSolvedAnswerData
#print axioms scheduledSolvedAnswerData_shortWindows
#print axioms scheduledSolvedAnswerData_repliesAtControls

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

/-- The native solved answers retain the literal fitted cuts, ordinary
rooms and admission reserves on their selected chart.
Source: `04-calculus.tex:42–77,101–127,223–241,1068–1087`. -/
def nativePreparedSolvedAnswerData : PreparedListAnswerData V' solvedAtoms g' :=
  scheduledSolvedAnswerData law.answerData X V' g' kept

theorem nativePreparedSolvedAnswerData_shortWindows :
    (nativePreparedSolvedAnswerData law X V' g' kept).ShortWindows :=
  scheduledSolvedAnswerData_shortWindows law.answerData X V' g' kept

theorem nativePreparedSolvedAnswerData_repliesAtControls
    (a : NativeAnswer) (part : Set (Fin v)) (controls : ScheduledReplyControls V')
    (floor : controls.sourcePrecision ≤ a.2.sourceFloor) :
    ∀ family, (nativePreparedSolvedAnswerData law X V' g' kept).RepliesAtControls a part family controls :=
  scheduledSolvedAnswerData_repliesAtControls law.answerData X V' g' kept a part controls floor

/-- The selected initial and later answers form one prepared list with
canonical cuts and a short-window reply at each answer's exact reserve.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:34–77,101–127,223–241`. -/
theorem exists_nativePreparedSolvedAnswers_of_selected
    (initial : ∀ R : PacketRequest m n k b, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ Rw : PacketRequest m n k b, R.SameItems Rw → ∃ room : Set (ComplexSpace n), IsOpen room ∧
      Hilbert16.Blueprint.complexify b ∈ room ∧ ∃ bound : ℕ, ∃ W₀ : PacketRequest m n k b,
        ∀ R', Rw.SameBeforeCeiling R' → (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) →
          ∃ (a : NativeAnswer) (W : PacketRequest m n k b), univ ⊆ a.2.part ∧
            (∀ e, a.2.working.member e = W) ∧ LaterRequestExtension R' W ∧
            W.retainedJoins = R'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧ W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧
            W₀.SameBeforeCeiling W)
    (later : ∀ (a : NativeAnswer) (part : Set (Fin v)) (Q : ListRequest m n k v b),
      part.Nonempty → part ⊆ a.2.part →
      (∀ e ∈ part, LaterRequestExtension (a.2.working.member e) (Q.member e)) → ∃ a' : NativeAnswer, part ⊆ a'.2.part ∧
        (∀ e ∈ part, PaysFiniteRequest (Q.member e) (a'.2.working.member e) ∧
          LaterRequestExtension (a.2.working.member e) (a'.2.working.member e)) ∧
        a'.2.working.controls.retainedJoins = Q.controls.retainedJoins ∧
        ((∀ e ∈ part, OrdinaryRoomFits (solvedAtoms e).core ((a.2.working.member e).withRoom Q.controls.ordinary) (Q.member e)) →
          Q.controls.ordinary.larger ⊆ a'.2.working.controls.ordinary.larger ∧
          ∀ e ∈ part, OrdinaryRoomFits (solvedAtoms e).core ((a.2.working.member e).withRoom Q.controls.ordinary)
            (a'.2.working.member e)))
    (laterBounded : ∀ (a : NativeAnswer) (part : Set (Fin v)),
      part.Nonempty → part ⊆ a.2.part → a.2.working.controls.retainedJoins = ∅ →
      ∀ (Q₀ : ListRequest m n k v b) (T : ℕ), ∃ bound : ℕ,
        ∀ Q : ListRequest m n k v b, Q.controls.retainedJoins = Q₀.controls.retainedJoins →
          (∀ e ∈ part, Q.items e = Q₀.items e) → Q.controls.jetOrder ≤ T → Q.controls.taylorOrder ≤ T →
          (∀ e ∈ part, LaterRequestExtension (a.2.working.member e) (Q.member e)) → ∃ a' : NativeAnswer, part ⊆ a'.2.part ∧
            (∀ e ∈ part, PaysFiniteRequest (Q.member e) (a'.2.working.member e) ∧
              LaterRequestExtension (a.2.working.member e) (a'.2.working.member e)) ∧
            a'.2.working.controls.retainedJoins = Q.controls.retainedJoins ∧
            ((∀ e ∈ part, OrdinaryRoomFits (solvedAtoms e).core ((a.2.working.member e).withRoom Q.controls.ordinary) (Q.member e)) →
              Q.controls.ordinary.larger ⊆ a'.2.working.controls.ordinary.larger ∧
              ∀ e ∈ part, OrdinaryRoomFits (solvedAtoms e).core ((a.2.working.member e).withRoom Q.controls.ordinary)
                (a'.2.working.member e)) ∧
            a'.2.working.controls.jetOrder ≤ bound ∧ a'.2.working.controls.taylorOrder ≤ bound) :
    ∃ answers : PreparedListAnswers V' solvedAtoms g', answers.ShortWindows := by
  let D := nativePreparedSolvedAnswerData law X V' g' kept
  let answers : PreparedListAnswers V' solvedAtoms g' :=
    { Answer := D.Answer
      working := D.working
      On := D.On
      on_subset := D.on_subset
      cuts := D.cuts
      cuts_canonical := D.cuts_canonical
      ordinary := D.ordinary
      fits := D.fits
      initial := initial
      later := later
      later_bounded := laterBounded
      good := D.good
      reserve := D.reserve
      reserve_nonnegative := D.reserve_nonnegative
      reply := D.reply }
  exact ⟨answers, PreparedListAnswers.ShortWindows.ofAnswerData (S := answers)
    (nativePreparedSolvedAnswerData_shortWindows law X V' g' kept)⟩

#print axioms nativePreparedSolvedAnswerData
#print axioms nativePreparedSolvedAnswerData_shortWindows
#print axioms nativePreparedSolvedAnswerData_repliesAtControls
#print axioms exists_nativePreparedSolvedAnswers_of_selected

end Hilbert16.CleanRoom.Series
