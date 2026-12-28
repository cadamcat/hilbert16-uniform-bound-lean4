import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # Prepared answers at the selected side power -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}
  {p : ℝ} (low : 2 < p) (high : p ≤ V.power)

/-- Restrict the carried families to the chart at the selected power.
The answer, its reserve and its literal test restriction are the same.
Source: `04-calculus.tex:34–77,223–241,663–694,1068–1087`. -/
def PreparedListAnswers.atPower (answers : PreparedListAnswers V L G LaterWords) :
    PreparedListAnswers (V.atPower p low high) L G LaterWords where
  Answer := answers.Answer
  working := answers.working
  On := answers.On
  on_subset := answers.on_subset
  cuts := answers.cuts
  cuts_canonical := answers.cuts_canonical
  ordinary := answers.ordinary
  fits := answers.fits
  initial := answers.initial
  later := answers.later
  later_bounded := answers.later_bounded
  good := answers.good
  reserve := answers.reserve
  reserve_nonnegative := answers.reserve_nonnegative
  reply a _ index on ι reference angular carried seed lifts δ positive :=
    answers.reply a index on ι reference angular (V.carries_of_atPower low high carried) seed lifts δ positive

/-- The smaller power reads the short sweeps on the same working family. -/
theorem PreparedListAnswers.ShortWindows.atPower {answers : PreparedListAnswers V L G LaterWords}
    (short : answers.ShortWindows) : (answers.atPower low high).ShortWindows where
  fits := short.fits
  orders := short.orders
  reply a _ index on ι reference angular carried seed lifts δ positive :=
    short.reply a index on ι reference angular (V.carries_of_atPower low high carried) seed lifts δ positive

/-- At the selected power the room service belongs to the selected chart.
Its prepared answer and short windows come from the original law.
Source: `04-calculus.tex:34–77,223–241,663–694,1068–1087`. -/
theorem PreparedFiniteListLaw.atPower_of_service {near near' : ℕ → Set (ComplexSpace n)} {order : ℕ}
    (law : PreparedFiniteListLaw LaterWords V near order L)
    (service : PreparedRoomServices (V.atPower p low high) near') :
    PreparedFiniteListLaw LaterWords (V.atPower p low high) near' order L := by
  obtain ⟨growth, shape, answers, short⟩ := law.answered
  exact ⟨service, law.background_marks, law.marks,
    ⟨JointGrowth.ReadsAtMarks.atPower low high law.reads.1,
      fun e => JointGrowth.ReadsAtMarks.atPower low high (law.reads.2 e)⟩,
    law.coherent, ⟨growth, shape, answers.atPower low high, short.atPower low high⟩,
    law.inside, law.zero_pruned⟩

#print axioms PreparedListAnswers.atPower
#print axioms PreparedListAnswers.ShortWindows.atPower
#print axioms PreparedFiniteListLaw.atPower_of_service

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
