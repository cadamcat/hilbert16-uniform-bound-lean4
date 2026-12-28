import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # Prepared derivative schedules at a smaller side power -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {p : ℝ}

/-- The selected answers, working cuts and reserves serve the families
carried at the smaller power.
Source: `03-separation.tex:43–56,91–112,142–172`; `04-calculus.tex:42–77,795–869`. -/
def PreparedListAnswerData.atPower (S : PreparedListAnswerData V L G)
    (low : 2 < p) (high : p ≤ V.power) : PreparedListAnswerData (V.atPower p low high) L G :=
  { S with
    reply a _ index on ι reference angular carried seed lifts δ positive :=
      S.reply a index on ι reference angular
        (V.carries_of_atPower low high carried) seed lifts δ positive }

/-- The same initial classes and guarded continuations select the
original answers at the smaller power. -/
def ScheduledPreparedListAnswers.atPower (S : ScheduledPreparedListAnswers V L G)
    (low : 2 < p) (high : p ≤ V.power) : ScheduledPreparedListAnswers (V.atPower p low high) L G where
  toPreparedListAnswerData := S.toPreparedListAnswerData.atPower low high
  initial R := by
    obtain ⟨cls⟩ := S.initial R
    exact ⟨⟨cls.ceiling, cls.ceiling_positive, cls.room, cls.room_open, cls.room_contains, cls.orderBound,
      cls.model, cls.reserveBound, cls.reserve_nonnegative, cls.select⟩⟩
  later := S.later
  later_bounded := S.later_bounded

/-- The original cuts and reserves also give the short columns on
every family carried at the smaller power. -/
theorem PreparedListAnswerData.ShortWindows.atPower {S : PreparedListAnswerData V L G} (short : S.ShortWindows)
    (low : 2 < p) (high : p ≤ V.power) : (S.atPower low high).ShortWindows where
  fits := short.fits
  orders := short.orders
  reply a _ index on ι reference angular carried seed lifts δ positive :=
    short.reply a index on ι reference angular
      (V.carries_of_atPower low high carried) seed lifts δ positive

#print axioms PreparedListAnswerData.atPower
#print axioms ScheduledPreparedListAnswers.atPower
#print axioms PreparedListAnswerData.ShortWindows.atPower

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
