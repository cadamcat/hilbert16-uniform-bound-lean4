import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedFrameAnswers
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # Prepared derivative schedules on the same frame -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.CleanRoom.Series

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C D : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- Changing the context core within one frame keeps the selected
requests, cuts, and reserves. The replies use the same admitted families.
Source: `04-calculus.tex:34–77,95–134,223–241`. -/
def PreparedListAnswerData.sameFrame (S : PreparedListAnswerData V L G) (frame : SameFrame C D) :
    PreparedListAnswerData (frame.chart V) (fun e => frame.atom (L e)) G where
  Answer := S.Answer
  working := S.working
  On := S.On
  on_subset := S.on_subset
  cuts := S.cuts
  cuts_canonical := S.cuts_canonical
  ordinary := S.ordinary
  fits := S.fits
  good := S.good
  reserve := S.reserve
  reserve_nonnegative := S.reserve_nonnegative
  reply a _ index on ι reference angular carried seed lifts δ positive :=
    frame.listReply (S.reply a index on ι reference angular
      ((ServedChart.carrier_carries V).mpr (frame.carries ((ServedChart.carrier_carries (frame.chart V)).mp carried)))
      seed lifts δ positive)

/-- The initial class and guarded continuation read the original selected
answers when the context core changes within one frame. -/
def ScheduledPreparedListAnswers.sameFrame (S : ScheduledPreparedListAnswers V L G) (frame : SameFrame C D) :
    ScheduledPreparedListAnswers (frame.chart V) (fun e => frame.atom (L e)) G where
  toPreparedListAnswerData := S.toPreparedListAnswerData.sameFrame frame
  initial R := by
    obtain ⟨cls⟩ := S.initial R
    exact ⟨⟨cls.ceiling, cls.ceiling_positive, cls.room, cls.room_open, cls.room_contains, cls.orderBound,
      cls.model, cls.reserveBound, cls.reserve_nonnegative, cls.select⟩⟩
  later := S.later
  later_bounded := S.later_bounded

/-- The same short sweep windows certify the literal readings after a
change of context within one frame. -/
theorem PreparedListAnswerData.ShortWindows.sameFrame {S : PreparedListAnswerData V L G} (short : S.ShortWindows)
    (frame : SameFrame C D) : (S.sameFrame frame).ShortWindows where
  fits := short.fits
  orders := short.orders
  reply a _ index on ι reference angular carried seed lifts δ positive :=
    (short.reply a index on ι reference angular
      ((ServedChart.carrier_carries V).mpr (frame.carries ((ServedChart.carrier_carries (frame.chart V)).mp carried)))
      seed lifts δ positive).onFrame frame

#print axioms PreparedListAnswerData.sameFrame
#print axioms ScheduledPreparedListAnswers.sameFrame
#print axioms PreparedListAnswerData.ShortWindows.sameFrame

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
