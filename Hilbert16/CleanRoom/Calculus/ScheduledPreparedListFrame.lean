import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
/-! # Prepared derivative schedules on the same frame -/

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

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
