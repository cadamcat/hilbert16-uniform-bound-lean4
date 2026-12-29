import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRecorded
/-! # The prepared record with a trivial later word condition -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}
  {X : Fin s → PacketCore Tag F n b}

/-- Discharging the trivial guard recovers the canonical reader on the
same working requests, stored reserve and short windows.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77`. -/
def PreparedListAnswers.toCanonical (S : PreparedListAnswers V Y G (fun _ _ => True)) :
    ReserveDraft.PreparedListAnswers V Y G where
  Answer := S.Answer
  working := S.working
  On := S.On
  on_subset := S.on_subset
  cuts := S.cuts
  cuts_canonical := S.cuts_canonical
  ordinary := S.ordinary
  fits := S.fits
  initial := S.initial
  later a part ask active on extension := S.later a part ask active on extension (fun _ _ => trivial)
  later_bounded := S.later_bounded
  good := S.good
  reserve := S.reserve
  reserve_nonnegative := S.reserve_nonnegative
  reply := S.reply

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
