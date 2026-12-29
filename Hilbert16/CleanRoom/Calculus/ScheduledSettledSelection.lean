import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSettledContour
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledSettledFloors
/-! # Selection before and after the analytic contour guards

The operand answers keep their original finite inventory. Later
requests carry the extra controls as part of the parent's working
request, so the selected answers preserve the same held angles.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,407–432,494–537`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {S : PreparedListAnswerData V L G}
  (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)

theorem Settlement.later (A : Settlement S) (e : Fin v) :
    LaterRequestExtension ((S.working A.inner).member e) (((S.settle shape).working A).member e) :=
  settledContour_later ((S.working A.inner).member e) A.side A.cap A.positive

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
