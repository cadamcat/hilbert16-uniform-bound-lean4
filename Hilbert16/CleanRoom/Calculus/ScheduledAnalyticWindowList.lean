import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AngularListPrecision
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReply
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedAppend
import Hilbert16.CleanRoom.Calculus.SelectedBoundedReplyRead
import Hilbert16.CleanRoom.Calculus.ScheduledFullComparison
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticAdmittedLiteralCleanup
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindowAtMarks
import Hilbert16.CleanRoom.Calculus.ScheduledSettledSelection
import Hilbert16.CleanRoom.Calculus.PlainWindowReadAssembly
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralTrialCover
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralPlainReads
/-! # The active part of an analytic append

Only the last member needs an extra cleanup. If it is inactive the
old ceiling suffices. Otherwise its finite inventory determines the
room, order and reserve for all subsequent numerical choices in the
class. The earlier answer can then be read at the stronger side
guard and free angles without moving its backstep.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,407–432,494–537,623–652`. -/

noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {G : Fin v → PacketRequest m n k b → ℝ}
  {c₀ : Fin v} {input : Fin s → Fin v} {H : RegularOperation T coeff} {rm : Room T H.domain}
  {S : PreparedListAnswerData V Y G} {place : Fin w → Option (Fin v)}

theorem _root_.Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData.Settlement.fittedAt
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
    (A B : PreparedListAnswerData.Settlement S) {part : Set (Fin v)} {R : ListRequest m n k v b}
    (asked : ∀ e ∈ part, LaterRequestExtension (((S.settle shape).working A).member e) (R.member e))
    (selected : S.FittedLater A.inner part R B.inner) :
    (S.settle shape).FittedLater A part R B := by
  obtain ⟨on, each, joins, fits⟩ := selected
  refine ⟨on, fun e he => ?_, joins, fits⟩
  have move := PreparedListAnswerData.Settlement.later shape B e
  have pays := (each e he).1.trans (pays_of_later move)
  exact ⟨pays, laterExtension_fromSettledContour (side := A.side) (cap := A.cap) (positive := A.positive)
    (laterExtension_trans (each e he).2 move) ((pays_of_later (asked e he)).trans pays)⟩

end Hilbert16.CleanRoom.PositiveAnalytic
