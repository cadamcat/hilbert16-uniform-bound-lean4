import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.ListedCleanupMember
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedLiteralSheetReads
import Hilbert16.CleanRoom.Calculus.PreparedColumnCurve
import Hilbert16.CleanRoom.Calculus.PreparedSquareSheetTrialsReserve
import Hilbert16.CleanRoom.Calculus.SelectedColumnAnswer
import Hilbert16.CleanRoom.Calculus.PreparedSheetService
import Hilbert16.CleanRoom.Calculus.BranchLimit
/-! # The recorded reads of the prepared member trials -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.InversePackets.DatumEstimates
open Set Metric Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag T₀ : Type} {m n n₀ k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {C₀ : PacketCore T₀ F n₀ b₀} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : PreparedListAnswerData (V.restrict frameCut) old g) (a : law.Answer)

/-- The selected calculation can be read under an equal mark function. -/
def WindowSheetService.atEqualMarks
    {Gx : SheetGraph Xw L weight} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {W : PacketRequest m (n + q) k (Fin.append b u)}
    {mark mark' : (ℂ → Fin k → ℂ) → Bool → Fin m → Gx.graph.Lift} {ρ : ℝ} {d : ℕ}
    (Y : WindowSheetService Gx.graph V mark Gx.wide.value (limitJacobian P) ρ W A d)
    (same : mark = mark') :
    WindowSheetService Gx.graph V mark' Gx.wide.value (limitJacobian P) ρ W A d :=
  same ▸ Y

end Hilbert16.CleanRoom.Series
