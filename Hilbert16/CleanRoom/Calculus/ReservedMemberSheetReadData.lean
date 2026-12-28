import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.ListedCleanupMember
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedLiteralSheetReads
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.SelectedColumnAnswer
import Hilbert16.CleanRoom.Calculus.SelectedMemberColumnData
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedTrimmedWindows
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowOldAnswerReads
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The recorded reads of the prepared member trials -/

set_option autoImplicit false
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

/-- The selected primary sheet supplies the ordinary estimates and
cleaned transitions. Its paired trials supply the auxiliary columns. -/
structure ReservedMemberSheetReads
    {Gx : SheetGraph Xw L weight} (short : law.ShortWindows) {a : law.Answer}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Gx.graph.Lift} {ρ : ℝ} {d : ℕ}
    (Y : WindowSheetService Gx.graph V mark Gx.wide.value (limitJacobian P) ρ
      (law.working a).controls A (d + 1))
    (clean : Bool) (e : Fin v) (equations : Fin q → Fin v)
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) : Prop where
  ordinary : Y.MarkedMemberReplies frameCut old g (W := law.working a)
  columns : ∀ same : mark = fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j,
    Nonempty (SelectedMemberColumnCase (.admitted law a short) Gx (Y.atEqualMarks same))
  main : clean = true →
    Y.CleanedWindowSteps (old e).core.toPacketAtlas (zeroPrefixTransitions (need e).transitions) d
  equations : ∀ r, Y.CleanedWindowSteps (P.equation r).toPacketAtlas
    (zeroPrefixTransitions (need (equations r)).transitions) d

/-- The selected reads are preserved by equality of the mark function. -/
theorem ReservedMemberSheetReads.withEqualMarks
    {Gx : SheetGraph Xw L weight} {short : law.ShortWindows} {a : law.Answer}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {mark mark' : (ℂ → Fin k → ℂ) → Bool → Fin m → Gx.graph.Lift} {ρ : ℝ} {d : ℕ}
    {Y : WindowSheetService Gx.graph V mark Gx.wide.value (limitJacobian P) ρ
      (law.working a).controls A (d + 1)}
    {clean : Bool} {e : Fin v} {equations : Fin q → Fin v}
    {need : Fin v → PacketRequest m (n + q) k (Fin.append b u)}
    (read : ReservedMemberSheetReads law short Y clean e equations need) (same : mark = mark') :
    ReservedMemberSheetReads law short (Y.atEqualMarks same) clean e equations need := by
  subst mark'
  exact read

#print axioms ReservedMemberSheetReads.withEqualMarks

end Hilbert16.CleanRoom.Series
