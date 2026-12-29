import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.ListedCleanupMember
import Hilbert16.CleanRoom.Calculus.PreparedSheetService
import Hilbert16.CleanRoom.Calculus.PreparedColumnRoom
import Hilbert16.CleanRoom.Calculus.PreparedSquareSheetTrialsReserve
import Hilbert16.CleanRoom.Calculus.SolvedTrimmedWindows
import Hilbert16.CleanRoom.Calculus.PairedSweepService
/-! # The finite reads at the selected sheet of a solved member

The old ordinary reply, the paired-column estimates and the cleaned
scalar replies use a single marked sheet family. The cleaned reads
only need the finite zero-prefix demands of the member and equations.
Source: `04-calculus.tex:42–77,101–127,223–241,494–537,839–855,1005–1086`.
-/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)
open SheetService (memberClean memberAtlas)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko}
  {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  {law : ListAnswers (V.restrict frameCut) old g} {a : law.Answer}
  {Gx : SheetGraph Xw L weight} {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {d : ℕ} {ρ : ℝ} {e : Fin v} {clean : Bool} {equation : Fin q → Fin v}
  {need : Fin v → PacketRequest m (n + q) k (Fin.append b u)}
  {Y : WindowSheetService Gx.graph V (fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
    Gx.wide.value (limitJacobian P) ρ (law.working a).controls A (d + 1)}

/-- A selected trial can use the full transition list when its
zero-prefix transitions have been read. -/
theorem WindowSheetService.CleanedWindowSteps.of_selectedZeroPrefixTransitions
    {B : PacketRequest m (n + q) k (Fin.append b u)}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Gx.graph.Lift}
    {trial : WindowSheetService Gx.graph V mark Gx.wide.value (limitJacobian P) ρ B A (d + 1)}
    {K : PacketAtlas Tag F (n + q) (Fin.append b u)} {cuts : List (TransitionRequest m)} {order : ℕ}
    (paid : trial.CleanedWindowSteps K (zeroPrefixTransitions cuts) order) : trial.CleanedWindowSteps K cuts order := by
  obtain ⟨H, M, common, read⟩ := paid
  exact ⟨H, M, common, fun Z asked => read Z fun τ hτ =>
    ⟨mem_zeroPrefixTransitions.mpr (asked τ hτ), (asked τ hτ).2⟩⟩

end Hilbert16.CleanRoom.Series
