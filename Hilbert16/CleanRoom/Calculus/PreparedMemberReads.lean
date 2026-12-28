import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.ListedCleanupMember
import Hilbert16.CleanRoom.Calculus.PreparedMemberColumnCase
import Hilbert16.CleanRoom.Calculus.PreparedMemberColumnData
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.SelectedListTrialReply
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedMemberSteps
import Hilbert16.CleanRoom.Calculus.SolvedTrimmedWindows
import Hilbert16.CleanRoom.Calculus.SourceSteps
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TrialPointSteps
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Retest.PrefixSupport
/-! # The finite reads at the selected sheet of a solved member

The old ordinary reply, the paired-column estimates and the cleaned
scalar replies use a single marked sheet family. The cleaned reads
only need the finite zero-prefix demands of the member and equations.
Source: `04-calculus.tex:42–77,101–127,223–241,494–537,839–855,1005–1086`.
-/

set_option autoImplicit false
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

/-- The auxiliary reads for a finite set of items are attached to the
same primary sheet as the ordinary estimates of the member. -/
structure PreparedMemberReads
    (Y : WindowSheetService Gx.graph V (fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
      Gx.wide.value (limitJacobian P) ρ (law.working a).controls A (d + 1))
    (clean : Bool) (e : Fin v) (equation : Fin q → Fin v)
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) : Prop where
  ordinary : law.RepliesOnTrials a Y.serving.actual
  columns : Nonempty (PreparedMemberColumnCase law Gx Y)
  main : clean = true →
    Y.CleanedWindowSteps (old e).core.toPacketAtlas (zeroPrefixTransitions (need e).transitions) d
  equations : ∀ r, Y.CleanedWindowSteps (P.equation r).toPacketAtlas
    (zeroPrefixTransitions (need (equation r)).transitions) d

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

theorem WindowSheetService.CleanedWindowSteps.of_zeroPrefixTransitions
    {K : PacketAtlas Tag F (n + q) (Fin.append b u)} {cuts : List (TransitionRequest m)} {order : ℕ}
    (paid : Y.CleanedWindowSteps K (zeroPrefixTransitions cuts) order) : Y.CleanedWindowSteps K cuts order :=
  paid.of_selectedZeroPrefixTransitions

/-- Normalizing the main root and taking the finite union of the equation
replies gives the exact trimmed steps of the old member calculation. -/
theorem PreparedMemberReads.trimmed (read : PreparedMemberReads Y clean e equation need)
    (symbols : Fin m → Fin q → Bool → List (TransitionRequest m)) :
    ∃ (H : RateThreshold m) (K : ℝ), CommonFar Y.serving.actual H ∧
      ∀ s sign (j : Fin m) (src : Source m q) (ν : FlagExponent m) (β : ℝ),
        TrimmedAt (memberClean clean s) j src (prefixOf j.castSucc ν) →
        (∃ h ∈ (packetAtlas (contextSymbols S) (memberAtlas (rootCore (old e).core) s) src).tree.children
          sign j (prefixOf j.castSucc ν), h < 0) →
        OldStepAsked need e equation symbols s src ⟨sign, j, prefixOf j.castSucc ν, β⟩ →
        ∃ next : Y.Index → Bool → Fin m → Tag, (∀ i (h : j.val + 1 < m), next i sign j = Y.old i sign ⟨j.val + 1, h⟩) ∧
          StepsPaidAt Y.serving.actual Y.trials.point Y.trialOwner Y.old next (fun sign j => S.context.logarithm sign j j)
            (packetAtlas (contextSymbols S) (memberAtlas (rootCore (old e).core) s) src) true
            [⟨sign, j, prefixOf j.castSucc ν, β⟩] d H K := by
  refine Y.exists_trimmed_steps_of_cleaned (C := rootCore (old e).core) need e equation symbols d ?_ ?_
  · intro active
    exact ((read.main active).of_zeroPrefixTransitions).rootAtlas
      ((Nat.zero_le _).trans_lt (old e).core.firstBand.isLt)
  · intro i
    exact (read.equations i).of_zeroPrefixTransitions

/-- Changing an explicitly equal name for the path marks leaves
the sheet calculation and the families of all its trials intact. -/
def WindowSheetService.withEqualMarks
    {mark mark' : (ℂ → Fin k → ℂ) → Bool → Fin m → Gx.graph.Lift}
    (Y : WindowSheetService Gx.graph V mark Gx.wide.value (limitJacobian P) ρ (law.working a).controls A (d + 1))
    (same : mark = mark') :
    WindowSheetService Gx.graph V mark' Gx.wide.value (limitJacobian P) ρ (law.working a).controls A (d + 1) :=
  same ▸ Y

/-- Changing the name of the marks twice restores the selected sheet. -/
theorem WindowSheetService.withEqualMarks_roundTrip
    {mark mark' : (ℂ → Fin k → ℂ) → Bool → Fin m → Gx.graph.Lift}
    (Y : WindowSheetService Gx.graph V mark Gx.wide.value (limitJacobian P) ρ (law.working a).controls A (d + 1))
    (same : mark' = mark) : (Y.withEqualMarks same.symm).withEqualMarks same = Y := by
  cases same
  rfl

#print axioms WindowSheetService.CleanedWindowSteps.of_selectedZeroPrefixTransitions
#print axioms PreparedMemberReads.trimmed
#print axioms WindowSheetService.withEqualMarks
#print axioms WindowSheetService.withEqualMarks_roundTrip

end Hilbert16.CleanRoom.Series
