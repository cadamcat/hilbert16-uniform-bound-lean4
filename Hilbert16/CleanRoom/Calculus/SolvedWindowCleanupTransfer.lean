import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.SolvedTrimmedWindows
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialPointSteps
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The cleaned reply of the sheet reading family

The earlier trial and the sheet trial at its reading cut have the
same actual tests, points, and marks. The cleaned estimates therefore
give the steps of the sheet service at their original indices.
Source: `04-calculus.tex:42–77,494–537,839–855,1005–1084`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {Q : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b Q ι}
  {W : PacketRequest m (n + q) k (Fin.append b u)} {N : ℕ}

/-- Read the answer on the same working family with its data of
selected points and marks. -/
theorem WindowSheetService.cleanedWindowSteps_of_same_family
    (Y : WindowSheetService G V mark branch J ρ W A N)
    {E : ControlledPacketTests F (Fin.append b u) W Y.Index}
    (family : E = Y.serving.actual)
    {point : Y.Index → ℂ} {owner : Y.Index → Bool × Fin m} {marks : Y.Index → Bool → Fin m → Tag}
    (points : point = Y.trials.point) (owners : owner = Y.trialOwner) (lifts : marks = Y.old)
    (K : PacketAtlas Tag F (n + q) (Fin.append b u)) (asked : List (TransitionRequest m)) (d : ℕ)
    (paid : ∃ (H : RateThreshold m) (M : ℝ), CommonFar E H ∧
      ∀ Z : List (TransitionRequest m), (∀ t ∈ Z, t ∈ asked ∧ t.prefixValues = 0) →
        ∃ next : Y.Index → Bool → Fin m → Tag,
          (∀ i sign j (h : j.val + 1 < m), next i sign j = marks i sign ⟨j.val + 1, h⟩) ∧
          StepsPaidAt E point owner marks next (fun sign j => S.context.logarithm sign j j) K true Z d H M) :
    Y.CleanedWindowSteps K asked d := by
  subst E point owner marks
  exact paid

/-- The cleaned steps depend on the packet tests and their threshold. -/
theorem WindowSheetService.cleanedWindowSteps_of_same_tests
    (Y : WindowSheetService G V mark branch J ρ W A N)
    {E : ControlledPacketTests F (Fin.append b u) W Y.Index}
    (tests : ∀ i, E.test i = Y.serving.actual.test i) (threshold : E.threshold = Y.serving.actual.threshold)
    {point : Y.Index → ℂ} {owner : Y.Index → Bool × Fin m} {marks : Y.Index → Bool → Fin m → Tag}
    (points : point = Y.trials.point) (owners : owner = Y.trialOwner) (lifts : marks = Y.old)
    (K : PacketAtlas Tag F (n + q) (Fin.append b u)) (asked : List (TransitionRequest m)) (d : ℕ)
    (paid : ∃ (H : RateThreshold m) (M : ℝ), CommonFar E H ∧
      ∀ Z : List (TransitionRequest m), (∀ t ∈ Z, t ∈ asked ∧ t.prefixValues = 0) →
        ∃ next : Y.Index → Bool → Fin m → Tag,
          (∀ i sign j (h : j.val + 1 < m), next i sign j = marks i sign ⟨j.val + 1, h⟩) ∧
          StepsPaidAt E point owner marks next (fun sign j => S.context.logarithm sign j j) K true Z d H M) :
    Y.CleanedWindowSteps K asked d := by
  subst point owner marks
  obtain ⟨H, M, common, read⟩ := paid
  refine ⟨H, M, common, fun Z held => ?_⟩
  obtain ⟨next, lifts, steps⟩ := read Z held
  refine ⟨next, lifts, fun i t ht own clear high target => ?_⟩
  have clear' : ClearPoint (E.test i) t.sign t.band (Y.trials.point i) := by
    rw [tests i]
    exact clear
  have high' : ((E.test i).geometry.room t.sign t.band).good (Y.trials.point i).re < signedHeight t.sign (Y.trials.point i) := by
    rw [tests i]
    exact high
  have target' : ForwardTarget E H i (Y.trials.point i) := by
    unfold ForwardTarget
    rw [tests i, threshold]
    exact target
  obtain ⟨T, small, step⟩ := steps i t ht own clear' high' target'
  rw [tests i] at step
  exact ⟨T, small, step⟩

#print axioms WindowSheetService.cleanedWindowSteps_of_same_family
#print axioms WindowSheetService.cleanedWindowSteps_of_same_tests

end Hilbert16.CleanRoom.Series
