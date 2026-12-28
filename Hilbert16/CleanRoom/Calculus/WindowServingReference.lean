import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Reuse the served paths for a second trial

The serving supplies the reference backgrounds of its actual paths.
The original strips then give a second trial with the same marked
input and the actual contours of the first service as reference.
Source: `04-calculus.tex:46–77,95–109,795–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order : ℕ}
  {W : PacketRequest m n k b} {n₀ : ℕ} {b₀ : Space n₀} {R : PacketRequest m n₀ k b₀}
  {ι : Type} {A : ControlledPacketTests F b₀ R ι} {X : WindowFrameTrials C near order A}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}

/-- The real input of the original strip on the actual path is the
real input of the serving, at every real time. -/
theorem WindowFrameServing.reference_input_eq
    (S : WindowFrameServing C mark power W X) (i : ι) (t : ℝ) :
    freePathInput (S.actual.test i).path (X.tests.reference i) t = packetRealSourcePath (S.actual.test i) t := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · simp only [packetRealSourcePath, freePathInput, Fin.append_left, S.ordinary i, X.tests.test_reference]
  · simp only [packetRealSourcePath, freePathInput, Fin.append_right]

/-- View the same strips over their served paths, beginning at a time
in the real range of the first serving. -/
def WindowFrameServing.trials_on_actual (S : WindowFrameServing C mark power W X)
    (time : ι → ℝ) (start : ∀ i, (S.actual.test i).workingAnchor - W.backstep ≤ time i)
    (late : ∀ i, X.start i ≤ time i) (before : ∀ i, time i < (X.point i).re) :
    WindowFrameTrials C near order S.actual where
  tests := X.tests
  box := X.box
  box_compact := X.box_compact
  box_near := X.box_near
  range := X.range
  sign := X.sign
  band := X.band
  point := X.point
  usable := S.usable
  upward := X.upward
  start := time
  start_before := before
  start_after := start
  tests_started i := (X.tests_started i).trans (late i)
  slow := by
    have anchors : (fun i => (S.actual.test i).path.anchor) = fun i => (A.test i).path.anchor :=
      funext S.anchor
    rw [anchors]
    exact X.slow.later late
  real_room i t past := by
    rw [S.reference_input_eq]
    exact (S.references i t ((start i).trans_lt past)).1
  background_jets i l a low := by
    have same : freePathInput (S.actual.test i).path (X.tests.reference i) =
        freePathInput (A.test i).path (X.tests.reference i) := by
      funext t
      simp only [freePathInput, S.free_log i]
    rw [same]
    exact (X.background_jets i l a low).trans (S.background_jets i l low).symm

/-- The second trials prescribe the same complex inputs. -/
theorem WindowFrameServing.trials_on_actual_input (S : WindowFrameServing C mark power W X)
    (time : ι → ℝ) (start : ∀ i, (S.actual.test i).workingAnchor - W.backstep ≤ time i)
    (late : ∀ i, X.start i ≤ time i) (before : ∀ i, time i < (X.point i).re) (i : ι) :
    (S.trials_on_actual time start late before).input i = X.input i := by
  simp only [WindowFrameTrials.input, WindowFrameServing.trials_on_actual, S.free_log]

#print axioms WindowFrameServing.trials_on_actual
#print axioms WindowFrameServing.trials_on_actual_input

end Hilbert16.CleanRoom
