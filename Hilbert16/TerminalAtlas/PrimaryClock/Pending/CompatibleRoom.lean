import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.TerminalAtlas.PrimaryClock.StableSourceData
import Hilbert16.TerminalModels.StableRealField
noncomputable section

namespace Hilbert16.TerminalAtlas.PrimaryClock

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.BoxKernels Hilbert16.TerminalModels

/-- A factor-16 room leaves a quarter of the outer radius above half the inner one. -/
private theorem sixteen_room_half_le_quarter {r R : ℝ} (hR : 0 < R)
    (h : 16 * r < R) : r / 2 ≤ R / 4 := by
  have hr : r < R / 16 := (lt_div_iff₀' (by norm_num : (0 : ℝ) < 16)).mpr h
  have hhalf : r / 2 < R / 32 := by
    have hdiv : r / 2 < (R / 16) / 2 :=
      div_lt_div_of_pos_right hr (by norm_num : (0 : ℝ) < 2)
    have hmul : (16 : ℝ) * 2 = 32 := by norm_num
    rw [div_div, hmul] at hdiv
    exact hdiv
  exact hhalf.le.trans <|
    div_le_div_of_nonneg_left hR.le (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) ≤ 32)

/-- The same factor-16 room leaves half the outer radius above half the inner one. -/
private theorem sixteen_room_half_le_half {r R : ℝ} (hR : 0 < R)
    (h : 16 * r < R) : r / 2 ≤ R / 2 :=
  (sixteen_room_half_le_quarter hR h).trans <|
    div_le_div_of_nonneg_left hR.le (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 4)

/- Take threshold max(stableThreshold S,B.threshold), input amplitude
B.inputRadius/2, and parameter slack B.parameterRadius/2. The positive
library radii and their factor-16 room inequalities prove the actual
StRoom fields and compatibility of its unchanged kernel certificate. -/
/-- The chosen primitive bounds admit a genuine stable kernel room,
before its primitive library is selected.
Source: 07-regular.tex:41–45,119–146,205–219,305–332. -/
theorem compatibleRoom_exists {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) : Nonempty (CompatibleRoom B) := by
  let M : StRoom S := {
    thr := max (stableThreshold S) B.threshold
    amp := B.inputRadius / 2
    slack := B.parameterRadius / 2
    thr_ge := le_max_left _ _
    amp_pos := half_pos B.input_positive
    amp_le := sixteen_room_half_le_quarter S.stateRadius_positive
      (lt_of_lt_of_le B.input_room (min_le_left _ _))
    slack_pos := half_pos B.parameter_positive
    slack_le := sixteen_room_half_le_half S.parameterRadius_positive
      (lt_of_lt_of_le B.parameter_room (min_le_left _ _))
  }
  refine ⟨{ room := M, compatible := ?_ }⟩
  dsimp only [StableLibrarySize.Compatible]
  exact ⟨le_max_right (stableThreshold S) B.threshold,
    half_le_self B.input_positive.le, half_le_self B.parameter_positive.le⟩

end Hilbert16.TerminalAtlas.PrimaryClock
