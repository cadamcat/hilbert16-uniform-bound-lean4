import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.EveryColumnPrimitiveLibrary
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.CanonicalLibraryAdmissionSources
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Source-backed independent kernels for local additive action

Numerical rooms are chosen after the normalized field and before its
independent arguments. The selected one-rate library keeps chart response
sources on its actual packet arrays. Source: 10-terminal.tex:521–555,973–1029;
11-counting.tex:724–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAnnuli

variable {S : AdditiveBSpec} {reference : ℝ} {χ : Space S.slow.count}
  {η : Space S.ordinaryDimension} {δ M : ℝ}

/-- An actual independent numerical kernel room with its selected source library. -/
structure SegmentKernel (R : SegmentFieldRoom S reference χ η δ M) where
  room : LayerRoom R.spec
  threshold_positive : 0 < room.thr
  library : RetestablePrimitiveLibrary (.layer R.spec (room.certificate threshold_positive))
  sources : PrimitiveLibraryChartCohortSources library

/-- The normalized field constructs its numerical room and source library;
no primitive, compatible certificate or library is supplied as a premise. -/
theorem segmentKernel_exists (R : SegmentFieldRoom S reference χ η δ M) :
    Nonempty (SegmentKernel R) := by
  obtain ⟨A, N, B, hlib⟩ := one_rate_layer_library_family_with_chartCohortSources R.spec
  let i := min B.inputRadius R.spec.base.stateRadius / 2
  let p := min B.parameterRadius R.spec.base.parameterRadius / 2
  have hi : 0 < i := half_pos (lt_min B.input_positive R.spec.base.stateRadius_positive)
  have hp : 0 < p := half_pos (lt_min B.parameter_positive R.spec.base.parameterRadius_positive)
  have hiS : i < R.spec.base.stateRadius := by
    have hmin := min_le_right B.inputRadius R.spec.base.stateRadius
    dsimp only [i]
    linarith [R.spec.base.stateRadius_positive]
  have hpS : p < R.spec.base.parameterRadius := by
    have hmin := min_le_right B.parameterRadius R.spec.base.parameterRadius
    dsimp only [p]
    linarith [R.spec.base.parameterRadius_positive]
  have hiB : i ≤ B.inputRadius := by
    have hmin := min_le_left B.inputRadius R.spec.base.stateRadius
    dsimp only [i]
    linarith [B.input_positive]
  have hpB : p ≤ B.parameterRadius := by
    have hmin := min_le_left B.parameterRadius R.spec.base.parameterRadius
    dsimp only [p]
    linarith [B.parameter_positive]
  obtain ⟨Q, hQ, hQA, hQi, hQp⟩ := LayerRoom.exists_le R.spec R.spec_base_zero
    B.threshold B.amplitude i p (lt_trans zero_lt_one B.threshold_large)
    B.amplitude_positive hi hiS hp hpS
  have hQpos : 0 < Q.thr := by rw [hQ]; exact lt_trans zero_lt_one B.threshold_large
  have hcompatible : B.Compatible (Q.certificate hQpos) := by
    refine ⟨?_, hQA, ?_, ?_⟩
    · change B.threshold ≤ Q.thr
      exact hQ.ge
    · change Q.inRad ≤ B.inputRadius
      rw [hQi]
      exact hiB
    · change Q.pSlack ≤ B.parameterRadius
      rw [hQp]
      exact hpB
  obtain ⟨L, hL⟩ := hlib _ Q.kernel (Q.certificate hQpos) hcompatible
  exact ⟨⟨Q, hQpos, L.library, hL⟩⟩

/-- The same numerical kernel, certificate, working room and selected library. -/
def SegmentKernel.primitive {R : SegmentFieldRoom S reference χ η δ M} (Q : SegmentKernel R) :
    AdmittedPrimitive (1 + (S.left.count + (S.right.count + (1 + parameterCount S)))) :=
  Q.room.admitted Q.threshold_positive Q.library

theorem SegmentKernel.primitive_sources {R : SegmentFieldRoom S reference χ η δ M}
    (Q : SegmentKernel R) : PrimitiveLibraryChartCohortSources Q.primitive.library := Q.sources

end Hilbert16.RawPackets.AdditiveBActionNormalization
