import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedDampedLibrarySize
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastCentralPassage.Room
/-!
# Input rooms of the mixed libraries

The input rooms of the mixed libraries are a fixed fraction, depending only on
the room data, of the tree-coefficient room (and of the chart room when damped).

Source: `08-mixed.tex:1426–1491`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The fraction of the tree and chart rooms used as the input room of the
mixed libraries; it depends only on the room data: the tree weights, homogeneous in
the fast coordinates of degree at least the event count, then pay the contour base
once per event. Source: `08-mixed.tex:1426–1491`. -/
def mixedRoomFraction (D : MixedRoomData) : ℝ := 1 / (64 * mixedContourBase D)

theorem mixedRoomFraction_pos (D : MixedRoomData) : 0 < mixedRoomFraction D := by
  have := one_le_mixedContourBase D
  unfold mixedRoomFraction; positivity

theorem mixedRoomFraction_le (D : MixedRoomData) : mixedRoomFraction D ≤ 1 / 32 := by
  have := one_le_mixedContourBase D
  unfold mixedRoomFraction
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The input room of an undamped mixed library: the fixed fraction of the
tree-coefficient room. -/
def mixedTreeSize {S : MixedSpec} (G : MixedTreeCoefficients S) : MixedTreeLibrarySize G where
  amplitude := mixedRoomFraction (mixedRoomData S) * G.amplitude
  amplitude_positive := mul_pos (mixedRoomFraction_pos _) G.amplitude_positive
  amplitude_inside := by
    have := G.amplitude_inside; have := G.amplitude_positive
    have := mixedRoomFraction_pos (mixedRoomData S); have := mixedRoomFraction_le (mixedRoomData S); nlinarith
  inputRadius := mixedRoomFraction (mixedRoomData S) * G.inputRadius
  input_positive := mul_pos (mixedRoomFraction_pos _) G.input_positive
  input_inside := by
    have := G.input_inside; have := G.input_positive
    have := mixedRoomFraction_pos (mixedRoomData S); have := mixedRoomFraction_le (mixedRoomData S); nlinarith
  parameterRadius := mixedRoomFraction (mixedRoomData S) * G.parameterRadius
  parameter_positive := mul_pos (mixedRoomFraction_pos _) G.parameter_positive
  parameter_inside := by
    have := G.parameter_inside; have := G.parameter_positive
    have := mixedRoomFraction_pos (mixedRoomData S); have := mixedRoomFraction_le (mixedRoomData S); nlinarith
  tree_amplitude := by have := G.amplitude_positive; have := mixedRoomFraction_pos (mixedRoomData S); have := mixedRoomFraction_le (mixedRoomData S); nlinarith
  tree_input := by have := G.input_positive; have := mixedRoomFraction_pos (mixedRoomData S); have := mixedRoomFraction_le (mixedRoomData S); nlinarith
  tree_parameter := by have := G.parameter_positive; have := mixedRoomFraction_pos (mixedRoomData S); have := mixedRoomFraction_le (mixedRoomData S); nlinarith

/-- The input room of a damped mixed library: the fixed fraction of the smaller
of the tree-coefficient and chart rooms; the amplitude is also capped by the amplitude room of the
continued fast-damping passage (`08-mixed.tex:261–305`). -/
def mixedDampedSize {S : MixedSpec} (G : MixedTreeCoefficients S) (Φ : MixedFastChartLibrary S) :
    MixedDampedLibrarySize G Φ where
  amplitude := mixedRoomFraction (mixedRoomData S) * min (min G.amplitude Φ.amplitude) (mixedFastPassageAmplitude (mixedRoomData S))
  amplitude_positive := mul_pos (mixedRoomFraction_pos _) (lt_min (lt_min G.amplitude_positive Φ.amplitude_positive) (mixedFastPassageAmplitude_pos S))
  amplitude_inside := by
    have := G.amplitude_inside
    have : min (min G.amplitude Φ.amplitude) (mixedFastPassageAmplitude (mixedRoomData S)) ≤ G.amplitude := (min_le_left _ _).trans (min_le_left _ _)
    have := lt_min (lt_min G.amplitude_positive Φ.amplitude_positive) (mixedFastPassageAmplitude_pos S)
    have := mixedRoomFraction_pos (mixedRoomData S); have := mixedRoomFraction_le (mixedRoomData S); nlinarith
  inputRadius := mixedRoomFraction (mixedRoomData S) * min G.inputRadius Φ.stateRadius
  input_positive := mul_pos (mixedRoomFraction_pos _) (lt_min G.input_positive Φ.state_positive)
  input_inside := by
    have := G.input_inside; have := min_le_left G.inputRadius Φ.stateRadius
    have := lt_min G.input_positive Φ.state_positive
    have := mixedRoomFraction_pos (mixedRoomData S); have := mixedRoomFraction_le (mixedRoomData S); nlinarith
  parameterRadius := mixedRoomFraction (mixedRoomData S) * min G.parameterRadius Φ.parameterRadius
  parameter_positive := mul_pos (mixedRoomFraction_pos _) (lt_min G.parameter_positive Φ.parameter_positive)
  parameter_inside := by
    have := G.parameter_inside; have := min_le_left G.parameterRadius Φ.parameterRadius
    have := lt_min G.parameter_positive Φ.parameter_positive
    have := mixedRoomFraction_pos (mixedRoomData S); have := mixedRoomFraction_le (mixedRoomData S); nlinarith
  tree_amplitude := by
    have : min (min G.amplitude Φ.amplitude) (mixedFastPassageAmplitude (mixedRoomData S)) ≤ G.amplitude := (min_le_left _ _).trans (min_le_left _ _)
    have := lt_min (lt_min G.amplitude_positive Φ.amplitude_positive) (mixedFastPassageAmplitude_pos S)
    have := mixedRoomFraction_pos (mixedRoomData S); have := mixedRoomFraction_le (mixedRoomData S); nlinarith
  tree_input := by
    have := min_le_left G.inputRadius Φ.stateRadius; have := lt_min G.input_positive Φ.state_positive
    have := mixedRoomFraction_pos (mixedRoomData S); have := mixedRoomFraction_le (mixedRoomData S); nlinarith
  tree_parameter := by
    have := min_le_left G.parameterRadius Φ.parameterRadius
    have := lt_min G.parameter_positive Φ.parameter_positive
    have := mixedRoomFraction_pos (mixedRoomData S); have := mixedRoomFraction_le (mixedRoomData S); nlinarith
  chart_amplitude := by
    have : min (min G.amplitude Φ.amplitude) (mixedFastPassageAmplitude (mixedRoomData S)) ≤ Φ.amplitude := (min_le_left _ _).trans (min_le_right _ _)
    have := lt_min (lt_min G.amplitude_positive Φ.amplitude_positive) (mixedFastPassageAmplitude_pos S)
    have := mixedRoomFraction_pos (mixedRoomData S); have := mixedRoomFraction_le (mixedRoomData S); nlinarith
  chart_input := by
    have := min_le_right G.inputRadius Φ.stateRadius; have := lt_min G.input_positive Φ.state_positive
    have := mixedRoomFraction_pos (mixedRoomData S); have := mixedRoomFraction_le (mixedRoomData S); nlinarith
  chart_parameter := by
    have := min_le_right G.parameterRadius Φ.parameterRadius
    have := lt_min G.parameter_positive Φ.parameter_positive
    have := mixedRoomFraction_pos (mixedRoomData S); have := mixedRoomFraction_le (mixedRoomData S); nlinarith

/-- The fraction of the smaller of the tree and chart amplitudes guaranteed by the damped input room: the room
fraction, reduced by the passage amplitude against the profile radius. It depends only on the room data.
Source: `08-mixed.tex:261–305,1426–1491`. -/
def mixedDampedFraction (D : MixedRoomData) : ℝ :=
  if 0 < mixedFastPassageAmplitude D ∧ 0 < D.profileRadius then
    mixedRoomFraction D * min 1 (16 * mixedFastPassageAmplitude D / D.profileRadius)
  else mixedRoomFraction D

theorem mixedDampedFraction_pos (D : MixedRoomData) : 0 < mixedDampedFraction D := by
  unfold mixedDampedFraction
  split_ifs with h
  · exact mul_pos (mixedRoomFraction_pos D) (lt_min one_pos (div_pos (by linarith [h.1]) h.2))
  · exact mixedRoomFraction_pos D

theorem mixedDampedFraction_le (D : MixedRoomData) : mixedDampedFraction D ≤ mixedRoomFraction D := by
  unfold mixedDampedFraction
  split_ifs
  · exact mul_le_of_le_one_right (mixedRoomFraction_pos D).le (min_le_left _ _)
  · exact le_rfl

/-- The damped amplitude room contains the guaranteed fraction of the smaller of the tree and chart
amplitudes. -/
theorem mixedDampedFraction_amplitude_le {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Φ : MixedFastChartLibrary S) :
    mixedDampedFraction (mixedRoomData S) * min G.amplitude Φ.amplitude ≤ (mixedDampedSize G Φ).amplitude := by
  have ha := mixedFastPassageAmplitude_pos S
  have hP : 0 < (mixedRoomData S).profileRadius := S.profileRadius_positive
  have hf := mixedRoomFraction_pos (mixedRoomData S)
  have hm : 0 < min G.amplitude Φ.amplitude := lt_min G.amplitude_positive Φ.amplitude_positive
  have hmP : 16 * min G.amplitude Φ.amplitude < (mixedRoomData S).profileRadius := by
    have h1 := min_le_left G.amplitude Φ.amplitude
    have h2 : 16 * G.amplitude < S.profileRadius := G.amplitude_inside
    show 16 * min G.amplitude Φ.amplitude < S.profileRadius
    linarith
  unfold mixedDampedFraction
  rw [if_pos ⟨ha, hP⟩, mul_assoc]
  show mixedRoomFraction (mixedRoomData S) *
      (min 1 (16 * mixedFastPassageAmplitude (mixedRoomData S) / (mixedRoomData S).profileRadius) *
        min G.amplitude Φ.amplitude) ≤
    mixedRoomFraction (mixedRoomData S) *
      min (min G.amplitude Φ.amplitude) (mixedFastPassageAmplitude (mixedRoomData S))
  apply mul_le_mul_of_nonneg_left _ hf.le
  apply le_min
  · calc min 1 (16 * mixedFastPassageAmplitude (mixedRoomData S) / (mixedRoomData S).profileRadius) *
          min G.amplitude Φ.amplitude ≤ 1 * min G.amplitude Φ.amplitude :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hm.le
      _ = min G.amplitude Φ.amplitude := one_mul _
  · calc min 1 (16 * mixedFastPassageAmplitude (mixedRoomData S) / (mixedRoomData S).profileRadius) *
          min G.amplitude Φ.amplitude ≤
        16 * mixedFastPassageAmplitude (mixedRoomData S) / (mixedRoomData S).profileRadius *
          min G.amplitude Φ.amplitude := mul_le_mul_of_nonneg_right (min_le_right _ _) hm.le
      _ ≤ 16 * mixedFastPassageAmplitude (mixedRoomData S) / (mixedRoomData S).profileRadius *
          ((mixedRoomData S).profileRadius / 16) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_pos (by linarith) hP).le
      _ = mixedFastPassageAmplitude (mixedRoomData S) := by
        have hP0 : (mixedRoomData S).profileRadius ≠ 0 := hP.ne'
        field_simp

/-- A certificate compatible with the damped input room is compatible with the
tree input room. -/
theorem mixedDampedSize_compatible {S : MixedSpec} {G : MixedTreeCoefficients S}
    {Φ : MixedFastChartLibrary S} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
    (hC : (mixedDampedSize G Φ).Compatible C) : (mixedTreeSize G).Compatible C := by
  obtain ⟨h1, h2, h3⟩ := hC
  have hκ := (mixedRoomFraction_pos (mixedRoomData S)).le
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
  · exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) hκ
  · exact mul_le_mul_of_nonneg_left (min_le_left _ _) hκ
  · exact mul_le_mul_of_nonneg_left (min_le_left _ _) hκ

/-- A certificate compatible with the tree input room has its sizes at most `1/32`
of the tree room. -/
theorem mixedTreeSize_compatible_bounds {S : MixedSpec} {G : MixedTreeCoefficients S}
    {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S} (hC : (mixedTreeSize G).Compatible C) :
    C.amplitude ≤ G.amplitude / 32 ∧ C.inputRadius ≤ G.inputRadius / 32 ∧
      C.parameterSlack ≤ G.parameterRadius / 32 := by
  obtain ⟨h1, h2, h3⟩ := hC
  have hf := mixedRoomFraction_le (mixedRoomData S)
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
  · show mixedRoomFraction _ * G.amplitude ≤ G.amplitude / 32
    have := G.amplitude_positive; nlinarith
  · show mixedRoomFraction _ * G.inputRadius ≤ G.inputRadius / 32
    have := G.input_positive; nlinarith
  · show mixedRoomFraction _ * G.parameterRadius ≤ G.parameterRadius / 32
    have := G.parameter_positive; nlinarith

end Hilbert16.MixedLayers
