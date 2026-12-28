import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastCentralPassage.Room
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof sketch. From two fields of the constants: `κ.amplitude ≤ mixedFastPassageAmplitude (mixedRoomData S)`
and the coefficient-point bounds `‖fastAmplitudes pt‖ < κ.amplitude`, `‖pt.2.2.1‖ < κ.state`,
`‖pt.2.2.2 - complexify S.parameterCenter‖ < κ.parameter` on the doubled chart ball. Then: the amplitude parts are
coordinates of `fastAmplitudes pt = Fin.append pt.1 pt.2.1` (sup norm); `S.stateCenter = 0` (`S.damped_center h`) and
`κ.state ≤ Φ.stateRadius / 2 < S.stateRadius / 32` (`κ.state_le`, `Φ.state_inside`); `κ.parameter ≤ Φ.parameterRadius / 2 <
S.parameterRadius / 32`. -/
private lemma norm_left_le_norm_fastAmplitudes (pt : MixedCoefficientPoint S) :
    ‖pt.1‖ ≤ ‖fastAmplitudes pt‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  have := norm_le_pi_norm (fastAmplitudes pt) (Fin.castAdd S.right.count i)
  simpa only [fastAmplitudes, Fin.append_left] using this

private lemma norm_right_le_norm_fastAmplitudes (pt : MixedCoefficientPoint S) :
    ‖pt.2.1‖ ≤ ‖fastAmplitudes pt‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  have := norm_le_pi_norm (fastAmplitudes pt) (Fin.natAdd S.left.count i)
  simpa only [fastAmplitudes, Fin.append_right] using this

/-- The coefficient points of the doubled chart ball lie in the inner box of the continued passage.
Source: `08-mixed.tex:261–305,1138–1155`. -/
theorem fastConstants_passage_box (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ) :
    ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius),
      fastCoefficientPoint (fastChartData A) w ∈ mixedFastInnerBox S := by
  intro w hw
  let pt := fastCoefficientPoint (fastChartData A) w
  have hcov := κ.ball_cover w hw
  have hcov_amp : ‖fastAmplitudes pt‖ < κ.amplitude := hcov.1
  have hcov_state : ‖pt.2.2.1‖ < κ.state := hcov.2.1
  have hcov_param : ‖pt.2.2.2 - complexify S.parameterCenter‖ < κ.parameter := hcov.2.2
  have h_amp1 : ‖pt.1‖ < mixedFastPassageAmplitude (mixedRoomData S) :=
    lt_of_le_of_lt (norm_left_le_norm_fastAmplitudes pt) (lt_of_lt_of_le hcov_amp κ.amplitude_passage)
  have h_amp2 : ‖pt.2.1‖ < mixedFastPassageAmplitude (mixedRoomData S) :=
    lt_of_le_of_lt (norm_right_le_norm_fastAmplitudes pt) (lt_of_lt_of_le hcov_amp κ.amplitude_passage)
  have hsc : (S.stateCenter : ℂ) = 0 := by
    have := S.damped_center h
    rw [this]
    simp
  have h_state_norm : ‖pt.2.2.1 - (S.stateCenter : ℂ)‖ = ‖pt.2.2.1‖ := by
    rw [hsc, sub_zero]
  have h_state_bound : κ.state < S.stateRadius / 8 := by
    have h1 := κ.state_le
    have h2 := Φ.state_inside
    have h3 := Φ.state_positive
    linarith
  have h_state : ‖pt.2.2.1 - (S.stateCenter : ℂ)‖ < S.stateRadius / 8 := by
    rw [h_state_norm]
    exact lt_trans hcov_state h_state_bound
  have h_param_bound : κ.parameter < S.parameterRadius / 4 := by
    have h1 := κ.parameter_le
    have h2 := Φ.parameter_inside
    have h3 := Φ.parameter_positive
    linarith
  have h_param : ‖pt.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius / 4 :=
    lt_trans hcov_param h_param_bound
  exact ⟨h_amp1, h_amp2, h_state, h_param⟩

end Hilbert16.MixedLayers
