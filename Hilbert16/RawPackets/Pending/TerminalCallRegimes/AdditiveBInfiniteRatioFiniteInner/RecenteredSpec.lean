import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.AdditiveBWorkingRoom
/-! # Smaller additive source boxes around interior reference values

The analytic field and all profile lists are retained literally. Only the
state and ordinary centers and their radii change.
Source: 06-additive.tex:62–86; 10-terminal.tex:973–989.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Hilbert16.Blueprint

private theorem complex_state_margin {c w R : ℝ} (hw : |w - c| < R)
    {z : ℂ} (hz : ‖z - (w : ℂ)‖ < (R - |w - c|) / 2) :
    ‖z - (c : ℂ)‖ < R := by
  have h : ‖z - (c : ℂ)‖ ≤ ‖z - (w : ℂ)‖ + ‖(w : ℂ) - (c : ℂ)‖ := by
    simpa only [dist_eq_norm] using dist_triangle z (w : ℂ) (c : ℂ)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  linarith only [h, hz, hw]

private theorem complex_parameter_margin {p : ℕ} {c w : Space p} {R : ℝ}
    (hw : ‖w - c‖ < R) {z : ComplexSpace p}
    (hz : ‖z - complexify w‖ < (R - ‖w - c‖) / 2) :
    ‖z - complexify c‖ < R := by
  have heq : complexify w - complexify c = complexify (w - c) := by
    ext i
    simp [complexify, Complex.ofReal_sub]
  have hn : ‖complexify (w - c)‖ = ‖w - c‖ := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (w - c))).mpr
      intro i
      simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using
        norm_le_pi_norm (w - c) i
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify (w - c)))).mpr
      intro i
      simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using
        norm_le_pi_norm (complexify (w - c)) i
  have h : ‖z - complexify c‖ ≤ ‖z - complexify w‖ + ‖complexify w - complexify c‖ := by
    simpa only [dist_eq_norm] using dist_triangle z (complexify w) (complexify c)
  rw [heq, hn] at h
  linarith only [h, hz, hw]

/-- Interior reference values give strictly smaller source boxes for the
same residual analytic field and the same independent signed profiles. -/
def recenteredSpec (S : AdditiveBSpec) (w : ℝ) (η : Space S.ordinaryDimension)
    (hw : |w - S.stateCenter| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) : AdditiveBSpec where
  slow := S.slow
  left := S.left
  right := S.right
  leftPower := S.leftPower
  rightPower := S.rightPower
  ordinaryDimension := S.ordinaryDimension
  field := S.field
  stateCenter := w
  stateRadius := (S.stateRadius - |w - S.stateCenter|) / 2
  stateRadius_positive := half_pos (sub_pos.mpr hw)
  parameterCenter := η
  parameterRadius := (S.parameterRadius - ‖η - S.parameterCenter‖) / 2
  parameterRadius_positive := half_pos (sub_pos.mpr hη)
  profileRadius := S.profileRadius
  profileRadius_positive := S.profileRadius_positive
  larger_room := fun X E H z α hX hE hH hz hα =>
    S.larger_room X E H z α hX hE hH
      (complex_state_margin hw hz) (complex_parameter_margin hη hα)
  zero_fast := fun X z α hX hz hα =>
    S.zero_fast X z α hX (complex_state_margin hw hz) (complex_parameter_margin hη hα)

end Hilbert16.RawPackets.AdditiveBActionNormalization
