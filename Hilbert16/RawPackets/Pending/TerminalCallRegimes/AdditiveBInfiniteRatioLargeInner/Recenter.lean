import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.UniformMiddle
/-! # Independent residual rooms about the selected ordinary limits

The original holomorphic field and all signed profiles are retained. Smaller
state and parameter disks about the selected limits lie inside the original
analytic boxes, before any clock or profile ties are imposed.
Source: 10-terminal.tex:973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

private theorem complexify_norm {n : ℕ} (x : Space n) : ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using
      norm_le_pi_norm (complexify x) j

private theorem recenter_state_room (S : AdditiveBSpec) (w : ℝ)
    (hw : |w - S.stateCenter| < S.stateRadius) (z : ℂ)
    (hz : ‖z - (w : ℂ)‖ < (S.stateRadius - |w - S.stateCenter|) / 2) :
    ‖z - (S.stateCenter : ℂ)‖ < S.stateRadius := by
  have heq : ‖(w : ℂ) - (S.stateCenter : ℂ)‖ = |w - S.stateCenter| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hb : ‖z - (S.stateCenter : ℂ)‖ ≤ ‖z - (w : ℂ)‖ + |w - S.stateCenter| := by
    rw [← heq]
    calc
      _ = ‖(z - (w : ℂ)) + ((w : ℂ) - (S.stateCenter : ℂ))‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  linarith only [hb, hz, hw]

private theorem recenter_parameter_room (S : AdditiveBSpec) (η : Space S.ordinaryDimension)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) (α : ComplexSpace S.ordinaryDimension)
    (hα : ‖α - complexify η‖ < (S.parameterRadius - ‖η - S.parameterCenter‖) / 2) :
    ‖α - complexify S.parameterCenter‖ < S.parameterRadius := by
  have heq : complexify η - complexify S.parameterCenter = complexify (η - S.parameterCenter) := by
    ext j
    simp [complexify, Complex.ofReal_sub]
  have hb : ‖α - complexify S.parameterCenter‖ ≤
      ‖α - complexify η‖ + ‖η - S.parameterCenter‖ := by
    calc
      _ = ‖(α - complexify η) + (complexify η - complexify S.parameterCenter)‖ := by
        congr 1
        abel
      _ ≤ ‖α - complexify η‖ + ‖complexify η - complexify S.parameterCenter‖ := norm_add_le _ _
      _ = _ := by rw [heq, complexify_norm]
  linarith only [hb, hα, hη]

/-- A selected interior state and ordinary parameter give a new independent
residual specification with the same field and signed profiles.
Source: 10-terminal.tex:973–1029. -/
def recenterResidualSpec (S : AdditiveBSpec) (w : ℝ) (η : Space S.ordinaryDimension)
    (hw : |w - S.stateCenter| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) : AdditiveBSpec :=
  { S with
    stateCenter := w
    stateRadius := (S.stateRadius - |w - S.stateCenter|) / 2
    stateRadius_positive := half_pos (sub_pos.mpr hw)
    parameterCenter := η
    parameterRadius := (S.parameterRadius - ‖η - S.parameterCenter‖) / 2
    parameterRadius_positive := half_pos (sub_pos.mpr hη)
    larger_room := fun X E H z α hX hE hH hz hα =>
      S.larger_room X E H z α hX hE hH
        (recenter_state_room S w hw z hz) (recenter_parameter_room S η hη α hα)
    zero_fast := fun X z α hX hz hα =>
      S.zero_fast X z α hX
        (recenter_state_room S w hw z hz) (recenter_parameter_room S η hη α hα) }

end Hilbert16.RawPackets.AdditiveBActionNormalization
