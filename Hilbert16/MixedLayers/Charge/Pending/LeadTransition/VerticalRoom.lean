import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.MixedLayers.Charge.TransitionDefs
/-! # An outward room segment gives an inward real-detuning margin -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.Separation

/-- An absolute real-detuning margin survives bounded motion of both real clock components. -/
theorem real_detuning_of_margin (L₀ L H₀ H δ rL rH : ℝ) (hδ : 0 ≤ δ)
    (hmargin : δ * rL + rH < δ * L₀ - |H₀|)
    (hL : |L - L₀| ≤ rL) (hH : |H - H₀| ≤ rH) :
    |H| < δ * L := by
  have htri : |H| ≤ |H₀| + rH := by
    calc
      |H| = |H₀ + (H - H₀)| := by congr 1; ring
      _ ≤ |H₀| + |H - H₀| := abs_add_le _ _
      _ ≤ |H₀| + rH := add_le_add le_rfl hH
  have hlo := (abs_le.mp hL).1
  have hmul := mul_le_mul_of_nonneg_left hlo hδ
  nlinarith

end Hilbert16.MixedLayers.ChargeLeadTransition
