import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.MixedLayers.Charge.TransitionDefs
import Hilbert16.Separation.GoodPhase
/-! # An outward room segment gives an inward real-detuning margin -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.Separation

/-- Every fringe point has the complete outward segment of one side width inside its original
room. No bound on the top of the room is needed. -/
theorem outward_segment_in_room {sign : Bool} (B : BandRoom sign) {z : ℂ}
    (hz : z ∈ B.fringe) {w : ℝ} (hw : w ≤ B.sideWidth z.re) :
    ∀ v ∈ Icc (signedHeight sign z) (signedHeight sign z + w),
      atHeight sign z.re v ∈ B.domain := by
  intro v hv
  apply (atHeight_mem_band_iff B z.re v).mpr
  have hord := B.ordered z.re hz.1.1
  exact ⟨hz.1.1, hz.1.2.1.trans_le hv.1, by linarith [hz.2.2, hv.2, hord.2.2]⟩

/-- Comparing with an outward point where the real detuning is still admissible converts a
decrease in the leading real clock into an absolute margin at the original point. -/
theorem real_detuning_margin_of_outward (L₀ L₁ H₀ H₁ δ d e : ℝ)
    (hδ : 0 ≤ δ) (hdom : |H₁| < δ * L₁)
    (hL : d ≤ L₀ - L₁) (hH : |H₀ - H₁| ≤ e) :
    δ * d - e < δ * L₀ - |H₀| := by
  have htri : |H₀| ≤ |H₁| + e := by
    calc
      |H₀| = |H₁ + (H₀ - H₁)| := by congr 1; ring
      _ ≤ |H₁| + |H₀ - H₁| := abs_add_le _ _
      _ ≤ |H₁| + e := add_le_add le_rfl hH
  have hmul := mul_le_mul_of_nonneg_left hL hδ
  nlinarith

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
