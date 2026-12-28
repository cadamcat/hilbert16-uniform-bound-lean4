import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.PowerAnnuli.LayerLarge.FieldDefs
import Hilbert16.TerminalModels.ComplexActionProfiles
/-!
# Residual layer field: `lyValue_bounded`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalModels

variable {k r : ℕ}

/- Proof sketch. On the domain `‖lyFactor σ w‖ < 4` and both residual arguments lie in
`G.domain`, so `‖G.value (lyMap ..) - G.value (lyMap0 ..)‖ ≤ 2 G.bound` (`G.bounded`, triangle
inequality); `‖(c : ℂ)‖ = |c|`; multiply (`norm_mul`, `mul_le_mul`). -/
/-- The residual layer field is bounded on its domain. -/
theorem lyValue_bounded (G : BoundedAnalyticField (k + (r + 1) + 1)) (a b : Fin r → ℚ)
    (σ : Bool) (c : ℝ) :
    ∀ w ∈ lyDomain G a b σ, ‖lyValue G a b σ c w‖ ≤ |c| * 4 * (2 * G.bound) := by
  intro w hw
  have hfactor : ‖lyFactor σ w‖ ≤ 4 := le_of_lt hw.2.2.1
  have hfirst : ‖G.value (lyMap a b σ w)‖ ≤ G.bound :=
    G.bounded _ hw.2.2.2.1
  have hsecond : ‖G.value (lyMap0 a b σ w)‖ ≤ G.bound :=
    G.bounded _ hw.2.2.2.2
  have hdiff :
      ‖G.value (lyMap a b σ w) - G.value (lyMap0 a b σ w)‖ ≤ 2 * G.bound := by
    calc
      ‖G.value (lyMap a b σ w) - G.value (lyMap0 a b σ w)‖ ≤
          ‖G.value (lyMap a b σ w)‖ + ‖G.value (lyMap0 a b σ w)‖ := norm_sub_le _ _
      _ ≤ G.bound + G.bound := add_le_add hfirst hsecond
      _ = 2 * G.bound := by ring
  have hc : 0 ≤ |c| := abs_nonneg c
  have hscale : 0 ≤ |c| * 4 := mul_nonneg hc (by norm_num)
  calc
    ‖lyValue G a b σ c w‖ = |c| * ‖lyFactor σ w‖ *
        ‖G.value (lyMap a b σ w) - G.value (lyMap0 a b σ w)‖ := by
      simp [lyValue, norm_mul]
    _ ≤ |c| * 4 * (2 * G.bound) := by
      calc
        |c| * ‖lyFactor σ w‖ *
            ‖G.value (lyMap a b σ w) - G.value (lyMap0 a b σ w)‖ ≤
            |c| * 4 *
              ‖G.value (lyMap a b σ w) - G.value (lyMap0 a b σ w)‖ := by
          calc
            _ = (|c| * ‖lyFactor σ w‖) *
                ‖G.value (lyMap a b σ w) - G.value (lyMap0 a b σ w)‖ := by ring
            _ ≤ (|c| * 4) *
                ‖G.value (lyMap a b σ w) - G.value (lyMap0 a b σ w)‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hfactor hc) (norm_nonneg _)
            _ = |c| * 4 *
                ‖G.value (lyMap a b σ w) - G.value (lyMap0 a b σ w)‖ := by ring
        _ ≤ |c| * 4 * (2 * G.bound) := mul_le_mul_of_nonneg_left hdiff hscale

end Hilbert16.PowerAnnuli
