import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Factors
import Hilbert16.Blueprint.Controls
/-! # Gevrey bound of the fringe coefficients built from the factors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers (smallTaylorCoeff)
open scoped BigOperators

namespace SlowChargeFactors

variable {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
  {F : ℂ → ℂ → ComplexSpace a → ℂ}

/-- The fringe coefficients are bounded by `G ^ (j + 1) j!` on the capped fringe room.
Proof sketch: `G := Φ.gevrey ^ 2`; `‖outer j‖ ≤ g ^ (j + 1) j!` (`Φ.outer_bound`), `‖inner‖ ≤ g`
(`Φ.inner_bound`, with `‖ζ 0‖ ≤ ‖ζ‖ < 2 r`), and `g ^ (j + 1) * g ≤ (g ^ 2) ^ (j + 1)` since `1 ≤ g`.
Source: `06-additive.tex:778–779,1173–1196`. -/
theorem exists_fringeCoeff_bound (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) :
    ∃ G : ℝ, 0 < G ∧
      ∀ (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball 0 (2 * r) →
          w ∈ room → ‖ζ 0‖ ^ d * R < 128 * ‖q‖ →
            ‖Φ.fringeCoeff j R q ζ w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ) := by
  have hg : (1 : ℝ) ≤ Φ.gevrey := Φ.one_le_gevrey
  have hpos : (0 : ℝ) < Φ.gevrey := by linarith
  refine ⟨Φ.gevrey ^ 2, pow_pos hpos 2, ?_⟩
  intro j R q ζ w hq hqR hζ hw hcap
  have hζ0 : ‖ζ 0‖ < 2 * r :=
    (norm_le_pi_norm ζ 0).trans_lt (mem_ball_zero_iff.mp hζ)
  have hout := Φ.outer_bound j q ζ w hq hζ hw
  have hin := Φ.inner_bound R q (ζ 0) w hq hqR hζ0 hw hcap
  have hfac : (0 : ℝ) ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
  have hnn : (0 : ℝ) ≤ Φ.gevrey ^ (j + 1) * (j.factorial : ℝ) :=
    mul_nonneg (pow_nonneg hpos.le _) hfac
  unfold fringeCoeff
  rw [norm_mul]
  calc ‖Φ.outer j q ζ w‖ * ‖Φ.inner R q (ζ 0) w‖
      ≤ (Φ.gevrey ^ (j + 1) * (j.factorial : ℝ)) * Φ.gevrey :=
        mul_le_mul hout hin (norm_nonneg _) hnn
    _ = Φ.gevrey ^ (j + 2) * (j.factorial : ℝ) := by ring
    _ ≤ (Φ.gevrey ^ 2) ^ (j + 1) * (j.factorial : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hfac
        rw [← pow_mul]
        exact pow_le_pow_right₀ hg (by omega)

end SlowChargeFactors

end Hilbert16.AdditiveA
