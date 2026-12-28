import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Factors
import Hilbert16.Blueprint.Controls
/-! # Neighbouring anchors of the fringe coefficients built from the factors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers (smallTaylorCoeff)
open scoped BigOperators

namespace SlowChargeFactors

variable {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
  {F : ℂ → ℂ → ComplexSpace a → ℂ}

/-- Neighbouring anchors `R ≤ R' ≤ 2 R` change the fringe coefficients by `e^{-c R}` with a fixed
polynomial loss.
Proof sketch: `fringeCoeff j R - fringeCoeff j R' = outer j · (inner R - inner R')`; take `G := Φ.gevrey`
and `c A P` from `Φ.inner_anchor` (its premises: `‖ζ 0‖ < 2 r` from `ζ ∈ ball 0 (2 r)`, the cap at `R'`);
`‖outer j‖ ≤ G ^ (j + 1) j!` (`Φ.outer_bound`). Source: `06-additive.tex:780–781,970–976`. -/
theorem exists_fringeCoeff_anchor (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) :
    ∃ G c A P : ℝ, 0 < G ∧ 0 < c ∧ 0 < A ∧ 0 < P ∧
      ∀ (j : ℕ) (R R' : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
        1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball 0 (2 * r) →
        w ∈ room → ‖ζ 0‖ ^ d * R' < 128 * ‖q‖ →
          ‖Φ.fringeCoeff j R q ζ w - Φ.fringeCoeff j R' q ζ w‖ ≤
            A * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P * Real.exp (-c * R) := by
  obtain ⟨c, A, P, hc, hA, hP, hanchor⟩ := Φ.inner_anchor
  have hG : (0 : ℝ) < Φ.gevrey := lt_of_lt_of_le one_pos Φ.one_le_gevrey
  refine ⟨Φ.gevrey, c, A, P, hG, hc, hA, hP, ?_⟩
  intro j R R' q ζ w hR hRR' hR'2 hq hqR hζ hw hcap
  have hz : ‖ζ 0‖ < 2 * r := lt_of_le_of_lt (norm_le_pi_norm ζ 0) (mem_ball_zero_iff.mp hζ)
  have houter : ‖Φ.outer j q ζ w‖ ≤ Φ.gevrey ^ (j + 1) * (j.factorial : ℝ) :=
    Φ.outer_bound j q ζ w hq hζ hw
  have hinner : ‖Φ.inner R q (ζ 0) w - Φ.inner R' q (ζ 0) w‖ ≤
      A * (1 + R) ^ P * Real.exp (-c * R) :=
    hanchor R R' q (ζ 0) w hR hRR' hR'2 hq hqR hz hw hcap
  have hb : (0 : ℝ) ≤ Φ.gevrey ^ (j + 1) * (j.factorial : ℝ) :=
    mul_nonneg (pow_nonneg hG.le _) (Nat.cast_nonneg _)
  have key : ‖Φ.outer j q ζ w‖ * ‖Φ.inner R q (ζ 0) w - Φ.inner R' q (ζ 0) w‖ ≤
      (Φ.gevrey ^ (j + 1) * (j.factorial : ℝ)) * (A * (1 + R) ^ P * Real.exp (-c * R)) :=
    mul_le_mul houter hinner (norm_nonneg _) hb
  have hdiff : Φ.fringeCoeff j R q ζ w - Φ.fringeCoeff j R' q ζ w =
      Φ.outer j q ζ w * (Φ.inner R q (ζ 0) w - Φ.inner R' q (ζ 0) w) := by
    unfold fringeCoeff
    ring
  rw [hdiff, norm_mul]
  refine key.trans (le_of_eq ?_)
  ring

end SlowChargeFactors

end Hilbert16.AdditiveA
