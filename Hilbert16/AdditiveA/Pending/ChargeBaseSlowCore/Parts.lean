import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Factors
import Hilbert16.Blueprint.Controls
/-!
# Outer and inner factors of one damped charge coefficient, separately

`SlowChargeOuter` collects the anchor-free outer series of one charge coefficient (the coefficients
of `Q⁻¹ ^ j`, analytic in the small arguments, with their `q⁻¹` series), `SlowChargeInner` the inner
factor at a finite outer anchor with its `q⁻¹` series and its infinite-anchor profile jets. These are the
two halves of `SlowChargeFactors` without the link to the charge coefficient.
Source: `06-additive.tex:755–1020,1065–1089,1162–1196`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The outer series of one charge coefficient on one lateral determination.
Source: `06-additive.tex:1065–1089,1162–1196,1279–1365`. -/
structure SlowChargeOuter {a : ℕ} (r θ₀ α₀ : ℝ) (room : Set (ComplexSpace a)) (upper : Bool) where
  outer : ℕ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ
  outerFormal : ℕ → ℕ → (Fin 5 → ℂ) → ComplexSpace a → ℂ
  formalRadius : ℝ
  formalRadius_gt : 4 * r < formalRadius
  gevrey : ℝ
  one_le_gevrey : 1 ≤ gevrey
  outer_analytic : ∀ j, AnalyticOnNhd ℂ
    (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => outer j p.1 p.2.1 p.2.2)
    (additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room)
  outer_bound : ∀ (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
    q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ Metric.ball 0 (2 * r) → w ∈ room →
      ‖outer j q ζ w‖ ≤ gevrey ^ (j + 1) * (j.factorial : ℝ)
  outerFormal_analytic : ∀ j k, AnalyticOnNhd ℂ
    (fun p : (Fin 5 → ℂ) × ComplexSpace a => outerFormal j k p.1 p.2)
    (Metric.ball 0 formalRadius ×ˢ room)
  outerFormal_bound : ∀ (j k : ℕ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
    ζ ∈ Metric.ball 0 formalRadius → w ∈ room →
      ‖outerFormal j k ζ w‖ ≤ gevrey ^ (j + k + 1) * (j.factorial : ℝ) * (k.factorial : ℝ)
  outer_formal : ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ Metric.ball 0 (2 * r) → w ∈ room →
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖outer j q ζ w - ∑ k ∈ Finset.range J, outerFormal j k ζ w * q⁻¹ ^ k‖ ≤
          constant * gevrey ^ (j + 1) * (j.factorial : ℝ) * Real.exp (-(decay * ‖q‖))

/-- The inner factor of one charge coefficient at the finite outer anchors, on one lateral
determination. Source: `06-additive.tex:755–1020,1162–1176,1299–1335`. -/
structure SlowChargeInner {a : ℕ} (d : ℕ) (r θ₀ α₀ : ℝ) (room : Set (ComplexSpace a))
    (upper : Bool) where
  inner : ℝ → ℂ → ℂ → ComplexSpace a → ℂ
  innerFormal : ℕ → ℂ → ComplexSpace a → ℂ
  innerInfinite : ℕ → ℂ → ComplexSpace a → ℂ
  formalRadius : ℝ
  formalRadius_gt : 4 * r < formalRadius
  gevrey : ℝ
  one_le_gevrey : 1 ≤ gevrey
  inner_analytic : ∀ R : ℝ, AnalyticOnNhd ℂ
    (fun p : ℂ × ℂ × ComplexSpace a => inner R p.1 p.2.1 p.2.2)
    {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧ ‖p.2.1‖ < 2 * r ∧
      p.2.2 ∈ room ∧ ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖}
  inner_bound : ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a),
    q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
      ‖z‖ ^ d * R < 128 * ‖q‖ → ‖inner R q z w‖ ≤ gevrey
  inner_anchor : ∃ c A P : ℝ, 0 < c ∧ 0 < A ∧ 0 < P ∧
    ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a), 1 ≤ R → R ≤ R' → R' ≤ 2 * R →
      q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
      ‖z‖ ^ d * R' < 128 * ‖q‖ →
        ‖inner R q z w - inner R' q z w‖ ≤ A * (1 + R) ^ P * Real.exp (-c * R)
  innerFormal_analytic : ∀ k, AnalyticOnNhd ℂ
    (fun p : ℂ × ComplexSpace a => innerFormal k p.1 p.2) (Metric.ball 0 formalRadius ×ˢ room)
  innerFormal_bound : ∀ (k : ℕ) (z : ℂ) (w : ComplexSpace a), ‖z‖ < formalRadius → w ∈ room →
    ‖innerFormal k z w‖ ≤ gevrey ^ (k + 1) * (k.factorial : ℝ)
  inner_formal : ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
      ‖z‖ ^ d * R < 128 * ‖q‖ →
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖inner R q z w - ∑ k ∈ Finset.range J, innerFormal k z w * q⁻¹ ^ k‖ ≤
          constant * Real.exp (-(decay * ‖q‖))
  innerInfinite_analytic : ∀ α, AnalyticOnNhd ℂ
    (fun p : ℂ × ComplexSpace a => innerInfinite α p.1 p.2)
    (additiveInnerRoom θ₀ α₀ upper ×ˢ room)
  innerInfinite_bound : ∀ α, ∃ C : ℝ, ∀ (q : ℂ) (w : ComplexSpace a),
    q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room → ‖innerInfinite α q w‖ ≤ C
  inner_infinite : ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < r → w ∈ room →
      ‖z‖ ^ d * R < 128 * ‖q‖ →
        ‖inner R q z w - ∑ α ∈ Finset.range N, innerInfinite α q w * z ^ α‖ ≤
          C * (‖z‖ ^ N + R⁻¹ ^ N)
  infinite_formal : ∀ α : ℕ, ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ (q : ℂ) (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room →
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖innerInfinite α q w - ∑ k ∈ Finset.range J,
            (iteratedDeriv α (fun z => innerFormal k z w) 0 / (α.factorial : ℂ)) * q⁻¹ ^ k‖ ≤
          constant * Real.exp (-(decay * ‖q‖))

end Hilbert16.AdditiveA
