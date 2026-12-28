import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerFamily
import Hilbert16.Blueprint.Controls
/-!
# Inner families with a state parameter

The fixed-side coefficients of the residual transformation at the inner point depend on the state `u`, an independent argument that is
later replaced by the pure-left inverse `H₀` (an inner factor) and by the higher coefficients of the initial state
(`06-additive.tex:1162–1176`: "first evaluate these entries with `u` independent; then substitute `H₀`"). A parametric inner family has
the properties of an inner function uniformly in `u ∈ ball c ρ`, without infinite-anchor jets (these are produced after substitution,
`exists_slowChargeInner_of_family`).
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner SlowChargeInnerLink InnerValid chargeArguments)
open scoped BigOperators

/-- An inner family with a state parameter `u ∈ ball center radius`. Source: `06-additive.tex:1162–1176`. -/
structure SlowChargeInnerParam {a : ℕ} (d : ℕ) (r θ₀ α₀ : ℝ) (room : Set (ComplexSpace a)) (upper : Bool) where
  center : ℂ
  radius : ℝ
  radius_pos : 0 < radius
  inner : ℝ → ℂ → ℂ → ComplexSpace a → ℂ → ℂ
  innerFormal : ℕ → ℂ → ComplexSpace a → ℂ → ℂ
  formalRadius : ℝ
  formalRadius_gt : 4 * r < formalRadius
  gevrey : ℝ
  one_le_gevrey : 1 ≤ gevrey
  inner_analytic : ∀ R : ℝ, AnalyticOnNhd ℂ
    (fun p : ℂ × ℂ × ComplexSpace a × ℂ => inner R p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧ ‖p.2.1‖ < 2 * r ∧ p.2.2.1 ∈ room ∧
      ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖ ∧ p.2.2.2 ∈ Metric.ball center radius}
  inner_bound : ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
    u ∈ Metric.ball center radius → ‖inner R q z w u‖ ≤ gevrey
  inner_anchor : ∃ c A P' : ℝ, 0 < c ∧ 0 < A ∧ 0 < P' ∧
    ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ), 1 ≤ R → R ≤ R' → R' ≤ 2 * R →
      q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room → ‖z‖ ^ d * R' < 128 * ‖q‖ →
      u ∈ Metric.ball center radius →
        ‖inner R q z w u - inner R' q z w u‖ ≤ A * (1 + R) ^ P' * Real.exp (-c * R)
  innerFormal_analytic : ∀ k, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a × ℂ => innerFormal k p.1 p.2.1 p.2.2)
    (Metric.ball 0 formalRadius ×ˢ room ×ˢ Metric.ball center radius)
  innerFormal_bound : ∀ (k : ℕ) (z : ℂ) (w : ComplexSpace a) (u : ℂ), ‖z‖ < formalRadius → w ∈ room →
    u ∈ Metric.ball center radius → ‖innerFormal k z w u‖ ≤ gevrey ^ (k + 1) * (k.factorial : ℝ)
  inner_formal : ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      u ∈ Metric.ball center radius →
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖inner R q z w u - ∑ k ∈ Finset.range J, innerFormal k z w u * q⁻¹ ^ k‖ ≤ constant * Real.exp (-(decay * ‖q‖))

/-- The link of a parametric inner family to an actual state-dependent inner quantity, uniformly in the state. -/
def SlowChargeInnerParamLink {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} (s₀ : ℝ) {room : Set (ComplexSpace a)} {upper : Bool}
    (I : SlowChargeInnerParam d r θ₀ α₀ room upper) (f : ℝ → ℂ → ℂ → ComplexSpace a → ℂ → ℂ) : Prop :=
  ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R → ∀ u ∈ Metric.ball I.center I.radius,
        ‖f R q Q w u - I.inner R q (chargeArguments d q Q 0) w u‖ ≤ constant * Real.exp (-(decay * ‖Q‖))

end Hilbert16.AdditiveB
