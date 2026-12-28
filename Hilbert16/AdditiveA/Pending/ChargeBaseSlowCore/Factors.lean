import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.Blueprint.Controls
/-!
# Outer and inner factors of one charge coefficient of the damped passage

One charge coefficient `tₙ(x_out) Uⁿ` of the conjugacy formula is, up to an exponentially small
error in `|Q|`, the product of an outer factor and an inner factor
(`06-additive.tex:1065–1089,1162–1196`):

* the outer factor is the optimal truncation of a Gevrey series in `Q⁻¹` whose coefficients
  `outer j q ζ w` are analytic in the five small arguments `ζ` (independent of the anchor); the
  inner clock enters them only through `q⁻¹`, with a Gevrey series `outerFormal j k ζ w` in `q⁻¹`
  (the factored `Q⁻¹ L(p)` of the exponential of the slow primitive, `06-additive.tex:1079–1089`);
* the inner factor `inner R q z w` is the bounded inner kernel at `q` normalized at the finite outer
  anchor `R`, analytic in `q`, in the profile ratio `z = ζ 0` and in the bounded arguments under the
  ratio cap `‖z‖ ^ d R < 128 ‖q‖`; it is stable under neighbouring anchors, has the optimal inner
  expansion `innerFormal k z w` in `q⁻¹` (inner kernels at `L = 0`, `06-additive.tex:773–779`) and the
  infinite-anchor profile jets `innerInfinite α q w` with power accuracy
  (`06-additive.tex:783–787,978–1020`).

The formal series are analytic on a polydisc of radius above `4 r`, so that their Cauchy estimates
give the base `2 (2 r)` of the formal charge coefficients.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Outer and inner factors of one charge coefficient `F q Q w` on one lateral determination, with
the clock rooms `(θ₀, s₀, α₀)`, the bounded room `room`, the denominator `d` and the radius `r`
of the small arguments. Source: `06-additive.tex:755–1020,1065–1089,1162–1208,1279–1365`. -/
structure SlowChargeFactors {a : ℕ} (d : ℕ) (r θ₀ s₀ α₀ : ℝ) (room : Set (ComplexSpace a))
    (upper : Bool) (F : ℂ → ℂ → ComplexSpace a → ℂ) where
  /-- The coefficient of `Q⁻¹ ^ j` of the outer factor. -/
  outer : ℕ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ
  /-- The coefficient of `q⁻¹ ^ k` of `outer j`. -/
  outerFormal : ℕ → ℕ → (Fin 5 → ℂ) → ComplexSpace a → ℂ
  /-- The inner factor at the finite outer anchor `R`, as a function of `q`, `z = ζ 0` and `w`. -/
  inner : ℝ → ℂ → ℂ → ComplexSpace a → ℂ
  /-- The coefficient of `q⁻¹ ^ k` of the inner factor. -/
  innerFormal : ℕ → ℂ → ComplexSpace a → ℂ
  /-- The infinite-anchor profile jets: the coefficient of `z ^ α`. -/
  innerInfinite : ℕ → ℂ → ComplexSpace a → ℂ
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
  /-- The charge coefficient is the product of the truncated outer factor and the inner factor,
  up to `e^{-c |Q|}`, at every anchor `R` comparable to `|Q|` with `‖q‖ < 2 R`. -/
  link : ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
      ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
        ‖F q Q w - (∑ j ∈ Finset.range J, outer j q (chargeArguments d q Q) w * Q⁻¹ ^ j) *
            inner R q (chargeArguments d q Q 0) w‖ ≤
          constant * Real.exp (-(decay * ‖Q‖))

end Hilbert16.AdditiveA
