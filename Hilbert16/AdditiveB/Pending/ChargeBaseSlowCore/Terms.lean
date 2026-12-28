import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.Blueprint.Controls
/-!
# Terms of the slow expansion of one residual charge coefficient

A term of the expansion of one charge coefficient (`06-additive.tex:1162–1196`) is an explicit prefactor times
an outer Gevrey series in `Q⁻¹` evaluated at finitely many bounded inner kernels: the outer coefficients
`outer j q ζ w u` are analytic in the small arguments `ζ`, the bounded arguments `w` and a polydisc of inner
slots `u` ("outer coefficients may be evaluated at bounded inner kernels such as `H₀`", `:1189–1190`); each inner
kernel is an inner factor at the finite outer anchor (`AdditiveA.SlowChargeInner`) with values in the half
polydisc. A term with one slot and `outer = o · u` is a product of an outer and an inner factor.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner)
open scoped BigOperators

/-- An outer Gevrey series with `m` inner slots on one lateral determination.
Source: `06-additive.tex:1162–1196,1279–1365`. -/
structure SlowChargeOuterSlots {a : ℕ} (m : ℕ) (r θ₀ α₀ : ℝ) (room : Set (ComplexSpace a))
    (upper : Bool) where
  center : ComplexSpace m
  radius : ℝ
  radius_pos : 0 < radius
  outer : ℕ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ComplexSpace m → ℂ
  outerFormal : ℕ → ℕ → (Fin 5 → ℂ) → ComplexSpace a → ComplexSpace m → ℂ
  formalRadius : ℝ
  formalRadius_gt : 4 * r < formalRadius
  gevrey : ℝ
  one_le_gevrey : 1 ≤ gevrey
  outer_analytic : ∀ j, AnalyticOnNhd ℂ
    (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace m => outer j p.1 p.2.1 p.2.2.1 p.2.2.2)
    (additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room ×ˢ Metric.ball center radius)
  outer_bound : ∀ (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (u : ComplexSpace m),
    q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ Metric.ball 0 (2 * r) → w ∈ room →
      u ∈ Metric.ball center radius → ‖outer j q ζ w u‖ ≤ gevrey ^ (j + 1) * (j.factorial : ℝ)
  outerFormal_analytic : ∀ j k, AnalyticOnNhd ℂ
    (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace m => outerFormal j k p.1 p.2.1 p.2.2)
    (Metric.ball 0 formalRadius ×ˢ room ×ˢ Metric.ball center radius)
  outerFormal_bound : ∀ (j k : ℕ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (u : ComplexSpace m),
    ζ ∈ Metric.ball 0 formalRadius → w ∈ room → u ∈ Metric.ball center radius →
      ‖outerFormal j k ζ w u‖ ≤ gevrey ^ (j + k + 1) * (j.factorial : ℝ) * (k.factorial : ℝ)
  outer_formal : ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (u : ComplexSpace m),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ Metric.ball 0 (2 * r) → w ∈ room →
      u ∈ Metric.ball center radius →
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖outer j q ζ w u - ∑ k ∈ Finset.range J, outerFormal j k ζ w u * q⁻¹ ^ k‖ ≤
          constant * gevrey ^ (j + 1) * (j.factorial : ℝ) * Real.exp (-(decay * ‖q‖))

/-- One term of the slow expansion of a charge coefficient: a prefactor, an outer series with `slots`
inner slots and the inner kernels filling them, which stay in the half polydisc of the outer series.
Source: `06-additive.tex:1162–1196`. -/
structure SlowChargeTerm {a : ℕ} (d : ℕ) (r θ₀ α₀ : ℝ) (room : Set (ComplexSpace a))
    (upper : Bool) where
  prefactor : ℤ × ℤ × ℕ × ℕ
  slots : ℕ
  outer : SlowChargeOuterSlots slots r θ₀ α₀ room upper
  inner : Fin slots → SlowChargeInner d r θ₀ α₀ room upper
  formalRadius_le : ∀ i, outer.formalRadius ≤ (inner i).formalRadius
  inner_mem : ∀ (i : Fin slots) (R : ℝ) (q z : ℂ) (w : ComplexSpace a),
    q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
      ‖z‖ ^ d * R < 128 * ‖q‖ → ‖(inner i).inner R q z w - outer.center i‖ ≤ outer.radius / 2
  formal_mem : ∀ (i : Fin slots) (z : ℂ) (w : ComplexSpace a), ‖z‖ < outer.formalRadius →
    w ∈ room → ‖(inner i).innerFormal 0 z w - outer.center i‖ ≤ outer.radius / 2
  infinite_mem : ∀ (i : Fin slots) (q : ℂ) (w : ComplexSpace a),
    q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room →
      ‖(inner i).innerInfinite 0 q w - outer.center i‖ ≤ outer.radius / 2

/-- The slow expansion of one charge coefficient: finitely many terms. -/
structure SlowChargeExpansion {a : ℕ} (d : ℕ) (r θ₀ α₀ : ℝ) (room : Set (ComplexSpace a))
    (upper : Bool) where
  count : ℕ
  term : Fin count → SlowChargeTerm d r θ₀ α₀ room upper

end Hilbert16.AdditiveB
