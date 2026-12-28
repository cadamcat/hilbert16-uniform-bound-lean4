import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.Blueprint.Controls
/-!
# Links of outer series and inner factors to actual parts of a charge coefficient

`SlowChargeOuterLink O f`: the actual outer quantity `f R q Q w` is the optimal `Q⁻¹` truncation of the
outer series of `O` at the small arguments `chargeArguments d q Q`, up to `e^{-c |Q|}`, at every anchor `R`
comparable to `|Q|` with `‖q‖ < 2 R`. `SlowChargeInnerLink I f`: the actual inner quantity is the inner factor
of `I` at the anchor and the profile ratio `(q/Q)^{1/d}`, up to `e^{-c |Q|}`.
Source: `06-additive.tex:1065–1089`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The link of an outer series to an actual outer quantity. -/
def SlowChargeOuterLink {a : ℕ} (d : ℕ) {r θ₀ α₀ : ℝ} (s₀ : ℝ) {room : Set (ComplexSpace a)}
    {upper : Bool} (O : SlowChargeOuter r θ₀ α₀ room upper)
    (f : ℝ → ℂ → ℂ → ComplexSpace a → ℂ) : Prop :=
  ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
      ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
        ‖f R q Q w - ∑ j ∈ Finset.range J, O.outer j q (chargeArguments d q Q) w * Q⁻¹ ^ j‖ ≤
          constant * Real.exp (-(decay * ‖Q‖))

/-- The link of an inner factor to an actual inner quantity. -/
def SlowChargeInnerLink {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} (s₀ : ℝ) {room : Set (ComplexSpace a)}
    {upper : Bool} (I : SlowChargeInner d r θ₀ α₀ room upper)
    (f : ℝ → ℂ → ℂ → ComplexSpace a → ℂ) : Prop :=
  ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ‖f R q Q w - I.inner R q (chargeArguments d q Q 0) w‖ ≤
          constant * Real.exp (-(decay * ‖Q‖))

end Hilbert16.AdditiveA
