import Mathlib.Analysis.Complex.TaylorSeries
import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalGraphGevrey
import Hilbert16.AdditiveA.FormalTransform
import Hilbert16.AdditiveA.FormalTransformGevrey
import Hilbert16.AdditiveA.Pending.CoefficientCauchy
import Hilbert16.AdditiveA.Pending.FormalTransformAnalytic
import Hilbert16.Blueprint.PrimitiveModels
/-! # Gevrey bounds of the fiber Taylor coefficients of the formal fiber change -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Take `K` from `formal_transform_gevrey` (bound `K ^ (j+1) j!` on
`formalRoom S (ρ₀ / 4) η₀ × {‖u‖ < r₀ / 2}`). For `Y` in that room, `u ↦ formalTransform S j Y u`
is differentiable on `ball 0 (S.stateRadius / 4) ⊇ ball 0 (r₀ / 2)` (`formal_transform_analytic`,
slice at `Y`), so `Complex.hasSum_taylorSeries_on_ball` gives
`HasSum (fun m => iteratedDeriv m (T Y) 0 / m! * u ^ m) (T Y u)` for `‖u‖ < r₀ / 2`.
`norm_coeff_le_of_hasSum` with `r₀ / 4 < r₀ / 2` gives the bound. -/
/-- Fiber Taylor coefficients of the formal fiber change: Gevrey in the slow
order, geometric in the fiber degree. -/
theorem formal_fiber_coeff_bound (S : AdditiveASpec) {ρ₀ η₀ r₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) (hr₀ : 0 < r₀) (hr₀S : r₀ ≤ S.stateRadius / 8) :
    ∃ K : ℝ, 0 < K ∧ ∀ j m : ℕ, ∀ Y ∈ formalRoom S (ρ₀ / 4) η₀,
      ‖iteratedDeriv m (formalTransform S j Y) 0 / (m.factorial : ℂ)‖ ≤
        K ^ (j + 1) * (j.factorial : ℝ) / (r₀ / 4) ^ m := by
  obtain ⟨K, hK, hTgev⟩ :=
    formal_transform_gevrey S hρ₀ hρS hρ1 hη₀ hηS hr₀ hr₀S
  have hTanalytic := formal_transform_analytic S hρ₀ hρS hρ1 hη₀ hηS
  refine ⟨K, hK, fun j m Y hY => ?_⟩
  let T : ℂ → ℂ := formalTransform S j Y
  have hradius : r₀ / 4 < r₀ / 2 := by linarith
  have hstate : r₀ / 2 < S.stateRadius / 4 := by
    have hpos := S.stateRadius_positive
    nlinarith [hr₀S]
  have hTdiff : DifferentiableOn ℂ T (ball 0 (r₀ / 2)) := by
    have hJoint := (hTanalytic j).1.differentiableOn
    have hSlice : DifferentiableOn ℂ (fun u : ℂ => (Y, u)) (ball 0 (r₀ / 2)) := by
      fun_prop
    have hMaps : MapsTo (fun u : ℂ => (Y, u)) (ball 0 (r₀ / 2))
        (formalRoom S ρ₀ η₀ ×ˢ ball 0 (S.stateRadius / 4)) := by
      intro u hu
      refine ⟨formalRoom_mono S (by linarith) hY, ?_⟩
      rw [mem_ball_zero_iff] at hu ⊢
      exact hu.trans hstate
    simpa [T, Function.comp_def] using hJoint.comp hSlice hMaps
  have hsum : ∀ u : ℂ, ‖u‖ < r₀ / 2 →
      HasSum (fun k => iteratedDeriv k T 0 / (k.factorial : ℂ) * u ^ k) (T u) := by
    intro u hu
    have h := Complex.hasSum_taylorSeries_on_ball hTdiff (z := u) (by simpa using hu)
    convert h using 1
    funext k
    simp only [sub_zero, smul_eq_mul]
    ring
  have hM : ∀ u : ℂ, ‖u‖ ≤ r₀ / 4 → ‖T u‖ ≤ K ^ (j + 1) * (j.factorial : ℝ) := by
    intro u hu
    have hu' : ‖u‖ < r₀ / 2 := by linarith
    simpa [T] using hTgev j Y hY u hu'
  have hc := norm_coeff_le_of_hasSum (D := T) (r := r₀ / 2) (r₀ := r₀ / 4)
    (M := K ^ (j + 1) * (j.factorial : ℝ)) (by positivity) hradius hsum hM m
  simpa [T] using hc

end Hilbert16.AdditiveA
