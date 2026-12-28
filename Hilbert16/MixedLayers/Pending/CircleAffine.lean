import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Affine change of variables in circle integrals
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex

/- Proof sketch. With `w = ‖w‖ * exp (arg w * I)`, `c + w * circleMap 0 ρ θ =
circleMap c (‖w‖ * ρ) (θ + arg w)` and `w * deriv (circleMap 0 ρ) θ =
deriv (circleMap c (‖w‖ * ρ)) (θ + arg w)` (`deriv_circleMap`). Hence the right side is
`∫ θ in 0..2π, h (θ + arg w)` for the `2π`-periodic integrand `h` of the left side;
conclude with `Function.Periodic.intervalIntegral_add_eq` (`periodic_circleMap`). -/
/-- Circle integrals transform under `z ↦ c + w z` with the Jacobian `w`. -/
theorem circleIntegral_affine (c w : ℂ) (hw : w ≠ 0) (ρ : ℝ) (g : ℂ → ℂ) :
    (∮ z in C(c, ‖w‖ * ρ), g z) = ∮ z in C(0, ρ), g (c + w * z) * w := by
  let R : ℝ := ‖w‖ * ρ
  let α : ℝ := w.arg
  let F : ℝ → ℂ := fun θ => deriv (circleMap c R) θ • g (circleMap c R θ)
  have hpolar : (‖w‖ : ℂ) * exp (w.arg * I) = w :=
    Complex.norm_mul_exp_arg_mul_I w
  have hmap0 (θ : ℝ) : circleMap 0 R (θ + α) = w * circleMap 0 ρ θ := by
    calc
      circleMap 0 R (θ + α) =
          (‖w‖ : ℂ) * exp (w.arg * I) * ((ρ : ℂ) * exp (θ * I)) := by
            simp only [R, α, circleMap]
            push_cast
            rw [show (θ + w.arg) * I = θ * I + w.arg * I by ring, exp_add]
            ring
      _ = w * circleMap 0 ρ θ := by
            calc
              _ = ((‖w‖ : ℂ) * exp (w.arg * I)) * ((ρ : ℂ) * exp (θ * I)) := by ring
              _ = w * ((ρ : ℂ) * exp (θ * I)) := by rw [hpolar]
              _ = w * circleMap 0 ρ θ := by simp [circleMap_zero]
  have hmap (θ : ℝ) : circleMap c R (θ + α) = c + w * circleMap 0 ρ θ := by
    calc
      circleMap c R (θ + α) = c + circleMap 0 R (θ + α) := by
        simp only [circleMap]
        ring
      _ = c + w * circleMap 0 ρ θ := by rw [hmap0 θ]
  have hderiv (θ : ℝ) :
      deriv (circleMap c R) (θ + α) = w * deriv (circleMap 0 ρ) θ := by
    rw [deriv_circleMap, deriv_circleMap, hmap0 θ]
    ring
  have hper : F.Periodic (2 * Real.pi) := by
    intro θ
    dsimp [F]
    simp only [deriv_circleMap]
    rw [(periodic_circleMap 0 R) θ, (periodic_circleMap c R) θ]
  have hperiod : (∫ θ in 0..2 * Real.pi, F θ) =
      ∫ θ in α..α + 2 * Real.pi, F θ := by
    simpa only [zero_add] using hper.intervalIntegral_add_eq 0 α
  have hshift : (∫ θ in 0..2 * Real.pi, F (θ + α)) =
      ∫ θ in α..α + 2 * Real.pi, F θ := by
    simpa only [zero_add, add_comm (2 * Real.pi) α] using
      (intervalIntegral.integral_comp_add_right (f := F) (a := 0)
        (b := 2 * Real.pi) α)
  have hintegrand (θ : ℝ) :
      F (θ + α) = deriv (circleMap 0 ρ) θ • (g (c + w * circleMap 0 ρ θ) * w) := by
    dsimp [F]
    rw [hderiv θ, hmap θ]
    ring
  calc
    (∮ z in C(c, ‖w‖ * ρ), g z) = ∫ θ in 0..2 * Real.pi, F θ := by rfl
    _ = ∫ θ in 0..2 * Real.pi, F (θ + α) := hperiod.trans hshift.symm
    _ = ∫ θ in 0..2 * Real.pi,
        deriv (circleMap 0 ρ) θ • (g (c + w * circleMap 0 ρ θ) * w) := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      exact hintegrand θ
    _ = (∮ z in C(0, ρ), g (c + w * z) * w) := by rfl

end Hilbert16.MixedLayers
