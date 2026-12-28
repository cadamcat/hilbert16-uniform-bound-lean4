import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
/-!
# The fundamental theorem of calculus along a ray of a disk
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set MeasureTheory intervalIntegral
open scoped Topology

/- Proof sketch. `h` is holomorphic on the open ball, so `deriv h` is holomorphic there too (`DifferentiableOn.deriv` with
`Metric.isOpen_ball`), in particular continuous on the segment `{v s | s ∈ [0, 1]} ⊆ ball 0 R` (`‖v s‖ ≤ ‖v‖ < R`). The function
`s ↦ h (v s)` has derivative `v * deriv h (v s)` at every real `s` near `[0, 1]` (chain rule, `HasDerivAt.comp_ofReal` and
`HasDerivAt.const_mul`), which is continuous in `s`; `intervalIntegral.integral_eq_sub_of_hasDerivAt` gives
`∫₀¹ v h'(v s) ds = h v - h 0`, and `intervalIntegral.integral_const_mul` pulls out `v`. -/
/-- A holomorphic function on a disk about `0` is the integral of its derivative along the ray to `v`. -/
theorem sub_eq_mul_integral_deriv_comp_mul {h : ℂ → ℂ} {R : ℝ} (hh : DifferentiableOn ℂ h (Metric.ball 0 R)) {v : ℂ}
    (hv : ‖v‖ < R) :
    h v - h 0 = v * ∫ s in (0 : ℝ)..1, deriv h (v * (s : ℂ)) := by
  have hball : ∀ s ∈ uIcc (0 : ℝ) 1, v * (s : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    intro s hs
    rw [Set.mem_uIcc] at hs
    have hs1 : |s| ≤ 1 := by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;> linarith
    have hn : ‖(s : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hs1
    rw [mem_ball_zero_iff, norm_mul]
    calc ‖v‖ * ‖(s : ℂ)‖ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      _ < R := by linarith
  have hdiff : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => h (v * (y : ℂ))) (v * deriv h (v * (s : ℂ))) s := by
    intro s hs
    have hdA : DifferentiableAt ℂ h (v * (s : ℂ)) :=
      hh.differentiableAt (Metric.isOpen_ball.mem_nhds (hball s hs))
    have hlin : HasDerivAt (fun w : ℂ => v * w) v (s : ℂ) := by
      simpa using (hasDerivAt_id' (s : ℂ)).const_mul v
    have hc := hdA.hasDerivAt.comp (s : ℂ) hlin
    have hc2 := hc.comp_ofReal
    exact hc2.congr_deriv (mul_comm _ _)
  have hdd : DifferentiableOn ℂ (deriv h) (Metric.ball (0 : ℂ) R) :=
    hh.deriv Metric.isOpen_ball
  have hcont : ContinuousOn (fun s : ℝ => v * deriv h (v * (s : ℂ))) (uIcc (0 : ℝ) 1) := by
    refine ContinuousOn.mul continuousOn_const ?_
    exact hdd.continuousOn.comp (continuous_const.mul Complex.continuous_ofReal).continuousOn
      (fun s hs => hball s hs)
  have hFTC : ∫ s in (0 : ℝ)..1, v * deriv h (v * (s : ℂ))
      = h (v * ((1 : ℝ) : ℂ)) - h (v * ((0 : ℝ) : ℂ)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => h (v * (y : ℂ)))
      (f' := fun s : ℝ => v * deriv h (v * (s : ℂ)))
      (fun s hs => hdiff s hs) (hcont.intervalIntegrable)
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero] at hFTC
  rw [← intervalIntegral.integral_const_mul, ← hFTC]

end Hilbert16.MixedLayers
