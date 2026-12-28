import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.Blueprint.Controls
/-! # Real derivative bounds on analytic balls -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint

/-- Complex version of the bound, by induction on the order `r`. The ball of
radius `δ` about `y` lies in the ball of radius `R - r * δ` about `x`, where the
`r`-th derivative is bounded by `M * (2 / δ) ^ r`; the Schwarz lemma applied to
that derivative on the ball about `y` gives the bound for the next order. -/
private theorem complex_iteratedFDeriv_bound_aux {d : ℕ}
    {f : ComplexSpace d → ℂ} {x : ComplexSpace d} {R M δ : ℝ}
    (hδ : 0 < δ)
    (hana : AnalyticOnNhd ℂ f (Metric.ball x R))
    (hbound : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ M)
    (r : ℕ) :
    ∀ {y : ComplexSpace d}, y ∈ Metric.ball x (R - (r : ℝ) * δ) →
      ‖iteratedFDeriv ℂ r f y‖ ≤ M * (2 / δ) ^ r := by
  induction r with
  | zero =>
    intro y hy
    have hy' : y ∈ Metric.ball x R := by simpa using hy
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    exact hbound y hy'
  | succ r ih =>
    intro y hy
    have hy1 : dist y x < R - (r : ℝ) * δ - δ := by
      rw [Metric.mem_ball] at hy
      push_cast at hy
      linarith
    have hsub : Metric.ball y δ ⊆ Metric.ball x (R - (r : ℝ) * δ) := by
      intro z hz
      rw [Metric.mem_ball] at hz ⊢
      have := dist_triangle z y x
      linarith
    have hgy : ‖iteratedFDeriv ℂ r f y‖ ≤ M * (2 / δ) ^ r :=
      ih (hsub (Metric.mem_ball_self hδ))
    have hC : ∀ z ∈ Metric.ball y δ, ‖iteratedFDeriv ℂ r f z‖ ≤ M * (2 / δ) ^ r :=
      fun z hz => ih (hsub hz)
    have hR : (0 : ℝ) ≤ (r : ℝ) * δ := mul_nonneg (Nat.cast_nonneg r) hδ.le
    have hana_r : AnalyticOnNhd ℂ (iteratedFDeriv ℂ r f) (Metric.ball x R) :=
      hana.iteratedFDeriv r
    have hball_R : Metric.ball y δ ⊆ Metric.ball x R :=
      hsub.trans (Metric.ball_subset_ball (by linarith))
    have hdiff : DifferentiableOn ℂ (iteratedFDeriv ℂ r f) (Metric.ball y δ) :=
      hana_r.differentiableOn.mono hball_R
    have hmaps : Set.MapsTo (iteratedFDeriv ℂ r f) (Metric.ball y δ)
        (Metric.closedBall (iteratedFDeriv ℂ r f y) (2 * (M * (2 / δ) ^ r))) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 := hC z hz
      calc ‖iteratedFDeriv ℂ r f z - iteratedFDeriv ℂ r f y‖
          ≤ ‖iteratedFDeriv ℂ r f z‖ + ‖iteratedFDeriv ℂ r f y‖ := norm_sub_le _ _
        _ ≤ 2 * (M * (2 / δ) ^ r) := by linarith
    have hfd := Complex.norm_fderiv_le_div_of_mapsTo_ball hdiff hmaps hδ
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      LinearIsometryEquiv.norm_map]
    calc ‖fderiv ℂ (iteratedFDeriv ℂ r f) y‖
        ≤ 2 * (M * (2 / δ) ^ r) / δ := hfd
      _ = M * (2 / δ) ^ (r + 1) := by rw [pow_succ]; ring

/-- First prove the complex version by induction on `r`, with the same
shrinking balls. The ball of radius `δ` about `y` lies in the preceding
ball. There `g := iteratedFDeriv ℂ r f` is analytic and bounded by
`C := M * (2 / δ)^r`, so its values lie in the closed ball of radius
`2 * C` about `g y`. Apply `Complex.norm_fderiv_le_div_of_mapsTo_ball`.
Currying is an isometry (`iteratedFDeriv_succ_eq_comp_left`); hence the
successor bound is `2 * C / δ`. Finally use
`ContDiffAt.restrictScalars_iteratedFDeriv` and
`ContinuousMultilinearMap.norm_restrictScalars` to obtain the real bound.
Source: `04-calculus.tex:90–109,280–313`; `06-additive.tex:1436–1450`. -/
theorem real_iteratedFDeriv_bound_of_analytic_ball {d : ℕ}
    {f : ComplexSpace d → ℂ} {x : ComplexSpace d} {R M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 < δ)
    (hana : AnalyticOnNhd ℂ f (Metric.ball x R))
    (hbound : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ M)
    (r : ℕ) {y : ComplexSpace d}
    (hy : y ∈ Metric.ball x (R - (r : ℝ) * δ)) :
    ‖iteratedFDeriv ℝ r f y‖ ≤ M * (2 / δ) ^ r := by
  have hr : (0 : ℝ) ≤ (r : ℝ) * δ := mul_nonneg (Nat.cast_nonneg r) hδ.le
  have hy' : y ∈ Metric.ball x R := by
    rw [Metric.mem_ball] at hy ⊢
    linarith
  have hcont : ContDiffAt ℂ r f y := (hana y hy').contDiffAt
  have hres := hcont.restrictScalars_iteratedFDeriv (𝕜 := ℝ)
  rw [← hres, Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars]
  exact complex_iteratedFDeriv_bound_aux hδ hana hbound r hy

end Hilbert16.AdditiveA
