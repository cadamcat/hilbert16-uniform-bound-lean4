import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Order.IntermediateValue
/-!
# A simple real root of `g(t) = t` near one

If an analytic function on the disk `|ζ - 1| < 1/4`, real on the real axis,
stays within `η ≤ 1/64` of one, then `Re g(t) - t` has a real root within
`2η` of one, where its derivative has absolute value at least one half.
Source: 10-terminal.tex:404-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric

/- Set `F t = (g t).re - t`. On `[1 - 2η, 1 + 2η]`, the bound
`|Re (g t) - 1| ≤ ‖g t - 1‖ ≤ η` gives opposite weak signs at the endpoints, so the
intermediate value theorem supplies a root. If `|t - 1| ≤ 1/32`, the circle of radius `1/8`
centered at `t` lies inside the given disk. Cauchy's integral formula for the derivative of
`g - 1` then gives `‖deriv g t‖ ≤ 8η ≤ 1/8`; the real derivative of `F` is
`(deriv g t).re - 1`, whose absolute value is at least `1/2`. Source: 10-terminal.tex:404-416. -/

private lemma real_root_near_one_deriv_bound (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (1 : ℂ) (1 / 4))) {η : ℝ}
    (hb : ∀ ζ ∈ ball (1 : ℂ) (1 / 4), ‖g ζ - 1‖ ≤ η)
    {t : ℝ} (ht : |t - 1| ≤ 1 / 32) :
    ‖deriv g (t : ℂ)‖ ≤ 8 * η := by
  let c : ℂ := t
  have hc : dist c (1 : ℂ) ≤ 1 / 32 := by
    dsimp [c]
    have hsub : (t : ℂ) - (1 : ℂ) = ((t - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [dist_eq_norm, hsub, Complex.norm_real, Real.norm_eq_abs]
    exact ht
  have hclosed : closedBall c (1 / 8) ⊆ ball (1 : ℂ) (1 / 4) := by
    intro z hz
    have hz' : dist z c ≤ (1 / 8 : ℝ) := Metric.mem_closedBall.mp hz
    have hdist : dist z 1 ≤ 1 / 8 + 1 / 32 := by
      calc
        dist z 1 ≤ dist z c + dist c 1 := dist_triangle _ _ _
        _ ≤ 1 / 8 + 1 / 32 := add_le_add hz' hc
    exact Metric.mem_ball.mpr (hdist.trans_lt (by norm_num))
  have hf : DifferentiableOn ℂ (fun z : ℂ => g z - 1) (closure (ball c (1 / 8))) := by
    intro z hz
    have hz' : z ∈ ball (1 : ℂ) (1 / 4) :=
      hclosed (closure_ball_subset_closedBall hz)
    exact ((hg.sub analyticOnNhd_const) z hz').differentiableAt.differentiableWithinAt
  have hdc : DiffContOnCl ℂ (fun z : ℂ => g z - 1) (ball c (1 / 8)) :=
    hf.diffContOnCl
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  have hcircle : ∀ z ∈ sphere c (1 / 8),
      ‖(1 / (z - c) ^ 2 : ℂ) • (g z - 1)‖ ≤ η / (1 / 8) ^ 2 := by
    intro z hz
    have hz' : z ∈ ball (1 : ℂ) (1 / 4) := hclosed (sphere_subset_closedBall hz)
    have hznorm : ‖z - c‖ = (1 / 8 : ℝ) := by
      simpa only [mem_sphere_iff_norm] using hz
    have hkernel : ‖(1 / (z - c) ^ 2 : ℂ)‖ = 1 / (1 / 8 : ℝ) ^ 2 := by
      simp [hznorm]
    calc
      ‖(1 / (z - c) ^ 2 : ℂ) • (g z - 1)‖ =
          ‖(1 / (z - c) ^ 2 : ℂ)‖ * ‖g z - 1‖ := norm_smul _ _
      _ = (1 / (1 / 8 : ℝ) ^ 2) * ‖g z - 1‖ := by rw [hkernel]
      _ ≤ (1 / (1 / 8 : ℝ) ^ 2) * η :=
        mul_le_mul_of_nonneg_left (hb z hz') (by positivity)
      _ = η / (1 / 8 : ℝ) ^ 2 := by ring
  have hformula := hdc.deriv_eq_smul_circleIntegral hr
  have hbound := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (by norm_num : (0 : ℝ) ≤ 1 / 8) hcircle
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp
  calc
    ‖deriv g c‖ = ‖deriv (fun z : ℂ => g z - 1) c‖ := by
      simp [deriv_sub_const]
    _ = ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, 1 / 8),
          (1 / (z - c) ^ 2 : ℂ) • (g z - 1)‖ := by
      rw [hformula, inv_smul_smul₀ hne]
    _ ≤ (1 / 8 : ℝ) * (η / (1 / 8) ^ 2) := hbound
    _ = 8 * η := by ring

theorem real_root_near_one (g : ℂ → ℂ) (hg : AnalyticOnNhd ℂ g (ball (1 : ℂ) (1 / 4)))
    (hreal : ∀ t : ℝ, |t - 1| < 1 / 4 → (g t).im = 0) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 64)
    (hb : ∀ ζ ∈ ball (1 : ℂ) (1 / 4), ‖g ζ - 1‖ ≤ η) :
    ∃ c : ℝ, |c - 1| ≤ 2 * η ∧ (g c).re - c = 0 ∧
      1 / 2 ≤ |deriv (fun t : ℝ => (g t).re - t) c| := by
  let a : ℝ := 1 - 2 * η
  let b : ℝ := 1 + 2 * η
  let F : ℝ → ℝ := fun t => (g t).re - t
  have hab : a ≤ b := by
    dsimp [a, b]
    linarith [hη0]
  have hinterval_abs {t : ℝ} (ht : t ∈ Icc a b) : |t - 1| ≤ 2 * η := by
    rw [mem_Icc] at ht
    dsimp [a, b] at ht
    rw [abs_le]
    constructor <;> linarith
  have hreal_lt {t : ℝ} (ht : |t - 1| ≤ 2 * η) : |t - 1| < 1 / 4 := by
    calc
      |t - 1| ≤ 2 * η := ht
      _ ≤ 1 / 32 := by nlinarith [hη]
      _ < 1 / 4 := by norm_num
  have hcast_ball {t : ℝ} (ht : |t - 1| < 1 / 4) :
      (t : ℂ) ∈ ball (1 : ℂ) (1 / 4) := by
    rw [Metric.mem_ball]
    have hsub : (t : ℂ) - (1 : ℂ) = ((t - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [dist_eq_norm, hsub, Complex.norm_real, Real.norm_eq_abs]
    exact ht
  have hvalue {t : ℝ} (ht : t ∈ Icc a b) : |(g t).re - 1| ≤ η := by
    have htball : (t : ℂ) ∈ ball (1 : ℂ) (1 / 4) :=
      hcast_ball (hreal_lt (hinterval_abs ht))
    have hrealnorm : |(g t).re - 1| ≤ ‖g t - 1‖ := by
      simpa using Complex.abs_re_le_norm (g t - 1)
    exact hrealnorm.trans (hb (t : ℂ) htball)
  have hleft : 0 ≤ F a := by
    have hv := hvalue (left_mem_Icc.2 hab)
    have hv' : -η ≤ (g a).re - 1 := (abs_le.mp hv).1
    dsimp [F, a] at hv' ⊢
    linarith [hη0]
  have hright : F b ≤ 0 := by
    have hv := hvalue (right_mem_Icc.2 hab)
    have hv' : (g b).re - 1 ≤ η := (abs_le.mp hv).2
    dsimp [F, b] at hv' ⊢
    linarith [hη0]
  have hmaps : MapsTo (fun t : ℝ => (t : ℂ)) (Icc a b)
      (ball (1 : ℂ) (1 / 4)) := by
    intro t ht
    exact hcast_ball (hreal_lt (hinterval_abs ht))
  have hcontg : ContinuousOn (fun t : ℝ => g t) (Icc a b) :=
    hg.continuousOn.comp Complex.continuous_ofReal.continuousOn hmaps
  have hcontF : ContinuousOn F (Icc a b) := by
    have hcontRe : ContinuousOn (fun t : ℝ => (g t).re) (Icc a b) :=
      Complex.continuous_re.continuousOn.comp hcontg (mapsTo_univ _ _)
    change ContinuousOn ((fun t : ℝ => (g t).re) - (fun t => t)) (Icc a b)
    exact hcontRe.sub continuousOn_id
  have hzero : 0 ∈ Icc (F b) (F a) := ⟨hright, hleft⟩
  obtain ⟨c, hcI, hcF⟩ := intermediate_value_Icc' hab hcontF hzero
  have hcAbs : |c - 1| ≤ 2 * η := hinterval_abs hcI
  have hcAbsSmall : |c - 1| ≤ 1 / 32 := by
    calc
      |c - 1| ≤ 2 * η := hcAbs
      _ ≤ 1 / 32 := by nlinarith [hη]
  have hcball : (c : ℂ) ∈ ball (1 : ℂ) (1 / 4) :=
    hcast_ball (hreal_lt hcAbs)
  have hcomplexDeriv : ‖deriv g (c : ℂ)‖ ≤ 8 * η :=
    real_root_near_one_deriv_bound g hg hb hcAbsSmall
  have hhas : HasDerivAt g (deriv g (c : ℂ)) (c : ℂ) :=
    (hg (c : ℂ) hcball).differentiableAt.hasDerivAt
  have hrealDeriv : HasDerivAt (fun t : ℝ => (g t).re)
      (deriv g (c : ℂ)).re c := hhas.real_of_complex
  have hderivEq : deriv (fun t : ℝ => (g t).re - t) c = (deriv g (c : ℂ)).re - 1 :=
    (hrealDeriv.sub (hasDerivAt_id c)).deriv
  have hReBound : (deriv g (c : ℂ)).re ≤ 1 / 8 := by
    calc
      (deriv g (c : ℂ)).re ≤ |(deriv g (c : ℂ)).re| := le_abs_self _
      _ ≤ ‖deriv g (c : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ 8 * η := hcomplexDeriv
      _ ≤ 1 / 8 := by nlinarith [hη]
  have hderivLower : 1 / 2 ≤ |(deriv g (c : ℂ)).re - 1| := by
    have hneg : (deriv g (c : ℂ)).re - 1 ≤ 0 := by linarith [hReBound]
    rw [abs_of_nonpos hneg]
    linarith [hReBound]
  refine ⟨c, hcAbs, ?_, ?_⟩
  · simpa [F] using hcF
  · rw [hderivEq]
    exact hderivLower

end Hilbert16.PowerAnnuli
