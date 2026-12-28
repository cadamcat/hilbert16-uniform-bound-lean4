import Mathlib.Analysis.Analytic.Uniqueness
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Pending.FastFactorBound
noncomputable section

namespace Hilbert16.MixedLayers.RatioCorrections

open Set Filter Hilbert16.Blueprint
open scoped Topology

private def realEmbedding (n : ℕ) : Space n →L[ℝ] ComplexSpace n :=
  ContinuousLinearMap.pi fun i =>
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj i)

private theorem realEmbedding_apply {n : ℕ} (x : Space n) : realEmbedding n x = complexify x := rfl

theorem complexify_dist {n : ℕ} (x y : Space n) :
    dist (complexify x) (complexify y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have he : complexify x - complexify y = complexify (x - y) := by
    ext i
    simp [complexify]
  rw [he]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mpr
    intro i
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm (x - y) i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify (x - y)))).mpr
    intro i
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm (complexify (x - y)) i

/-- Real agreement near the center determines real values on a larger analytic ball. -/
theorem real_on_ball {n : ℕ} {b : Space n} {f : ComplexSpace n → ℂ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.ball (complexify b) R))
    (hreal : ∀ x ∈ Metric.ball b r, (f (complexify x)).im = 0) :
    ∀ x ∈ Metric.ball b R, (f (complexify x)).im = 0 := by
  let g : Space n → ℝ := fun x => (f (complexify x)).im
  have hg : AnalyticOnNhd ℝ g (Metric.ball b R) := by
    intro x hx
    have hxc : complexify x ∈ Metric.ball (complexify b) R := by
      simpa only [Metric.mem_ball, complexify_dist] using hx
    exact (Complex.imCLM.analyticAt _).comp
      (((hf _ hxc).restrictScalars (𝕜 := ℝ)).comp (by
        change AnalyticAt ℝ (fun y => realEmbedding n y) x
        exact (realEmbedding n).analyticAt x))
  have hzero : g =ᶠ[𝓝 b] 0 := by
    filter_upwards [Metric.ball_mem_nhds b hr] with x hx
    exact hreal x hx
  exact hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball b R).isPreconnected (Metric.mem_ball_self hR) hzero

/-- An analytic scalar function has a common Lipschitz constant on a compact ball strictly
inside its domain. -/
theorem lipschitz_on_closedBall {n : ℕ} {b : Space n} {f : ComplexSpace n → ℂ} {R : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (Metric.ball (complexify b) (4 * R))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ w ∈ Metric.closedBall (complexify b) (2 * R),
      ∀ w' ∈ Metric.closedBall (complexify b) (2 * R),
        ‖f w - f w'‖ ≤ L * ‖w - w'‖ := by
  let s := Metric.closedBall (complexify b) (2 * R)
  have hs : IsCompact s := isCompact_closedBall _ _
  have hloc : LocallyLipschitzOn s f := by
    intro w hw
    have hw4 : w ∈ Metric.ball (complexify b) (4 * R) :=
      Metric.closedBall_subset_ball (by linarith) hw
    obtain ⟨K, t, ht, hK⟩ := (hf w hw4).contDiffAt.exists_lipschitzOnWith
    exact ⟨K, s ∩ t, inter_mem_nhdsWithin _ ht, hK.mono Set.inter_subset_right⟩
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hloc
  refine ⟨K, K.coe_nonneg, ?_⟩
  intro w hw w' hw'
  simpa only [dist_eq_norm] using (lipschitzOnWith_iff_dist_le_mul.mp hK) w hw w' hw'

/-- The imaginary part of an exponential is bounded by its modulus times its phase. -/
theorem abs_im_exp_le (w : ℂ) : |(Complex.exp w).im| ≤ Real.exp w.re * |w.im| := by
  rw [Complex.exp_im, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) (Real.exp_pos _).le

/-- A product estimate preserving a linear factor in the imaginary height. -/
theorem abs_im_exp_mul_le (w f : ℂ) (v K A : ℝ) (hv : 0 ≤ v) (hK : 0 ≤ K)
    (hf : ‖f‖ ≤ K) (hfi : |f.im| ≤ K * v) (hwi : |w.im| ≤ A * v) :
    |(Complex.exp w * f).im| ≤ Real.exp w.re * K * (A + 1) * v := by
  have hAv : 0 ≤ A * v := (abs_nonneg _).trans hwi
  have hfr : |f.re| ≤ K := (Complex.abs_re_le_norm _).trans hf
  have hwr : |(Complex.exp w).re| ≤ Real.exp w.re := by
    simpa only [Complex.norm_exp] using Complex.abs_re_le_norm (Complex.exp w)
  calc
    |(Complex.exp w * f).im| ≤
        |(Complex.exp w).re| * |f.im| + |(Complex.exp w).im| * |f.re| := by
      rw [Complex.mul_im]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ Real.exp w.re * (K * v) + (Real.exp w.re * (A * v)) * K := by
      apply add_le_add
      · exact mul_le_mul hwr hfi (abs_nonneg _) (Real.exp_pos _).le
      · exact mul_le_mul ((abs_im_exp_le w).trans
          (mul_le_mul_of_nonneg_left hwi (Real.exp_pos _).le)) hfr
            (abs_nonneg _) (by positivity)
    _ = Real.exp w.re * K * (A + 1) * v := by ring

/-- Exponential growth eventually dominates each fixed polynomial. -/
theorem eventually_polynomial_le_exp (K : ℝ) (p : ℕ) :
    ∀ᶠ x : ℝ in atTop, K * (1 + x) ^ p ≤ Real.exp x := by
  have h := (Real.tendsto_mul_exp_add_div_pow_atTop
    (Real.exp (-1)) 0 p (Real.exp_pos _)).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h' : Tendsto (fun x : ℝ => Real.exp x / (1 + x) ^ p) atTop atTop := by
    convert h using 1
    ext x
    simp only [Function.comp_apply, id_eq, add_zero]
    congr 1
    rw [← Real.exp_add]
    congr 1 <;> ring
  filter_upwards [h'.eventually_ge_atTop K, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  exact (le_div_iff₀ (pow_pos (by linarith) p)).mp hx

/-- The primary exponential decay absorbs a fixed exponential loss in the reference logarithm. -/
theorem eventually_decay_exp_le (a B δ : ℝ) (ha : 0 < a) (hB : 0 < B)
    (hδ : 0 < δ) (p : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (-(a * (Real.exp x / (1 + x) ^ p))) * B * Real.exp (c * x) ≤ δ := by
  let L := Real.log (B / δ)
  have hK : ∀ᶠ x : ℝ in atTop,
      ((c + |L|) / a) * (1 + x) ^ (p + 1) ≤ Real.exp x :=
    eventually_polynomial_le_exp _ _
  filter_upwards [hK, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  have hpow : 0 < (1 + x) ^ p := pow_pos (by linarith) _
  have he : (c + |L|) * (1 + x) ≤ a * (Real.exp x / (1 + x) ^ p) := by
    rw [pow_succ] at hx
    rw [← mul_div_assoc, le_div_iff₀ hpow]
    have hh := mul_le_mul_of_nonneg_left hx ha.le
    have heq : a * ((c + |L|) / a * ((1 + x) ^ p * (1 + x))) =
        (c + |L|) * (1 + x) * (1 + x) ^ p := by
      field_simp
      <;> ring
    rw [heq] at hh
    exact hh
  have hlow : c * x + L ≤ a * (Real.exp x / (1 + x) ^ p) := by
    have hab := le_abs_self L
    have hn : 0 ≤ |L| * x := mul_nonneg (abs_nonneg _) hx0
    nlinarith
  have hBlog : Real.exp L = B / δ := Real.exp_log (div_pos hB hδ)
  have hδlog : Real.exp (-L) * B = δ := by
    rw [Real.exp_neg, hBlog]
    field_simp
  calc
    Real.exp (-(a * (Real.exp x / (1 + x) ^ p))) * B * Real.exp (c * x) =
        Real.exp (-(a * (Real.exp x / (1 + x) ^ p)) + c * x) * B := by
      rw [Real.exp_add]
      ring
    _ ≤ Real.exp (-L) * B := by
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hB.le
    _ = δ := hδlog

end Hilbert16.MixedLayers.RatioCorrections
