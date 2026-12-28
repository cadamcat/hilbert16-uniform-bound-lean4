import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.HolomorphicRealGerm
/-! # Uniform root invariance from analyticity of a physical state fiber -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Agreement on the positive real ray determines a holomorphic germ. -/
theorem analytic_complex_germ_eq_of_positive_real_ray
    (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hreal : ∀ᶠ (t : ℝ) in 𝓝[>] 0, f (t : ℂ) = g (t : ℂ)) :
    f =ᶠ[𝓝 (0 : ℂ)] g := by
  rcases hf.eventually_eq_or_eventually_ne hg with heq | hne
  · exact heq
  · have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        change (t : ℂ) ≠ 0
        exact_mod_cast ne_of_gt ht
    obtain ⟨t, heq, hnot⟩ := (hreal.and (ht.eventually hne)).exists
    exact False.elim (hnot heq)

/-- A physical analytic germ has a scalar holomorphic extension with the
same values on a whole real neighborhood. -/
theorem scalar_holomorphic_real_germ (f : ℝ → ℝ) (hf : AnalyticAt ℝ f 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
      ∀ᶠ (t : ℝ) in 𝓝 0, F (t : ℂ) = (f t : ℂ) := by
  let f₁ : Space 1 → ℝ := fun x => f (x 0)
  have hf₁ : AnalyticAt ℝ f₁ 0 := by
    exact AnalyticAt.comp (g := f) (f := fun x : Space 1 => x 0) hf
      ((ContinuousLinearMap.proj (0 : Fin 1) : Space 1 →L[ℝ] ℝ).analyticAt 0)
  obtain ⟨g, hg, hreal⟩ := bounded_holomorphic_real_germ f₁ 0 hf₁
  let line : ℂ →L[ℂ] ComplexSpace 1 :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ
  have hc : complexify (0 : Space 1) = 0 := by
    ext j
    simp [complexify]
  have hzero : line 0 ∈ g.domain := by simpa only [map_zero, hc] using hg
  refine ⟨fun z => g.value (line z), (g.analytic _ hzero).comp (line.analyticAt 0), ?_⟩
  have ht : Tendsto (fun t : ℝ => line (t : ℂ)) (𝓝 0) (𝓝 (line 0)) :=
    (line.continuous.comp Complex.continuous_ofReal).tendsto 0
  filter_upwards [ht.eventually (g.domain_open.mem_nhds hzero)] with t ht
  have hline : line (t : ℂ) = complexify (fun _ : Fin 1 => t) := rfl
  rw [hline] at ht ⊢
  apply Complex.ext
  · simpa only [Complex.ofReal_re, f₁, BoundedAnalyticField.realValue] using!
      hreal (fun _ => t) ht
  · simpa only [Complex.ofReal_im, complexify] using! g.real_values (fun _ => t) ht

/-- Analytic continuation makes the root-invariance room depend only on
the original holomorphic disc. The descended physical germ may have an
arbitrarily small initial neighborhood. -/
theorem analytic_root_invariance_on_disc
    (f g : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r)) (hg : AnalyticAt ℂ g 0)
    (L : ℕ) (hL : 0 < L)
    (hreal : ∀ᶠ (t : ℝ) in 𝓝[>] 0, f (t : ℂ) = g ((t : ℂ) ^ L))
    (α : ℂ) (hαnorm : ‖α‖ = 1) (hαpower : α ^ L = 1) :
    ∀ z ∈ Metric.ball (0 : ℂ) r, f (α * z) = f z := by
  have hzero : (0 : ℂ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hpower : AnalyticAt ℂ (fun z : ℂ => g (z ^ L)) 0 := by
    apply AnalyticAt.comp (g := g) (f := fun z : ℂ => z ^ L)
    · simpa only [zero_pow hL.ne'] using hg
    · exact analyticAt_id.pow L
  have heq := analytic_complex_germ_eq_of_positive_real_ray f (fun z => g (z ^ L))
    (hf 0 hzero) hpower hreal
  have ht : Tendsto (fun z : ℂ => α * z) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ => α * z) := continuous_const.mul continuous_id
    simpa only [mul_zero] using hc.tendsto (0 : ℂ)
  have hlocal : (fun z => f (α * z)) =ᶠ[𝓝 (0 : ℂ)] f := by
    filter_upwards [heq, ht.eventually heq] with z hz hαz
    rw [hαz, hz, mul_pow, hαpower, one_mul]
  have hroom (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) : α * z ∈ Metric.ball (0 : ℂ) r := by
    simpa only [Metric.mem_ball, dist_zero_right, norm_mul, hαnorm, one_mul] using hz
  have hrot : AnalyticOnNhd ℂ (fun z => f (α * z)) (Metric.ball 0 r) := by
    intro z hz
    exact (hf _ (hroom z hz)).comp (analyticAt_const.mul analyticAt_id)
  exact hrot.eqOn_of_preconnected_of_eventuallyEq hf Metric.isPreconnected_ball hzero hlocal

/-- Fiberwise real analyticity removes the nonintegral powers of an
analytic ramified expression on its full common complex disc. -/
theorem analytic_root_invariance_of_real_source
    (F : ℂ → ℂ) (f : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 r)) (hf : AnalyticAt ℝ f 0)
    (L : ℕ) (hL : 0 < L)
    (hsource : ∀ᶠ (t : ℝ) in 𝓝[>] 0, F (t : ℂ) = (f (t ^ L) : ℂ))
    (α : ℂ) (hαnorm : ‖α‖ = 1) (hαpower : α ^ L = 1) :
    ∀ z ∈ Metric.ball (0 : ℂ) r, F (α * z) = F z := by
  obtain ⟨g, hg, hreal⟩ := scalar_holomorphic_real_germ f hf
  have ht : Tendsto (fun t : ℝ => t ^ L) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t ^ L) := continuous_id.pow L
    simpa only [zero_pow hL.ne'] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply analytic_root_invariance_on_disc F g r hr hF hg L hL _ α hαnorm hαpower
  filter_upwards [hsource, ht.eventually hreal] with t hF hreal
  rw [hF, ← hreal, Complex.ofReal_pow]

#print axioms analytic_complex_germ_eq_of_positive_real_ray
#print axioms scalar_holomorphic_real_germ
#print axioms analytic_root_invariance_of_real_source

end Hilbert16.TerminalModels
