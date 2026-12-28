import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.BoxKernels.AdditiveKernel.Endpoint
import Hilbert16.BoxKernels.AdditiveKernel.Pending.OuterEndSpec
import Hilbert16.Rotation.ParameterImplicit
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Filter
open scoped Topology

/- Proof sketch. Fix `u₀ = (q₀, Q₀, δ₀) ∈ endTriples` and `p₀ = outerEnd q₀ Q₀ δ₀ > q₀ > 0`
(`outerEnd_spec`). The map `f (u, p) = p + u.2.2 * u.1 * log (p / u.1) - u.2.1` is analytic
near `(u₀, p₀)` (log of a positive analytic quotient: `analyticAt_log`, root namespace) with `∂_p f = 1 + δ₀ q₀ / p₀ ≥ 3/4 ≠ 0`,
so `Hilbert16.Rotation.exists_analytic_parameter_root` gives `τ` analytic at `u₀`, `τ u₀ = p₀`,
`f (u, τ u) = 0` eventually. By continuity `u.1 < τ u` and `u ∈ endTriples` eventually
(`endTriples_open`), so the uniqueness clause of `outerEnd_spec` gives `τ = outerEnd` near `u₀`;
conclude with `AnalyticAt.congr`. -/
/-- The outer endpoint is analytic on the admitted triples. -/
theorem outerEnd_analytic :
    AnalyticOnNhd ℝ (fun u : ℝ × ℝ × ℝ => outerEnd u.1 u.2.1 u.2.2) endTriples := by
  intro u hu
  obtain ⟨hq0, hqQ, hδ⟩ := hu
  have hu' : u ∈ endTriples := ⟨hq0, hqQ, hδ⟩
  let p₀ := outerEnd u.1 u.2.1 u.2.2
  have hpq : u.1 < p₀ := by
    simpa [p₀] using (outerEnd_spec hq0 hqQ hδ).1
  have hp0 : 0 < p₀ := lt_trans hq0 hpq
  have hspec := outerEnd_spec hq0 hqQ hδ

  let equation : (ℝ × ℝ × ℝ) × ℝ → ℝ := fun z =>
    z.2 + z.1.2.2 * z.1.1 * Real.log (z.2 / z.1.1) - z.1.2.1
  have hq : AnalyticAt ℝ (fun z : (ℝ × ℝ × ℝ) × ℝ => z.1.1) (u, p₀) := by
    exact analyticAt_fst.comp analyticAt_fst
  have hQ : AnalyticAt ℝ (fun z : (ℝ × ℝ × ℝ) × ℝ => z.1.2.1) (u, p₀) := by
    exact analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
  have hδmap : AnalyticAt ℝ (fun z : (ℝ × ℝ × ℝ) × ℝ => z.1.2.2) (u, p₀) := by
    exact analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have hp : AnalyticAt ℝ (fun z : (ℝ × ℝ × ℝ) × ℝ => z.2) (u, p₀) :=
    analyticAt_snd
  have hratio : 0 < p₀ / u.1 := div_pos hp0 hq0
  have hquot : AnalyticAt ℝ (fun z : (ℝ × ℝ × ℝ) × ℝ => z.2 / z.1.1) (u, p₀) :=
    hp.div hq hq0.ne'
  have hlog : AnalyticAt ℝ
      (fun z : (ℝ × ℝ × ℝ) × ℝ => Real.log (z.2 / z.1.1)) (u, p₀) :=
    AnalyticAt.comp (g := Real.log) (f := fun z : (ℝ × ℝ × ℝ) × ℝ => z.2 / z.1.1)
      (analyticAt_log hratio) hquot
  have heqfun : equation = (fun z : (ℝ × ℝ × ℝ) × ℝ => z.2) +
      ((fun z => z.1.2.2) * (fun z => z.1.1)) *
        (fun z => Real.log (z.2 / z.1.1)) - (fun z => z.1.2.1) := by
    funext z
    rfl
  have hequation : AnalyticAt ℝ equation (u, p₀) := by
    rw [heqfun]
    exact (hp.add ((hδmap.mul hq).mul hlog)).sub hQ
  have hzero : equation (u, p₀) = 0 := by
    change action u.1 u.2.2 p₀ - u.2.1 = 0
    linarith [hspec.2.1]

  have hlogderiv : HasDerivAt (fun t : ℝ => Real.log (t / u.1)) p₀⁻¹ p₀ := by
    have hsub : HasDerivAt (fun t : ℝ => Real.log t - Real.log u.1)
        (p₀⁻¹ - 0) p₀ :=
      (Real.hasDerivAt_log hp0.ne').sub (hasDerivAt_const p₀ (Real.log u.1))
    have hsub' : HasDerivAt (fun t : ℝ => Real.log t - Real.log u.1) p₀⁻¹ p₀ :=
      hsub.congr_deriv (by ring)
    have hevent : (fun t : ℝ => Real.log (t / u.1)) =ᶠ[𝓝 p₀]
        fun t => Real.log t - Real.log u.1 := by
      filter_upwards [Ioi_mem_nhds hp0] with t ht
      rw [Real.log_div ht.ne' hq0.ne']
    exact hsub'.congr_of_eventuallyEq hevent
  have hlogterm : HasDerivAt (fun t : ℝ => u.2.2 * u.1 * Real.log (t / u.1))
      (u.2.2 * u.1 * p₀⁻¹) p₀ := by
    simpa [mul_assoc] using hlogderiv.const_mul (u.2.2 * u.1)
  have hline : HasDerivAt (fun t : ℝ => equation (u, t))
      (1 + u.2.2 * u.1 * p₀⁻¹) p₀ := by
    simpa [equation, mul_assoc] using
      ((hasDerivAt_id' p₀).add hlogterm).sub_const u.2.1
  let A : ℝ →L[ℝ] ℝ :=
    (fderiv ℝ equation (u, p₀)) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) ℝ
  have hcomp : HasFDerivAt (fun t : ℝ => equation (u, t)) A p₀ := by
    have hmap : HasFDerivAt (fun t : ℝ => (u, t))
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) ℝ) p₀ :=
      hasFDerivAt_prodMk_right u p₀
    have h := hequation.differentiableAt.hasFDerivAt.comp p₀ hmap
    simpa only [Function.comp_def, A] using h
  have hA : A 1 = 1 + u.2.2 * u.1 * p₀⁻¹ := hcomp.hasDerivAt.unique hline
  have hratio_lt : u.1 / p₀ < 1 := (div_lt_one hp0).mpr hpq
  have hcoef_lower : -(1 / 4 : ℝ) < u.2.2 * (u.1 / p₀) := by
    have hδlower : -(1 / 4 : ℝ) < u.2.2 := (abs_lt.mp hδ).1
    have hratio_pos : 0 < u.1 / p₀ := div_pos hq0 hp0
    by_cases hδnonneg : 0 ≤ u.2.2
    · have hnonneg : 0 ≤ u.2.2 * (u.1 / p₀) := mul_nonneg hδnonneg hratio_pos.le
      linarith
    · have hδneg : u.2.2 < 0 := lt_of_not_ge hδnonneg
      have hcmp : u.2.2 * 1 < u.2.2 * (u.1 / p₀) :=
        mul_lt_mul_of_neg_left hratio_lt hδneg
      linarith
  have hcoef_eq : u.2.2 * u.1 * p₀⁻¹ = u.2.2 * (u.1 / p₀) := by
    rw [div_eq_mul_inv]
    ring
  have hcoef_pos : 0 < 1 + u.2.2 * u.1 * p₀⁻¹ := by
    rw [hcoef_eq]
    linarith
  have hinv : A.IsInvertible := by
    have hAne : A 1 ≠ 0 := by
      rw [hA]
      exact ne_of_gt hcoef_pos
    rw [← ContinuousLinearMap.toSpanSingleton_apply_map_one (R₁ := ℝ) A]
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := ContinuousLinearMap.toSpanSingleton ℝ (A 1)⁻¹) ?_ ?_
    · rw [ContinuousLinearMap.toSpanSingleton_comp_toSpanSingleton]
      ext
      simp [smul_eq_mul, hAne]
    · rw [ContinuousLinearMap.toSpanSingleton_comp_toSpanSingleton]
      ext
      simp [smul_eq_mul, hAne]
  obtain ⟨τ, hτ, hτbase, hroot⟩ :=
    Hilbert16.Rotation.exists_analytic_parameter_root hequation hinv hzero
  have htriples : ∀ᶠ s in 𝓝 u, s ∈ endTriples := endTriples_open.mem_nhds hu'
  have hτabove : ∀ᶠ s in 𝓝 u, s.1 < τ s := by
    have hgap : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.1 - τ s) u :=
      continuous_fst.continuousAt.sub hτ.continuousAt
    have hmem : (fun s : ℝ × ℝ × ℝ => s.1 - τ s) u ∈ Set.Iio 0 := by
      change u.1 - τ u < 0
      rw [hτbase]
      exact sub_neg.mpr hpq
    exact (hgap.eventually (Iio_mem_nhds hmem)).mono fun _ hs => sub_neg.mp hs
  have haction : ∀ᶠ s in 𝓝 u, action s.1 s.2.2 (τ s) = s.2.1 := by
    filter_upwards [hroot] with s hs
    change action s.1 s.2.2 (τ s) - s.2.1 = 0 at hs
    linarith
  have hEq : ∀ᶠ s in 𝓝 u, outerEnd s.1 s.2.1 s.2.2 = τ s := by
    filter_upwards [htriples, hτabove, haction] with s hs ht ha
    exact ((outerEnd_spec hs.1 hs.2.1 hs.2.2).2.2.2 (τ s) ht ha).symm
  have hev : (fun s : ℝ × ℝ × ℝ => τ s) =ᶠ[𝓝 u]
      fun s => outerEnd s.1 s.2.1 s.2.2 := by
    filter_upwards [hEq] with s hs
    exact hs.symm
  exact AnalyticAt.congr hτ hev

end Hilbert16.BoxKernels
