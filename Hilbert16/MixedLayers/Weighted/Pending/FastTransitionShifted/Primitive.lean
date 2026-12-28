import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
/-!
# A primitive on a disk by radial integration
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set MeasureTheory intervalIntegral
open scoped Topology

/- Proof sketch. Put `F v' := v' * ∫ s in 0..1, Ψ (v' * s)`. Fix `r` with `‖v‖ < r < R` and work on the ball of radius
`(r - ‖v‖) / 2` about `v`: there `v' * s` stays in the closed ball of radius `r` for `s ∈ [0, 1]`. Differentiate under the integral
sign (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`) the integrand `v' ↦ v' * Ψ (v' * s)`, whose derivative is
`Ψ (v' * s) + v' * s * deriv Ψ (v' * s)`; `deriv Ψ` is bounded on the closed ball of radius `r` by the Cauchy estimate
(`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` on circles of radius `(R - r) / 2`, or continuity of `deriv Ψ` on a compact
set), which gives the dominating constant. The resulting derivative `∫ s in 0..1, (Ψ (v s) + v s Ψ' (v s))` is
`∫ s in 0..1, d/ds [s * Ψ (v s)] = 1 * Ψ v - 0` by FTC (`integral_eq_sub_of_hasDerivAt`, the integrand is continuous). -/
/-- The radial primitive `v ↦ v ∫₀¹ Ψ(v s) ds` of a holomorphic function on a disk about `0` has derivative `Ψ`. -/
theorem hasDerivAt_mul_integral_comp_mul {Ψ : ℂ → ℂ} {R : ℝ} (hΨ : DifferentiableOn ℂ Ψ (Metric.ball 0 R)) {v : ℂ}
    (hv : ‖v‖ < R) :
    HasDerivAt (fun v' : ℂ => v' * ∫ s in (0 : ℝ)..1, Ψ (v' * (s : ℂ))) (Ψ v) v := by
  -- Radii: `‖v‖ < r < R`, and a neighbourhood `ball v ε` on which `‖x‖ ≤ r`.
  obtain ⟨r, hvr, hrR⟩ : ∃ r : ℝ, ‖v‖ < r ∧ r < R := ⟨(‖v‖ + R) / 2, by linarith, by linarith⟩
  have hr0 : 0 ≤ r := le_trans (norm_nonneg _) hvr.le
  obtain ⟨ε, hε0, hεr⟩ : ∃ ε : ℝ, 0 < ε ∧ ‖v‖ + ε ≤ r := ⟨(r - ‖v‖) / 2, by linarith, by linarith⟩
  have hK : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball 0 R := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff]
    linarith
  have hball : ∀ x ∈ Metric.ball v ε, ‖x‖ ≤ r := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have := norm_sub_norm_le x v
    linarith
  -- Bounds for `Ψ` and `deriv Ψ` on the closed ball of radius `r`.
  have hDc : ContinuousOn (deriv Ψ) (Metric.ball 0 R) := (hΨ.deriv Metric.isOpen_ball).continuousOn
  have hΨc : ContinuousOn Ψ (Metric.closedBall 0 r) := hΨ.continuousOn.mono hK
  have hDc' : ContinuousOn (deriv Ψ) (Metric.closedBall 0 r) := hDc.mono hK
  obtain ⟨C1, hC1⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hΨc
  obtain ⟨C2, hC2⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hDc'
  -- For `‖x‖ ≤ r` and `s ∈ [0, 1]`, the point `x * s` lies in the closed ball of radius `r`.
  have hmem : ∀ x : ℂ, ‖x‖ ≤ r → ∀ s : ℝ, s ∈ Set.uIcc (0 : ℝ) 1 → x * (s : ℂ) ∈ Metric.closedBall (0 : ℂ) r := by
    intro x hx s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    obtain ⟨hs0, hs1⟩ := hs
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
    nlinarith [norm_nonneg x, mul_nonneg (norm_nonneg x) (sub_nonneg.2 hs1)]
  have hmemR : ∀ x : ℂ, ‖x‖ ≤ r → ∀ s : ℝ, s ∈ Set.uIcc (0 : ℝ) 1 → x * (s : ℂ) ∈ Metric.ball 0 R :=
    fun x hx s hs => hK (hmem x hx s hs)
  -- Continuity in the real variable on `[0, 1]`.
  have hlin : ∀ x : ℂ, ContinuousOn (fun s : ℝ => x * (s : ℂ)) (Set.uIcc 0 1) :=
    fun x => (continuous_const.mul Complex.continuous_ofReal).continuousOn
  have hcΨ : ∀ x : ℂ, ‖x‖ ≤ r → ContinuousOn (fun s : ℝ => Ψ (x * (s : ℂ))) (Set.uIcc 0 1) :=
    fun x hx => hΨc.comp (hlin x) (fun s hs => hmem x hx s hs)
  have hcD : ∀ x : ℂ, ‖x‖ ≤ r → ContinuousOn (fun s : ℝ => deriv Ψ (x * (s : ℂ))) (Set.uIcc 0 1) :=
    fun x hx => hDc'.comp (hlin x) (fun s hs => hmem x hx s hs)
  have hcF' : ∀ x : ℂ, ‖x‖ ≤ r →
      ContinuousOn (fun s : ℝ => Ψ (x * (s : ℂ)) + x * (deriv Ψ (x * (s : ℂ)) * (s : ℂ))) (Set.uIcc 0 1) :=
    fun x hx => (hcΨ x hx).add (continuousOn_const.mul ((hcD x hx).mul Complex.continuous_ofReal.continuousOn))
  have hcF : ∀ x : ℂ, ‖x‖ ≤ r → ContinuousOn (fun s : ℝ => x * Ψ (x * (s : ℂ))) (Set.uIcc 0 1) :=
    fun x hx => continuousOn_const.mul (hcΨ x hx)
  -- Differentiability in the parameter `x`, for each fixed real `s`.
  have hderivx : ∀ (x : ℂ) (s : ℝ), x * (s : ℂ) ∈ Metric.ball (0 : ℂ) R →
      HasDerivAt (fun y : ℂ => y * Ψ (y * (s : ℂ)))
        (Ψ (x * (s : ℂ)) + x * (deriv Ψ (x * (s : ℂ)) * (s : ℂ))) x := by
    intro x s hxs
    have hΨx : HasDerivAt Ψ (deriv Ψ (x * (s : ℂ))) (x * (s : ℂ)) :=
      (hΨ.differentiableAt (Metric.isOpen_ball.mem_nhds hxs)).hasDerivAt
    have hl : HasDerivAt (fun y : ℂ => y * (s : ℂ)) (s : ℂ) x := hasDerivAt_mul_const (s : ℂ)
    have h1 : HasDerivAt (fun y : ℂ => Ψ (y * (s : ℂ))) (deriv Ψ (x * (s : ℂ)) * (s : ℂ)) x :=
      hΨx.comp x hl
    have h2 := (hasDerivAt_id' x).mul h1
    exact h2.congr_deriv (by ring)
  -- The dominated differentiation under the integral sign.
  have hFmeas : ∀ᶠ x in nhds v,
      AEStronglyMeasurable (fun s : ℝ => x * Ψ (x * (s : ℂ))) (MeasureTheory.volume.restrict (Set.uIoc 0 1)) := by
    filter_upwards [Metric.ball_mem_nhds v hε0] with x hx
    exact ((hcF x (hball x hx)).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hFint : IntervalIntegrable (fun s : ℝ => v * Ψ (v * (s : ℂ))) MeasureTheory.volume 0 1 :=
    (hcF v hvr.le).intervalIntegrable
  have hF'meas : AEStronglyMeasurable
      (fun s : ℝ => Ψ (v * (s : ℂ)) + v * (deriv Ψ (v * (s : ℂ)) * (s : ℂ)))
      (MeasureTheory.volume.restrict (Set.uIoc 0 1)) :=
    ((hcF' v hvr.le).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hbound : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ∈ Set.uIoc (0 : ℝ) 1 →
      ∀ x ∈ Metric.ball v ε,
        ‖Ψ (x * (t : ℂ)) + x * (deriv Ψ (x * (t : ℂ)) * (t : ℂ))‖ ≤ C1 + r * C2 := by
    refine MeasureTheory.ae_of_all _ (fun t ht x hx => ?_)
    have ht' : t ∈ Set.uIcc (0 : ℝ) 1 := Set.uIoc_subset_uIcc ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hxt : x * (t : ℂ) ∈ Metric.closedBall (0 : ℂ) r := hmem x (hball x hx) t ht'
    have hA : ‖Ψ (x * (t : ℂ))‖ ≤ C1 := hC1 _ hxt
    have hB : ‖deriv Ψ (x * (t : ℂ))‖ ≤ C2 := hC2 _ hxt
    have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    have h3 : ‖deriv Ψ (x * (t : ℂ))‖ * t ≤ C2 := by
      nlinarith [norm_nonneg (deriv Ψ (x * (t : ℂ))), mul_le_mul_of_nonneg_left ht.2 (norm_nonneg (deriv Ψ (x * (t : ℂ))))]
    have h4 : ‖x‖ * (‖deriv Ψ (x * (t : ℂ))‖ * t) ≤ r * C2 :=
      mul_le_mul (hball x hx) h3 (mul_nonneg (norm_nonneg _) ht.1.le) hr0
    calc ‖Ψ (x * (t : ℂ)) + x * (deriv Ψ (x * (t : ℂ)) * (t : ℂ))‖
        ≤ ‖Ψ (x * (t : ℂ))‖ + ‖x * (deriv Ψ (x * (t : ℂ)) * (t : ℂ))‖ := norm_add_le _ _
      _ ≤ C1 + r * C2 := by
        rw [norm_mul, norm_mul, hnt]
        linarith
  have hdiff : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ∈ Set.uIoc (0 : ℝ) 1 →
      ∀ x ∈ Metric.ball v ε,
        HasDerivAt (fun y : ℂ => y * Ψ (y * (t : ℂ)))
          (Ψ (x * (t : ℂ)) + x * (deriv Ψ (x * (t : ℂ)) * (t : ℂ))) x := by
    refine MeasureTheory.ae_of_all _ (fun t ht x hx => ?_)
    exact hderivx x t (hmemR x (hball x hx) t (Set.uIoc_subset_uIcc ht))
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (F := fun x (s : ℝ) => x * Ψ (x * (s : ℂ)))
    (F' := fun x (s : ℝ) => Ψ (x * (s : ℂ)) + x * (deriv Ψ (x * (s : ℂ)) * (s : ℂ)))
    (x₀ := v) (s := Metric.ball v ε) (a := 0) (b := 1) (bound := fun _ => C1 + r * C2)
    (Metric.ball_mem_nhds v hε0) hFmeas hFint hF'meas hbound intervalIntegrable_const hdiff
  -- The derivative of the integral is the integral of the derivative, which is `Ψ v` by the
  -- fundamental theorem of calculus applied to `s ↦ s * Ψ (v * s)`.
  have hval : ∫ t in (0 : ℝ)..1, (Ψ (v * (t : ℂ)) + v * (deriv Ψ (v * (t : ℂ)) * (t : ℂ))) = Ψ v := by
    have hG : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => (s : ℂ) * Ψ (v * (s : ℂ)))
          (Ψ (v * (s : ℂ)) + v * (deriv Ψ (v * (s : ℂ)) * (s : ℂ))) s := by
      intro s hs
      have hvs : v * (s : ℂ) ∈ Metric.ball (0 : ℂ) R := hmemR v hvr.le s hs
      have hl : HasDerivAt (fun s : ℝ => v * (s : ℂ)) v s := by
        simpa using ((hasDerivAt_id s).ofReal_comp).const_mul v
      have hΨs : HasDerivAt (fun s : ℝ => Ψ (v * (s : ℂ))) (deriv Ψ (v * (s : ℂ)) * v) s := by
        have hd : HasDerivAt Ψ (deriv Ψ (v * (s : ℂ))) (v * (s : ℂ)) :=
          (hΨ.differentiableAt (Metric.isOpen_ball.mem_nhds hvs)).hasDerivAt
        exact (hd.scomp s hl).congr_deriv (by simp only [smul_eq_mul]; ring)
      have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := by
        simpa using (hasDerivAt_id s).ofReal_comp
      exact (hid.mul hΨs).congr_deriv (by ring)
    have hint : IntervalIntegrable
        (fun t : ℝ => Ψ (v * (t : ℂ)) + v * (deriv Ψ (v * (t : ℂ)) * (t : ℂ))) MeasureTheory.volume 0 1 :=
      (hcF' v hvr.le).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
    simp
  have hfun : (fun v' : ℂ => v' * ∫ s in (0 : ℝ)..1, Ψ (v' * (s : ℂ)))
      = fun v' : ℂ => ∫ s in (0 : ℝ)..1, v' * Ψ (v' * (s : ℂ)) := by
    funext v'
    rw [intervalIntegral.integral_const_mul]
  rw [hfun]
  have h : HasDerivAt (fun x : ℂ => ∫ t in (0 : ℝ)..1, x * Ψ (x * (t : ℂ)))
      (∫ t in (0 : ℝ)..1, (Ψ (v * (t : ℂ)) + v * (deriv Ψ (v * (t : ℂ)) * (t : ℂ)))) v := key.2
  rw [hval] at h
  exact h

end Hilbert16.MixedLayers
