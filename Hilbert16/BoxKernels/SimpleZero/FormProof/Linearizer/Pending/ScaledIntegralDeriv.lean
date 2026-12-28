import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearizer.Defs
/-!
# The scaled integral is a primitive
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Set Metric Filter MeasureTheory Topology
open scoped Topology

/-- For `t ∈ [0, 1]` and `v` in the disc, `t v` stays in the disc. -/
private lemma mem_ball_scaled_segment {R : ℝ} {v : ℂ} (hv : v ∈ ball (0 : ℂ) R) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) * v ∈ ball (0 : ℂ) R := by
  rw [mem_ball_iff_norm, sub_zero] at hv ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg v)
    (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)).trans_lt hv

/-
Proof sketch:
Put `Ψ(v) = ∫₀¹ φ(t v) dt`. On a closed ball `closedBall u δ ⊆ ball 0 R` the derivative `φ'` is
bounded (continuous on a compact set), so differentiation under the integral
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`, Mathlib ParametricIntervalIntegral) gives
`Ψ'(u) = ∫₀¹ t φ'(t u) dt` (for `t ∈ [0,1]`, `t v ∈ ball 0 R` when `v ∈ ball 0 R`). Then
`(v Ψ(v))' = Ψ(u) + u Ψ'(u) = ∫₀¹ (φ(t u) + t u φ'(t u)) dt = ∫₀¹ d/dt (t φ(t u)) dt = φ(u)`
(`intervalIntegral.integral_eq_sub_of_hasDerivAt`, the integrand being continuous).
-/
/-- `v ↦ v ∫₀¹ φ(t v) dt` is a primitive of an analytic `φ` on a disc. -/
theorem hasDerivAt_scaled_integral {R : ℝ} {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ (ball 0 R))
    {u : ℂ} (hu : u ∈ ball (0 : ℂ) R) :
    HasDerivAt (fun v : ℂ => v * ∫ t in (0 : ℝ)..1, φ ((t : ℂ) * v)) (φ u) u := by
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hu)
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hcl : closedBall u δ ⊆ ball (0 : ℂ) R :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεball
  let S : Set ℂ := (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) '' (Icc (0 : ℝ) 1 ×ˢ closedBall u δ)
  have hScont : Continuous (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd
  have hS : IsCompact S := (isCompact_Icc.prod (isCompact_closedBall u δ)).image hScont
  have hSsub : S ⊆ ball (0 : ℂ) R := by
    rintro _ ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
    exact mem_ball_scaled_segment (hcl hv) ht
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn ((hφ.deriv).continuousOn.mono hSsub)
  have hIoc : uIoc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  have hscale : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ closedBall u δ,
      ‖(t : ℂ) * deriv φ ((t : ℂ) * v)‖ ≤ C := by
    intro t ht v hv
    have hz : (t : ℂ) * v ∈ S := ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)).trans (hC _ hz)
  have hFcont : ∀ v ∈ closedBall u δ,
      ContinuousOn (fun t : ℝ => φ ((t : ℂ) * v)) (Icc (0 : ℝ) 1) := by
    intro v hv
    refine hφ.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn ?_
    intro t ht
    exact mem_ball_scaled_segment (hcl hv) ht
  have hFmeas : ∀ᶠ v in 𝓝 u, AEStronglyMeasurable (fun t : ℝ => φ ((t : ℂ) * v))
      (volume.restrict (uIoc (0 : ℝ) 1)) := by
    filter_upwards [closedBall_mem_nhds u hδ] with v hv
    exact (hFcont v hv).aestronglyMeasurable_of_subset_isCompact isCompact_Icc
      measurableSet_uIoc hIoc
  have hFint : IntervalIntegrable (fun t : ℝ => φ ((t : ℂ) * u)) volume 0 1 :=
    (hFcont u (mem_closedBall_self hδ.le)).intervalIntegrable_of_Icc zero_le_one
  have hF'cont : ContinuousOn (fun t : ℝ => (t : ℂ) * deriv φ ((t : ℂ) * u)) (Icc (0 : ℝ) 1) := by
    refine Complex.continuous_ofReal.continuousOn.mul ?_
    refine (hφ.deriv).continuousOn.comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn ?_
    intro t ht
    exact mem_ball_scaled_segment hu ht
  have hF'meas : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) * deriv φ ((t : ℂ) * u))
      (volume.restrict (uIoc (0 : ℝ) 1)) :=
    hF'cont.aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_uIoc hIoc
  have h_bound : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → ∀ v ∈ closedBall u δ,
      ‖(t : ℂ) * deriv φ ((t : ℂ) * v)‖ ≤ C := by
    filter_upwards with t ht v hv
    exact hscale t (hIoc ht) v hv
  have h_diff : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → ∀ v ∈ closedBall u δ,
      HasDerivAt (fun y : ℂ => φ ((t : ℂ) * y)) ((t : ℂ) * deriv φ ((t : ℂ) * v)) v := by
    filter_upwards with t ht v hv
    have hz : (t : ℂ) * v ∈ ball (0 : ℂ) R := mem_ball_scaled_segment (hcl hv) (hIoc ht)
    have hlin : HasDerivAt (fun y : ℂ => (t : ℂ) * y) (t : ℂ) v := by
      simpa using (hasDerivAt_id v).const_mul (t : ℂ)
    exact (((hφ _ hz).differentiableAt).hasDerivAt.comp v hlin).congr_deriv (mul_comm _ _)
  have hΨ : HasDerivAt (fun v : ℂ => ∫ t in (0 : ℝ)..1, φ ((t : ℂ) * v))
      (∫ t in (0 : ℝ)..1, (t : ℂ) * deriv φ ((t : ℂ) * u)) u :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := 0) (b := 1)
      (F := fun v t => φ ((t : ℂ) * v))
      (F' := fun v t => (t : ℂ) * deriv φ ((t : ℂ) * v))
      (bound := fun _ : ℝ => C)
      (s := closedBall u δ)
      (closedBall_mem_nhds u hδ)
      hFmeas hFint hF'meas h_bound intervalIntegrable_const h_diff).2
  -- `∫ (φ(tu) + t u φ'(tu)) dt = φ(u)` by the fundamental theorem of calculus
  have hval : (∫ t in (0 : ℝ)..1, φ ((t : ℂ) * u)) +
      u * ∫ t in (0 : ℝ)..1, (t : ℂ) * deriv φ ((t : ℂ) * u) = φ u := by
    let path : ℝ → ℂ := fun t => (t : ℂ) * u
    have hpath_maps : MapsTo path (Icc (0 : ℝ) 1) (ball (0 : ℂ) R) :=
      fun t ht => mem_ball_scaled_segment hu ht
    have hpath_cont : ContinuousOn path (Icc (0 : ℝ) 1) :=
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
    have hφline : ContinuousOn (φ ∘ path) (Icc (0 : ℝ) 1) :=
      hφ.continuousOn.comp hpath_cont hpath_maps
    have hφ'line : ContinuousOn (deriv φ ∘ path) (Icc (0 : ℝ) 1) :=
      (hφ.deriv).continuousOn.comp hpath_cont hpath_maps
    let g : ℝ → ℂ := fun t => (t : ℂ) * φ (path t)
    let g' : ℝ → ℂ := fun t => φ (path t) + (t : ℂ) * (deriv φ (path t) * u)
    have hgderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
      intro t ht
      have htu : path t ∈ ball (0 : ℂ) R := hpath_maps ht
      have hpath : HasDerivAt path u t := by
        simpa [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
          (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u
      have hcomp : HasDerivAt (fun s : ℝ => φ (path s)) (deriv φ (path t) * u) t :=
        ((hφ _ htu).differentiableAt.hasDerivAt).comp t hpath
      have hre : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
        simpa [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
          Complex.ofRealCLM.hasDerivAt (x := t)
      simpa [g, g', path, one_mul] using! hre.mul hcomp
    have hg'cont : ContinuousOn g' (Icc (0 : ℝ) 1) :=
      hφline.add (Complex.continuous_ofReal.continuousOn.mul
        (hφ'line.mul continuous_const.continuousOn))
    have hint : IntervalIntegrable g' volume 0 1 :=
      hg'cont.intervalIntegrable_of_Icc zero_le_one
    have hftc : ∫ t in (0 : ℝ)..1, g' t = g 1 - g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hgderiv t (by rwa [uIcc_of_le zero_le_one] at ht)) hint
    have hg10 : g 1 - g 0 = φ u := by
      simp [g, path, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul]
    have hintφ : IntervalIntegrable (φ ∘ path) volume 0 1 :=
      hφline.intervalIntegrable_of_Icc zero_le_one
    have hintrest : IntervalIntegrable
        (fun t : ℝ => (t : ℂ) * (deriv φ (path t) * u)) volume 0 1 :=
      (Complex.continuous_ofReal.continuousOn.mul
        (hφ'line.mul continuous_const.continuousOn)).intervalIntegrable_of_Icc zero_le_one
    have hsplit : ∫ t in (0 : ℝ)..1, g' t =
        (∫ t in (0 : ℝ)..1, φ (path t)) +
          ∫ t in (0 : ℝ)..1, (t : ℂ) * (deriv φ (path t) * u) := by
      simpa [g'] using intervalIntegral.integral_add hintφ hintrest
    have hpull : ∫ t in (0 : ℝ)..1, (t : ℂ) * (deriv φ (path t) * u) =
        u * ∫ t in (0 : ℝ)..1, (t : ℂ) * deriv φ (path t) := by
      rw [show (fun t : ℝ => (t : ℂ) * (deriv φ (path t) * u)) =
          (fun t : ℝ => u * ((t : ℂ) * deriv φ (path t))) by ext t; ring,
        intervalIntegral.integral_const_mul]
    calc (∫ t in (0 : ℝ)..1, φ ((t : ℂ) * u)) +
          u * ∫ t in (0 : ℝ)..1, (t : ℂ) * deriv φ ((t : ℂ) * u)
        = (∫ t in (0 : ℝ)..1, φ (path t)) +
            ∫ t in (0 : ℝ)..1, (t : ℂ) * (deriv φ (path t) * u) := by
          simp [path, hpull]
      _ = ∫ t in (0 : ℝ)..1, g' t := by rw [hsplit]
      _ = g 1 - g 0 := hftc
      _ = φ u := hg10
  refine ((hasDerivAt_id u).mul hΨ).congr_deriv ?_
  rw [one_mul]
  exact hval

end Hilbert16.BoxKernels
