import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FastHalflineLimit
/-! # A finite endpoint for a trajectory with an exponentially small tail -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric
open scoped Topology

/-- Two monotone exponential envelopes give both the limiting state and an
explicit tail bound, with no dependence on a later finite cut length.
Source: 07-regular.tex:68–81; 10-terminal.tex:973–1029. -/
theorem scalar_exponential_tail_limit (z f : ℝ → ℝ) (C r : ℝ) (hC : 0 ≤ C)
    (hd : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt z (f u) (Ici 0) u)
    (state : ∀ u ∈ Ici (0 : ℝ), |z u| ≤ r)
    (bound : ∀ u ∈ Ici (0 : ℝ), |f u| ≤ C * Real.exp (-u)) :
    ∃ v : ℝ, Tendsto z atTop (𝓝 v) ∧ |v| ≤ r ∧
      ∀ u ∈ Ici (0 : ℝ), |z u - v| ≤ C * Real.exp (-u) := by
  have he (u : ℝ) : HasDerivAt (fun t : ℝ => C * Real.exp (-t))
      (-(C * Real.exp (-u))) u := by
    simpa [id_eq, mul_neg] using (((hasDerivAt_id u).neg.exp).const_mul C)
  have hzcont : ContinuousOn z (Ici 0) := fun u hu => (hd u hu).continuousWithinAt
  have hm : MonotoneOn (fun u => z u - C * Real.exp (-u)) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (hzcont.sub
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn)
      (fun u hu => ((hd u (interior_subset hu)).sub (he u).hasDerivWithinAt).mono interior_subset)
    intro u hu
    have hb := (abs_le.mp (bound u (interior_subset hu))).1
    linarith
  have ha : AntitoneOn (fun u => z u + C * Real.exp (-u)) (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (hzcont.add
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn)
      (fun u hu => ((hd u (interior_subset hu)).add (he u).hasDerivWithinAt).mono interior_subset)
    intro u hu
    have hb := (abs_le.mp (bound u (interior_subset hu))).2
    linarith
  let g : ℝ → ℝ := fun u => z (max u 0) - C * Real.exp (-(max u 0))
  have hg : Monotone g := fun u v huv =>
    hm (show max u 0 ∈ Ici (0 : ℝ) from le_max_right u 0)
      (show max v 0 ∈ Ici (0 : ℝ) from le_max_right v 0) (max_le_max_right 0 huv)
  have hgb : BddAbove (range g) := by
    refine ⟨r, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hz := (le_abs_self _).trans (state (max u 0) (show max u 0 ∈ Ici (0 : ℝ) from le_max_right u 0))
    have hpos := mul_nonneg hC (Real.exp_nonneg (-(max u 0)))
    dsimp [g]
    linarith
  let v := sSup (range g)
  have hgl : Tendsto g atTop (𝓝 v) := tendsto_atTop_ciSup hg hgb
  have hexp : Tendsto (fun u : ℝ => C * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul Real.tendsto_exp_neg_atTop_nhds_zero
  have hzl : Tendsto z atTop (𝓝 v) := by
    have hl := hgl.add hexp
    simp only [add_zero] at hl
    apply hl.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    simp [g, max_eq_left hu]
  have hll : Tendsto (fun u => z u - C * Real.exp (-u)) atTop (𝓝 v) := by
    simpa using hzl.sub hexp
  have hlu : Tendsto (fun u => z u + C * Real.exp (-u)) atTop (𝓝 v) := by
    simpa using hzl.add hexp
  refine ⟨v, hzl, le_of_tendsto hzl.abs ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact state u hu
  · intro u hu
    have hlo : z u - C * Real.exp (-u) ≤ v := by
      apply ge_of_tendsto hll
      filter_upwards [eventually_ge_atTop u] with t ht
      simpa only [sub_zero] using hm hu (hu.trans ht) ht
    have hhi : v ≤ z u + C * Real.exp (-u) := by
      apply le_of_tendsto hlu
      filter_upwards [eventually_ge_atTop u] with t ht
      simpa only [add_zero] using ha hu (hu.trans ht) ht
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Hilbert16.RawPackets
