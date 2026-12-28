import Mathlib.Analysis.Analytic.IsolatedZeros
import Hilbert16.Preparation.GermDomain
import Hilbert16.Preparation.Statements
/-!
# Regular directions for real analytic germs

A nonzero analytic germ remains nonzero on some line through the origin.
The one-variable factorization theorem then gives finite vanishing order
and a nonvanishing analytic factor on that line.
-/

namespace Hilbert16.Preparation

open Set Filter Metric
open scoped Topology

/-- A nonzero real analytic germ has a nonzero restriction to some line. -/
theorem AnalyticAt.exists_nonzeroLine {n : ℕ} {f : Space n → ℝ}
    (hf : AnalyticAt ℝ f 0) (hne : ¬ f =ᶠ[𝓝 (0 : Space n)] 0) :
    ∃ v : Space n, AnalyticAt ℝ (fun t : ℝ => f (t • v)) 0 ∧
      ¬ (fun t : ℝ => f (t • v)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
  obtain ⟨r, hr, hfa⟩ := hf.exists_ball_analyticOnNhd
  have hex : ∃ v ∈ ball (0 : Space n) r, f v ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hne (Filter.eventually_of_mem (ball_mem_nhds _ hr) hn)
  obtain ⟨v, hv, hfv⟩ := hex
  have hline : AnalyticOnNhd ℝ (fun t : ℝ => f (t • v)) (Icc (0 : ℝ) 1) := by
    intro t ht
    have htv : t • v ∈ ball (0 : Space n) r := by
      apply mem_ball_zero_iff.mpr
      calc
        ‖t • v‖ = t * ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)
        _ < r := by simpa only [one_mul] using mem_ball_zero_iff.mp hv
    exact (hfa _ htv).comp (f := fun s : ℝ => s • v) (x := t)
      (analyticAt_id.smul (analyticAt_const (v := v)))
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨v, hline 0 hzero, ?_⟩
  intro hlinezero
  have hon := hline.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_Icc hzero hlinezero
  have hone := hon (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  exact hfv (by simpa only [one_smul, Pi.zero_apply] using hone)

/-- A nonzero analytic germ has finite vanishing order along some line. -/
theorem AnalyticAt.exists_regularLine {n : ℕ} {f : Space n → ℝ}
    (hf : AnalyticAt ℝ f 0) (hne : ¬ f =ᶠ[𝓝 (0 : Space n)] 0) :
    ∃ (v : Space n) (k : ℕ) (u : ℝ → ℝ),
      AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), f (t • v) = t ^ k * u t := by
  obtain ⟨v, hv, hvne⟩ := AnalyticAt.exists_nonzeroLine hf hne
  obtain ⟨k, u, hu, hu0, hfactor⟩ :=
    hv.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hvne
  exact ⟨v, k, u, hu, hu0, by simpa only [sub_zero, smul_eq_mul] using hfactor⟩

end Hilbert16.Preparation
