import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TwoEndpointIncrement
/-! # Convergence at a growing initial fast cut -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric
open scoped Topology

/-- Fixed-cut convergence and the integrated endpoint estimate identify
the state at a growing cut. The fast cut diverges while its physical time
vanishes; the opposite endpoint stays infinitely far away in fast time.
Source: 07-regular.tex:68–81; 10-terminal.tex:973–1029. -/
theorem scalar_moving_fast_cut_limit (q U : ℕ → ℝ) (z : ℕ → ℝ → ℝ)
    (w : ℝ → ℝ) (v B N : ℝ)
    (hU : Tendsto U atTop atTop)
    (hphysical : Tendsto (fun n => U n / q n) atTop (𝓝 0))
    (hright : Tendsto (fun n => q n - U n) atTop atTop)
    (hfinite : ∀ A : ℝ, 0 < A → Tendsto (fun n => z n A) atTop (𝓝 (w A)))
    (hwend : Tendsto w atTop (𝓝 v))
    (increment : ∀ n A u, 0 ≤ A → A ≤ u → u ≤ q n →
      |z n u - z n A| ≤ (B / q n) * u + N * (Real.exp (-A) + Real.exp (u - q n))) :
    Tendsto (fun n => z n (U n)) atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have htail : Tendsto (fun A : ℝ => N * Real.exp (-A) + |w A - v|) atTop (𝓝 0) := by
    simpa only [mul_zero, sub_self, abs_zero, add_zero] using
      ((tendsto_const_nhds (x := N)).mul Real.tendsto_exp_neg_atTop_nhds_zero).add
        (hwend.sub_const v).abs
  obtain ⟨A, hA, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htail.eventually (Iio_mem_nhds (half_pos hε)))).exists
  have hleft : Tendsto (fun n => (B / q n) * U n) atTop (𝓝 0) := by
    simpa only [div_mul_eq_mul_div, mul_div_assoc, mul_zero] using
      (tendsto_const_nhds (x := B)).mul hphysical
  have hright' : Tendsto (fun n => N * Real.exp (U n - q n)) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_sub, Function.comp_def] using
      (tendsto_const_nhds (x := N)).mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp hright)
  have hdiff : Tendsto (fun n => |z n A - w A|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using ((hfinite A hA).sub_const (w A)).abs
  have herror : Tendsto (fun n => (B / q n) * U n + N * Real.exp (U n - q n) +
      |z n A - w A|) atTop (𝓝 0) := by
    simpa only [add_zero] using (hleft.add hright').add hdiff
  filter_upwards [hU.eventually (eventually_ge_atTop A),
    hright.eventually (eventually_ge_atTop (0 : ℝ)),
    herror.eventually (Iio_mem_nhds (half_pos hε))] with n hUA hqU he
  rw [Real.dist_eq]
  have hi := increment n A (U n) hA.le hUA (by linarith)
  have ht₁ := abs_sub_le (z n (U n)) (z n A) v
  have ht₂ := abs_sub_le (z n A) (w A) v
  linarith

end Hilbert16.RawPackets
