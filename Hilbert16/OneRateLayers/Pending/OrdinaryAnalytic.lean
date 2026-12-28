import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
/-!
# Analytic complex lifts of real ordinary functions
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

private theorem analyticAt_real_exp (x : ℝ) : AnalyticAt ℝ Real.exp x := by
  let c : ℕ → ℝ := fun n => Real.exp x * (n.factorial : ℝ)⁻¹
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hfac : Summable (fun n : ℕ => (1 : ℝ) / (n.factorial : ℝ)) := by
    simpa using Real.summable_pow_div_factorial (1 : ℝ)
  have hc : Summable (fun n : ℕ => ‖c n‖) := by
    simpa [c, norm_mul] using hfac.mul_left ‖Real.exp x‖
  have hp : Summable (fun n : ℕ => ‖p n‖ * (1 : ℝ) ^ n) := by
    simpa [p, FormalMultilinearSeries.ofScalars_norm] using hc
  have hr : (1 : ENNReal) ≤ p.radius := p.le_radius_of_summable (r := 1) hp
  have hfac0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n.factorial : ℝ)) atTop (𝓝 0) :=
    hfac.tendsto_atTop_zero
  have hbound0 : Tendsto (fun n : ℕ => 2 * ((1 : ℝ) / (n.factorial : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hfac0
  refine ⟨p, (1 : ENNReal), hr, by norm_num, ?_⟩
  intro y hy
  have hy' : |y| ≤ 1 := by
    have hyball : ENNReal.ofReal ‖y‖ < 1 := by
      simpa only [Metric.mem_eball, edist_dist, dist_zero_right] using hy
    have hy'' : ‖y‖ < 1 := ENNReal.ofReal_lt_one.mp hyball
    simpa [Real.norm_eq_abs] using hy''.le
  have htail : ∀ᶠ n : ℕ in atTop,
      |Real.exp y - ∑ i ∈ Finset.range n, y ^ i / (i.factorial : ℝ)| ≤
        2 * ((1 : ℝ) / (n.factorial : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hrem := Real.exp_bound (x := y) (n := n) hy'
      (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hf0 : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hratio : (n.succ : ℝ) / ((n.factorial : ℝ) * n) ≤
        2 * ((1 : ℝ) / (n.factorial : ℝ)) := by
      rw [div_le_iff₀ (mul_pos hf0 hn0)]
      calc
        (n.succ : ℝ) ≤ 2 * n := by exact_mod_cast (show n + 1 ≤ 2 * n by omega)
        _ = 2 * ((1 : ℝ) / (n.factorial : ℝ)) * ((n.factorial : ℝ) * n) := by
          field_simp
    calc
      |Real.exp y - ∑ i ∈ Finset.range n, y ^ i / (i.factorial : ℝ)| ≤
          |y| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n)) := hrem
      _ ≤ 1 * ((n.succ : ℝ) / ((n.factorial : ℝ) * n)) := by
        exact mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg y) hy') (by positivity)
      _ ≤ 2 * ((1 : ℝ) / (n.factorial : ℝ)) := by simpa using hratio
  have habs : Tendsto
      (fun n : ℕ => |Real.exp y - ∑ i ∈ Finset.range n, y ^ i / (i.factorial : ℝ)|)
      atTop (𝓝 0) := squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) htail hbound0
  have herr : Tendsto
      (fun n : ℕ => Real.exp y - ∑ i ∈ Finset.range n, y ^ i / (i.factorial : ℝ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.norm_eq_abs] using habs
  have hpartial : Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range n, y ^ i / (i.factorial : ℝ))
      atTop (𝓝 (Real.exp y)) := by
    have hsub : Tendsto
        (fun n : ℕ => Real.exp y -
          (Real.exp y - ∑ i ∈ Finset.range n, y ^ i / (i.factorial : ℝ)))
        atTop (𝓝 (Real.exp y - 0)) := tendsto_const_nhds.sub herr
    simpa [sub_sub_cancel_left] using hsub
  have hseries := Real.summable_pow_div_factorial y
  have htsum : (∑' n : ℕ, y ^ n / (n.factorial : ℝ)) = Real.exp y :=
    tendsto_nhds_unique hseries.hasSum.tendsto_sum_nat hpartial
  have hhasSum : HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (Real.exp y) :=
    hseries.hasSum_iff.mpr htsum
  simpa [p, c, FormalMultilinearSeries.ofScalars_apply_eq, Real.exp_add,
    div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hhasSum.mul_left (Real.exp x)

/- Proof sketch. `Complex.ofRealCLM` is a continuous linear map, hence analytic; compose with `hg` (`AnalyticAt.comp`), and for the exponential compose `Real.exp` (`analyticAt_rexp`, or `AnalyticAt.rexp`) with `s • g` first. -/
/-- The complex lift of a real analytic function and of its real exponentials are analytic. -/
theorem analyticAt_ofReal_exp {n : ℕ} {b : Space n} {g : Space n → ℝ} (hg : AnalyticAt ℝ g b) (s : ℝ) :
    AnalyticAt ℝ (fun t => (g t : ℂ)) b ∧ AnalyticAt ℝ (fun t => (Real.exp (s * g t) : ℂ)) b := by
  constructor
  · exact (Complex.ofRealCLM.analyticAt _).comp hg
  · exact (Complex.ofRealCLM.analyticAt _).comp
      ((analyticAt_real_exp _).comp (analyticAt_const.mul hg))

end Hilbert16.OneRateLayers
