import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripProfiles
/-! # A logarithmic cut used to construct the unforced reference -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter
open scoped Topology

def layerGrowingCut (q : ℝ) : ℝ := 2 * Real.log q

theorem layerGrowingCut_exponential (q : ℝ) (hq : 0 < q) :
    q * Real.exp (-layerGrowingCut q) = q⁻¹ := by
  rw [layerGrowingCut, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hq]
  field_simp

/-- This temporary cut has vanishing physical time and uniformly vanishing
middle forcing. It constructs the reference trajectory; the eventual
normalized family still uses a single fixed cut.
Source: 07-regular.tex:68–81; 10-terminal.tex:973–1029. -/
theorem layerGrowingCut_limits (q : ℕ → ℝ) (large : Tendsto q atTop atTop) :
    Tendsto (fun n => layerGrowingCut (q n)) atTop atTop ∧
      Tendsto (fun n => layerGrowingCut (q n) / q n) atTop (𝓝 0) ∧
      Tendsto (fun n => q n - layerGrowingCut (q n)) atTop atTop ∧
      Tendsto (fun n => q n * Real.exp (-layerGrowingCut (q n))) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 0 ≤ layerGrowingCut (q n) ∧ 2 * layerGrowingCut (q n) ≤ q n := by
  have hU : Tendsto (fun n => layerGrowingCut (q n)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_log_atTop.comp large)
  have hlog : Tendsto (fun n => Real.log (q n) / q n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp large
  have hδ : Tendsto (fun n => layerGrowingCut (q n) / q n) atTop (𝓝 0) := by
    simpa only [layerGrowingCut, mul_div_assoc, mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hlog
  have hsafe : ∀ᶠ n in atTop, 0 ≤ layerGrowingCut (q n) ∧ layerGrowingCut (q n) ≤ q n / 2 := by
    filter_upwards [hU.eventually (eventually_ge_atTop (0 : ℝ)),
      large.eventually (eventually_gt_atTop (0 : ℝ)),
      hδ.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hUn hqn hδn
    refine ⟨hUn, ?_⟩
    have h := (div_le_iff₀ hqn).mp hδn.le
    linarith
  have hright : Tendsto (fun n => q n - layerGrowingCut (q n)) atTop atTop := by
    apply tendsto_atTop_mono' atTop ?_ (Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) large)
    filter_upwards [hsafe] with n hn
    linarith [hn.2]
  have hsmall : Tendsto (fun n => q n * Real.exp (-layerGrowingCut (q n))) atTop (𝓝 0) := by
    apply (tendsto_inv_atTop_zero.comp large).congr'
    filter_upwards [large.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    exact (layerGrowingCut_exponential (q n) hn).symm
  exact ⟨hU, hδ, hright, hsmall, hsafe.mono fun n hn => ⟨hn.1, by linarith [hn.2]⟩⟩

end Hilbert16.RawPackets
