import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalModels.SeriesMultipliers
import Hilbert16.TerminalModels.StableRealField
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

end Hilbert16.TerminalModels
