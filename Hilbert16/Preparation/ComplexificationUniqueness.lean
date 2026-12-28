import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
/-!
# Uniqueness of complexification

Two one-variable complex analytic germs that agree on the real line agree
as complex germs. The real line supplies an accumulating set of equalities
for the analytic identity theorem.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- Agreement on the real line determines a one-variable complex analytic germ. -/
theorem complexification_unique {F G : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (heq : ∀ᶠ (t : ℝ) in 𝓝 0, F (t : ℂ) = G (t : ℂ)) :
    F =ᶠ[𝓝 (0 : ℂ)] G := by
  have hmaps : Set.MapsTo (fun t : ℝ => (t : ℂ))
      ({0}ᶜ : Set ℝ) ({0}ᶜ : Set ℂ) := by
    intro t ht
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff,
      Complex.ofReal_eq_zero] using ht
  have hcont : ContinuousWithinAt (fun t : ℝ => (t : ℂ))
      ({0}ᶜ : Set ℝ) 0 :=
    Complex.continuous_ofReal.continuousAt.continuousWithinAt
  have htend : Tendsto (fun t : ℝ => (t : ℂ))
      (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using hcont.tendsto_nhdsWithin hmaps
  exact (hF.frequently_eq_iff_eventually_eq hG).mp
    (htend.frequently (heq.filter_mono nhdsWithin_le_nhds).frequently)

end Hilbert16.Preparation
