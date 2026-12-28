import Mathlib.Analysis.Analytic.Order
/-!
# Local zeros of real analytic functions
-/

noncomputable section

open Filter
open scoped Topology

namespace Hilbert16.Rotation

/-- A non-identically-zero analytic germ vanishing at the origin has a finite positive order. -/
theorem analytic_zero_has_finite_order_factor {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hf0 : f 0 = 0)
    (hn : ¬ ∀ᶠ r in 𝓝 (0 : ℝ), f r = 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ g : ℝ → ℝ,
      AnalyticAt ℝ g 0 ∧ g 0 ≠ 0 ∧
        ∀ᶠ r in 𝓝 (0 : ℝ), f r = r ^ m * g r := by
  obtain ⟨m, g, hg, hg0, hfactor⟩ :=
    (hf.exists_eventuallyEq_pow_smul_nonzero_iff).2 hn
  have hm : m ≠ 0 := by
    intro hm
    subst m
    have hfg : f 0 = g 0 := by
      simpa using hfactor.self_of_nhds
    apply hg0
    rw [← hfg, hf0]
  refine ⟨m, Nat.pos_of_ne_zero hm, g, hg, hg0, ?_⟩
  filter_upwards [hfactor] with r hr
  simpa [sub_zero, smul_eq_mul] using hr

/-- The derivative of a finite positive-order analytic zero is nonzero at all nearby nonzero
points. -/
theorem analytic_deriv_ne_zero_punctured_of_factor {f g : ℝ → ℝ} {m : ℕ}
    (hf : AnalyticAt ℝ f 0) (hm : 0 < m)
    (hg : AnalyticAt ℝ g 0) (hg0 : g 0 ≠ 0)
    (hfactor : ∀ᶠ r in 𝓝 (0 : ℝ), f r = r ^ m * g r) :
    ∀ᶠ r in 𝓝[≠] (0 : ℝ), deriv f r ≠ 0 := by
  have hzero : f 0 = 0 := by
    have h := hfactor.self_of_nhds
    simpa [Nat.ne_of_gt hm] using h
  have hfactor' : ∀ᶠ r in 𝓝 (0 : ℝ), f r = (r - 0) ^ m • g r := by
    filter_upwards [hfactor] with r hr
    simpa [sub_zero, smul_eq_mul] using hr
  have horder : analyticOrderAt f 0 = (m : ℕ∞) := by
    exact hf.analyticOrderAt_eq_natCast.mpr ⟨g, hg, hg0, hfactor'⟩
  have hcast : ((m - 1 : ℕ) : ℕ∞) + 1 = (m : ℕ∞) := by
    exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ m by omega))
  have horder_deriv : analyticOrderAt (deriv f) 0 = ((m - 1 : ℕ) : ℕ∞) := by
    apply (analyticOrderAt_deriv_eq_iff (f := f) (z₀ := 0) hf hzero
      (n := m - 1)).mp
    exact horder.trans hcast.symm
  have hnot_top : analyticOrderAt (deriv f) 0 ≠ ⊤ := by
    rw [horder_deriv]
    simp
  rcases hf.deriv.eventually_eq_zero_or_eventually_ne_zero with hzero' | hne
  · exact False.elim (hnot_top (analyticOrderAt_eq_top.mpr hzero'))
  · exact hne

end Hilbert16.Rotation
