import Hilbert16.Blueprint.Controls
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

/- Proof sketch. Induction on `r` proving `realJet r f₁ =ᶠ[𝓝 u] realJet r f₂`: the step is
`Filter.EventuallyEq.deriv` (eventual equality near `u` of the derivatives, from eventual equality
near every nearby point: use `h.eventually_nhds`). Then evaluate at `u` (`EventuallyEq.eq_of_nhds`). -/
/-- Real jets only depend on the germ. -/
theorem realJet_congr_nhds {f₁ f₂ : ℝ → ℂ} {u : ℝ} (h : f₁ =ᶠ[𝓝 u] f₂) (r : ℕ) :
    realJet r f₁ u = realJet r f₂ u := by
  have hjet : ∀ r, realJet r f₁ =ᶠ[𝓝 u] realJet r f₂ := by
    intro r
    induction r with
    | zero =>
        simpa [realJet] using h
    | succ r ih =>
        have hnear : ∀ᶠ v in 𝓝 u, realJet r f₁ =ᶠ[𝓝 v] realJet r f₂ :=
          ih.eventually_nhds
        filter_upwards [hnear] with v hv
        simpa only [realJet, Function.iterate_succ', Function.comp_apply] using hv.deriv_eq
  exact (hjet r).eq_of_nhds

end Hilbert16.OneRateLayers.PathSupply
