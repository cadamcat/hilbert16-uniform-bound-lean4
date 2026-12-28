import Mathlib.Order.Filter.Cofinite
import Hilbert16.Preparation.Statements
/-!
# Isolation under open restrictions

An isolated zero in an open retained domain is isolated in the ambient space.
Consequently, local finiteness of isolated analytic zeros excludes a convergent
sequence of distinct isolated solutions, even when its limit leaves that domain.
-/

namespace Hilbert16.Preparation

open Set Filter
open scoped Topology

/-- An open restriction cannot create an isolated zero at one of its interior points. -/
theorem IsIsolatedZeroWithin.of_isOpen {n m : ℕ} {F : Space n → Space m}
    {D : Set (Space n)} {x : Space n} (hx : IsIsolatedZeroWithin F D x)
    (hD : IsOpen D) : IsIsolatedZeroWithin F univ x := by
  obtain ⟨hxD, hFx, U, hU, hIso⟩ := hx
  refine ⟨mem_univ x, hFx, U ∩ D, inter_mem hU (hD.mem_nhds hxD), ?_⟩
  intro y hy _ hFy
  exact hIso y hy.1 hy.2 hFy

/-- Local analytic finiteness implies the no-accumulation statement for open domains. -/
theorem analyticExtensionNoAccumulation_of_localIsolatedZeroFiniteness
    (hfinite : LocalIsolatedZeroFiniteness) : AnalyticExtensionNoAccumulation := by
  intro n m F D a x hF hD hinj hiso hlim
  obtain ⟨r, hr, hfin⟩ := hfinite n m F a hF
  have hball : ∀ᶠ j in atTop, x j ∈ Metric.ball a r :=
    hlim (Metric.ball_mem_nhds a hr)
  have hinside : ∀ᶠ j in atTop,
      x j ∈ {z | z ∈ Metric.ball a r ∧ IsIsolatedZeroWithin F univ z} :=
    hball.mono fun j hj => ⟨hj, (hiso j).of_isOpen hD⟩
  have houtside : ∀ᶠ j in atTop,
      x j ∉ {z | z ∈ Metric.ball a r ∧ IsIsolatedZeroWithin F univ z} :=
    (hinj.tendsto_cofinite.mono_left atTop_le_cofinite) hfin.eventually_cofinite_notMem
  obtain ⟨j, hj, hnj⟩ := (hinside.and houtside).exists
  exact hnj hj

end Hilbert16.Preparation
