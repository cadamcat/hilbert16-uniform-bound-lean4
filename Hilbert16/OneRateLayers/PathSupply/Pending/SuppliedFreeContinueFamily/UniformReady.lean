import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Uniform readiness of clock-free family thresholds beyond one common time -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- A clock-free threshold whose expressions are the family's is ready on every member from the
request's backstep before its working anchor on, once a common time is passed: uniformly on the
late members by the uniform clock-free thresholds, and on the finitely many early members because
each of their comparisons diverges.

Proof sketch. `hA H hH hHe R.backstep (by linarith)` gives `N₀` with readiness for `q ≥ N₀` from
`workingAnchor − R.backstep`. For each `q < N₀` and `e ∈ H.comparisons`, `hHe e` gives
`t ∈ A.threshold.comparisons` with `e.1 = t.1`, so `A.comparisons_diverge q t` gives
`Tendsto (e.1.eval (A.test q).path) atTop atTop`, eventually `≥ e.2`; the list is finite
(`Filter.eventually_all_finite` over `{e | e ∈ H.comparisons}` or induction on the list), so
`∃ U_q, ∀ u ≥ U_q, H.Ready (A.test q).path u`. Take `U := ` the maximum of the `U_q`, `q < N₀`
(`Finset.sup'` over `Finset.range N₀` after `choose`, or `∃ U, ∀ q < N₀, U_q ≤ U` by induction on
`N₀`). -/
theorem ControlledPacketTests.exists_uniformReady {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ)
    (hA : A.UniformClockFreeThresholds) (H : RateThreshold m) (hH : H.ClockFree)
    (hHe : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) :
    ∃ U : ℝ, ∀ q u, (A.test q).workingAnchor - R.backstep ≤ u → U ≤ u →
      H.Ready (A.test q).path u := by
  obtain ⟨N, hN⟩ := hA H hH hHe R.backstep (by linarith)
  have hEarly : ∀ᶠ u : ℝ in atTop, ∀ q < N, H.Ready (A.test q).path u := by
    apply (eventually_all_finite (Set.finite_lt_nat N)).mpr
    intro q hq
    have hready : ∀ᶠ u : ℝ in atTop, H.Ready (A.test q).path u := by
      change ∀ᶠ u : ℝ in atTop, ∀ e ∈ H.comparisons,
        e.2 ≤ e.1.eval (A.test q).path u
      apply (eventually_all_finite (List.finite_toSet H.comparisons)).mpr
      intro e he
      obtain ⟨t, ht, hte⟩ := hHe e he
      have hdiv := (A.comparisons_diverge q t ht).eventually
        (eventually_ge_atTop e.2)
      rwa [← hte] at hdiv
    exact hready
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp hEarly
  refine ⟨U, ?_⟩
  intro q u hu hUu
  by_cases hq : N ≤ q
  · exact hN q hq u hu
  · exact hU u hUu q (Nat.lt_of_not_ge hq)

end Hilbert16.OneRateLayers.PathSupply
