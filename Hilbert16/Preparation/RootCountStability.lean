import Mathlib.Data.Set.Card
import Hilbert16.Preparation.CompactRootGraphs
import Hilbert16.Preparation.Statements
/-!
# Stability of compact real root counts

The number of roots of an analytic polynomial family in a compact scalar
window is locally constant when all base roots are simple and lie in the
interior of the window.
-/

namespace Hilbert16.Preparation

open Filter Set
open scoped Topology

/-- Simple interior roots in a compact window retain their finite count nearby. -/
theorem analyticPolynomialFamily_eventually_ncard_roots_eq {n d : ℕ}
    {P : Space n → Polynomial ℝ} {a : Space n} {K : Set ℝ}
    (hcoeff : ∀ k, AnalyticAt ℝ (fun x => (P x).coeff k) a)
    (hdeg : ∀ᶠ x in 𝓝 a, (P x).natDegree ≤ d)
    (hne : P a ≠ 0) (hK : IsCompact K)
    (hsimple : ∀ b ∈ K, (P a).eval b = 0 → (P a).derivative.eval b ≠ 0)
    (hinterior : ∀ b ∈ K, (P a).eval b = 0 → b ∈ interior K) :
    ∀ᶠ x in 𝓝 a,
      {t : ℝ | t ∈ K ∧ (P x).eval t = 0}.Finite ∧
      {t : ℝ | t ∈ K ∧ (P x).eval t = 0}.ncard =
        {t : ℝ | t ∈ K ∧ (P a).eval t = 0}.ncard := by
  classical
  obtain ⟨I, g, U, hI, hU, haU, hg, hsheets⟩ :=
    exists_compact_analytic_root_graphs hcoeff hdeg hne hK hsimple
  have hremain (i : I) : ∀ᶠ x in 𝓝 a, g i x ∈ K := by
    have hbase := (hI i.val).mp i.property
    have hinside : g i a ∈ interior K := by
      rw [(hg i).2]
      exact hinterior i.val hbase.1 hbase.2
    exact ((hg i).1 a haU).continuousAt.tendsto
      (mem_interior_iff_mem_nhds.mp hinside)
  have hbaseSet : {t : ℝ | t ∈ K ∧ (P a).eval t = 0} =
      Set.range (fun i : I => i.val) := by
    ext t
    constructor
    · intro ht
      exact ⟨⟨t, (hI t).mpr ht⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact (hI i.val).mp i.property
  filter_upwards [hU.mem_nhds haU, eventually_all.mpr hremain] with x hx hKx
  obtain ⟨hinj, hroots, hcover⟩ := hsheets x hx
  have hsetx : {t : ℝ | t ∈ K ∧ (P x).eval t = 0} =
      Set.range (fun i : I => g i x) := by
    ext t
    constructor
    · rintro ⟨htK, htzero⟩
      exact (hcover t htK).mp htzero
    · rintro ⟨i, rfl⟩
      exact ⟨hKx i, hroots i⟩
  refine ⟨?_, ?_⟩
  · rw [hsetx]
    exact Set.finite_range _
  · rw [hsetx, hbaseSet, Set.ncard_range_of_injective hinj,
      Set.ncard_range_of_injective Subtype.coe_injective]

end Hilbert16.Preparation
