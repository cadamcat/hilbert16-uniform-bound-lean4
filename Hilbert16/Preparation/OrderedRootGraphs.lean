import Mathlib.Topology.Order.OrderClosed
import Hilbert16.Preparation.CompactRootGraphs
import Hilbert16.Preparation.Statements
/-!
# Ordered analytic roots in a compact window

Simple roots in the interior of a compact scalar window admit local
analytic graphs that remain in the window and preserve their strict order.
-/

namespace Hilbert16.Preparation

open Filter Set
open scoped Topology

/-- The local analytic branches of simple interior roots retain their order and window. -/
theorem exists_ordered_compact_analytic_root_graphs {n d : ℕ}
    {P : Space n → Polynomial ℝ} {a : Space n} {K : Set ℝ}
    (hcoeff : ∀ k, AnalyticAt ℝ (fun x => (P x).coeff k) a)
    (hdeg : ∀ᶠ x in 𝓝 a, (P x).natDegree ≤ d)
    (hne : P a ≠ 0) (hK : IsCompact K)
    (hsimple : ∀ b ∈ K, (P a).eval b = 0 → (P a).derivative.eval b ≠ 0)
    (hinterior : ∀ b ∈ K, (P a).eval b = 0 → b ∈ interior K) :
    ∃ (I : Finset ℝ) (g : I → Space n → ℝ) (U : Set (Space n)),
      (∀ b, b ∈ I ↔ b ∈ K ∧ (P a).eval b = 0) ∧
      IsOpen U ∧ a ∈ U ∧
      (∀ i, AnalyticOnNhd ℝ (g i) U ∧ g i a = i.val) ∧
      ∀ x ∈ U, StrictMono (fun i : I => g i x) ∧
        (∀ i, g i x ∈ K ∧ (P x).eval (g i x) = 0) ∧
        ∀ t ∈ K, (P x).eval t = 0 ↔ ∃ i, g i x = t := by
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
  have hpair (i j : I) : ∀ᶠ x in 𝓝 a, i < j → g i x < g j x := by
    by_cases hij : i < j
    · have hbase : g i a < g j a := by
        rw [(hg i).2, (hg j).2]
        exact hij
      exact (((hg i).1 a haU).continuousAt.eventually_lt
        ((hg j).1 a haU).continuousAt hbase).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hij h).elim
  have hall : ∀ᶠ x in 𝓝 a,
      x ∈ U ∧ (∀ i, g i x ∈ K) ∧ StrictMono (fun i : I => g i x) := by
    filter_upwards [hU.mem_nhds haU, eventually_all.mpr hremain,
      eventually_all.mpr fun i => eventually_all.mpr (hpair i)] with x hx hr hp
    exact ⟨hx, hr, fun i j hij => hp i j hij⟩
  obtain ⟨V, hVsub, hV, haV⟩ := mem_nhds_iff.mp hall
  refine ⟨I, g, V, hI, hV, haV, ?_, ?_⟩
  · intro i
    exact ⟨fun x hx => (hg i).1 x (hVsub hx).1, (hg i).2⟩
  · intro x hx
    have hlocal := hVsub hx
    obtain ⟨_, hroots, hcover⟩ := hsheets x hlocal.1
    exact ⟨hlocal.2.2, fun i => ⟨hlocal.2.1 i, hroots i⟩, hcover⟩

end Hilbert16.Preparation
