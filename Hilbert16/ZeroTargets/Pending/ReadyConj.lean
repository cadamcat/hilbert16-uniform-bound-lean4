import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
/-
Zero subtrees: finite threshold readiness from pointwise divergence.

Mathematical names only. Threshold readiness is a finite conjunction over
the comparison list; each comparison diverges, hence eventually holds.
Combining finitely many eventuallys gives eventual readiness: far-out
points satisfy every threshold, discharging the ready premises of the
growth transfer. The divergence inputs come from the family threshold
(`comparisons_diverge`) transported along path identities.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Eventual readiness from pointwise eventual comparisons.
Proof sketch:
- Unfold `RateThreshold.Ready` to the finite conjunction over
  `H.comparisons`; induct on the list (`nil` closes by `simp` plus
  `eventually_of_forall`, `cons` combines the head eventually, from
  `h _ List.mem_cons_self`, with the induction hypothesis by
  `Filter.Eventually.and`, then cases on `List.mem_cons`). -/
theorem eventually_ready_of_pointwise {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} {H : RateThreshold m}
    (h : ∀ e ∈ H.comparisons, ∀ᶠ u in atTop, e.2 ≤ e.1.eval P u) :
    ∀ᶠ u in atTop, H.Ready P u := by
  have gen : ∀ (l : List (RateExpression m × ℝ)),
      (∀ e ∈ l, ∀ᶠ u in atTop, e.2 ≤ e.1.eval P u) →
      ∀ᶠ u in atTop, ∀ e ∈ l, e.2 ≤ e.1.eval P u := by
    intro l
    induction l with
    | nil =>
        intro _
        exact Filter.Eventually.of_forall fun u e hm => absurd hm (by simp)
    | cons a l ih =>
        intro h
        have ha : ∀ᶠ u in atTop, a.2 ≤ a.1.eval P u :=
          h a (List.mem_cons.mpr (Or.inl rfl))
        have hl : ∀ᶠ u in atTop, ∀ e ∈ l, e.2 ≤ e.1.eval P u :=
          ih (fun e he => h e (List.mem_cons.mpr (Or.inr he)))
        filter_upwards [ha, hl] with u hau hul e he
        rcases List.mem_cons.mp he with rfl | hm
        · exact hau
        · exact hul e hm
  have hmain := gen H.comparisons h
  exact hmain

#print axioms eventually_ready_of_pointwise

end Hilbert16.ZeroTargets
