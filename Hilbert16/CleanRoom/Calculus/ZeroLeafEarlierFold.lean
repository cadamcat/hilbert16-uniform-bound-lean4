import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.ZeroTargets.Pending.FirstLeafNormalization
import Hilbert16.ZeroTargets.PrelimPackage
/-!
# Simultaneously chosen earlier children

At one prefix, the proof passes its earlier children from left to right.
At each extension of the finite set of children it may carry the existing
choices to the selected cofinal family of the new child.
Source: 03-separation.tex:91–112,1236–1264,1336–1354.
-/

namespace Hilbert16.CleanRoom.Cleanup

/-- Process the downward closed parts of one finite ordered set. The step
may replace the witnesses of the processed part when adding its next
element. -/
theorem finiteEarlierChoices {α : Type*} [LinearOrder α] (all : Finset α)
    (ready : Finset α → Prop) (empty : ready ∅)
    (step : ∀ (c : α) (done : Finset α), c ∈ all → done ⊆ all →
      (∀ a ∈ done, a < c) → (∀ a ∈ all, a < c → a ∈ done) →
      ready done → ready (insert c done)) :
    ready all := by
  classical
  have build (done : Finset α) : done ⊆ all →
      (∀ c ∈ done, ∀ a ∈ all, a < c → a ∈ done) → ready done := by
    refine Finset.induction_on_max done (fun _ _ => empty) ?_
    intro c previous earlier ih kept closed
    have hc : c ∈ all := kept (Finset.mem_insert_self _ _)
    have hprevious : previous ⊆ all := fun _ h => kept (Finset.mem_insert_of_mem h)
    have lower (a : α) (ha : a ∈ all) (before : a < c) : a ∈ previous := by
      exact (Finset.mem_insert.mp (closed c (Finset.mem_insert_self _ _) a ha before)).resolve_left before.ne
    have down : ∀ a ∈ previous, ∀ a' ∈ all, a' < a → a' ∈ previous := by
      intro a ha a' ha' before
      exact lower a' ha' (before.trans (earlier a ha))
    exact step c previous hc hprevious earlier lower (ih hprevious down)
  exact build all (fun _ h => h) (fun _ _ _ h _ => h)

end Hilbert16.CleanRoom.Cleanup
