import Hilbert16.Blueprint.PacketTests
import Hilbert16.OneRateLayers.ChartRoomThresholds
/-!
# Membership in the gap comparisons
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint

/- Proof sketch. Unfold `allGapComparisons`; `simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]`; then split on `a < b` (`ite`, `Option.some.injEq`): an element is produced exactly when `a < b`, and it is `(gapExpression a b, g)`. Both directions by `constructor`, `rintro`, `split_ifs`. -/
/-- An element of the gap comparisons is the gap of an ordered pair of nodes at the threshold, and every such gap occurs. -/
theorem mem_allGapComparisons {m : ℕ} {g : ℝ} {e : RateExpression m × ℝ} :
    e ∈ allGapComparisons m g ↔ ∃ a b : Fin m, a < b ∧ e = (gapExpression a b, g) := by
  unfold allGapComparisons
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a, b, h⟩
    split_ifs at h with hab
    · simp only [Option.some.injEq] at h
      exact ⟨a, b, hab, h.symm⟩
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨a, b, ?_⟩
    simp [hab]

end Hilbert16.OneRateLayers
