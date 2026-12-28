import Hilbert16.Blueprint.PacketTests
import Hilbert16.OneRateLayers.PathSupply.SeedKinds
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

/- Proof sketch. The list `L` of the proof of `exists_pathThreshold`
(Pending/PathThreshold.lean): all logarithms, all speeds, all logarithm gaps and all speed
gaps `i < j`, each with value `0`. The four existence clauses are proved as there; the
last clause by `List.mem_append`/`List.mem_map`/`List.mem_flatMap`/`List.mem_filter`, each
case giving one disjunct of `StandardKind`. -/
/-- A threshold with every seed comparison kind and only seed comparisons. -/
theorem exists_standardThreshold (m : ℕ) : ∃ T : RateThreshold m,
    (∀ j : Fin m, ∃ e ∈ T.comparisons, e.1 = .logarithm j) ∧
    (∀ j : Fin m, ∃ e ∈ T.comparisons, e.1 = .speed j) ∧
    (∀ i j : Fin m, i < j → ∃ e ∈ T.comparisons,
      e.1 = .add (.logarithm i) (.mul (.constant (-1)) (.logarithm j))) ∧
    (∀ i j : Fin m, i < j → ∃ e ∈ T.comparisons,
      e.1 = .add (.speed i) (.mul (.constant (-1)) (.speed j))) ∧
    ∀ e ∈ T.comparisons, StandardKind e.1 := by
  let L : List (RateExpression m × ℝ) :=
    (List.finRange m).map (fun j => (RateExpression.logarithm j, (0 : ℝ))) ++
    (List.finRange m).map (fun j => (RateExpression.speed j, (0 : ℝ))) ++
    (List.finRange m).flatMap (fun i => ((List.finRange m).filter (fun j => decide (i < j))).map
      fun j => (RateExpression.add (RateExpression.logarithm i)
        (RateExpression.mul (RateExpression.constant (-1)) (RateExpression.logarithm j)), (0 : ℝ))) ++
    (List.finRange m).flatMap (fun i => ((List.finRange m).filter (fun j => decide (i < j))).map
      fun j => (RateExpression.add (RateExpression.speed i)
        (RateExpression.mul (RateExpression.constant (-1)) (RateExpression.speed j)), (0 : ℝ)))
  refine ⟨⟨L⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(RateExpression.logarithm j, 0), by simp [L], rfl⟩
  · intro j
    exact ⟨(RateExpression.speed j, 0), by simp [L], rfl⟩
  · intro i j hij
    exact ⟨(RateExpression.add (RateExpression.logarithm i)
      (RateExpression.mul (RateExpression.constant (-1)) (RateExpression.logarithm j)), 0),
      by simp [L, hij], rfl⟩
  · intro i j hij
    exact ⟨(RateExpression.add (RateExpression.speed i)
      (RateExpression.mul (RateExpression.constant (-1)) (RateExpression.speed j)), 0),
      by simp [L, hij], rfl⟩
  · intro e he
    rcases List.mem_append.1 he with he | hD
    · rcases List.mem_append.1 he with he | hC
      · rcases List.mem_append.1 he with hA | hB
        · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hA
          exact Or.inl ⟨j, rfl⟩
        · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hB
          exact Or.inr (Or.inl ⟨j, rfl⟩)
      · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hC
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
        have hij : i < j := of_decide_eq_true (List.mem_filter.1 hj).2
        exact Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩))
    · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hD
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
      have hij : i < j := of_decide_eq_true (List.mem_filter.1 hj).2
      exact Or.inr (Or.inr (Or.inr ⟨i, j, hij, rfl⟩))

end Hilbert16.OneRateLayers.PathSupply
