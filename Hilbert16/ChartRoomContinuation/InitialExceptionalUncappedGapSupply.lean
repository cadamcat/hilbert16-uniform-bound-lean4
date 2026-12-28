import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.ChartRoomContinuation.InitialAdjacentFreeGap
import Hilbert16.ChartRoomContinuation.InitialFreeBoundaryGap
import Hilbert16.ChartRoomContinuation.InitialFreeBoundarySupply
import Hilbert16.FlagPaths.RealCalc
/-! # The common logarithmic gap bound at uncapped predecessors -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.FlagPaths

/-- Choose one reference floor for both types of uncapped free predecessor.
The logarithmic gap takes the exceptional datum with coefficient one.
Source `02-flags.tex:298–336,793–829` and `03-separation.tex:959–980`. -/
theorem initialPath_uncapped_log_gap_exists {m k : ℕ} (F : FlagSignature m k)
    (M B : ℝ) (backgroundCap : 0 ≤ M) (rateCap : 0 ≤ B) (p : ℕ) :
    ∃ floor : ℝ, ∀ (P : FreePath F), FollowsFreeRules P → ∀ u, P.start < u →
      (∀ j, floor ≤ P.referenceLog j u ∧ 1 ≤ P.referenceLog j u) →
      (∀ i j, i < j → floor ≤ P.referenceLog i u - P.referenceLog j u) →
      (∀ j, |P.referenceBackground u j| ≤ M) →
      (∀ j, 1 ≤ P.rate j u ∧ P.referenceLog j u / 2 ≤ P.rate j u ∧
        |P.rate j u| ≤ B * P.referenceLog j u * plog p (P.referenceLog j u)) →
      (∀ i j, i ≤ j → P.rate j u ≤ P.rate i u) →
      (∀ j, u - P.anchor ≤ P.referenceLog j u) →
      (∀ i, i ∉ Set.range F.freeNode → P.uncappedAnchor i = none) →
      ∀ (j : Fin m) (h : 0 < j.val),
        let i : Fin m := ⟨j.val - 1, by omega⟩
        P.uncappedAnchor i ≠ none →
        Real.log (1 + (P.referenceLog i u - P.referenceLog j u)) ≤
          P.enteringExceptional j + (1 + Real.log 2) * P.referenceLog j u := by
  obtain ⟨floor, boundary⟩ := initialPath_boundary_supply_exists F M B backgroundCap rateCap p
  refine ⟨floor, ?_⟩
  intro P rules u late references gaps backgrounds rates ordered clock dependent j h i datum
  have free : i ∈ Set.range F.freeNode := by
    by_contra notFree
    exact datum (dependent i notFree)
  obtain ⟨l, index⟩ := free
  have adjacent : j.val = (F.freeNode l).val + 1 := by
    rw [index]
    dsimp only [i]
    omega
  by_cases nextFree : j ∈ Set.range F.freeNode
  · obtain ⟨next, nextIndex⟩ := nextFree
    have adjacentFree : (F.freeNode next).val = (F.freeNode l).val + 1 := by
      simpa only [nextIndex] using adjacent
    cases value : P.uncappedAnchor i with
    | none => exact (datum value).elim
    | some x =>
      have control := initialPath_adjacent_free_gap P rules l next adjacentFree late
        (by rw [nextIndex]; exact (references j).2) (by rw [nextIndex]; exact clock j)
        (fun s => (rates s).1) ordered
      have bound := control.2 x (by rwa [index])
      rw [index, nextIndex] at bound
      have entering : P.enteringExceptional j = Real.log (2 + x) := by
        simp only [FreePath.enteringExceptional, dite_eq_left h]
        change P.exceptional i = _
        rw [FreePath.exceptional, value]
      rw [entering]
      exact bound.trans (add_le_add (le_refl _)
        (le_mul_of_one_le_left (zero_le_one.trans (references j).2)
          (by linarith only [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])))
  · have bound := (boundary P rules u late references gaps backgrounds rates clock l j adjacent nextFree).2
    simpa only [index] using bound

#print axioms initialPath_uncapped_log_gap_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
