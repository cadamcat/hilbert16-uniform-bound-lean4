import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.ChartRoomContinuation.InitialAdjacentFreeGap
import Hilbert16.ChartRoomContinuation.InitialDependentFreeRelativeGap
import Hilbert16.ChartRoomContinuation.InitialDependentGapSpeed
import Hilbert16.ChartRoomContinuation.InitialFreeBoundarySupply
import Hilbert16.FlagPaths.RealCalc
/-! # Common relative gap bounds for consecutive nodes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.FlagPaths

/-- Choose the real floor and the cap tolerances from the fixed flag data.
Only a dependent node immediately followed by a free node uses the cap
comparisons. Source `02-flags.tex:409–424,429–501`. -/
theorem initialPath_relative_gaps_exists {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    (M B : ℝ) (backgroundCap : 0 ≤ M) (rateCap : 0 ≤ B) (p : ℕ) :
    ∃ (floor : ℝ) (tolerance : Fin m → ℝ), (∀ i, 0 < tolerance i) ∧
      ∀ (P : FreePath F), FollowsFreeRules P → ∀ u, P.start < u →
        (∀ j, floor ≤ P.referenceLog j u ∧ 1 ≤ P.referenceLog j u) →
        (∀ i j, i < j → floor ≤ P.referenceLog i u - P.referenceLog j u) →
        (∀ j, |P.referenceBackground u j| ≤ M) →
        (∀ j, |deriv (fun v => P.referenceBackground v j) u| ≤ M) →
        (∀ j, 1 ≤ P.rate j u ∧ P.referenceLog j u / 2 ≤ P.rate j u ∧
          |P.rate j u| ≤ B * P.referenceLog j u * plog p (P.referenceLog j u)) →
        (∀ i j, i ≤ j → P.rate j u ≤ P.rate i u) →
        (∀ j, u - P.anchor ≤ P.referenceLog j u) →
        (∀ (i : Fin m) (h : i.val + 1 < m) lead, let j : Fin m := ⟨i.val + 1, h⟩
          j ∈ Set.range F.freeNode → LeadingChild F i lead →
          P.referenceLog j u - P.referenceLog lead u ≤ tolerance i * P.scale lead u ∧
          P.rate j u - P.rate lead u ≤ tolerance i * P.scale lead u * P.rate lead u) →
        ∀ (i : Fin m) (h : i.val + 1 < m), let j : Fin m := ⟨i.val + 1, h⟩
          (P.rate i u - P.rate j u) / (P.referenceLog i u - P.referenceLog j u) ≤ 2 * P.rate j u := by
  obtain ⟨boundaryFloor, boundary⟩ := initialPath_boundary_supply_exists F M B backgroundCap rateCap p
  have dependent : ∀ i : Fin m, ∃ floor η : ℝ, 0 < η ∧
      ∀ (h : i.val + 1 < m), i ∉ Set.range F.freeNode → let j : Fin m := ⟨i.val + 1, h⟩
        ∀ (P : FreePath F) (u : ℝ), P.start < u →
          (∀ l, floor ≤ P.referenceLog l u ∧ 1 ≤ P.referenceLog l u) →
          (∀ l s, l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
          (∀ l, 1 ≤ P.rate l u) → (∀ l s, l ≤ s → P.rate s u ≤ P.rate l u) →
          (∀ l, |P.referenceBackground u l| ≤ M) →
          (∀ l, |deriv (fun v => P.referenceBackground v l) u| ≤ M) →
          (∀ lead, j ∈ Set.range F.freeNode → LeadingChild F i lead →
            P.referenceLog j u - P.referenceLog lead u ≤ η * P.scale lead u ∧
            P.rate j u - P.rate lead u ≤ η * P.scale lead u * P.rate lead u) →
          (P.rate i u - P.rate j u) / (P.referenceLog i u - P.referenceLog j u) ≤ 2 * P.rate j u := by
    intro i
    by_cases next : i.val + 1 < m
    · let j : Fin m := ⟨i.val + 1, next⟩
      by_cases iFree : i ∈ Set.range F.freeNode
      · exact ⟨0, 1, zero_lt_one, fun _ notFree => (notFree iFree).elim⟩
      by_cases jFree : j ∈ Set.range F.freeNode
      · obtain ⟨lead, before, positive, first⟩ := F.leading i iFree
        have child : LeadingChild F i lead := ⟨iFree, before, positive, first⟩
        have leadOrder : j ≤ lead := by
          rw [Fin.le_def]
          exact Nat.succ_le_of_lt (by exact before)
        obtain ⟨floor, η, ηPositive, bound⟩ :=
          initialPath_dependent_free_relative_gap_exists child leadOrder M backgroundCap
        refine ⟨floor, η, ηPositive, ?_⟩
        intro h notFree j' P u late references gaps rates ordered backgrounds velocities caps
        have cap := caps lead jFree child
        exact bound P u late (fun l => (references l).1) gaps rates ordered
          (zero_le_one.trans (references j).2) (backgrounds i) (velocities i) cap.1 cap.2
      · obtain ⟨floor, bound⟩ := initialPath_dependent_relative_gap_exists A i j rfl iFree jFree M backgroundCap
        refine ⟨floor, 1, zero_lt_one, ?_⟩
        intro h notFree j' P u late references gaps rates ordered backgrounds velocities caps
        exact bound P u late (fun l => (references l).1) gaps rates ordered backgrounds velocities
    · exact ⟨0, 1, zero_lt_one, fun h => (next h).elim⟩
  choose depFloor tolerance tolerancePositive depBound using dependent
  obtain ⟨depCommon, allFloors⟩ := eventually_atTop.mp
    (eventually_all.mpr fun i : Fin m => eventually_ge_atTop (depFloor i))
  refine ⟨max boundaryFloor depCommon, tolerance, tolerancePositive, ?_⟩
  intro P rules u late references gaps backgrounds velocities rates ordered clock caps i h j
  have rateOne (l : Fin m) := (rates l).1
  by_cases iFree : i ∈ Set.range F.freeNode
  · obtain ⟨l, index⟩ := iFree
    by_cases jFree : j ∈ Set.range F.freeNode
    · obtain ⟨next, nextIndex⟩ := jFree
      have adjacent : (F.freeNode next).val = (F.freeNode l).val + 1 := by
        rw [nextIndex, index]
      have bound := (initialPath_adjacent_free_gap P rules l next adjacent late
        (by rw [nextIndex]; exact (references j).2) (by rw [nextIndex]; exact clock j) rateOne ordered).1
      rw [index, nextIndex] at bound
      exact bound.trans (by linarith only [rateOne j])
    · have adjacent : j.val = (F.freeNode l).val + 1 := by
        rw [index]
      have bound := boundary P rules u late
        (fun s => ⟨(le_max_left _ _).trans (references s).1, (references s).2⟩)
        (fun s t order => (le_max_left _ _).trans (gaps s t order)) backgrounds rates clock l j adjacent jFree
      simpa only [index] using bound.1
  · exact depBound i h iFree P u late
      (fun s => ⟨allFloors _ ((le_max_right _ _).trans (references s).1) i, (references s).2⟩)
      (fun s t order => allFloors _ ((le_max_right _ _).trans (gaps s t order)) i) rateOne ordered
      backgrounds velocities (caps i h)

#print axioms initialPath_relative_gaps_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
