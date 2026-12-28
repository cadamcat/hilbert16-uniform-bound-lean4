import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveNegativeNormal
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The normalization budget of a retained implicit transition -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- At a given join, the cost of normalizing a deleted child is bounded
by the zero-prefix tree and the transition budgets at that join. A future
derivative request or a transition at another join leaves this bound
available. Source: `04-calculus.tex:494–534,1005–1086`. -/
theorem exists_cleanupBudgetAtJoins (steps : List (TransitionRequest m)) :
    ∃ κ : Fin m → ℝ, (∀ j, 0 ≤ κ j) ∧
      ∀ (j : Fin m) (D : PacketData C) (continuation : RoomComplexPathSupply C D)
        (room : Set (ComplexSpace n)) (words : PacketRequest m n k b),
        (∀ t ∈ words.transitions, t.band = j → t ∈ steps) →
        ∀ (c : CoreConfiguration D continuation room words) (p : c.Point), p.t.band = j →
          ∀ a ∈ ((D.plan c.Q).truncation p.t p.ht).terms, a < 0 → p.t.budget + 2 - a ≤ κ j := by
  classical
  have finite : (⋃ sign : Bool, ⋃ j : Fin m, (C.tree.children sign j 0 ∩ Iic 0)).Finite :=
    Set.finite_iUnion fun sign => Set.finite_iUnion fun j => C.tree.children_left_finite sign j 0 0
  obtain ⟨floor, floor_le⟩ := finite.bddBelow
  let budgets (j : Fin m) := (steps.filter fun t => decide (t.band = j)).map (·.budget)
  let bound (j : Fin m) := max 1 ((budgets j).foldr max 0)
  let κ (j : Fin m) := max 0 (bound j + 2 - floor)
  refine ⟨κ, fun _ => le_max_left _ _, ?_⟩
  intro j D continuation room words retained c p band a term negative
  have budget : p.t.budget ≤ bound j := by
    rcases p.selected with requested | gap
    · have working : p.t ∈ words.transitions := c.before.transitions ▸ requested
      have inSteps := retained _ working band
      have inBudgets : p.t.budget ∈ budgets j :=
        List.mem_map.mpr ⟨p.t, List.mem_filter.mpr ⟨inSteps, decide_eq_true band⟩, rfl⟩
      exact (Hilbert16.CleanRoom.le_foldr_max (budgets j) p.t.budget inBudgets).trans (le_max_right _ _)
    · exact gap.trans (le_max_left _ _)
  have child := ((((D.plan c.Q).truncation p.t p.ht).exact_terms a).mp term).1
  rw [p.zero] at child
  have lower : floor ≤ a :=
    floor_le (Set.mem_iUnion.mpr ⟨p.t.sign, Set.mem_iUnion.mpr ⟨p.t.band, child, negative.le⟩⟩)
  exact (by linarith : p.t.budget + 2 - a ≤ bound j + 2 - floor).trans (le_max_right _ _)

/-- The same normalization budget pays all later derivative requests at
a retained join. Source: `03-separation.tex:132–147`;
`04-calculus.tex:504–534`. -/
theorem exists_cleanupBudgetForLaterWords (R : PacketRequest m n k b) :
    ∃ κ : Fin m → ℝ, (∀ j, 0 ≤ κ j) ∧
      ∀ (j : Fin m) (D : PacketData C) (continuation : RoomComplexPathSupply C D)
        (room : Set (ComplexSpace n)) (words : PacketRequest m n k b),
        j ∈ R.retainedJoins → LaterRequestExtension R words →
        ∀ (c : CoreConfiguration D continuation room words) (p : c.Point), p.t.band = j →
          ∀ a ∈ ((D.plan c.Q).truncation p.t p.ht).terms, a < 0 → p.t.budget + 2 - a ≤ κ j := by
  obtain ⟨κ, κ0, bound⟩ := exists_cleanupBudgetAtJoins (C := C) R.transitions
  refine ⟨κ, κ0, fun j D continuation room words held later => ?_⟩
  exact bound j D continuation room words
    (fun t mem band => (later.joined_iff (band.symm ▸ held)).mp mem)

#print axioms exists_cleanupBudgetAtJoins
#print axioms exists_cleanupBudgetForLaterWords

end Hilbert16.CleanRoom.Series
