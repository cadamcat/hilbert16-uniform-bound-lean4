import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Tools.MatchedAffineUniqueness
import Hilbert16.CleanRoom.Tools.StageCommonAlongSteps
/-! # The common ordinary input map of two actual matched moves -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Move
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {n l l' k : ℕ} {b : Space n} {c : Space l} {c' : Space l'}

/-- The recorded move specifies its output dimension, base and input
map. Passive samples may vary, while their actual projection is
unchanged. -/
theorem equal_instruction_input (M : Move b c) (M' : Move b c')
    (same : M.instruction = M'.instruction) :
    l = l' ∧ HEq c c' ∧ HEq (M.input k) (M'.input k) := by
  cases M <;> cases M'
  all_goals simp only [Move.instruction] at same
  all_goals try contradiction
  case affine.affine =>
    cases same
    exact ⟨rfl,HEq.rfl,HEq.rfl⟩
  case passive.passive =>
    cases same
    exact ⟨rfl,HEq.rfl,HEq.rfl⟩
  case section.section =>
    exact ⟨rfl,HEq.rfl,HEq.rfl⟩

#print axioms equal_instruction_input

end Hilbert16.CleanRoom.Move
