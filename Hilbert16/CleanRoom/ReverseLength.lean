import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.FormulaSyntax
/-! # The number of initial Taylor instructions

Each reverse polynomial adds one store before the monomial list.
Source: `05-elimination.tex:264–281`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

theorem reverseBlock_length (n d m k depth : ℕ) :
    ((reverseBlock n d m k depth).flatMap Change.instructions).length = d := by
  rw [List.length_flatMap, show List.map (fun c => c.instructions.length)
      (reverseBlock n d m k depth) = (reverseBlock n d m k depth).map (fun _ => 1) by
    apply List.map_congr_left
    intro c hc
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hc
    rfl]
  rw [List.map_const', List.sum_replicate]
  simp [reverseBlock]

#print axioms reverseBlock_length

end Hilbert16.CleanRoom
