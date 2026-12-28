import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
/-! # The initial cofinal selection under chronological extension -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : Endpoint source} {N : ℕ} {instruction : Instruction}
  {f : Space N → Space (E.n + E.k)} {clock : ℕ → ℕ}

/-- Appending a geometric instruction preserves an existing first
cofinal selection and composes all earlier position maps and clocks.
Source: `05-elimination.tex:43–48,256–262`. -/
theorem Position.append_preserves_leading_selection
    (selected : E.instructions[0]? = some .select) :
    ((Position.append E E.path instruction f clock).map Position.instruction)[0]? = some .select := by
  cases path : E.path with
  | nil => simp [Endpoint.instructions, path] at selected
  | cons p tail => simpa [Endpoint.instructions, Position.append, path] using selected

/-- Skipping the first permitted selection leaves the same paired
positions when a later instruction is appended. The recorded maps
still include the actual clock of the entire history.
Source: `05-elimination.tex:43–48,256–262`. -/
theorem Position.drop_leading_selection_append {skip : ℕ} (bound : skip ≤ 1)
    (selected : skip = 1 → E.instructions[0]? = some .select) :
    (Position.append E E.path instruction f clock).drop skip =
      (E.path.drop skip).map (fun p => ⟨p.before, p.instruction, p.input ∘ f, p.index ∘ clock⟩) ++
        [⟨E, instruction, f, clock⟩] := by
  have either : skip = 0 ∨ skip = 1 := by omega
  rcases either with rfl | rfl
  · simp [Position.append]
  · have first := selected rfl
    cases path : E.path with
    | nil => simp [Endpoint.instructions, path] at first
    | cons p tail => simp [Position.append, path]

#print axioms Position.append_preserves_leading_selection
#print axioms Position.drop_leading_selection_append

end Hilbert16.CleanRoom
