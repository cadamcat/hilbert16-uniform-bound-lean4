import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedStartCore
/-! # The cut operations of a paired history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Endpoint

/-- The chart before a position of the history is the stage there. -/
theorem path_before (E : Endpoint source) {j : ℕ} (hj : j < E.path.length) :
    E.path[j].before = E.atStep j := by
  simp [atStep, List.getElem?_eq_getElem hj]

/-- The instruction at a position of the history. -/
theorem instructions_get (E : Endpoint source) {j : ℕ} (hj : j < E.path.length) :
    E.instructions[j]? = some E.path[j].instruction := by
  rw [instructions, List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

end Endpoint

/-- A cut of the new chart is paired with a cut of the old one, read in the old chart. -/
theorem step_narrow_left {E D : Endpoint source} {g : Retention E D} {i j : Instruction}
    (h : g.step i j) {U' : Set (Space D.n)} {W' : Set (Space D.k)} (hj : j = .narrow U' W') :
    ∃ (U : Set (Space E.n)) (W : Set (Space E.k)), i = .narrow U W := by
  subst hj
  rcases h with ⟨_, -, h⟩ | ⟨_, _, _, _, -, h, -⟩ | ⟨_, _, -, h⟩ | ⟨_, _, _, _, -, h, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, -, h, -⟩ | ⟨_, _, _, _, rfl, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
  all_goals first | exact ⟨_, _, rfl⟩ | cases h

end Hilbert16.CleanRoom
