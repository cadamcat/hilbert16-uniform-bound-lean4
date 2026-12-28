import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffinePosition
import Hilbert16.CleanRoom.BlockPositions
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.IntervalCover
import Hilbert16.CleanRoom.PositionSlice
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The positions of a change with one new coordinate

The operand is stored before the fresh variable is inserted.
The two last arguments are then interchanged. The equation
reads the stored operand and is itself the last scalar before
the solve.
Source: `05-elimination.tex:254–269,319–332,710–724,917–926`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k a t d l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {Y J D : Endpoint source}
  {C : Segment Y J D} {c : Change J.m J.k} {b₀ : Space l} {z u : Space 1}
  {f : PacketFormula d (l + 1) J.m J.k} {g : PacketFormula (d + 1) (l + 2) J.m J.k}

theorem Segment.fresh_first (hc : C.changes[t]? = some c)
    (steps : c.instructions = Replacement.withFresh b₀ z u f g) :
    ∃ p ∈ C.interval (C.structuralIndex t),
      p.before = C.stage t ∧ p.instruction = .absorb f ∧ p.before.path.length = C.boundary t := by
  have length := C.boundary_succ hc
  rw [steps] at length
  change C.boundary (t + 1) = C.boundary t + 5 at length
  have read := C.instruction_inside hc le_rfl (by omega : C.boundary t < C.boundary (t + 1))
  rw [Nat.sub_self, steps] at read
  obtain ⟨p, one, step, eq, count⟩ := Endpoint.positions_one (i := .absorb f) read
  have inside : p ∈ C.inside t := by
    refine List.mem_iff_getElem?.mpr ⟨0, ?_⟩
    have old := (D.positions_get (C.boundary t) (by decide : 0 < 1)).symm
    rw [one, Nat.add_zero] at old
    rw [Segment.inside, List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]
    exact old
  exact ⟨p, C.inside_interval (List.getElem?_eq_some_iff.mp hc).choose inside, eq, step, count⟩

theorem Segment.fresh_indices (hc : C.changes[t]? = some c)
    (steps : c.instructions = Replacement.withFresh b₀ z u f g) :
    let a := C.boundary t
    C.boundary (t + 1) = a + 5 ∧
    D.instructions[a]? = some (.absorb f) ∧
    D.instructions[a + 1]? = some (.passive u) ∧
    D.instructions[a + 2]? = some (.affine (Fin.append (Fin.append b₀ z) u)
      (Fin.append (Fin.append b₀ u) z) (Replacement.swap l)) ∧
    D.instructions[a + 3]? = some (.absorb g) ∧
    D.instructions[a + 4]? = some (.solve (Fin.append b₀ u) z (fun _ => Fin.last (d + 1))) := by
  have length := C.boundary_succ hc
  rw [steps] at length
  change C.boundary (t + 1) = C.boundary t + 5 at length
  have get (i : ℕ) (hi : i < 5) : D.instructions[C.boundary t + i]? =
      (Replacement.withFresh b₀ z u f g)[i]? := by
    rw [C.instruction_inside hc (Nat.le_add_right _ _) (by omega), Nat.add_sub_cancel_left, steps]
  exact ⟨length, get 0 (by decide), get 1 (by decide), get 2 (by decide),
    get 3 (by decide), get 4 (by decide)⟩

#print axioms Segment.fresh_first
#print axioms Segment.fresh_indices

end Hilbert16.CleanRoom
