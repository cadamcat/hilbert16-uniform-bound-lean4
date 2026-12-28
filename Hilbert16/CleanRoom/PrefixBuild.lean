import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CompletedRoom
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.IndependentRoom
import Hilbert16.CleanRoom.InteriorRoom
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TubeAt
/-! # The independent part of the prefix invariant

For an actual history the completed layouts supply the rooms inside
every change, and every solve ends at the next completed boundary.
All current generators can be tested at the final hit. The remaining
independent derivative and tube bounds follow from the calculations
at those same positions.
Source: `05-elimination.tex:413–435,495–573,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {ρ : ℕ → ℝ} {D : PrefixData I} {order : ℕ}

theorem Segment.tube_of_next_completed {j a : ℕ} (hj : j < C.changes.length)
    (lo : C.boundary j ≤ a) (hi : a < C.boundary (j + 1))
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1) (next : C.Completed (j + 1) ρ order D)
    {l q d : ℕ} {c : Space l} {u : Space q} {idx : Fin q → Fin (d + 1)}
    (ins : E.instructions[a]? = some (.solve c u idx)) :
    C.Tube (E.atStep a) (E.atStep (a + 1)) ρ order D (C.structuralIndex j) l idx := by
  obtain ⟨eq, step⟩ := C.solve_boundary hj lo hi ins trivial
  have room := next.room
  rw [step, Segment.stage, eq] at room
  obtain ⟨old, tail, dom⟩ := room
  exact C.tube_at ρ order D (C.structuralIndex j) a unit ins old tail dom

/-- After the completed layouts, the profiles and the initial generator
estimates have been constructed, the history supplies all remaining
independent position tests. -/
theorem PrefixInvariant.of_completed (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (agree : D.agrees C) (full : C.noRestriction) (initial : C.generatorRoom ρ order D)
    (generators : C.GeneratorsAt E ρ D)
    (done : ∀ j, j ≤ C.changes.length → C.Completed j ρ order D) :
    PrefixInvariant C D ρ order := by
  refine ⟨agree, full, initial,
    fun j hj => ⟨done j hj, C.generatorsAt_of_final ρ D generators (E.atStep_earlier _)⟩, ?_⟩
  intro j hj
  dsimp only
  intro i lo hi
  obtain ⟨start, suffix, room⟩ := (done j hj.le).room
  obtain ⟨h, dom⟩ := C.interior_room hj lo hi start suffix unit room
  refine ⟨C.independent_of_room h (E.atStep_earlier i) order _ dom
      unit,
    C.generatorsAt_of_final ρ D generators (E.atStep_earlier i), ?_⟩
  intro l q d c u idx ins
  exact C.tube_of_next_completed hj lo hi unit (done (j + 1) hj) ins

#print axioms Segment.tube_of_next_completed
#print axioms PrefixInvariant.of_completed

end Hilbert16.CleanRoom
