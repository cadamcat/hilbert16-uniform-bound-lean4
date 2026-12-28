import Hilbert16.Blueprint.Controls
import Hilbert16.TerminalModels.CompactComplexRoomStatement
noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Metric

/-- A compact set in an open complex domain admits finitely many equal-radius
balls whose fourfold enlargements remain in the domain. -/
theorem compact_complex_room_proof : compactComplexRoomClaim := by
  classical
  intro n K U hK hU hKU
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hU hKU
  let room : ℝ := δ / 8
  have hroom : 0 < room := by
    dsimp [room]
    positivity
  let balls : {c // c ∈ K} → Set (ComplexSpace n) := fun c => ball c.1 room
  have hballs_open : ∀ c, IsOpen (balls c) := fun _ => isOpen_ball
  have hballs_cover : K ⊆ ⋃ c, balls c := by
    intro x hx
    rw [mem_iUnion]
    refine ⟨⟨x, hx⟩, ?_⟩
    change dist x x < room
    rw [dist_self]
    exact hroom
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover balls hballs_open hballs_cover
  let chosen : Fin s.card → {c // c ∈ K} := fun j => (s.equivFin.symm j).1
  let center : Fin s.card → ComplexSpace n := fun j => (chosen j).1
  refine ⟨room, s.card, center, hroom, ?_, ?_⟩
  · intro j
    constructor
    · exact (chosen j).2
    · intro x hx
      have hdist : dist x (center j) < δ := by
        have hball : dist x (center j) < 4 * room := by
          change x ∈ ball (center j) (4 * room) at hx
          exact hx
        calc
          dist x (center j) < 4 * room := hball
          _ = δ / 2 := by dsimp [room]; ring
          _ < δ := by linarith
      apply hthick
      exact mem_thickening_iff.mpr ⟨center j, (chosen j).2, hdist⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨his, hxi⟩ := mem_iUnion.mp hi
    refine ⟨s.equivFin ⟨i, his⟩, ?_⟩
    simpa only [center, chosen, Equiv.symm_apply_apply, balls] using hxi

example : compactComplexRoomClaim := compact_complex_room_proof

#print axioms compact_complex_room_proof

end Hilbert16.TerminalModels
