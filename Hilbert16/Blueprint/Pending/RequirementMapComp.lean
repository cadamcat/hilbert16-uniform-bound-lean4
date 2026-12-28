import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic
/-! # Requirements along inverse maps

A request map that changes ordinary coordinates sends the ordinary room of a request to its
preimage under the coordinate map, and it sends the request's ordinary domain requirements to
their preimages under the same map. These list facts carry the requirement conjunct of
`PacketRequest.Refines` through such maps and their inverses.
Source: 03-separation.tex:91–98; 04-calculus.tex:34–77. -/

namespace Hilbert16.Blueprint


/- Proof sketch: `List.mem_map` twice gives `V ∈ A` with `g ⁻¹' (f ⁻¹' V) = U`, and that set is
`V` (`Set.ext`, `hfg`). -/
/-- When `f (g y) = y`, the `g`-preimages of the `f`-preimages of `A` are members of `A`.
Source: 04-calculus.tex:34–77. -/
theorem requirements_mem_of_mem_map_map_preimage {X Y : Type*} (f : X → Y) (g : Y → X)
    (hfg : ∀ y, f (g y) = y) {A : List (Set Y)} :
    ∀ U ∈ (A.map (f ⁻¹' ·)).map (g ⁻¹' ·), U ∈ A := by
  intro U hU
  -- unfold the two `List.map` memberships: `U = g ⁻¹' B` with `B = f ⁻¹' V`, `V ∈ A`
  obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hU
  obtain ⟨V, hV, rfl⟩ := List.mem_map.1 hB
  -- `g ⁻¹' (f ⁻¹' V) = V` because `f (g y) = y`
  have hset : g ⁻¹' (f ⁻¹' V) = V := by
    ext y
    simp only [Set.mem_preimage, hfg]
  show g ⁻¹' (f ⁻¹' V) ∈ A
  rw [hset]
  exact hV

end Hilbert16.Blueprint
