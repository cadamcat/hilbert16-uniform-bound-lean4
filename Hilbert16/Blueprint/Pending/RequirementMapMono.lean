import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic
/-! # Preimages keep requirement inclusions

A request map that changes ordinary coordinates sends the ordinary room of a request to its
preimage under the coordinate map, and it sends the request's ordinary domain requirements to
their preimages under the same map. These list facts carry the requirement conjunct of
`PacketRequest.Refines` through such maps and their inverses.
Source: 03-separation.tex:91–98; 04-calculus.tex:34–77. -/

namespace Hilbert16.Blueprint


/- Proof sketch: `List.mem_map` gives `V ∈ A` with `f ⁻¹' V = U`; then `h V` and
`List.mem_map_of_mem`. -/
/-- Preimages keep list membership inclusions.
Source: 04-calculus.tex:34–77. -/
theorem requirements_map_preimage_mono {X Y : Type*} (f : X → Y) {A B : List (Set Y)}
    (h : ∀ U ∈ A, U ∈ B) : ∀ U ∈ A.map (f ⁻¹' ·), U ∈ B.map (f ⁻¹' ·) := by
  intro U hU
  obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
  exact List.mem_map_of_mem (h V hV)

end Hilbert16.Blueprint
