import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic
/-! # Requirements along a map with a left inverse

A request map that changes ordinary coordinates sends the ordinary room of a request to its
preimage under the coordinate map, and it sends the request's ordinary domain requirements to
their preimages under the same map. These list facts carry the requirement conjunct of
`PacketRequest.Refines` through such maps and their inverses.
Source: 03-separation.tex:91–98; 04-calculus.tex:34–77. -/

namespace Hilbert16.Blueprint


/- Proof sketch: for `U ∈ A`, `g ⁻¹' U ∈ B` by `h` and `List.mem_map_of_mem`; its `f`-preimage is
`U` (`Set.ext`, `hgf`). -/
/-- When `g (f x) = x`, a list whose `g`-preimages lie in `B` lies in the `f`-preimages of `B`.
Source: 04-calculus.tex:34–77. -/
theorem requirements_mem_map_preimage_of_leftInverse {X Y : Type*} (f : X → Y) (g : Y → X)
    (hgf : ∀ x, g (f x) = x) {A : List (Set X)} {B : List (Set Y)}
    (h : ∀ U ∈ A.map (g ⁻¹' ·), U ∈ B) : ∀ U ∈ A, U ∈ B.map (f ⁻¹' ·) := by
  intro U hU
  have hmem : g ⁻¹' U ∈ A.map (g ⁻¹' ·) := List.mem_map_of_mem hU
  have hB : g ⁻¹' U ∈ B := h _ hmem
  refine List.mem_map.mpr ⟨g ⁻¹' U, hB, ?_⟩
  ext x
  simp [hgf]

end Hilbert16.Blueprint
