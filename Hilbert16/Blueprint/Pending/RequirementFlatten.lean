import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic
/-! # Requirements of a finite family of requests

A request map that changes ordinary coordinates sends the ordinary room of a request to its
preimage under the coordinate map, and it sends the request's ordinary domain requirements to
their preimages under the same map. These list facts carry the requirement conjunct of
`PacketRequest.Refines` through such maps and their inverses.
Source: 03-separation.tex:91–98; 04-calculus.tex:34–77. -/

namespace Hilbert16.Blueprint


/- Proof sketch: `List.mem_flatten` with the member `L i` of `List.ofFn L` (`List.mem_ofFn`). -/
/-- A member of one list of a finite family lies in the concatenation of the family.
Source: 04-calculus.tex:245–313. -/
theorem requirements_mem_flatten_ofFn {X : Type*} {s : ℕ} (L : Fin s → List X) (i : Fin s) :
    ∀ U ∈ L i, U ∈ (List.ofFn L).flatten := by
  intro U hU
  exact List.mem_flatten.mpr ⟨L i, List.mem_ofFn.mpr ⟨i, rfl⟩, hU⟩

end Hilbert16.Blueprint
