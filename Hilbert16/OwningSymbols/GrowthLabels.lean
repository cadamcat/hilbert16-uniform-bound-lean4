import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # The finite list used in tail growth constants -/

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

open Classical in
/-- Count the listed labels and the labels occurring through an owner.
The list is fixed by the finite request, before choosing a family.
Source: 03-separation.tex:91–112 and 04-calculus.tex:101–127,245–313. -/
noncomputable def tailGrowthLabels (L : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  L.labels ∪ (L.domainUses.map fun u => (u.sign, u.label)).toFinset

/-- Each requested main label occurs in this finite count.
Source: 04-calculus.tex:101–127,245–313. -/
theorem mem_tailGrowthLabels {L : PacketRequest m n k b} {sign : Bool} {α : PacketLabel m}
    (h : L.RequestedMainLabel sign α) : (sign, α) ∈ tailGrowthLabels L := by
  classical
  rcases h with h | ⟨v, hv, _, rfl, rfl, _⟩
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv, rfl⟩))

end Hilbert16.OwningSymbols
