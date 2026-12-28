import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Pending.BackgroundDemandMono
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
/-! # Prefixes of requests in a selected background tail

Source: 04-calculus.tex:141–158,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem tailRequested_underPrefix {i p : Fin m} {π : Space i.val} {ρ : Space p.val}
    {R : PacketRequest m n k b} (input : RequestUnderPrefix i π R)
    (root : UnderPrefix i π (⟨p.castSucc, ρ⟩ : PacketLabel m)) :
    RequestUnderPrefix i π (tailRequested p ρ R) := by
  refine ⟨?_, input.uses, input.transitions⟩
  intro l mem
  rcases Finset.mem_union.mp mem with listed | added
  · exact input.labels l listed
  · simp only [Finset.mem_insert, Finset.mem_singleton] at added
    rcases added with rfl | rfl <;> exact root

theorem backgroundDemand_underPrefix (node : Fin m)
    {i p : Fin m} {π : Space i.val} {ρ : Space p.val} {R : PacketRequest m n k b}
    (input : RequestUnderPrefix i π R) (root : UnderPrefix i π (⟨p.castSucc, ρ⟩ : PacketLabel m)) :
    RequestUnderPrefix i π (backgroundDemand node p ρ R) := by
  have original := tailRequested_underPrefix input root
  refine ⟨original.labels, ?_, original.transitions⟩
  intro u used
  rw [mem_backgroundDemand_uses] at used
  rcases used with asked | added
  · exact input.uses u asked
  · simp only [backgroundGeneratedUses, List.mem_append] at added
    rcases added with (listed | copied) | parent
    · obtain ⟨x, hx, value⟩ := List.mem_filterMap.mp listed
      have inside := original.labels x (Finset.mem_toList.mp hx)
      unfold labelBackgroundUse at value
      split at value
      · cases value
        exact inside
      · contradiction
    · obtain ⟨v, paid, rfl⟩ := List.mem_map.mp copied
      exact input.uses v (List.mem_filter.mp paid).1
    · obtain ⟨t, paid, rfl⟩ := List.mem_map.mp parent
      exact input.transitions t paid

theorem backgroundRoomDemand_underPrefix (V : PacketAtlas Tag F n b) (node : Fin m)
    {i p : Fin m} {π : Space i.val} {ρ : Space p.val} {R : PacketRequest m n k b}
    (input : RequestUnderPrefix i π R) (root : UnderPrefix i π (⟨p.castSucc, ρ⟩ : PacketLabel m)) :
    RequestUnderPrefix i π (backgroundRoomDemand V node p ρ R) := by
  obtain ⟨labels, uses, transitions⟩ := backgroundDemand_underPrefix node input root
  exact ⟨labels, uses, transitions⟩

#print axioms backgroundRoomDemand_underPrefix

end Hilbert16.OwningSymbols
