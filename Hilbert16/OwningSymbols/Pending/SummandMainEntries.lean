import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.Pending.ArithmeticOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.BandParentEntries
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumDefs
/-! # Main entering prefixes of summand fringe requests

Source: 03-separation.tex:132–147 and 04-calculus.tex:245–253,280–304.
-/

set_option autoImplicit false

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open private childEntry_eq_parentEntry from Hilbert16.OwningSymbols.Pending.ArithmeticOwnedEntryPrefixes
open private labelAtDepth_congr from Hilbert16.OwningSymbols.Pending.BandParentEntries

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem summandRequest_onlyMainUses (V₁ V₂ : PacketAtlas Tag F n b)
    {R : PacketRequest m n k b}
    (onlyMain : ∀ u ∈ R.domainUses, u.backgroundNode = none) :
    ∀ u ∈ (summandRequest V₁ V₂ R).domainUses, u.backgroundNode = none := by
  intro u mem
  rcases List.mem_append.mp mem with old | child
  · exact onlyMain u old
  · obtain ⟨_, _, hit⟩ := List.mem_flatMap.mp child
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hit
    rfl

/-- Every generated summand fringe is read under the entering prefix of
its input transition. Copied uses retain their own prefixes. -/
theorem summandRequest_keepsMainEntryPrefixesAt (V₁ V₂ : PacketAtlas Tag F n b)
    {L R : PacketRequest m n k b} {j : Fin m} (join : j ∈ L.retainedJoins)
    (kept : HeldItemsCovered L R) (announced : HeldMainEntryPrefixesAt j L R) :
    HeldMainEntryPrefixesAt j (summandRequest V₁ V₂ L) (summandRequest V₁ V₂ R) := by
  intro i selected
  have eq : i = j := Finset.mem_singleton.mp selected
  subst i
  obtain ⟨labels, uses, transitions⟩ := announced j (Finset.mem_singleton_self j)
  refine ⟨labels, ?_, ?_⟩
  · intro u asked fresh main owner
    rcases List.mem_append.mp asked with copied | cut
    · exact uses u copied (fun old => fresh (List.mem_append_left _ old)) main owner
    · obtain ⟨t, ht, child⟩ := List.mem_flatMap.mp cut
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp child
      have new : t ∉ L.transitions := fun old => fresh (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨t, old, List.mem_map.mpr ⟨a, ha, rfl⟩⟩))
      change (t.sign, labelAtDepth (PacketLabel.child t.band t.prefixValues a)
        (min (PacketLabel.child t.band t.prefixValues a).1.val (j.val + 1)) _) ∈ L.labels
      rw [childEntry_eq_parentEntry t a owner]
      by_cases band : t.band.val = j.val + 1
      · rw [labelAtDepth_congr _ band.symm (he := le_rfl)]
        exact kept.transitions j join t ht band.le new
      · exact transitions t ht new
          (lt_of_le_of_ne (Nat.succ_le_of_lt (Fin.lt_def.mp owner)) (Ne.symm band))
  · intro t asked fresh depth
    obtain ⟨origin, listed, rfl⟩ := List.mem_map.mp asked
    exact transitions origin listed (fun old => fresh (List.mem_map_of_mem old)) depth

#print axioms summandRequest_keepsMainEntryPrefixesAt

end Hilbert16.OwningSymbols
