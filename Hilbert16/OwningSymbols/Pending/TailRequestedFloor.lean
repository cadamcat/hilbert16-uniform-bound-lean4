import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
/-! # The floor of the requested part of a tail request -/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The labels of the requested part of a request: its own labels and the two roots. -/
private theorem mem_tailRequested_labels_iff (p : Fin m) (π : Space p.val)
    (E : PacketRequest m n k b) (x : Bool × PacketLabel m) :
    x ∈ (tailRequested p π E).labels ↔
      x ∈ E.labels ∨ x = (true, ⟨p.castSucc, π⟩) ∨ x = (false, ⟨p.castSucc, π⟩) := by
  simp only [tailRequested, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

/-- The requested part of an item-free tail request adds only the core's lists of the two roots and
keeps the room. Source: 03-separation.tex:91–98; 04-calculus.tex:46–54. -/
theorem tailRequested_floor (C : PacketCore Tag F n b) (p : Fin m) (π : Space p.val) :
    ∃ Lst : List (Set (ComplexSpace n)), (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
      ∀ E : PacketRequest m n k b, E.ItemFree (PacketRequest.rootPair p π) →
        DemandFloor C Lst E (tailRequested p π E) := by
  refine ⟨C.labelDomains (true, ⟨p.castSucc, π⟩) ++ C.labelDomains (false, ⟨p.castSucc, π⟩),
    ?_, ?_⟩
  · intro U hU
    rcases List.mem_append.mp hU with h | h
    · exact C.labelDomains_nhds _ U h
    · exact C.labelDomains_nhds _ U h
  · intro E _hE
    have hne : p.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last p).ne
    have hlab : ∀ x ∈ (tailRequested p π E).labels, x ∈ E.labels ∨
        x = (true, ⟨p.castSucc, π⟩) ∨ x = (false, ⟨p.castSucc, π⟩) :=
      fun x hx => (mem_tailRequested_labels_iff p π E x).mp hx
    unfold DemandFloor
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign α hα hN
      exfalso
      unfold PacketRequest.NewLabel at hN
      rcases hN with ⟨hmem, hnot⟩ | ⟨u, hu, hu', -, -⟩ | ⟨t, ht, ht', -⟩
      · rcases hlab _ hmem with h | h | h
        · exact hnot h
        · simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact hne hα
        · simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact hne hα
      · exact hu' hu
      · exact ht' ht
    · intro U hU hnot
      exact absurd (show U ∈ E.ordinaryDomainRequirements from hU) hnot
    · intro U hU
      unfold PacketRequest.NewItemDomain at hU
      rcases hU with ⟨t, ht, ht', -⟩ | ⟨x, hx, hx', hUx⟩ | ⟨u, hu, hu', -⟩
      · exact absurd (show t ∈ E.transitions from ht) ht'
      · rcases hlab x hx with h | h | h
        · exact absurd h hx'
        · subst h
          exact List.mem_append.mpr (Or.inl hUx)
        · subst h
          exact List.mem_append.mpr (Or.inr hUx)
      · exact absurd (show u ∈ E.domainUses from hu) hu'
    · intro V W hV hW _ _
      exact ⟨hV, hW⟩

end Hilbert16.OwningSymbols
