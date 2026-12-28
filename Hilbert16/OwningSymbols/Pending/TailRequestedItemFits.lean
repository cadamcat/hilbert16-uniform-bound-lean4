import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NewLabelDomains
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
/-!
# The requested part of a tail request fits item by item on the empty lists

Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `tailRequested p π R` is `R` with the two root labels at `⟨p.castSucc, π⟩` added (Tails.lean:271), which both demands contain. Part 1: `PacketRequest.newLabel_domain_mem` gives a new label pair, a new use or a new transition of `tailRequested p π R` over `tailRequested p π L` listing the domain; a new label pair is not a root label, so it is a label of `R` not of `L`; uses and transitions are those of `R` and `L`; the first summand of the base list (`labelTerminalDomains`, `transitionWindowDomains`) contains the domain. Part 2: the requirements are those of `R`, vacuous. Part 3: the item is new in `R` over `L`, the middle summand (`C.transitionDomains` etc.). Part 4: the rooms are those of `L` and `R`: `Set.inter_subset_right`.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
/-- The labels of a requested tail request are those of the request and the two root labels. -/
private theorem mem_tailRequested_labels {p : Fin m} {π : Space p.val}
    {R : PacketRequest m n k b} {x : Bool × PacketLabel m} :
    x ∈ (tailRequested p π R).labels ↔
      x ∈ R.labels ∨ x = (true, ⟨p.castSucc, π⟩) ∨ x = (false, ⟨p.castSucc, π⟩) := by
  classical
  simp only [tailRequested, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

/-- A label of a requested tail request that the earlier one lacks is a label of the request
that the earlier one lacks: the two root labels occur in both. -/
private theorem mem_of_mem_tailRequested_notMem {p : Fin m} {π : Space p.val}
    {S R : PacketRequest m n k b} {x : Bool × PacketLabel m}
    (hx : x ∈ (tailRequested p π R).labels) (hx' : x ∉ (tailRequested p π S).labels) :
    x ∈ R.labels ∧ x ∉ S.labels := by
  refine ⟨?_, fun h => hx' (mem_tailRequested_labels.mpr (Or.inl h))⟩
  rcases mem_tailRequested_labels.mp hx with h | h | h
  · exact h
  · exact absurd (mem_tailRequested_labels.mpr (Or.inr (Or.inl h))) hx'
  · exact absurd (mem_tailRequested_labels.mpr (Or.inr (Or.inr h))) hx'

/-- The requested part of a tail request fits item by item on the empty lists: it adds only the root labels.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
theorem tailRequested_itemFits (C : PacketCore Tag F n b) (p : Fin m) (π : Space p.val)
    {L R : PacketRequest m n k b} (h : L.Refines R) :
    DemandItemFits C ItemDomainLists.empty L R (tailRequested p π L) (tailRequested p π R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign α hα hNew
    rcases PacketRequest.newLabel_domain_mem C hα hNew with
      ⟨x, hxR, hxS, hmem⟩ | ⟨u, huR, huS, hmem⟩ | ⟨t, htR, htS, hmem⟩
    · obtain ⟨hxR', hxS'⟩ := mem_of_mem_tailRequested_notMem hxR hxS
      refine Or.inr (Or.inl ⟨x, hxR', hxS', ?_⟩)
      simp only [ItemDomainLists.baseLabel, ItemDomainLists.empty, List.append_nil]
      exact List.mem_append_left _ hmem
    · refine Or.inr (Or.inr ⟨u, huR, huS, ?_⟩)
      simp only [ItemDomainLists.baseUse, ItemDomainLists.empty, List.append_nil]
      exact List.mem_append_left _ hmem
    · refine Or.inl ⟨t, htR, htS, ?_⟩
      simp only [ItemDomainLists.baseTransition, ItemDomainLists.empty, List.append_nil]
      exact List.mem_append_left _ hmem
  · intro U hU _ hUR
    exact absurd hU hUR
  · intro U hNew
    simp only [PacketRequest.NewItemDomain] at hNew
    rcases hNew with ⟨t, htR, htS, hmem⟩ | ⟨x, hxR, hxS, hmem⟩ | ⟨u, huR, huS, hmem⟩
    · refine Or.inl ⟨t, htR, htS, ?_⟩
      simp only [ItemDomainLists.baseTransition, ItemDomainLists.empty, List.append_nil]
      exact List.mem_append_right _ hmem
    · obtain ⟨hxR', hxS'⟩ := mem_of_mem_tailRequested_notMem hxR hxS
      refine Or.inr (Or.inl ⟨x, hxR', hxS', ?_⟩)
      simp only [ItemDomainLists.baseLabel, ItemDomainLists.empty, List.append_nil]
      exact List.mem_append_right _ hmem
    · refine Or.inr (Or.inr ⟨u, huR, huS, ?_⟩)
      simp only [ItemDomainLists.baseUse, ItemDomainLists.empty, List.append_nil]
      exact List.mem_append_right _ hmem
  · intro V W hV hW _ _
    exact ⟨fun x hx => hV hx.2, fun x hx => hW hx.2⟩

end Hilbert16.OwningSymbols
