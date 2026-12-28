import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
/-!
# The background demand is monotone in the request

Source: 04-calculus.tex:101–127,356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- The background demand is monotone in the request. Source: 04-calculus.tex:101–127,356–390. -/
theorem backgroundDemand_mono (l p : Fin m) (π : Space p.val) {L R : PacketRequest m n k b}
    (h : L.Refines R) : (backgroundDemand l p π L).Refines (backgroundDemand l p π R) := by
  rcases h with ⟨hlab, hjoin, hder, huse, hside, heps, htrans, hnorm, hjet, htay, hback,
    hsm, hlg, hreq⟩
  refine ⟨Finset.union_subset_union_left hlab, hjoin, hder, ?_, hside, heps, htrans, hnorm,
    hjet, htay, hback, hsm, hlg, hreq⟩
  intro u hu
  simp only [mem_backgroundDemand_uses, backgroundGeneratedUses, List.mem_append, or_assoc] at hu ⊢
  rcases hu with hu | hu | hu | hu
  · exact Or.inl (huse u hu)
  · obtain ⟨x, hx, hxu⟩ := List.mem_filterMap.mp hu
    have hxR : x ∈ (R.labels ∪ {(true, ⟨p.castSucc, π⟩), (false, ⟨p.castSucc, π⟩)}).toList := by
      rw [Finset.mem_toList] at hx ⊢
      exact Finset.union_subset_union_left hlab hx
    exact Or.inr (Or.inl (List.mem_filterMap.mpr ⟨x, hxR, hxu⟩))
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    rw [List.mem_filter] at hv
    have hv_filt : v ∈ R.domainUses.filter (fun w => decide (w.backgroundNode = none)) :=
      List.mem_filter.mpr ⟨huse v hv.1, hv.2⟩
    exact Or.inr (Or.inr (Or.inl (List.mem_map.mpr ⟨v, hv_filt, rfl⟩)))
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    exact Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨t, htrans t ht, rfl⟩)))

/-- The selected ordinary room for a background tail at its listed and used terminal raws.
Source: 03-separation.tex:91–112; 04-calculus.tex:245–313. -/
def backgroundRoomDemand {Tag : Type} {F : FlagSignature m k} (V : PacketAtlas Tag F n b)
    (l p : Fin m) (π : Space p.val) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  leafRoomRequestSelected [V] (backgroundCutLabels p π R) (backgroundDemand l p π R)

theorem backgroundRoomDemand_refines {Tag : Type} {F : FlagSignature m k} (V : PacketAtlas Tag F n b)
    (l p : Fin m) (π : Space p.val) (R : PacketRequest m n k b) :
    (backgroundDemand l p π R).Refines (backgroundRoomDemand V l p π R) :=
  leafRoomRequestSelected_refines _ _ _

theorem backgroundCutLabels_mono (p : Fin m) (π : Space p.val) {L R : PacketRequest m n k b}
    (h : L.Refines R) : backgroundCutLabels p π L ⊆ backgroundCutLabels p π R :=
  Finset.union_subset_union (Finset.union_subset_union_left h.1)
    (backgroundTerminalKeys_mono h.2.2.2.1)

theorem backgroundRoomDemand_heldDemandsKept {Tag : Type} {F : FlagSignature m k}
    (V : PacketAtlas Tag F n b) (l p : Fin m) (π : Space p.val) {R Q : PacketRequest m n k b}
    (kept : WordsItemsKept R Q) :
    WordsItemsKept (backgroundRoomDemand V l p π R) (backgroundRoomDemand V l p π Q) := by
  obtain ⟨words, ⟨labels, uses, normalizations, transitions, earlier⟩⟩ :=
    backgroundDemand_heldDemandsKept l p π kept
  exact ⟨words, labels, uses, normalizations, transitions, earlier⟩

#print axioms backgroundRoomDemand_heldDemandsKept

end Hilbert16.OwningSymbols
