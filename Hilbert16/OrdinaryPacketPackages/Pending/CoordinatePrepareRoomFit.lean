import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.PreparationRoomFitOfItems
import Hilbert16.Blueprint.Pending.TransitionWindowDomainsFinite
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Evaluate
import Hilbert16.OrdinaryPacketPackages.Coordinate.Items
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceCuts
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.Retest.FormalArray
/-! # Room fit of the coordinate preparation -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The coordinate preparation is monotone for request refinement. -/
private theorem coordinatePrepare_refines_mono {L R : PacketRequest m n k b} (h : L.Refines R) :
    (coordinatePrepare L).Refines (coordinatePrepare R) :=
  refines_requestWithRoom (coordinateSource_mono h) (ballRoom L.ordinary 1 one_pos)
    (ballRoom R.ordinary 1 one_pos) (fun _ hz => ⟨h.2.2.2.2.2.2.2.2.2.2.2.1 hz.1, hz.2⟩)
    (fun _ hz => ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.1 hz.1, hz.2⟩)

/-- The coefficient domain of a terminal label is in the base list of the label pair. -/
private theorem domain_mem_baseLabel (C : PacketCore Tag F n b) {X : ItemDomainLists m n b}
    {sign : Bool} {α : PacketLabel m} (hα : α.1 = Fin.last m) :
    (C.coefficient sign (α.terminalExponent hα)).domain ∈
      ItemDomainLists.baseLabel C X (sign, α) := by
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  simp [PacketRequest.labelTerminalDomains, hα]

/-- The coefficient domain of the terminal label of a domain use is in the base list of the use. -/
private theorem domain_mem_baseUse (C : PacketCore Tag F n b) {X : ItemDomainLists m n b}
    {sign : Bool} {α : PacketLabel m}
    (hα : α.1 = Fin.last m) {u : PacketDomainUse m} (hs : u.sign = sign) (hl : u.label = α) :
    (C.coefficient sign (α.terminalExponent hα)).domain ∈ ItemDomainLists.baseUse C X u := by
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  subst hs hl
  simp [PacketRequest.labelTerminalDomains, hα]

/-- A domain listed for a transition use of a transition is in the coordinate list of the
transition. -/
private theorem mem_coordinateTransitionLists_of_use (C : PacketCore Tag F n b)
    {t : TransitionRequest m} {u : PacketDomainUse m} (hu : u ∈ coordinateTransitionPair t)
    {U : Set (ComplexSpace n)} (hU : U ∈ ItemDomainLists.baseUse C ItemDomainLists.empty u) :
    U ∈ coordinateTransitionLists C t :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, List.mem_append_left _ hU⟩)

/-- A domain listed for the label pair of a transition use of a transition is in the coordinate
list of the transition. -/
private theorem mem_coordinateTransitionLists_of_label (C : PacketCore Tag F n b)
    {t : TransitionRequest m} {u : PacketDomainUse m} (hu : u ∈ coordinateTransitionPair t)
    {U : Set (ComplexSpace n)}
    (hU : U ∈ ItemDomainLists.baseLabel C ItemDomainLists.empty (u.sign, u.label)) :
    U ∈ coordinateTransitionLists C t :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, List.mem_append_right _ hU⟩)

/-- A new listed label is an original label or a parent of a newly listed transition. -/
private theorem coordinatePrepare_newLabelPair {R Q : PacketRequest m n k b}
    {x : Bool × PacketLabel m} (asked : x ∈ (coordinatePrepare Q).labels)
    (fresh : x ∉ (coordinatePrepare R).labels) :
    (x ∈ Q.labels ∧ x ∉ R.labels) ∨ ∃ t ∈ Q.transitions, t ∉ R.transitions ∧
      (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m)) = x := by
  rcases mem_coordinateSource_labels.mp asked with listed | ⟨t, ht, eq⟩
  · exact Or.inl ⟨listed, fun old => fresh (mem_coordinateSource_labels.mpr (Or.inl old))⟩
  · exact Or.inr ⟨t, ht, fun old => fresh (mem_coordinateSource_labels.mpr
      (Or.inr ⟨t, old, eq⟩)), eq⟩

/-- A new use is an original occurrence or the zero child of a newly listed transition. -/
private theorem coordinatePrepare_newUse {R Q : PacketRequest m n k b}
    {u : PacketDomainUse m} (asked : u ∈ (coordinatePrepare Q).domainUses)
    (fresh : u ∉ (coordinatePrepare R).domainUses) :
    (u ∈ Q.domainUses ∧ u ∉ R.domainUses) ∨
      ∃ t ∈ Q.transitions, t ∉ R.transitions ∧ u ∈ coordinateTransitionPair t := by
  rcases mem_coordinateSource_uses.mp asked with listed | cut
  · exact Or.inl ⟨listed, fun old => fresh (mem_coordinateSource_uses.mpr (Or.inl old))⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp cut
    refine Or.inr ⟨t, ht, ?_, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
    exact fun old => fresh (mem_coordinateSource_uses.mpr
      (Or.inr (List.mem_map.mpr ⟨t, old, rfl⟩)))

/-- The coordinate preparation has the room-fit clause of the coordinate core over the packet.
Source: 03-separation.tex:91–98,106–112,1146–1162; 04-calculus.tex:46–77,210–285. -/
theorem coordinatePrepare_roomFit (P : RealPacketField Tag F n b) (j : Fin n) :
    PreparationRoomFit P.core (coordinateCore P j)
      (coordinatePrepare (m := m) (n := n) (k := k) (b := b)) := by
  refine preparationRoomFit_of_itemDomains coordinatePrepare
    (fun _ _ h => coordinatePrepare_refines_mono h) ?_ ?_ ?_
  · -- the terminal labels of the later preparation beyond the earlier one
    intro R R' _ sign α hα hnew
    rcases hnew with ⟨hx, hnx⟩ | ⟨u, hu, hnu, hs, hl⟩ | ⟨t, ht, hnt, a, ha, hcase⟩
    · rcases coordinatePrepare_newLabelPair hx hnx with ⟨hx', hnx'⟩ | ⟨t, _, _, eq⟩
      · exact Or.inr (Or.inl ⟨(sign, α), hx', hnx', domain_mem_baseLabel P.core hα⟩)
      · have depth := congrArg (fun x : Bool × PacketLabel m => x.2.1) eq
        exact ((Fin.castSucc_lt_last t.band).ne (depth.trans hα)).elim
    · rcases coordinatePrepare_newUse hu hnu with ⟨hu', hnu'⟩ | ⟨t, ht, hnt, hut⟩
      · exact Or.inr (Or.inr ⟨u, hu', hnu', domain_mem_baseUse P.core hα hs hl⟩)
      · exact Or.inl ⟨t, ht, hnt,
          mem_coordinateTransitionLists_of_use P.core hut (domain_mem_baseUse P.core hα hs hl)⟩
    · refine Or.inl ⟨t, ht, hnt, List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ ?_))⟩
      rw [PacketRequest.transitionWindowDomains,
        dite_eq_left (PacketRequest.transitionWindowDomains_finite P.core t), Finset.mem_toList,
        Set.Finite.mem_toFinset]
      exact ⟨sign, α, hα, a, ha, hcase, rfl⟩
  · -- the preparation keeps the requirements of the request
    intro R R' _ U hU _ hR'
    exact absurd hU hR'
  · -- the base item domains of the later preparation beyond the earlier one
    intro R R' _ U hU
    rcases hU with ⟨t, ht, hnt, hU⟩ | ⟨x, hx, hnx, hU⟩ | ⟨u, hu, hnu, hU⟩
    · exact Or.inl ⟨t, ht, hnt, List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hU))⟩
    · rcases coordinatePrepare_newLabelPair hx hnx with ⟨hx', hnx'⟩ | ⟨t, ht, hnt, eq⟩
      · exact Or.inr (Or.inl ⟨x, hx', hnx', List.mem_append_left _ (List.mem_append_right _ hU)⟩)
      · have parent : sourceParentUse t ∈ coordinateTransitionPair t := List.mem_cons_self
        refine Or.inl ⟨t, ht, hnt, mem_coordinateTransitionLists_of_label P.core parent ?_⟩
        change U ∈ ItemDomainLists.baseLabel P.core ItemDomainLists.empty
          (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m))
        rw [eq]
        exact List.mem_append_left _ (List.mem_append_right _ hU)
    · rcases coordinatePrepare_newUse hu hnu with ⟨hu', hnu'⟩ | ⟨t, ht, hnt, hut⟩
      · exact Or.inr (Or.inr ⟨u, hu', hnu', List.mem_append_left _ (List.mem_append_right _ hU)⟩)
      · exact Or.inl ⟨t, ht, hnt, mem_coordinateTransitionLists_of_use P.core hut
          (List.mem_append_left _ (List.mem_append_right _ hU))⟩

end Hilbert16.OrdinaryPacketPackages
