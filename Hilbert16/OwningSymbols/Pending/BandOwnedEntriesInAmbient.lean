import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandParentEntries
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
/-! # Entering prefixes of a band demand in its earlier ambient request

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open private childDemand childDemand_sameShape demandParts joinReqs_refines_base joinReqs_refines_part
  from Hilbert16.OwningSymbols.Pending.BandTailCore
open private OwnedEntryPrefixesAt.monoEarlier heldDemandsKept_atJoin
  tailRequested_keepsOwnedEntryPrefixesAt childReq_keepsOwnedEntryPrefixesAt ownedEntryPrefixesAt_joinReqs
  from Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {π : Space i.val} {g : Bool → LiftedFunction Tag (n + k)} {BD : BandData C D i hi π g}

/-- At an earlier join a child's item lists are inherited from the earlier
preparation of that child. At the entering join, the parent's finite entries
and the ambient terminal coverage supply the needed prefixes. At later
joins the selected child passes its own prefix law. -/
theorem bandDemand_keepsOwnedEntryPrefixesAt_in_ambient (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (parent : BandParentEntries RE) {L R P : PacketRequest m n k b}
    (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R)
    (old : (bandDemand BA RE L hL).Refines P) (kept : WordsItemsKept L R)
    {j : Fin m} (joined : j ∈ L.retainedJoins) (ambientJoin : j ∈ P.retainedJoins)
    (main : HeldMainEntryPrefixesAt j L R) (input : OwnedEntryPrefixesAt j L R)
    (rootPrefixes : OwnedEntryPrefixesAt j (RE.demand L hL) (RE.demand R hR))
    (childPrefixes : ∀ a ∈ bandChildKeys i L, a ∈ bandChildKeys i R → i ≤ j →
      OwnedEntryPrefixesAt j (childReq i π a L) (childReq i π a R) →
        OwnedEntryPrefixesAt j P (childDemand BD a R))
    (covered : HeldItemsCovered P (bandDemand BA RE R hR)) :
    OwnedEntryPrefixesAt j P (bandDemand BA RE R hR) := by
  let oldAtJoin := { L with retainedJoins := {j} }
  have single : j ∈ oldAtJoin.retainedJoins := Finset.mem_singleton_self j
  have atJoin : WordsItemsKept oldAtJoin R := heldDemandsKept_atJoin kept joined
  have onlyShape : oldAtJoin.SameGrowthShape L := ⟨rfl, rfl, rfl, rfl⟩
  have base := (joinReqs_refines_base (tailRequested i π L) (demandParts BA RE L hL)).trans old
  have rootRequest := tailRequested_keepsOwnedEntryPrefixesAt i π input
  refine ownedEntryPrefixesAt_joinReqs (OwnedEntryPrefixesAt.monoEarlier rootRequest base) ?_
  intro request part
  simp only [demandParts, List.mem_cons, List.mem_map] at part
  rcases part with rfl | ⟨a, active, rfl⟩
  · have prior : RE.demand L hL ∈ demandParts BA RE L hL := List.mem_cons_self
    exact OwnedEntryPrefixesAt.monoEarlier rootPrefixes ((joinReqs_refines_part _ _ prior).trans old)
  · by_cases before : i ≤ j
    · have selected : a ∈ bandChildKeys i L :=
        bandChildKeys_kept (L := oldAtJoin) single before atJoin.2 main active
      exact childPrefixes a selected active before (childReq_keepsOwnedEntryPrefixesAt i j π a before input)
    · have previous : j.val + 1 ≤ i.val := lt_of_not_ge before
      rcases lt_or_eq_of_le previous with earlier | atEntry
      · have onlyPrefix : PrefixTailRequest i π oldAtJoin := hL
        have selected : a ∈ bandChildKeys i L :=
          bandChildKeys_kept_belowEntry (L := oldAtJoin) onlyPrefix single earlier atJoin.2 main active
        have prior : childDemand BD a L ∈ demandParts BA RE L hL :=
          List.mem_cons_of_mem _ (List.mem_map_of_mem selected)
        have partRefines := (joinReqs_refines_part (tailRequested i π L) _ prior).trans old
        obtain ⟨subsetLabels, subsetUses, subsetTransitions⟩ :=
          childDemand_included_beforeEntry BD onlyPrefix atJoin main single earlier a
        obtain ⟨labels, uses, transitions, _⟩ := childDemand_sameShape BD a onlyShape
        exact ⟨fun l mem fresh _ => (fresh (partRefines.1 (labels ▸ subsetLabels mem))).elim,
          fun u mem fresh _ _ => (fresh (partRefines.2.2.2.1 u (uses ▸ subsetUses mem))).elim,
          fun t mem fresh _ => (fresh (partRefines.2.2.2.2.2.2.1 t (transitions ▸ subsetTransitions mem))).elim⟩
      · have included : childDemand BD a R ∈ demandParts BA RE R hR :=
          List.mem_cons_of_mem _ (List.mem_map_of_mem active)
        have part := joinReqs_refines_part (tailRequested i π R) _ included
        exact parent.childKeepsEntryIn hL kept.2 old joined atEntry.symm
          (fun l asked atLeaf => covered.labels j ambientJoin l (part.1 asked) (Or.inr atLeaf))

/-- Apply the prefix preservation at each retained join of the earlier
ambient request. -/
theorem bandDemand_keepsOwnedEntryPrefixes_in_ambient (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (parent : BandParentEntries RE) {L R P : PacketRequest m n k b}
    (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R)
    (old : (bandDemand BA RE L hL).Refines P) (joins : P.retainedJoins ⊆ L.retainedJoins)
    (kept : WordsItemsKept L R) (main : HeldMainEntryPrefixes L R) (input : HeldOwnedEntryPrefixes L R)
    (rootPrefixes : ∀ j ∈ L.retainedJoins, OwnedEntryPrefixesAt j (RE.demand L hL) (RE.demand R hR))
    (childPrefixes : ∀ a ∈ bandChildKeys i L, a ∈ bandChildKeys i R →
      ∀ j ∈ P.retainedJoins, i ≤ j →
        OwnedEntryPrefixesAt j (childReq i π a L) (childReq i π a R) →
          OwnedEntryPrefixesAt j P (childDemand BD a R))
    (covered : HeldItemsCovered P (bandDemand BA RE R hR)) :
    HeldOwnedEntryPrefixes P (bandDemand BA RE R hR) := by
  intro j ambientJoin
  have joined := joins ambientJoin
  have atJoin : HeldMainEntryPrefixesAt j L R := by
    intro a chosen
    have same := Finset.mem_singleton.mp chosen
    subst a
    exact main j joined
  exact bandDemand_keepsOwnedEntryPrefixesAt_in_ambient BA RE parent hL hR old kept joined ambientJoin
    atJoin (input j joined) (rootPrefixes j joined)
    (fun a selected active => childPrefixes a selected active j ambientJoin) covered

#print axioms bandDemand_keepsOwnedEntryPrefixesAt_in_ambient
#print axioms bandDemand_keepsOwnedEntryPrefixes_in_ambient

end Hilbert16.OwningSymbols
