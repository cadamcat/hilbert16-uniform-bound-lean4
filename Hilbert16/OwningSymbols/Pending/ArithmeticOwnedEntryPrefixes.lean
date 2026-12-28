import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandParentEntries
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
/-! # Held entering prefixes of summand and background requests

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open private labelAtDepth_congr from Hilbert16.OwningSymbols.Pending.BandParentEntries
open private tailRequested_keepsOwnedEntryPrefixesAt
  from Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- At the entering band a new transition reads its announced parent.
Deeper transitions read their parent restricted to that band. -/
theorem transitionEntry_mem_of_ownedEntryPrefixes {L R : PacketRequest m n k b}
    {j : Fin m} (join : j ∈ L.retainedJoins) (kept : HeldItemsCovered L R)
    (announced : OwnedEntryPrefixesAt j L R)
    {t : TransitionRequest m} (asked : t ∈ R.transitions) (fresh : t ∉ L.transitions)
    (later : j < t.band) :
    (t.sign, labelAtDepth ⟨t.band.castSucc, t.prefixValues⟩ (j.val + 1)
      (Nat.succ_le_of_lt (Fin.lt_def.mp later))) ∈ L.labels := by
  obtain same | deeper := eq_or_lt_of_le (Nat.succ_le_of_lt (Fin.lt_def.mp later))
  · rw [labelAtDepth_congr _ same (he := le_rfl)]
    exact kept.transitions j join t asked same.ge fresh
  · exact announced.2.2 t asked fresh deeper

private theorem childEntry_eq_parentEntry {j : Fin m} (t : TransitionRequest m) (a : ℝ)
    (later : j < t.band) :
    labelAtDepth (PacketLabel.child t.band t.prefixValues a)
      (min (PacketLabel.child t.band t.prefixValues a).1.val (j.val + 1)) (min_le_left _ _) =
    labelAtDepth ⟨t.band.castSucc, t.prefixValues⟩ (j.val + 1)
      (Nat.succ_le_of_lt (Fin.lt_def.mp later)) := by
  have depth : j.val + 1 ≤ t.band.val := Nat.succ_le_of_lt (Fin.lt_def.mp later)
  have clip : min (PacketLabel.child t.band t.prefixValues a).1.val (j.val + 1) = j.val + 1 :=
    min_eq_right (depth.trans (Nat.le_succ _))
  rw [labelAtDepth_congr _ clip (he := depth.trans (Nat.le_succ _))]
  refine Sigma.ext (Fin.ext rfl) (heq_of_eq ?_)
  funext x
  change (PacketLabel.child t.band t.prefixValues a).2 (Fin.castLE depth x).castSucc =
    t.prefixValues (Fin.castLE depth x)
  unfold PacketLabel.child
  dsimp only
  rw [Fin.snoc_castSucc]

/-- Summand fringe uses pay for their clipped prefixes through the requested
transition that supplies the child. -/
theorem summandRequest_keepsOwnedEntryPrefixes (V₁ V₂ : PacketAtlas Tag F n b)
    {L R : PacketRequest m n k b} (kept : HeldItemsCovered L R)
    (announced : HeldOwnedEntryPrefixes L R) :
    HeldOwnedEntryPrefixes (summandRequest V₁ V₂ L) (summandRequest V₁ V₂ R) := by
  intro j joined
  have join : j ∈ L.retainedJoins := joined
  have input := announced j join
  refine ⟨input.1, ?_, ?_⟩
  · intro u asked fresh owned owner
    rcases List.mem_append.mp asked with copied | cut
    · exact input.2.1 u copied (fun old => fresh (List.mem_append_left _ old)) owned owner
    · obtain ⟨t, ht, child⟩ := List.mem_flatMap.mp cut
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp child
      have new : t ∉ L.transitions := fun old => fresh (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨t, old, List.mem_map.mpr ⟨a, ha, rfl⟩⟩))
      right
      change (t.sign, labelAtDepth (PacketLabel.child t.band t.prefixValues a)
        (min (PacketLabel.child t.band t.prefixValues a).1.val (j.val + 1)) _) ∈ L.labels
      rw [childEntry_eq_parentEntry t a owner]
      exact transitionEntry_mem_of_ownedEntryPrefixes join kept input ht new owner
  · intro t asked fresh depth
    obtain ⟨origin, listed, rfl⟩ := List.mem_map.mp asked
    exact input.2.2 origin listed (fun old => fresh (List.mem_map_of_mem old)) depth

/-- Copies of background uses retain the same owner and label. A generated
parent use reads the prefix of its listed transition or label. -/
theorem backgroundDemand_keepsOwnedEntryPrefixes (node p : Fin m) (π : Space p.val)
    {L R : PacketRequest m n k b} (kept : HeldItemsCovered L R)
    (announced : HeldOwnedEntryPrefixes L R) :
    HeldOwnedEntryPrefixes (backgroundDemand node p π L) (backgroundDemand node p π R) := by
  classical
  intro j joined
  have join : j ∈ L.retainedJoins := joined
  have input := announced j join
  have roots := tailRequested_keepsOwnedEntryPrefixesAt p π input
  refine ⟨roots.1, ?_, roots.2.2⟩
  intro u asked fresh owned owner
  rw [mem_backgroundDemand_uses] at asked fresh
  rcases asked with copied | generated
  · exact (input.2.1 u copied (fun old => fresh (Or.inl old)) owned owner).imp id
      (Finset.mem_union_left _)
  · simp only [backgroundGeneratedUses, List.mem_append] at generated fresh
    rcases generated with (listed | copied) | parent
    · obtain ⟨x, selected, value⟩ := List.mem_filterMap.mp listed
      have old : x ∉ (tailRequested p π L).labels := fun mem =>
        fresh (Or.inr (Or.inl (Or.inl (List.mem_filterMap.mpr
          ⟨x, Finset.mem_toList.mpr mem, value⟩))))
      have paid := Finset.mem_toList.mp selected
      rcases Finset.mem_union.mp paid with asked | root
      · have notListed : x ∉ L.labels := fun mem => old (Finset.mem_union_left _ mem)
        unfold labelBackgroundUse at value
        split at value
        · next hBand =>
          cases value
          have later : j.val + 1 ≤ x.2.1.val := Nat.succ_le_of_lt
            (Fin.lt_def.mp owner)
          have depth : j.val + 1 < x.2.1.val := lt_of_le_of_ne later (fun eq =>
            notListed (kept.labels j join x asked (Or.inl eq.ge)))
          right
          rw [labelAtDepth_congr _ (min_eq_right later) (he := later)]
          exact Finset.mem_union_left _ (input.1 x asked notListed depth)
        · contradiction
      · exact (old (Finset.mem_union_right _ root)).elim
    · obtain ⟨v, paid, rfl⟩ := List.mem_map.mp copied
      obtain ⟨mem, main⟩ := List.mem_filter.mp paid
      have before : v ∉ L.domainUses := fun old => fresh (Or.inr (Or.inl (Or.inr
        (List.mem_map_of_mem (List.mem_filter.mpr ⟨old, main⟩)))))
      exact (input.2.1 v mem before owned owner).imp id (Finset.mem_union_left _)
    · obtain ⟨t, listed, rfl⟩ := List.mem_map.mp parent
      have later : j.val + 1 ≤ t.band.val := Nat.succ_le_of_lt (Fin.lt_def.mp owner)
      have new : t ∉ L.transitions := fun old =>
        fresh (Or.inr (Or.inr (List.mem_map_of_mem old)))
      right
      let parentLabel : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
      change (t.sign, labelAtDepth parentLabel (min t.band.val (j.val + 1)) _) ∈ _
      have same := labelAtDepth_congr parentLabel (min_eq_right later)
        (hd := min_le_left t.band.val (j.val + 1)) (he := later)
      have paid := transitionEntry_mem_of_ownedEntryPrefixes join kept input listed new owner
      exact (congrArg (fun l : PacketLabel m => (t.sign, l) ∈ (backgroundDemand node p π L).labels)
        same).mpr (Finset.mem_union_left _ paid)

#print axioms summandRequest_keepsOwnedEntryPrefixes
#print axioms backgroundDemand_keepsOwnedEntryPrefixes

end Hilbert16.OwningSymbols
