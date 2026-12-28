import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandParentEntries
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Pending.BandUseOrigins
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.WordsItemsKept
/-! # Held entering prefixes of a symbol's band demand

Source: 03-separation.tex:132–147 and 04-calculus.tex:101–127,141–158,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem symbolDemand_keepsOwnedEntryPrefixes (C : PacketCore Tag F n b) (i : Fin m)
    (hi : i.val + 1 < m) {L R : PacketRequest m n k b}
    (hL : PrefixTailRequest i 0 L) (announced : HeldOwnedEntryPrefixes L R) :
    HeldOwnedEntryPrefixes (symbolDemand C i hi L) (symbolDemand C i hi R) := by
  classical
  intro j joined
  have join : j ∈ L.retainedJoins := joined
  obtain ⟨labels, uses, transitions⟩ := announced j join
  have keepsTransition (t : TransitionRequest m) (asked : t ∈ bandTransitions i R)
      (deeper : j.val + 1 < i.val) : t ∈ bandTransitions i L := by
    obtain ⟨mem, atBand⟩ := List.mem_filter.mp asked
    have same : t.band = i := of_decide_eq_true atBand
    refine List.mem_filter.mpr ⟨?_, atBand⟩
    by_contra new
    have paid := transitions t mem new (same.symm ▸ deeper)
    exact (not_le_of_gt deeper) (hL.1 _ _ paid)
  refine ⟨?_, ?_, ?_⟩
  · intro l asked fresh depth
    simp only [symbolDemand, Finset.mem_union, Finset.mem_filter] at asked fresh
    rcases asked with ⟨listed, atBand⟩ | root
    · have new : l ∉ L.labels := fun old => fresh (Or.inl ⟨old, atBand⟩)
      have paid := labels l listed new depth
      exact (not_le_of_gt (atBand ▸ depth) (hL.1 _ _ paid)).elim
    · exact (fresh (Or.inr root)).elim
  · intro u asked fresh owned owner
    simp only [symbolDemand, List.mem_append] at asked fresh
    rcases asked with copied | added
    · obtain ⟨mem, atBand⟩ := List.mem_filter.mp copied
      have new : u ∉ L.domainUses := fun old => fresh
        (Or.inl (List.mem_filter.mpr ⟨old, atBand⟩))
      apply (uses u mem new owned owner).imp id
      intro paid
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨paid,
        le_antisymm ((min_le_left _ _).trans_eq (of_decide_eq_true atBand)) (hL.1 _ _ paid)⟩)
    · simp only [symbolBackgroundUses, List.mem_append, List.mem_flatMap, List.mem_map] at added fresh
      rcases added with root | ⟨t, ht, sl, hs, a, ha, rfl⟩
      · exact (fresh (Or.inr (Or.inl root))).elim
      · left
        have depth : j.val + 1 ≤ i.val :=
          Nat.succ_le_of_lt (Fin.lt_def.mp owner)
        change (labelAtDepth (PacketLabel.child i 0 a)
          (min (PacketLabel.child i 0 a).1.val (j.val + 1)) _).2 = 0
        funext x
        have inside : x.val < i.val :=
          x.isLt.trans_le ((min_le_right _ _).trans depth)
        have eq : (⟨x.val, x.isLt.trans_le (min_le_left _ _)⟩ : Fin (i.val + 1)) =
            (⟨x.val, inside⟩ : Fin i.val).castSucc := rfl
        change (PacketLabel.child i 0 a).2 ⟨x.val, x.isLt.trans_le (min_le_left _ _)⟩ = 0
        unfold PacketLabel.child
        dsimp only
        rw [eq, Fin.snoc_castSucc]
        rfl
  · intro t asked fresh depth
    simp only [symbolDemand, List.mem_append] at asked fresh
    rcases asked with old | expanded
    · have band : t.band = i := of_decide_eq_true (List.mem_filter.mp old).2
      exact (fresh (Or.inl (keepsTransition t old (band ▸ depth)))).elim
    · obtain ⟨origin, picked, hit⟩ := List.mem_flatMap.mp expanded
      have band : origin.band = i := of_decide_eq_true (List.mem_filter.mp picked).2
      have deeper : j.val + 1 < i.val := (symbolExtraTransitions_band origin t hit).symm.trans band ▸ depth
      exact (fresh (Or.inr (List.mem_flatMap.mpr
        ⟨origin, keepsTransition origin picked deeper, hit⟩))).elim

#print axioms symbolDemand_keepsOwnedEntryPrefixes

/-- The band-root generators use their own band. An earlier use is
an input use kept at its original owner and region. -/
theorem symbolDemand_earlierUsesFrom (C : PacketCore Tag F n b) (i : Fin m)
    (hi : i.val + 1 < m) (R : PacketRequest m n k b) :
    EarlierUsesFrom i R (symbolDemand C i hi R) := by
  intro u asked earlier
  rcases List.mem_append.mp asked with old | added
  · exact ⟨u, (List.mem_filter.mp old).1, rfl, rfl⟩
  · rcases List.mem_append.mp added with root | child
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp root
      exact (lt_irrefl i earlier).elim
    · obtain ⟨_, _, children⟩ := List.mem_flatMap.mp child
      obtain ⟨_, _, hit⟩ := List.mem_flatMap.mp children
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hit
      exact (lt_irrefl i earlier).elim

/-- A band graft whose root uses the selected symbol demand inherits held
items and entering prefixes from its actual coefficient tails. -/
theorem bandTailCoreOf_heldWithZeros_of_symbolDemand
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
    {g : Bool → LiftedFunction Tag (n + k)} {BD : BandData C D i hi 0 g}
    (BA : BandAtlas BD) (RE : BandRootEstimates BA) (parent : BandParentEntries RE)
    (rootDemand : ∀ R (hR : PrefixTailRequest i 0 R), RE.demand R hR = symbolDemand C i hi R)
    (children : ∀ a, (BD.tail a).HeldWithZeros) : (bandTailCoreOf BA RE).HeldWithZeros := by
  apply bandTailCoreOf_heldWithZeros BA RE parent
  · intro L R hL hR kept
    rw [rootDemand L hL, rootDemand R hR]
    exact (symbolDemand_heldDemandsKept C i hi kept).2
  · intro L R hL hR _ j _ input
    rw [rootDemand L hL, rootDemand R hR]
    let left := { L with retainedJoins := {j} }
    have atJoin : HeldOwnedEntryPrefixes left R := by
      intro k picked
      have eq : k = j := Finset.mem_singleton.mp picked
      subst k
      exact input
    exact symbolDemand_keepsOwnedEntryPrefixes C i hi (L := left) hL atJoin j (Finset.mem_singleton_self j)
  · intro R hR
    rw [rootDemand R hR]
    exact symbolDemand_earlierUsesFrom C i hi R
  · exact children

#print axioms symbolDemand_earlierUsesFrom
#print axioms bandTailCoreOf_heldWithZeros_of_symbolDemand

end Hilbert16.OwningSymbols
