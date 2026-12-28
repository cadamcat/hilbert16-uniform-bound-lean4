import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.Pending.ArithmeticOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.RetainedOperandControls
import Hilbert16.OwningSymbols.Pending.RetainedTailFiberEntry
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Entering prefixes of the derivative tail operand

Source: 03-separation.tex:132–147 and 04-calculus.tex:245–268,280–304,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open private childEntry_eq_parentEntry from Hilbert16.OwningSymbols.Pending.ArithmeticOwnedEntryPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
  {p j : Fin m} {π : Space p.val} {L R : PacketRequest m n k b}
  (slot : ComplexDerivativeSlot (n + k))
  (zero : ∀ q : Fin m, p ≤ q → ∀ sign (i : Fin m), i < q → ∀ x : Space i.val,
    (S q).tree.children sign i x ⊆ ({0} : Set ℝ))

private theorem derivTailTransition_band {t u : TransitionRequest m}
    (used : u ∈ derivTailTransitions V S p π t) : u.band = t.band := by
  rcases List.mem_cons.mp used with rfl | fibers
  · rfl
  · obtain ⟨q, _, mapped⟩ := List.mem_flatMap.mp fibers
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp mapped
    rfl

private theorem derivTailRequest_originalLabel {x : Bool × PacketLabel m} (used : x ∈ L.labels) :
    x ∈ (derivTailRequest V S p π slot L).labels := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_union_left _ used)

include zero in
private theorem derivTailTransition_entry (joined : j ∈ L.retainedJoins)
    (kept : HeldItemsCovered L R) (input : OwnedEntryPrefixesAt j L R)
    {t u : TransitionRequest m} (original : t ∈ R.transitions) (fresh : t ∉ L.transitions)
    (used : u ∈ derivTailTransitions V S p π t) (later : j < u.band) :
    (u.sign, labelAtDepth ⟨u.band.castSucc, u.prefixValues⟩ (j.val + 1)
      (Nat.succ_le_of_lt (Fin.lt_def.mp later))) ∈ (derivTailRequest V S p π slot L).labels := by
  classical
  have atBand := derivTailTransition_band V S used
  have laterT : j < t.band := atBand ▸ later
  have paid := transitionEntry_mem_of_ownedEntryPrefixes joined kept input original fresh laterT
  rcases List.mem_cons.mp used with rfl | fibers
  · exact derivTailRequest_originalLabel V S slot paid
  · obtain ⟨q, selected, mapped⟩ := List.mem_flatMap.mp fibers
    obtain ⟨f, read, rfl⟩ := List.mem_map.mp mapped
    have active := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_filter.mp selected).1)).2
    have depth := Nat.succ_le_of_lt (Fin.lt_def.mp laterT)
    let e : Fin m := ⟨j.val + 1, depth.trans_lt t.band.isLt⟩
    exact derivTailFiber_entry V S slot (e := e) depth active (Finset.mem_toList.mp (List.mem_filter.mp read).1)
      (of_decide_eq_true (List.mem_filter.mp read).2) paid (zero q active t.sign)

include zero in
/-- The selected tail operand's new entries follow its listed outputs and
its original transitions, including factors used only on a fringe. -/
theorem derivTailRequest_keepsMainEntriesAt (joined : j ∈ L.retainedJoins)
    (kept : HeldItemsCovered L R) (mainInput : HeldMainEntryPrefixesAt j L R)
    (input : OwnedEntryPrefixesAt j L R) :
    HeldMainEntryPrefixesAt j (derivTailRequest V S p π slot L) (derivTailRequest V S p π slot R) := by
  classical
  intro a chosen
  have equal := Finset.mem_singleton.mp chosen
  subst a
  have main := (mainInput j (Finset.mem_singleton_self _)).2.1
  refine ⟨?_, ?_, ?_⟩
  · intro l used fresh depth
    simp only [derivTailRequest, Finset.mem_union, List.mem_toFinset] at used fresh
    rcases used with (original | fibers) | transitions
    · have newInput : l ∉ L.labels := fun old => fresh (Or.inl (Or.inl old))
      exact derivTailRequest_originalLabel V S slot (input.1 l original newInput depth)
    · obtain ⟨x, selected, member⟩ := List.mem_flatMap.mp fibers
      have newOutput : x ∉ L.labels := fun old => fresh (Or.inl (Or.inr (List.mem_flatMap.mpr
        ⟨x, Finset.mem_toList.mpr old, member⟩)))
      obtain ⟨q, band, mapped⟩ := List.mem_flatMap.mp member
      obtain ⟨f, read, rfl⟩ := List.mem_map.mp mapped
      have active := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_filter.mp band).1)).2
      let e : Fin m := ⟨j.val + 1, depth.trans_le (Nat.le_of_lt_succ x.2.1.isLt)⟩
      have paid := input.1 x (Finset.mem_toList.mp selected) newOutput depth
      exact derivTailFiber_entry V S slot (e := e) depth.le active (Finset.mem_toList.mp (List.mem_filter.mp read).1)
        (of_decide_eq_true (List.mem_filter.mp read).2) paid (zero q active x.1)
    · obtain ⟨t, original, member⟩ := List.mem_flatMap.mp transitions
      have newInput : t ∉ L.transitions := fun old => fresh (Or.inr (List.mem_flatMap.mpr ⟨t, old, member⟩))
      obtain ⟨u, asked, parent⟩ := List.mem_flatMap.mp member
      obtain rfl := List.mem_singleton.mp parent
      exact derivTailTransition_entry V S slot zero joined kept input original newInput asked
        (Fin.lt_def.mpr ((Nat.lt_succ_self _).trans depth))
  · intro u used fresh onlyMain later
    simp only [derivTailRequest, List.mem_append] at used fresh
    rcases used with ((original | fibers) | transitions) | children
    · have newInput : u ∉ L.domainUses := fun old => fresh (Or.inl (Or.inl (Or.inl old)))
      exact derivTailRequest_originalLabel V S slot (main u original newInput onlyMain later)
    · obtain ⟨v, original, member⟩ := List.mem_flatMap.mp fibers
      have newInput : v ∉ L.domainUses := fun old => fresh
        (Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨v, old, member⟩))))
      cases background : v.backgroundNode with
      | none =>
        simp only [background, List.mem_map] at member
        obtain ⟨x, labels, rfl⟩ := member
        obtain ⟨q, band, mapped⟩ := List.mem_flatMap.mp labels
        obtain ⟨f, read, rfl⟩ := List.mem_map.mp mapped
        have active := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_filter.mp band).1)).2
        let e : Fin m := ⟨min v.label.1.val (j.val + 1),
          (min_le_right _ _).trans_lt ((Nat.succ_le_of_lt (Fin.lt_def.mp later)).trans_lt v.owner.isLt)⟩
        have paid := main v original newInput background later
        exact derivTailFiber_entry V S slot (e := e) (min_le_left _ _) active
          (Finset.mem_toList.mp (List.mem_filter.mp read).1) (of_decide_eq_true (List.mem_filter.mp read).2)
          paid (zero q active v.sign)
      | some node =>
        simp only [background] at member
        exact (List.not_mem_nil member).elim
    · obtain ⟨t, original, member⟩ := List.mem_flatMap.mp transitions
      have newInput : t ∉ L.transitions := fun old => fresh
        (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨t, old, member⟩)))
      obtain ⟨s, asked, child⟩ := List.mem_flatMap.mp member
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
      change (s.sign, labelAtDepth (PacketLabel.child s.band s.prefixValues a)
        (min (PacketLabel.child s.band s.prefixValues a).1.val (j.val + 1)) _) ∈ _
      rw [childEntry_eq_parentEntry s a later]
      exact derivTailTransition_entry V S slot zero joined kept input original newInput asked later
    · obtain ⟨t, original, child⟩ := List.mem_flatMap.mp children
      have newInput : t ∉ L.transitions := fun old => fresh (Or.inr (List.mem_flatMap.mpr ⟨t, old, child⟩))
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
      change (t.sign, labelAtDepth (PacketLabel.child t.band t.prefixValues a)
        (min (PacketLabel.child t.band t.prefixValues a).1.val (j.val + 1)) _) ∈ _
      rw [childEntry_eq_parentEntry t a later]
      exact derivTailRequest_originalLabel V S slot
        (transitionEntry_mem_of_ownedEntryPrefixes joined kept input original newInput later)
  · intro u used fresh depth
    obtain ⟨t, original, asked⟩ := List.mem_flatMap.mp used
    have newInput : t ∉ L.transitions := fun old => fresh (List.mem_flatMap.mpr ⟨t, old, asked⟩)
    exact derivTailTransition_entry V S slot zero joined kept input original newInput asked
      (Fin.lt_def.mpr ((Nat.lt_succ_self _).trans depth))

include zero in
/-- No additional prefix clause is needed for the tail operand's main
occurrences when the participating inputs are all main occurrences. -/
theorem derivTailRequest_keepsOwnedEntriesAt (joined : j ∈ L.retainedJoins)
    (kept : HeldItemsCovered L R) (mainInput : HeldMainEntryPrefixesAt j L R)
    (input : OwnedEntryPrefixesAt j L R) (onlyMain : ∀ u ∈ R.domainUses, u.backgroundNode = none) :
    OwnedEntryPrefixesAt j (derivTailRequest V S p π slot L) (derivTailRequest V S p π slot R) := by
  have main := derivTailRequest_keepsMainEntriesAt V S (π := π) slot zero joined kept mainInput input
  obtain ⟨labels, uses, transitions⟩ := main j (Finset.mem_singleton_self _)
  exact ⟨labels, fun u used fresh _ later => Or.inr
    (uses u used fresh (derivTailRequest_onlyMainUses V S p π slot onlyMain u used) later), transitions⟩

#print axioms derivTailRequest_keepsMainEntriesAt
#print axioms derivTailRequest_keepsOwnedEntriesAt

end Hilbert16.OwningSymbols
