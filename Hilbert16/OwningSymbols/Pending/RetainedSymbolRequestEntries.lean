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
/-! # Entering prefixes of the derivative symbol operand

Source: 03-separation.tex:132–147 and 04-calculus.tex:245–268,280–304,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open private mixedFiber_atPrefix from Hilbert16.OwningSymbols.Pending.RetainedTailFiberEntry
open private childEntry_eq_parentEntry from Hilbert16.OwningSymbols.Pending.ArithmeticOwnedEntryPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
  {p q j : Fin m} {π : Space p.val} {L R : PacketRequest m n k b}

private theorem derivSymbolFiber_entry {e : Fin m} {d : Fin (m + 1)} {sign : Bool}
    {x : Space d.val} {f : Space d.val × Space d.val}
    (before : e.val ≤ d.val) (deeper : q.val < e.val) (used : f ∈ mixedFiber V S p π q sign d x)
    (symbol : UnderPrefix q 0 ⟨d, f.2⟩)
    (output : (sign, (⟨e.castSucc, x ∘ Fin.castLE before⟩ : PacketLabel m)) ∈ L.labels) :
    (sign, (⟨e.castSucc, f.2 ∘ Fin.castLE before⟩ : PacketLabel m)) ∈ (derivSymbolRequest V S p π q L).labels := by
  classical
  obtain ⟨_, coordinates⟩ := symbol
  have inside : UnderPrefix q 0 (⟨e.castSucc, f.2 ∘ Fin.castLE before⟩ : PacketLabel m) :=
    ⟨deeper.le, fun i => coordinates i⟩
  have clipped := mixedFiber_atPrefix V S before used (e := e.castSucc)
  apply Finset.mem_union_left
  apply List.mem_toFinset.mpr
  refine List.mem_flatMap.mpr ⟨_, Finset.mem_toList.mpr output, ?_⟩
  unfold derivSymbolFiberLabels
  have active : q.val < (sign, (⟨e.castSucc, x ∘ Fin.castLE before⟩ : PacketLabel m)).2.1.val := deeper
  rw [if_pos active]
  exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨Finset.mem_toList.mpr clipped, by simpa using inside⟩, rfl⟩

private theorem derivSymbolTransition_band {t u : TransitionRequest m}
    (used : u ∈ derivSymbolTransitions V S p π q t) : u.band = t.band := by
  unfold derivSymbolTransitions at used
  rcases List.mem_append.mp used with root | fibers
  · split at root
    · obtain rfl := List.mem_singleton.mp root
      rfl
    · exact (List.not_mem_nil root).elim
  · split at fibers
    · obtain ⟨f, _, rfl⟩ := List.mem_map.mp fibers
      rfl
    · exact (List.not_mem_nil fibers).elim

private theorem derivSymbolTransition_entry (reaches : q ≤ j) (joined : j ∈ L.retainedJoins)
    (kept : HeldItemsCovered L R) (input : OwnedEntryPrefixesAt j L R)
    {t u : TransitionRequest m} (original : t ∈ R.transitions) (fresh : t ∉ L.transitions)
    (used : u ∈ derivSymbolTransitions V S p π q t) (later : j < u.band) :
    (u.sign, labelAtDepth ⟨u.band.castSucc, u.prefixValues⟩ (j.val + 1)
      (Nat.succ_le_of_lt (Fin.lt_def.mp later))) ∈ (derivSymbolRequest V S p π q L).labels := by
  classical
  have atBand := derivSymbolTransition_band V S used
  have laterT : j < t.band := atBand ▸ later
  have beforeT : q < t.band := reaches.trans_lt laterT
  have paid := transitionEntry_mem_of_ownedEntryPrefixes joined kept input original fresh laterT
  unfold derivSymbolTransitions at used
  rw [if_neg beforeT.ne, List.nil_append, if_pos beforeT] at used
  obtain ⟨f, read, rfl⟩ := List.mem_map.mp used
  have depth := Nat.succ_le_of_lt (Fin.lt_def.mp laterT)
  let e : Fin m := ⟨j.val + 1, depth.trans_lt t.band.isLt⟩
  have deeper : q.val < e.val := Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp reaches)
  exact derivSymbolFiber_entry V S (e := e) depth deeper (Finset.mem_toList.mp (List.mem_filter.mp read).1)
    (of_decide_eq_true (List.mem_filter.mp read).2) paid

/-- At or after its owning band, the derivative symbol operand obtains the
entered factor from the actual earlier output and the same finite fiber. -/
theorem derivSymbolRequest_keepsMainEntriesAt (reaches : q ≤ j) (joined : j ∈ L.retainedJoins)
    (kept : HeldItemsCovered L R) (mainInput : HeldMainEntryPrefixesAt j L R)
    (input : OwnedEntryPrefixesAt j L R) :
    HeldMainEntryPrefixesAt j (derivSymbolRequest V S p π q L) (derivSymbolRequest V S p π q R) := by
  classical
  intro a chosen
  have equal := Finset.mem_singleton.mp chosen
  subst a
  have main := (mainInput j (Finset.mem_singleton_self _)).2.1
  refine ⟨?_, ?_, ?_⟩
  · intro l used fresh depth
    simp only [derivSymbolRequest, Finset.mem_union, List.mem_toFinset] at used fresh
    rcases used with fibers | transitions
    · obtain ⟨x, selected, member⟩ := List.mem_flatMap.mp fibers
      have newOutput : x ∉ L.labels := fun old => fresh (Or.inl (List.mem_flatMap.mpr
        ⟨x, Finset.mem_toList.mpr old, member⟩))
      unfold derivSymbolFiberLabels at member
      split at member
      · obtain ⟨f, read, rfl⟩ := List.mem_map.mp member
        let e : Fin m := ⟨j.val + 1, depth.trans_le (Nat.le_of_lt_succ x.2.1.isLt)⟩
        have deeper : q.val < e.val := Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp reaches)
        have paid := input.1 x (Finset.mem_toList.mp selected) newOutput depth
        exact derivSymbolFiber_entry V S (e := e) depth.le deeper (Finset.mem_toList.mp (List.mem_filter.mp read).1)
          (of_decide_eq_true (List.mem_filter.mp read).2) paid
      · exact (List.not_mem_nil member).elim
    · obtain ⟨t, original, member⟩ := List.mem_flatMap.mp transitions
      have newInput : t ∉ L.transitions := fun old => fresh (Or.inr (List.mem_flatMap.mpr ⟨t, old, member⟩))
      obtain ⟨u, asked, parent⟩ := List.mem_flatMap.mp member
      obtain rfl := List.mem_singleton.mp parent
      exact derivSymbolTransition_entry V S reaches joined kept input original newInput asked
        (Fin.lt_def.mpr ((Nat.lt_succ_self _).trans depth))
  · intro u used fresh onlyMain later
    rcases List.mem_append.mp used with fibers | transitions
    · obtain ⟨v, original, member⟩ := List.mem_flatMap.mp fibers
      have newInput : v ∉ L.domainUses := fun old => fresh (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨v, old, member⟩))
      cases background : v.backgroundNode with
      | none =>
        simp only [background, List.mem_map] at member
        obtain ⟨x, labels, rfl⟩ := member
        unfold derivSymbolFiberLabels at labels
        split_ifs at labels with beyond
        · obtain ⟨f, read, rfl⟩ := List.mem_map.mp labels
          let e : Fin m := ⟨min v.label.1.val (j.val + 1),
            (min_le_right _ _).trans_lt ((Nat.succ_le_of_lt (Fin.lt_def.mp later)).trans_lt v.owner.isLt)⟩
          have deeper : q.val < e.val := lt_min beyond (Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp reaches))
          have paid := main v original newInput background later
          exact derivSymbolFiber_entry V S (e := e) (min_le_left _ _) deeper
            (Finset.mem_toList.mp (List.mem_filter.mp read).1) (of_decide_eq_true (List.mem_filter.mp read).2) paid
        · exact (List.not_mem_nil labels).elim
      | some node =>
        simp only [background] at member
        exact (List.not_mem_nil member).elim
    · obtain ⟨t, original, member⟩ := List.mem_flatMap.mp transitions
      have newInput : t ∉ L.transitions := fun old => fresh
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, old, member⟩))
      obtain ⟨s, asked, child⟩ := List.mem_flatMap.mp member
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
      change (s.sign, labelAtDepth (PacketLabel.child s.band s.prefixValues a)
        (min (PacketLabel.child s.band s.prefixValues a).1.val (j.val + 1)) _) ∈ _
      rw [childEntry_eq_parentEntry s a later]
      exact derivSymbolTransition_entry V S reaches joined kept input original newInput asked later
  · intro u used fresh depth
    obtain ⟨t, original, asked⟩ := List.mem_flatMap.mp used
    have newInput : t ∉ L.transitions := fun old => fresh (List.mem_flatMap.mpr ⟨t, old, asked⟩)
    exact derivSymbolTransition_entry V S reaches joined kept input original newInput asked
      (Fin.lt_def.mpr ((Nat.lt_succ_self _).trans depth))

theorem derivSymbolRequest_keepsOwnedEntriesAt (reaches : q ≤ j) (joined : j ∈ L.retainedJoins)
    (kept : HeldItemsCovered L R) (mainInput : HeldMainEntryPrefixesAt j L R)
    (input : OwnedEntryPrefixesAt j L R) :
    OwnedEntryPrefixesAt j (derivSymbolRequest V S p π q L) (derivSymbolRequest V S p π q R) := by
  have main := derivSymbolRequest_keepsMainEntriesAt V S (p := p) (π := π) reaches joined kept mainInput input
  obtain ⟨labels, uses, transitions⟩ := main j (Finset.mem_singleton_self _)
  exact ⟨labels, fun u used fresh _ later => Or.inr
    (uses u used fresh (derivSymbolRequest_onlyMainUses V S p q π u used) later), transitions⟩

#print axioms derivSymbolRequest_keepsMainEntriesAt
#print axioms derivSymbolRequest_keepsOwnedEntriesAt

end Hilbert16.OwningSymbols
