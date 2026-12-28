import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Pending.DerivRequests
import Hilbert16.OwningSymbols.Pending.DerivTailHeld
import Hilbert16.OwningSymbols.Pending.PreparedPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.PreparedRootPaddingTransfer
import Hilbert16.OwningSymbols.Pending.PreparedZeroEntry
import Hilbert16.OwningSymbols.Pending.RetainedDerivativeInputPrefixes
import Hilbert16.OwningSymbols.Pending.RetainedOperandControls
import Hilbert16.OwningSymbols.Pending.RetainedRawOperandCoverage
import Hilbert16.OwningSymbols.Pending.RetainedSymbolRequestEntries
import Hilbert16.OwningSymbols.Pending.RetainedTailRequestEntries
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
/-! # Held preparations of derivative operands

Source: 04-calculus.tex:101–127,245–268,280–304,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open private tailRequested_isPrefix from Hilbert16.OwningSymbols.Pending.BandTailCore
open private tailRequested_keepsOwnedEntryPrefixesAt from Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p j : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
  (slot : ComplexDerivativeSlot (n + k)) (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
  {L R : PacketRequest m n k b}

private theorem HeldMainEntryPrefixesAt.ownedOfMainUses (main : HeldMainEntryPrefixesAt j L R)
    (onlyMain : ∀ u ∈ R.domainUses, u.backgroundNode = none) : OwnedEntryPrefixesAt j L R := by
  obtain ⟨labels, uses, transitions⟩ := main j (Finset.mem_singleton_self j)
  exact ⟨labels, fun u used fresh _ later => Or.inr (uses u used fresh (onlyMain u used) later), transitions⟩

private theorem HeldMainEntryPrefixesAt.tailRequested (main : HeldMainEntryPrefixesAt j L R)
    (q : Fin m) (ρ : Space q.val) : HeldMainEntryPrefixesAt j (tailRequested q ρ L) (tailRequested q ρ R) :=
  tailRequested_keepsHeldEntryPrefixes q ρ main

section Tail

variable (zero : ∀ q : Fin m, p ≤ q → ∀ sign (i : Fin m), i < q → ∀ x : Space i.val,
  (symAtlas T.atlas σ q).tree.children sign i x ⊆ ({0} : Set ℝ))
  (hL : PrefixTailRequest p π L) (hR : PrefixTailRequest p π R)
  (laws : T.HeldWithZeros) (onlyMain : ∀ u ∈ R.domainUses, u.backgroundNode = none)
  (kept : WordsItemsKept L R)

include zero laws onlyMain kept

/-- The selected tail preparation keeps the held items of its actual
finite derivative operand. -/
theorem derivTailDemand_heldItemsWithZeros
    (announced : ∀ a ∈ L.retainedJoins, p ≤ a → HeldMainEntryPrefixesAt a L R) :
    HeldItemsCovered (withZeros C (derivTailDemand T slot σ L hL)) (derivTailDemand T slot σ R hR) := by
  let S := symAtlas T.atlas σ
  let spec := derivRequestSpec T.atlas S p π slot
  have covers := derivTailRequest_held T.atlas S p π slot
    (fun q active i earlier sign x => zero q active sign i earlier x) kept.2
  apply laws.covered (spec.tail L hL) (spec.tail R hR)
    (derivTailRequest_onlyMainUses T.atlas S p π slot onlyMain)
    ⟨derivTailRequest_wordsKept T.atlas S p π slot kept.1, covers⟩
  intro a joined reached
  have main := announced a joined reached
  exact derivTailRequest_keepsMainEntriesAt T.atlas S (π := π) slot zero joined kept.2 main
    (main.ownedOfMainUses onlyMain)

/-- The selected tail preparation reads the entering prefixes of the
same operand, with the fixed zero supply available to its earlier demand. -/
theorem derivTailDemand_ownedEntriesWithZeros (joined : j ∈ L.retainedJoins)
    (main : HeldMainEntryPrefixesAt j L R) (input : OwnedEntryPrefixesAt j L R) :
    OwnedEntryPrefixesAt j (withZeros C (derivTailDemand T slot σ L hL)) (derivTailDemand T slot σ R hR) := by
  let S := symAtlas T.atlas σ
  let spec := derivRequestSpec T.atlas S p π slot
  have covers := derivTailRequest_held T.atlas S p π slot
    (fun q active i earlier sign x => zero q active sign i earlier x) kept.2
  exact laws.entriesAt (spec.tail L hL) (spec.tail R hR)
    (derivTailRequest_onlyMainUses T.atlas S p π slot onlyMain)
    ⟨derivTailRequest_wordsKept T.atlas S p π slot kept.1, covers⟩ joined
    (derivTailRequest_keepsMainEntriesAt T.atlas S (π := π) slot zero joined kept.2 main input)
    (derivTailRequest_keepsOwnedEntriesAt T.atlas S (π := π) slot zero joined kept.2 main input onlyMain)

end Tail

section Symbol

variable (symbols : ∀ q : Fin m, p ≤ q → SymbolTail C D q slot)

/-- The selected symbol preparation keeps its held items using the two
owning roots and the restrictions of the finite derivative operand. -/
theorem symbolDemandAt_heldItemsWithZeros
    (q : {q : Fin m // q ∈ bandsFrom p})
    (laws : (symbols q.1 (mem_bandsFrom q.2)).toPacketTailCore.HeldWithZeros)
    (padded : (symbols q.1 (mem_bandsFrom q.2)).toPacketTailCore.RootPaddingItems)
    (onlyMain : ∀ u ∈ R.domainUses, u.backgroundNode = none) (kept : WordsItemsKept L R)
    (announced : ∀ a ∈ L.retainedJoins, p ≤ a → HeldMainEntryPrefixesAt a L R) :
    HeldItemsCovered (withZeros C (symbolDemandAt T slot (fun q h => (symbols q h).toSymbol) L q))
      (symbolDemandAt T slot (fun q h => (symbols q h).toSymbol) R q) := by
  let S := symAtlas T.atlas (fun q h => (symbols q h).toSymbol)
  let spec := derivRequestSpec T.atlas S p π slot
  have after := mem_bandsFrom q.2
  let Y := (symbols q.1 after).toPacketTailCore
  have left := TailRequest.toPrefix (spec.symbol q.1 after L)
  have right := TailRequest.toPrefix (spec.symbol q.1 after R)
  have covers := derivSymbolRequest_rooted_heldItems T.atlas S (π := π) (q := q.1) kept.2
  apply Y.heldItems_of_rootPadding left right padded
  apply laws.covered (tailRequested_isPrefix left) (tailRequested_isPrefix right)
    (derivSymbolRequest_onlyMainUses T.atlas S p q.1 π) ⟨kept.1, covers⟩
  intro a joined reached
  have main := announced a joined (after.trans reached)
  have entries := derivSymbolRequest_keepsMainEntriesAt T.atlas S (p := p) (π := π) (L := L) (R := R)
    reached joined kept.2 main (main.ownedOfMainUses onlyMain)
  exact entries.tailRequested q.1 0

/-- A later symbol preparation uses fixed zero prefixes before its owning
band and the entered prefixes of the finite factor request thereafter. -/
theorem symbolDemandAt_ownedEntriesWithZeros
    (q : {q : Fin m // q ∈ bandsFrom p})
    (laws : (symbols q.1 (mem_bandsFrom q.2)).toPacketTailCore.HeldWithZeros)
    (padded : (symbols q.1 (mem_bandsFrom q.2)).toPacketTailCore.RootPaddingItems)
    (preserves : ∀ a ≤ q.1, (symbols q.1 (mem_bandsFrom q.2)).toPacketTailCore.PreservesRequestPrefixAtOrBeyond a 0)
    (kept : WordsItemsKept L R) (joined : j ∈ L.retainedJoins)
    (main : HeldMainEntryPrefixesAt j L R) (input : OwnedEntryPrefixesAt j L R) :
    OwnedEntryPrefixesAt j (withZeros C (symbolDemandAt T slot (fun q h => (symbols q h).toSymbol) L q))
      (symbolDemandAt T slot (fun q h => (symbols q h).toSymbol) R q) := by
  let S := symAtlas T.atlas (fun q h => (symbols q h).toSymbol)
  let spec := derivRequestSpec T.atlas S p π slot
  have after := mem_bandsFrom q.2
  let Y := (symbols q.1 after).toPacketTailCore
  have left := TailRequest.toPrefix (spec.symbol q.1 after L)
  have right := TailRequest.toPrefix (spec.symbol q.1 after R)
  by_cases reached : q.1 ≤ j
  · have covers := derivSymbolRequest_rooted_heldItems T.atlas S (π := π) (q := q.1) kept.2
    apply Y.ownedEntries_of_rootPadding left right padded
    exact laws.entriesAt (tailRequested_isPrefix left) (tailRequested_isPrefix right)
      (derivSymbolRequest_onlyMainUses T.atlas S p q.1 π) ⟨kept.1, covers⟩ joined
      ((derivSymbolRequest_keepsMainEntriesAt T.atlas S (p := p) (π := π)
        reached joined kept.2 main input).tailRequested q.1 0)
      (tailRequested_keepsOwnedEntryPrefixesAt q.1 0
        (derivSymbolRequest_keepsOwnedEntriesAt T.atlas S (p := p) (π := π) reached joined kept.2 main input))
  · have earlier := Nat.succ_le_of_lt (Fin.lt_def.mp (lt_of_not_ge reached))
    have before := earlier.trans_lt q.1.isLt
    let a : Fin m := ⟨j.val + 1, before⟩
    have bounded : a ≤ q.1 := Fin.le_iff_val_le_val.mpr earlier
    have agrees := preserves a bounded _ right (derivSymbolRequest_underZeroPrefix T.atlas S p π bounded R)
    exact agrees.ownedEntriesWithFixedZeros before

end Symbol

#print axioms derivTailDemand_heldItemsWithZeros
#print axioms derivTailDemand_ownedEntriesWithZeros
#print axioms symbolDemandAt_heldItemsWithZeros
#print axioms symbolDemandAt_ownedEntriesWithZeros

end Hilbert16.OwningSymbols
