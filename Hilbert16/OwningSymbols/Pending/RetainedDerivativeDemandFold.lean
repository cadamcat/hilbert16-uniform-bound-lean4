import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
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
import Hilbert16.OwningSymbols.FiniteRequestHeld
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.Pending.ArithmeticHeldWithZeros
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.DerivRequests
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
/-! # Held preparations of the derivative coefficient fold

Source: 04-calculus.tex:101–127,245–268,280–304,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open private heldUnionWithZeros entriesUnionWithZeros from Hilbert16.OwningSymbols.Pending.ArithmeticHeldWithZeros
open private OwnedEntryPrefixesAt.monoEarlier tailRequested_keepsOwnedEntryPrefixesAt
  from Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p j : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
  (slot : ComplexDerivativeSlot (n + k)) (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
  {L R : PacketRequest m n k b} (hL : PrefixTailRequest p π L) (hR : PrefixTailRequest p π R)

/-- The selected derivative demand retains the held items of the prepared
tail and each prepared owning symbol, with the fixed zero supply shared. -/
theorem derivLeafDemand_heldItemsWithZeros (kept : WordsItemsKept L R)
    (tail : HeldItemsCovered (withZeros C (derivTailDemand T slot σ L hL)) (derivTailDemand T slot σ R hR))
    (symbols : ∀ q, HeldItemsCovered (withZeros C (symbolDemandAt T slot σ L q)) (symbolDemandAt T slot σ R q)) :
    HeldItemsCovered (withZeros C (derivLeafDemand T slot σ L hL)) (derivLeafDemand T slot σ R hR) := by
  classical
  let P := tailRequested p π L
  let Q := tailRequested p π R
  let spec := derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot
  let fold (W : PacketRequest m n k b) (qs : List {q : Fin m // q ∈ bandsFrom p}) :=
    qs.foldr (fun q acc => unionReq (symbolDemandAt T slot σ W q) acc) (tailRequested p π W)
  have base : HeldItemsCovered (withZeros C P) Q :=
    heldItemsCovered_refine_left (withZeros_refines C _) rfl (tailRequested_heldDemandsKept p π kept).2
  have sameTail : (derivTailDemand T slot σ L hL).retainedJoins = L.retainedJoins :=
    (T.demand_loose _ (spec.tail L hL)).retainedJoins
  have sameSymbol (q : {q : Fin m // q ∈ bandsFrom p}) :
      (symbolDemandAt T slot σ L q).retainedJoins = L.retainedJoins :=
    ((σ q.1 (mem_bandsFrom q.2)).demand_loose _ (spec.symbol q.1 (mem_bandsFrom q.2) L)).retainedJoins
  have folded (qs : List {q : Fin m // q ∈ bandsFrom p}) : (fold L qs).retainedJoins = L.retainedJoins ∧
      HeldItemsCovered (withZeros C (fold L qs)) (fold R qs) := by
    induction qs with
    | nil => exact ⟨rfl, base⟩
    | cons q qs ih =>
      have same := (sameSymbol q).trans ih.1.symm
      refine ⟨?_, heldUnionWithZeros same (symbols q) ih.2⟩
      change (symbolDemandAt T slot σ L q).retainedJoins ∪ (fold L qs).retainedJoins = L.retainedJoins
      rw [sameSymbol q, ih.1, Finset.union_self]
  have first : HeldItemsCovered (withZeros C (unionReq P (derivTailDemand T slot σ L hL)))
      (unionReq Q (derivTailDemand T slot σ R hR)) := heldUnionWithZeros sameTail.symm base tail
  obtain ⟨finalJoins, final⟩ := folded (bandsFrom p).attach.toList
  have joined : (unionReq P (derivTailDemand T slot σ L hL)).retainedJoins =
      (fold L (bandsFrom p).attach.toList).retainedJoins := by
    change L.retainedJoins ∪ (derivTailDemand T slot σ L hL).retainedJoins = _
    rw [sameTail, finalJoins, Finset.union_self]
  have combined := heldUnionWithZeros joined first final
  exact ⟨combined.labels, combined.uses, combined.normalizations, combined.transitions, combined.earlierTransitions⟩

/-- The exact derivative room cut retains the entering prefixes supplied
by the original request, the prepared tail and every prepared symbol. -/
theorem derivLeafDemand_ownedEntriesWithZeros (input : OwnedEntryPrefixesAt j L R)
    (tail : OwnedEntryPrefixesAt j (withZeros C (derivTailDemand T slot σ L hL)) (derivTailDemand T slot σ R hR))
    (symbols : ∀ q, OwnedEntryPrefixesAt j (withZeros C (symbolDemandAt T slot σ L q)) (symbolDemandAt T slot σ R q)) :
    OwnedEntryPrefixesAt j (withZeros C (derivLeafDemand T slot σ L hL)) (derivLeafDemand T slot σ R hR) := by
  let fold (W : PacketRequest m n k b) (qs : List {q : Fin m // q ∈ bandsFrom p}) :=
    qs.foldr (fun q acc => unionReq (symbolDemandAt T slot σ W q) acc) (tailRequested p π W)
  have base := OwnedEntryPrefixesAt.monoEarlier (tailRequested_keepsOwnedEntryPrefixesAt p π input)
    (withZeros_refines C _)
  have folded (qs : List {q : Fin m // q ∈ bandsFrom p}) :
      OwnedEntryPrefixesAt j (withZeros C (fold L qs)) (fold R qs) := by
    induction qs with
    | nil => exact base
    | cons q qs ih => exact entriesUnionWithZeros (symbols q) ih
  have combined := entriesUnionWithZeros (entriesUnionWithZeros base tail) (folded (bandsFrom p).attach.toList)
  exact ⟨combined.1, combined.2.1, combined.2.2⟩

#print axioms derivLeafDemand_heldItemsWithZeros
#print axioms derivLeafDemand_ownedEntriesWithZeros

end Hilbert16.OwningSymbols
