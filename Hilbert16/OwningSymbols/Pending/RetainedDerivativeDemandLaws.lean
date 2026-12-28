import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.Pending.BackgroundRequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Pending.BandTerminalOrigins
import Hilbert16.OwningSymbols.Pending.DerivAtlas
import Hilbert16.OwningSymbols.Pending.DerivRequests
import Hilbert16.OwningSymbols.Pending.PreparedPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.PreparedRootPaddingTransfer
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.RetainedDerivativeDemandFold
import Hilbert16.OwningSymbols.Pending.RetainedDerivativeDemandOrigins
import Hilbert16.OwningSymbols.Pending.RetainedDerivativeInputPrefixes
import Hilbert16.OwningSymbols.Pending.RetainedDerivativePreparedOperands
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
/-! # Held laws of the finite derivative demand

Source: 04-calculus.tex:101–127,245–268,280–304,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p j : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
  (slot : ComplexDerivativeSlot (n + k)) (symbols : ∀ q : Fin m, p ≤ q → SymbolTail C D q slot)

/-- A tail with the selected finite derivative demand has the held laws
of the prepared tail and owning symbols that it uses. -/
theorem PacketTailCore.heldWithZeros_of_derivLeafDemand {f : Bool → LiftedFunction Tag (n + k)}
    (Y : PacketTailCore C D p π f)
    (demand : ∀ R (hR : PrefixTailRequest p π R),
      Y.demand R hR = derivLeafDemand T slot (fun q h => (symbols q h).toSymbol) R hR)
    (tail : T.HeldWithZeros)
    (held : ∀ q h, (symbols q h).toPacketTailCore.HeldWithZeros)
    (padded : ∀ q h, (symbols q h).toPacketTailCore.RootPaddingItems)
    (preserves : ∀ q h a, a ≤ q → (symbols q h).toPacketTailCore.PreservesRequestPrefixAtOrBeyond a 0)
    (zero : ∀ q (h : p ≤ q) sign (i : Fin m), i < q → ∀ x : Space i.val,
      (symbols q h).atlas.tree.children sign i x ⊆ ({0} : Set ℝ)) : Y.HeldWithZeros := by
  let S := fun q h => (symbols q h).toSymbol
  have rawZero (q : Fin m) (h : p ≤ q) (sign : Bool) (i : Fin m) (earlier : i < q) (x : Space i.val) :
      (symAtlas T.atlas S q).tree.children sign i x ⊆ ({0} : Set ℝ) := by
    rw [symAtlas, dite_eq_left h]
    change (symbols q h).atlas.tree.children sign i x ⊆ _
    exact zero q h sign i earlier x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L R hL hR onlyMain kept announced
    rw [demand L hL, demand R hR]
    exact derivLeafDemand_heldItemsWithZeros T slot S hL hR kept
      (derivTailDemand_heldItemsWithZeros T slot S rawZero hL hR tail onlyMain kept announced)
      (fun q => symbolDemandAt_heldItemsWithZeros T slot symbols q
        (held q.1 (mem_bandsFrom q.2)) (padded q.1 (mem_bandsFrom q.2)) onlyMain kept announced)
  · intro L R hL hR onlyMain kept _ j joined main input
    rw [demand L hL, demand R hR]
    exact derivLeafDemand_ownedEntriesWithZeros T slot S hL hR input
      (derivTailDemand_ownedEntriesWithZeros T slot S rawZero hL hR tail onlyMain kept joined main input)
      (fun q => symbolDemandAt_ownedEntriesWithZeros T slot symbols q
        (held q.1 (mem_bandsFrom q.2)) (padded q.1 (mem_bandsFrom q.2)) (preserves q.1 (mem_bandsFrom q.2))
        kept joined main input)
  · intro R hR
    rw [demand R hR]
    exact (derivLeafDemand_itemOrigins T slot symbols tail held R hR).1
  · intro R hR
    rw [demand R hR]
    exact (derivLeafDemand_itemOrigins T slot symbols tail held R hR).2.1
  · intro R hR
    rw [demand R hR]
    exact (derivLeafDemand_itemOrigins T slot symbols tail held R hR).2.2

/-- The selected derivative request keeps the common prefix supplied by
its actual finite tail and owning-symbol demands. -/
theorem derivLeafDemand_preservesZeroAtOrBeyond (root : UnderPrefix j 0 (⟨p.castSucc, π⟩ : PacketLabel m))
    (earlier : j ≤ p) (tailPrefix : T.PreservesRequestPrefixAtOrBeyond j 0)
    (symbolsPrefix : ∀ q h, (symbols q h).toPacketTailCore.PreservesRequestPrefixAtOrBeyond j 0)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (input : RequestUnderPrefix j 0 R) :
    RequestUnderPrefixAtOrBeyond j 0 (derivLeafDemand T slot (fun q h => (symbols q h).toSymbol) R hR) := by
  let S := fun q h => (symbols q h).toSymbol
  let V := symAtlas T.atlas S
  let spec := derivRequestSpec T.atlas V p π slot
  have base := (tailRequested_underPrefix input root).atOrBeyond
  have tail : RequestUnderPrefixAtOrBeyond j 0 (derivTailDemand T slot S R hR) :=
    tailPrefix (derivTailRequest T.atlas V p π slot R) (spec.tail R hR)
      (derivTailRequest_underPrefix T.atlas V slot hR input root)
  have symbol (q : {q : Fin m // q ∈ bandsFrom p}) :
      RequestUnderPrefixAtOrBeyond j 0 (symbolDemandAt T slot S R q) :=
    symbolsPrefix q.1 (mem_bandsFrom q.2) (derivSymbolRequest T.atlas V p π q.1 R)
      (TailRequest.toPrefix (spec.symbol q.1 (mem_bandsFrom q.2) R))
      (derivSymbolRequest_underZeroPrefix T.atlas V p π (earlier.trans (mem_bandsFrom q.2)) R)
  have fold (qs : List {q : Fin m // q ∈ bandsFrom p}) :
      RequestUnderPrefixAtOrBeyond j 0 (qs.foldr (fun q acc => unionReq (symbolDemandAt T slot S R q) acc)
        (tailRequested p π R)) := by
    induction qs with
    | nil => exact base
    | cons q qs ih => exact (symbol q).unionReq ih
  have combined : RequestUnderPrefixAtOrBeyond j 0 (derivDemand T slot S R hR) :=
    (base.unionReq tail).unionReq (fold (bandsFrom p).attach.toList)
  exact ⟨combined.labels, combined.uses, combined.transitions⟩

#print axioms PacketTailCore.heldWithZeros_of_derivLeafDemand
#print axioms derivLeafDemand_preservesZeroAtOrBeyond

end Hilbert16.OwningSymbols
