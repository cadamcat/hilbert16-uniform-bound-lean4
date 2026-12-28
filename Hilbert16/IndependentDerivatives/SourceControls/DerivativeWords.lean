import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.TailDemandWords
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # Derivative words of a differentiated tail -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}

/-- A derivative tail adjoins the slot-extended base words and the words
of the owning symbols in its fixed list of bands. -/
theorem derivativeTailCoreOf_readsWords
    (T : PacketTailCore C D p π g) (slot : ComplexDerivativeSlot (n + k))
    (symbols : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    (root : ∀ sign, reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt p.isLt) π)
    (control : DerivativeProductControl T slot symbols)
    (base : TailDemandReadsWords T)
    (words : ∀ q h {R Q : PacketRequest m n k b} (r : TailRequest q R) (s : TailRequest q Q),
      R.derivatives ⊆ Q.derivatives →
        ((symbols q h).demand R r).derivatives ⊆ ((symbols q h).demand Q s).derivatives) :
    TailDemandReadsWords (derivativeTailCoreOf T slot symbols root control) := by
  intro R Q r q subset
  have tailWords : (derivTailDemand T slot symbols R r).derivatives ⊆
      (derivTailDemand T slot symbols Q q).derivatives := by
    unfold derivTailDemand
    apply base
    exact Finset.union_subset_union subset (Finset.image_subset_image subset)
  have symbolWords (i : {i : Fin m // i ∈ bandsFrom p}) :
      (symbolDemandAt T slot symbols R i).derivatives ⊆
        (symbolDemandAt T slot symbols Q i).derivatives := by
    unfold symbolDemandAt
    exact words i.val (mem_bandsFrom i.property) _ _ subset
  have allSymbols (bands : List {i : Fin m // i ∈ bandsFrom p}) :
      (bands.foldr (fun i acc => unionReq (symbolDemandAt T slot symbols R i) acc)
        (tailRequested p π R)).derivatives ⊆
      (bands.foldr (fun i acc => unionReq (symbolDemandAt T slot symbols Q i) acc)
        (tailRequested p π Q)).derivatives := by
    induction bands with
    | nil => exact subset
    | cons i rest ih => exact Finset.union_subset_union (symbolWords i) ih
  change (R.derivatives ∪ (derivTailDemand T slot symbols R r).derivatives) ∪
      (symbolDemands T slot symbols R).derivatives ⊆
    (Q.derivatives ∪ (derivTailDemand T slot symbols Q q).derivatives) ∪
      (symbolDemands T slot symbols Q).derivatives
  exact Finset.union_subset_union (Finset.union_subset_union subset tailWords) (allSymbols _)

end Hilbert16.OwningSymbols
