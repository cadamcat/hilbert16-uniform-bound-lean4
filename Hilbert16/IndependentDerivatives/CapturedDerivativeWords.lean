import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.Pending.DerivativeCore
import Hilbert16.IndependentDerivatives.Pending.FringeTail
import Hilbert16.IndependentDerivatives.Pending.PacketTail
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # The words in a captured derivative demand -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

local notation "Req" => PacketRequest m n k b

/-- A root derivative combines the slot-extended base words with the finite
union of the selected owning symbols' word sets. -/
theorem derivLeafDemand_words_mono {D : PacketData C} (hm : 0 < m)
    (slot : ComplexDerivativeSlot (n + k)) (S : OwningDerivativeSymbols C)
    (symbols : ∀ (i : Fin m) {R Q : Req} (hR : TailRequest i R) (hQ : TailRequest i Q),
      R.derivatives ⊆ Q.derivatives →
        ((S i slot).demand R hR).derivatives ⊆ ((S i slot).demand Q hQ).derivatives)
    {R Q : Req} (hR : PrefixTailRequest ⟨0, hm⟩ 0 R) (hQ : PrefixTailRequest ⟨0, hm⟩ 0 Q)
    (subset : R.derivatives ⊆ Q.derivatives) :
    let T := packetTailCoreOfBase C D hm
    let σ := fun q (_ : (⟨0, hm⟩ : Fin m) ≤ q) => S q slot
    (derivLeafDemand T slot σ R hR).derivatives ⊆ (derivLeafDemand T slot σ Q hQ).derivatives := by
  intro T σ
  have tailWords : (derivTailDemand T slot σ R hR).derivatives ⊆
      (derivTailDemand T slot σ Q hQ).derivatives := by
    change slotWords slot R.derivatives ⊆ slotWords slot Q.derivatives
    exact Finset.union_subset_union subset (Finset.image_subset_image subset)
  have allSymbols (l : List {q : Fin m // q ∈ bandsFrom ⟨0, hm⟩}) :
      (l.foldr (fun q acc => unionReq (symbolDemandAt T slot σ R q) acc)
        (tailRequested ⟨0, hm⟩ 0 R)).derivatives ⊆
      (l.foldr (fun q acc => unionReq (symbolDemandAt T slot σ Q q) acc)
        (tailRequested ⟨0, hm⟩ 0 Q)).derivatives := by
    induction l with
    | nil => exact subset
    | cons q qs ih =>
      have symbolWords : (symbolDemandAt T slot σ R q).derivatives ⊆
          (symbolDemandAt T slot σ Q q).derivatives := by
        unfold symbolDemandAt
        exact symbols q.val _ _ subset
      exact Finset.union_subset_union symbolWords ih
  change (R.derivatives ∪ (derivTailDemand T slot σ R hR).derivatives) ∪
      (symbolDemands T slot σ R).derivatives ⊆
    (Q.derivatives ∪ (derivTailDemand T slot σ Q hQ).derivatives) ∪
      (symbolDemands T slot σ Q).derivatives
  exact Finset.union_subset_union (Finset.union_subset_union subset tailWords) (allSymbols _)

/-- With the owning-symbol receipts, the actual captured derivative map's
words read only the outer word set, through guarded and fringe demands. -/
theorem DerivativeSourceCaptured.prepare_words_mono {D : PacketData C} {S : OwningDerivativeSymbols C}
    {slot : ComplexDerivativeSlot (n + k)} {K : DerivativeConstruction C S slot}
    (captured : DerivativeSourceCaptured D K)
    (symbols : ∀ (i : Fin m) {R Q : Req} (hR : TailRequest i R) (hQ : TailRequest i Q),
      R.derivatives ⊆ Q.derivatives →
        ((S i slot).demand R hR).derivatives ⊆ ((S i slot).demand Q hQ).derivatives) :
    ∀ ⦃R Q : Req⦄, R.derivatives ⊆ Q.derivatives →
      (K.evaluationMap.prepare R).derivatives ⊆ (K.evaluationMap.prepare Q).derivatives := by
  obtain ⟨hm, root, control, _, prepared⟩ := captured.kept
  rw [prepared]
  intro R Q subset
  exact Finset.union_subset_union subset (derivLeafDemand_words_mono hm slot S symbols _ _ subset)

#print axioms DerivativeSourceCaptured.prepare_words_mono

end Hilbert16.IndependentDerivatives
