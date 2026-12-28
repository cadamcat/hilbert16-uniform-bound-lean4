import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeItems
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.IndependentDerivatives.Pending.FringeTail
import Hilbert16.IndependentDerivatives.Pending.PacketTail
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.LeafRoomDemand
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # The requests of a derivative read the items of the request, whatever its room

The requests which the derivative of a scalar forms from a request, the request of its tail, the requests of its symbols, the
cut of the room into the terminal coefficient domains and the union with the demands, have the same items of a list for requests
with the same items of a list: they read the labels, the uses and the transitions of the request, and its room only for their
own room. So the preparation by a root tail keeps the items of a list, the named ordinary domains among them, when the tail
does, whatever the rooms and the numerical controls of the two requests.
Source: `03-separation.tex:91–112,1107–1116`; `04-calculus.tex:34–77,95–127,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Basic

variable {R R' X X' Y Y' : PacketRequest m n k b}

theorem unionReq_listItems (hX : X.SameListItems X') (hY : Y.SameListItems Y') :
    (unionReq X Y).SameListItems (unionReq X' Y') :=
  ⟨congrArg₂ (· ∪ ·) hX.labels hY.labels, congrArg₂ (· ∪ ·) hX.retainedJoins hY.retainedJoins,
    congrArg₂ (· ++ ·) hX.domainUses hY.domainUses, congrArg₂ (· ++ ·) hX.transitions hY.transitions,
    congrArg₂ (· ∪ ·) hX.normalizations hY.normalizations,
    congrArg₂ (· ++ ·) hX.ordinaryDomainRequirements hY.ordinaryDomainRequirements⟩

theorem guardedPart_listItems (h : R.SameListItems R') :
    (Hilbert16.IndependentDerivatives.guardedPart R).SameListItems (Hilbert16.IndependentDerivatives.guardedPart R') :=
  ⟨congrArg (· ∪ _) h.labels, h.retainedJoins, congrArg (List.filter _) h.domainUses, h.transitions, h.normalizations,
    h.ordinaryDomainRequirements⟩

theorem tailRequested_listItems (p : Fin m) (π : Space p.val) (h : R.SameListItems R') :
    (tailRequested p π R).SameListItems (tailRequested p π R') :=
  ⟨congrArg (· ∪ _) h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations, h.ordinaryDomainRequirements⟩

/-- A change of the room keeps the items of a list. -/
theorem withRoom_listItems (h : R.SameListItems R') (room room' : OrdinaryRoom n b) :
    (R.withRoom room).SameListItems (R'.withRoom room') :=
  ⟨h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations, h.ordinaryDomainRequirements⟩

theorem leafRoomRequestSelected_listItems (Vs : List (PacketAtlas Tag F n b)) (labels labels' : Finset (Bool × PacketLabel m))
    (h : R.SameListItems R') :
    (leafRoomRequestSelected Vs labels R).SameListItems (leafRoomRequestSelected Vs labels' R') :=
  withRoom_listItems h _ _

theorem foldr_unionReq_listItems {ι : Type*} (l : List ι) {f f' : ι → PacketRequest m n k b}
    (hf : ∀ i, (f i).SameListItems (f' i)) (hX : X.SameListItems X') :
    (l.foldr (fun i acc => unionReq (f i) acc) X).SameListItems (l.foldr (fun i acc => unionReq (f' i) acc) X') := by
  induction l with
  | nil => exact hX
  | cons i l ih => exact unionReq_listItems (hf i) ih

theorem foldl_unionReq_listItems {ι : Type*} (l : List ι) {f f' : ι → PacketRequest m n k b}
    (hf : ∀ a, (f a).SameListItems (f' a)) : ∀ {X X' : PacketRequest m n k b}, X.SameListItems X' →
      ((l.map f).foldl unionReq X).SameListItems ((l.map f').foldl unionReq X') := by
  induction l with
  | nil => exact fun hX => hX
  | cons a l ih => exact fun hX => ih (unionReq_listItems hX (hf a))

end Basic

section Derivative

variable (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
  (slot : ComplexDerivativeSlot (n + k)) {R R' : PacketRequest m n k b}

theorem derivTailRequest_listItems (h : R.SameListItems R') :
    (derivTailRequest V S p π slot R).SameListItems (derivTailRequest V S p π slot R') := by
  refine ⟨?_, h.retainedJoins, ?_, ?_, h.normalizations, h.ordinaryDomainRequirements⟩ <;>
    simp only [derivTailRequest, derivChildLabels, derivChildUses, h.labels, h.domainUses, h.transitions]

theorem derivSymbolRequest_listItems (q : Fin m) (h : R.SameListItems R') :
    (derivSymbolRequest V S p π q R).SameListItems (derivSymbolRequest V S p π q R') := by
  refine ⟨?_, h.retainedJoins, ?_, ?_, h.normalizations, h.ordinaryDomainRequirements⟩ <;>
    simp only [derivSymbolRequest, h.labels, h.domainUses, h.transitions]

end Derivative

section Tails

/-- The demand of a tail reads the items of a list of its request, whatever its room. -/
def TailListItemsRead {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
    {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g) : Prop :=
  ∀ (R R' : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (hR' : PrefixTailRequest p π R'), R.SameListItems R' →
    (T.demand R hR).SameListItems (T.demand R' hR')

/-- The demand of an owning symbol reads the items of a list of its request, whatever its room. -/
def SymbolListItemsRead {C : PacketCore Tag F n b} {i : Fin m} {slot : ComplexDerivativeSlot (n + k)}
    (s : OwningDerivativeSymbol C i slot) : Prop :=
  ∀ (R R' : PacketRequest m n k b) (hR : TailRequest i R) (hR' : TailRequest i R'), R.SameListItems R' →
    (s.demand R hR).SameListItems (s.demand R' hR')

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
  (T : PacketTailCore C D p π g) (slot : ComplexDerivativeSlot (n + k)) (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
  {R R' : PacketRequest m n k b}

theorem symbolDemands_listItems (hσ : ∀ q h, SymbolListItemsRead (σ q h)) (h : R.SameListItems R') :
    (symbolDemands T slot σ R).SameListItems (symbolDemands T slot σ R') := by
  unfold symbolDemands
  exact foldr_unionReq_listItems (f := symbolDemandAt T slot σ R) (f' := symbolDemandAt T slot σ R') _
    (fun q => hσ q.1 (mem_bandsFrom q.2) _ _ _ _ (derivSymbolRequest_listItems T.atlas (symAtlas T.atlas σ) p π q.1 h))
    (tailRequested_listItems p π h)

theorem derivLeafDemand_listItems (hT : TailListItemsRead T) (hσ : ∀ q h, SymbolListItemsRead (σ q h))
    (hR : PrefixTailRequest p π R) (hR' : PrefixTailRequest p π R') (h : R.SameListItems R') :
    (derivLeafDemand T slot σ R hR).SameListItems (derivLeafDemand T slot σ R' hR') :=
  leafRoomRequestSelected_listItems _ _ _
    (unionReq_listItems (unionReq_listItems (tailRequested_listItems p π h)
      (hT _ _ _ _ (derivTailRequest_listItems T.atlas (symAtlas T.atlas σ) p π slot h)))
      (symbolDemands_listItems T slot σ hσ h))

/-- The derivative tail reads the items of a list of its requests, whatever their rooms, when the tail and the symbols do. -/
theorem derivativeTailCoreOf_listItemsRead (hroot : ∀ sign, reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt p.isLt) π)
    (control : DerivativeProductControl T slot σ) (hT : TailListItemsRead T) (hσ : ∀ q h, SymbolListItemsRead (σ q h)) :
    TailListItemsRead (derivativeTailCoreOf T slot σ hroot control) :=
  fun _ _ hR hR' h => derivLeafDemand_listItems T slot σ hT hσ hR hR' h

end Tails

section Root

variable {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)}
  {R R' : PacketRequest m n k b}

theorem packetTailCoreOfBase_listItemsRead : TailListItemsRead (packetTailCoreOfBase C D hm) :=
  fun _ _ _ _ h => tailRequested_listItems _ _ h

theorem fringeTailCoreOf_listItemsRead {T' : PacketTailCore C D ⟨0, hm⟩ 0 g} (hT : TailListItemsRead T') :
    TailListItemsRead (fringeTailCoreOf hm T') := by
  intro R R' hR hR' h
  refine hT _ _ _ _ ?_
  exact ⟨congrArg₂ (fun (L : Finset (Bool × PacketLabel m)) (t : List (TransitionRequest m)) =>
      L ∪ (t.flatMap (transitionLabels T'.atlas)).toFinset) h.labels h.transitions, h.retainedJoins,
    congrArg₂ (fun (U : List (PacketDomainUse m)) (t : List (TransitionRequest m)) => U ++ t.flatMap (transitionChildUses T'.atlas))
      h.domainUses h.transitions, h.transitions, h.normalizations, h.ordinaryDomainRequirements⟩

/-- The preparation by a root tail keeps the items of a list of the request, whatever its room, when the tail does. -/
theorem rootPrepare_listItems {T : PacketTailCore C D ⟨0, hm⟩ 0 g} (hT : TailListItemsRead T) (h : R.SameListItems R') :
    (rootPrepare hm T R).SameListItems (rootPrepare hm T R') :=
  unionReq_listItems h (hT _ _ _ _ (guardedPart_listItems h))

end Root

#print axioms unionReq_listItems
#print axioms leafRoomRequestSelected_listItems
#print axioms derivTailRequest_listItems
#print axioms derivSymbolRequest_listItems
#print axioms derivativeTailCoreOf_listItemsRead
#print axioms fringeTailCoreOf_listItemsRead
#print axioms rootPrepare_listItems

end Hilbert16.CleanRoom.JointGrowth
