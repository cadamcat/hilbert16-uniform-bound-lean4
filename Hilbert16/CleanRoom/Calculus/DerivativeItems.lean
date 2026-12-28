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
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.IndependentDerivatives.Pending.FringeTail
import Hilbert16.IndependentDerivatives.Pending.PacketTail
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.RootRequest
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.LeafRoomDemand
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # The requests of a derivative read only the items of the request

The requests which the derivative of a scalar forms from a request, the request of its tail, the requests of its symbols, the
cut of the room into the terminal coefficient domains and the union with the demands, have the same items for requests with the
same items, and agree before the ceiling for requests which agree before the ceiling: they read the labels, the uses, the
transitions and the room of the request, and its words and orders only for their own words and orders.
Source: `03-separation.tex:91–112,1107–1116`; `04-calculus.tex:34–77,95–127,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Basic

variable {R R' X X' Y Y' : PacketRequest m n k b}

theorem unionReq_sameItems (hX : X.SameItems X') (hY : Y.SameItems Y') : (unionReq X Y).SameItems (unionReq X' Y') :=
  ⟨congrArg₂ (· ∪ ·) hX.labels hY.labels, congrArg₂ (· ∪ ·) hX.retainedJoins hY.retainedJoins,
    congrArg₂ (· ++ ·) hX.domainUses hY.domainUses, congrArg₂ (· ++ ·) hX.transitions hY.transitions,
    congrArg₂ (· ∪ ·) hX.normalizations hY.normalizations, congrArg₂ roomInter hX.ordinary hY.ordinary,
    congrArg₂ (· ++ ·) hX.ordinaryDomainRequirements hY.ordinaryDomainRequirements⟩

theorem unionReq_sameBeforeCeiling (hX : X.SameBeforeCeiling X') (hY : Y.SameBeforeCeiling Y') :
    (unionReq X Y).SameBeforeCeiling (unionReq X' Y') :=
  ⟨congrArg₂ (· ∪ ·) hX.labels hY.labels, congrArg₂ (· ∪ ·) hX.retainedJoins hY.retainedJoins,
    congrArg₂ (· ++ ·) hX.domainUses hY.domainUses, congrArg₂ (· ∪ ·) hX.derivatives hY.derivatives,
    congrArg₂ (· ++ ·) hX.transitions hY.transitions, congrArg₂ (· ∪ ·) hX.normalizations hY.normalizations,
    congrArg₂ max hX.jetOrder hY.jetOrder, congrArg₂ max hX.taylorOrder hY.taylorOrder, hX.angularBufferPowers,
    congrArg₂ min hX.safeIntervalLength hY.safeIntervalLength, congrArg₂ max hX.collarWindowConstant hY.collarWindowConstant,
    congrArg₂ roomInter hX.ordinary hY.ordinary, congrArg₂ (· ++ ·) hX.ordinaryDomainRequirements hY.ordinaryDomainRequirements⟩

theorem guardedPart_sameItems (h : R.SameItems R') : (Hilbert16.IndependentDerivatives.guardedPart R).SameItems (Hilbert16.IndependentDerivatives.guardedPart R') :=
  ⟨congrArg (· ∪ _) h.labels, h.retainedJoins, congrArg (List.filter _) h.domainUses, h.transitions, h.normalizations, h.ordinary,
    h.ordinaryDomainRequirements⟩

theorem guardedPart_sameBeforeCeiling (h : R.SameBeforeCeiling R') : (Hilbert16.IndependentDerivatives.guardedPart R).SameBeforeCeiling
      (Hilbert16.IndependentDerivatives.guardedPart R') :=
  ⟨congrArg (· ∪ _) h.labels, h.retainedJoins, congrArg (List.filter _) h.domainUses, h.derivatives, h.transitions, h.normalizations, h.jetOrder,
    h.taylorOrder, h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant, h.ordinary, h.ordinaryDomainRequirements⟩

theorem tailRequested_sameItems (p : Fin m) (π : Space p.val) (h : R.SameItems R') :
    (tailRequested p π R).SameItems (tailRequested p π R') :=
  ⟨congrArg (· ∪ _) h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations, h.ordinary,
    h.ordinaryDomainRequirements⟩

theorem tailRequested_sameBeforeCeiling (p : Fin m) (π : Space p.val) (h : R.SameBeforeCeiling R') :
    (tailRequested p π R).SameBeforeCeiling (tailRequested p π R') :=
  ⟨congrArg (· ∪ _) h.labels, h.retainedJoins, h.domainUses, h.derivatives, h.transitions, h.normalizations, h.jetOrder,
    h.taylorOrder, h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant, h.ordinary, h.ordinaryDomainRequirements⟩

theorem ordinaryRoomCut_congr {O O' : OrdinaryRoom n b} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (hO : O = O') (e : ρ = ρ') :
    OrdinaryRoom.cut O ρ hρ = OrdinaryRoom.cut O' ρ' hρ' := by
  subst hO e
  rfl

theorem requestRadius_congr (V : PacketAtlas Tag F n b) (h : R'.labels = R.labels) : requestRadius V R' = requestRadius V R := by
  unfold requestRadius
  rw [h]

theorem leafRoomRequest_sameItems (V : PacketAtlas Tag F n b) (h : R.SameItems R') :
    (leafRoomRequest V R).SameItems (leafRoomRequest V R') :=
  ⟨h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations,
    ordinaryRoomCut_congr (requestRadius_pos V R') (requestRadius_pos V R) h.ordinary (requestRadius_congr V h.labels), h.ordinaryDomainRequirements⟩

theorem leafRoomRequest_sameBeforeCeiling (V : PacketAtlas Tag F n b) (h : R.SameBeforeCeiling R') :
    (leafRoomRequest V R).SameBeforeCeiling (leafRoomRequest V R') :=
  ⟨h.labels, h.retainedJoins, h.domainUses, h.derivatives, h.transitions, h.normalizations, h.jetOrder, h.taylorOrder,
    h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant,
    ordinaryRoomCut_congr (requestRadius_pos V R') (requestRadius_pos V R) h.ordinary (requestRadius_congr V h.labels), h.ordinaryDomainRequirements⟩

theorem leafRoomRequestAll_sameItems (Vs : List (PacketAtlas Tag F n b)) (h : R.SameItems R') :
    (leafRoomRequestAll Vs R).SameItems (leafRoomRequestAll Vs R') := by
  induction Vs with
  | nil => exact h
  | cons V Vs ih => exact leafRoomRequest_sameItems V ih

theorem leafRoomRequestAll_sameBeforeCeiling (Vs : List (PacketAtlas Tag F n b)) (h : R.SameBeforeCeiling R') :
    (leafRoomRequestAll Vs R).SameBeforeCeiling (leafRoomRequestAll Vs R') := by
  induction Vs with
  | nil => exact h
  | cons V Vs ih => exact leafRoomRequest_sameBeforeCeiling V ih

theorem leafRoomRequestSelected_sameItems (Vs : List (PacketAtlas Tag F n b)) {labels labels' : Finset (Bool × PacketLabel m)}
    (e : labels' = labels) (h : R.SameItems R') :
    (leafRoomRequestSelected Vs labels R).SameItems (leafRoomRequestSelected Vs labels' R') := by
  have cut := leafRoomRequestAll_sameItems Vs (R := { R with labels := labels }) (R' := { R' with labels := labels' })
    ⟨e, h.retainedJoins, h.domainUses, h.transitions, h.normalizations, h.ordinary, h.ordinaryDomainRequirements⟩
  exact ⟨h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations, cut.ordinary, h.ordinaryDomainRequirements⟩

theorem leafRoomRequestSelected_sameBeforeCeiling (Vs : List (PacketAtlas Tag F n b))
    {labels labels' : Finset (Bool × PacketLabel m)} (e : labels' = labels) (h : R.SameBeforeCeiling R') :
    (leafRoomRequestSelected Vs labels R).SameBeforeCeiling (leafRoomRequestSelected Vs labels' R') := by
  have cut := leafRoomRequestAll_sameBeforeCeiling Vs (R := { R with labels := labels }) (R' := { R' with labels := labels' })
    ⟨e, h.retainedJoins, h.domainUses, h.derivatives, h.transitions, h.normalizations, h.jetOrder, h.taylorOrder,
      h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant, h.ordinary, h.ordinaryDomainRequirements⟩
  exact ⟨h.labels, h.retainedJoins, h.domainUses, h.derivatives, h.transitions, h.normalizations, h.jetOrder, h.taylorOrder,
    h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant, cut.ordinary, h.ordinaryDomainRequirements⟩

end Basic

section Derivative

variable (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
  (slot : ComplexDerivativeSlot (n + k)) {R R' : PacketRequest m n k b}

theorem derivTailRequest_sameItems (h : R.SameItems R') :
    (derivTailRequest V S p π slot R).SameItems (derivTailRequest V S p π slot R') := by
  refine ⟨?_, h.retainedJoins, ?_, ?_, h.normalizations, h.ordinary, h.ordinaryDomainRequirements⟩ <;>
    simp only [derivTailRequest, derivChildLabels, derivChildUses, h.labels, h.domainUses, h.transitions]

theorem derivTailRequest_sameBeforeCeiling (h : R.SameBeforeCeiling R') :
    (derivTailRequest V S p π slot R).SameBeforeCeiling (derivTailRequest V S p π slot R') := by
  refine ⟨?_, h.retainedJoins, ?_, ?_, ?_, h.normalizations, h.jetOrder, h.taylorOrder, h.angularBufferPowers,
    h.safeIntervalLength, h.collarWindowConstant, h.ordinary, h.ordinaryDomainRequirements⟩ <;>
    simp only [derivTailRequest, derivChildLabels, derivChildUses, h.labels, h.domainUses, h.transitions, h.derivatives]

theorem derivSymbolRequest_sameItems (q : Fin m) (h : R.SameItems R') :
    (derivSymbolRequest V S p π q R).SameItems (derivSymbolRequest V S p π q R') := by
  refine ⟨?_, h.retainedJoins, ?_, ?_, h.normalizations, h.ordinary, h.ordinaryDomainRequirements⟩ <;>
    simp only [derivSymbolRequest, h.labels, h.domainUses, h.transitions]

theorem derivSymbolRequest_sameBeforeCeiling (q : Fin m) (h : R.SameBeforeCeiling R') :
    (derivSymbolRequest V S p π q R).SameBeforeCeiling (derivSymbolRequest V S p π q R') := by
  refine ⟨?_, h.retainedJoins, ?_, h.derivatives, ?_, h.normalizations, h.jetOrder, h.taylorOrder, h.angularBufferPowers,
    h.safeIntervalLength, h.collarWindowConstant, h.ordinary, h.ordinaryDomainRequirements⟩ <;>
    simp only [derivSymbolRequest, h.labels, h.domainUses, h.transitions]

end Derivative

section Tails

/-- The demand of a tail reads only the items of its request. -/
def TailItemsRead {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π g) : Prop :=
  ∀ (R R' : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (hR' : PrefixTailRequest p π R'), R.SameItems R' →
    (T.demand R hR).SameItems (T.demand R' hR')

/-- The demand of a tail agrees before the ceiling for requests which agree before the ceiling. -/
def TailCeilingRead {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
    {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g) : Prop :=
  ∀ (R R' : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (hR' : PrefixTailRequest p π R'), R.SameBeforeCeiling R' →
    (T.demand R hR).SameBeforeCeiling (T.demand R' hR')

/-- The demand of an owning symbol reads only the items of its request. -/
def SymbolItemsRead {C : PacketCore Tag F n b} {i : Fin m} {slot : ComplexDerivativeSlot (n + k)}
    (s : OwningDerivativeSymbol C i slot) : Prop :=
  ∀ (R R' : PacketRequest m n k b) (hR : TailRequest i R) (hR' : TailRequest i R'), R.SameItems R' →
    (s.demand R hR).SameItems (s.demand R' hR')

/-- The demand of an owning symbol agrees before the ceiling for requests which agree before the ceiling. -/
def SymbolCeilingRead {C : PacketCore Tag F n b} {i : Fin m} {slot : ComplexDerivativeSlot (n + k)}
    (s : OwningDerivativeSymbol C i slot) : Prop :=
  ∀ (R R' : PacketRequest m n k b) (hR : TailRequest i R) (hR' : TailRequest i R'), R.SameBeforeCeiling R' →
    (s.demand R hR).SameBeforeCeiling (s.demand R' hR')

/-- Two requests have the same items exactly when they agree on their items. -/
theorem sameItems_iff_agreeOnItems {R R' : PacketRequest m n k b} : R.SameItems R' ↔ R.AgreeOnItems R' :=
  ⟨fun h => ⟨h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations, h.ordinary, h.ordinaryDomainRequirements⟩,
    fun h => ⟨h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations, h.ordinary, h.ordinaryDomainRequirements⟩⟩

/-- A tail whose demand reads only items reads only the items of its request. -/
theorem tailItemsRead_of_readsItems {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
    {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g} (h : T.ReadsItems) : TailItemsRead T :=
  fun R R' hR hR' e => sameItems_iff_agreeOnItems.mpr (h R R' hR hR' (sameItems_iff_agreeOnItems.mp e))

/-- A tail whose demand reads only the data before the ceiling agrees before the ceiling. -/
theorem tailCeilingRead_of_readsBeforeCeiling {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
    {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g} (h : T.ReadsBeforeCeiling) : TailCeilingRead T :=
  h

theorem foldr_unionReq_sameItems {ι : Type*} (l : List ι) {f f' : ι → PacketRequest m n k b} (hf : ∀ i, (f i).SameItems (f' i))
    {X X' : PacketRequest m n k b} (hX : X.SameItems X') :
    (l.foldr (fun i acc => unionReq (f i) acc) X).SameItems (l.foldr (fun i acc => unionReq (f' i) acc) X') := by
  induction l with
  | nil => exact hX
  | cons i l ih => exact unionReq_sameItems (hf i) ih

theorem foldr_unionReq_sameBeforeCeiling {ι : Type*} (l : List ι) {f f' : ι → PacketRequest m n k b}
    (hf : ∀ i, (f i).SameBeforeCeiling (f' i)) {X X' : PacketRequest m n k b} (hX : X.SameBeforeCeiling X') :
    (l.foldr (fun i acc => unionReq (f i) acc) X).SameBeforeCeiling (l.foldr (fun i acc => unionReq (f' i) acc) X') := by
  induction l with
  | nil => exact hX
  | cons i l ih => exact unionReq_sameBeforeCeiling (hf i) ih

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
  (T : PacketTailCore C D p π g) (slot : ComplexDerivativeSlot (n + k)) (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
  {R R' : PacketRequest m n k b}

theorem derivCutLabels_congr (h : R.SameItems R') : derivCutLabels T slot σ R' = derivCutLabels T slot σ R := by
  simp only [derivCutLabels, derivTailCoefficientKeys, derivSymbolCoefficientKeys,
    derivTailRequest, derivSymbolRequest, derivChildLabels, derivChildUses, h.labels, h.transitions]

theorem symbolDemands_sameItems (hσ : ∀ q h, SymbolItemsRead (σ q h)) (h : R.SameItems R') :
    (symbolDemands T slot σ R).SameItems (symbolDemands T slot σ R') := by
  unfold symbolDemands
  exact foldr_unionReq_sameItems (f := symbolDemandAt T slot σ R) (f' := symbolDemandAt T slot σ R') _
    (fun q => hσ q.1 (mem_bandsFrom q.2) _ _ _ _ (derivSymbolRequest_sameItems T.atlas (symAtlas T.atlas σ) p π q.1 h))
    (tailRequested_sameItems p π h)

theorem symbolDemands_sameBeforeCeiling (hσ : ∀ q h, SymbolCeilingRead (σ q h)) (h : R.SameBeforeCeiling R') :
    (symbolDemands T slot σ R).SameBeforeCeiling (symbolDemands T slot σ R') := by
  unfold symbolDemands
  exact foldr_unionReq_sameBeforeCeiling (f := symbolDemandAt T slot σ R) (f' := symbolDemandAt T slot σ R') _
    (fun q => hσ q.1 (mem_bandsFrom q.2) _ _ _ _ (derivSymbolRequest_sameBeforeCeiling T.atlas (symAtlas T.atlas σ) p π q.1 h))
    (tailRequested_sameBeforeCeiling p π h)

theorem derivLeafDemand_sameItems (hT : TailItemsRead T) (hσ : ∀ q h, SymbolItemsRead (σ q h)) (hR : PrefixTailRequest p π R)
    (hR' : PrefixTailRequest p π R') (h : R.SameItems R') :
    (derivLeafDemand T slot σ R hR).SameItems (derivLeafDemand T slot σ R' hR') :=
  leafRoomRequestSelected_sameItems _ (derivCutLabels_congr T slot σ h)
    (unionReq_sameItems (unionReq_sameItems (tailRequested_sameItems p π h)
      (hT _ _ _ _ (derivTailRequest_sameItems T.atlas (symAtlas T.atlas σ) p π slot h))) (symbolDemands_sameItems T slot σ hσ h))

theorem derivLeafDemand_sameBeforeCeiling (hT : TailCeilingRead T) (hσ : ∀ q h, SymbolCeilingRead (σ q h))
    (hR : PrefixTailRequest p π R) (hR' : PrefixTailRequest p π R') (h : R.SameBeforeCeiling R') :
    (derivLeafDemand T slot σ R hR).SameBeforeCeiling (derivLeafDemand T slot σ R' hR') :=
  leafRoomRequestSelected_sameBeforeCeiling _ (derivCutLabels_congr T slot σ h.sameItems)
    (unionReq_sameBeforeCeiling (unionReq_sameBeforeCeiling (tailRequested_sameBeforeCeiling p π h)
      (hT _ _ _ _ (derivTailRequest_sameBeforeCeiling T.atlas (symAtlas T.atlas σ) p π slot h)))
      (symbolDemands_sameBeforeCeiling T slot σ hσ h))

/-- The derivative tail reads only the items of its requests, when the tail and the symbols do. -/
theorem derivativeTailCoreOf_itemsRead (hroot : ∀ sign, reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt p.isLt) π)
    (control : DerivativeProductControl T slot σ) (hT : TailItemsRead T) (hσ : ∀ q h, SymbolItemsRead (σ q h)) :
    TailItemsRead (derivativeTailCoreOf T slot σ hroot control) :=
  fun _ _ hR hR' h => derivLeafDemand_sameItems T slot σ hT hσ hR hR' h

theorem derivativeTailCoreOf_ceilingRead (hroot : ∀ sign, reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt p.isLt) π)
    (control : DerivativeProductControl T slot σ) (hT : TailCeilingRead T) (hσ : ∀ q h, SymbolCeilingRead (σ q h)) :
    TailCeilingRead (derivativeTailCoreOf T slot σ hroot control) :=
  fun _ _ hR hR' h => derivLeafDemand_sameBeforeCeiling T slot σ hT hσ hR hR' h

end Tails

section Root

variable {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)}
  {R R' : PacketRequest m n k b}

theorem packetTailCoreOfBase_itemsRead : TailItemsRead (packetTailCoreOfBase C D hm) :=
  fun _ _ _ _ h => tailRequested_sameItems _ _ h

theorem packetTailCoreOfBase_ceilingRead : TailCeilingRead (packetTailCoreOfBase C D hm) :=
  fun _ _ _ _ h => tailRequested_sameBeforeCeiling _ _ h

theorem fringeTailCoreOf_itemsRead {T' : PacketTailCore C D ⟨0, hm⟩ 0 g} (hT : TailItemsRead T') :
    TailItemsRead (fringeTailCoreOf hm T') := by
  intro R R' hR hR' h
  refine hT _ _ _ _ ?_
  exact ⟨congrArg₂ (fun (L : Finset (Bool × PacketLabel m)) (t : List (TransitionRequest m)) =>
      L ∪ (t.flatMap (transitionLabels T'.atlas)).toFinset) h.labels h.transitions, h.retainedJoins,
    congrArg₂ (fun (U : List (PacketDomainUse m)) (t : List (TransitionRequest m)) => U ++ t.flatMap (transitionChildUses T'.atlas))
      h.domainUses h.transitions, h.transitions, h.normalizations, h.ordinary, h.ordinaryDomainRequirements⟩

theorem fringeTailCoreOf_ceilingRead {T' : PacketTailCore C D ⟨0, hm⟩ 0 g} (hT : TailCeilingRead T') :
    TailCeilingRead (fringeTailCoreOf hm T') := by
  intro R R' hR hR' h
  refine hT _ _ _ _ ?_
  exact ⟨congrArg₂ (fun (L : Finset (Bool × PacketLabel m)) (t : List (TransitionRequest m)) =>
      L ∪ (t.flatMap (transitionLabels T'.atlas)).toFinset) h.labels h.transitions, h.retainedJoins,
    congrArg₂ (fun (U : List (PacketDomainUse m)) (t : List (TransitionRequest m)) => U ++ t.flatMap (transitionChildUses T'.atlas))
      h.domainUses h.transitions, h.derivatives, h.transitions, h.normalizations, h.jetOrder, h.taylorOrder, h.angularBufferPowers,
    h.safeIntervalLength, h.collarWindowConstant, h.ordinary, h.ordinaryDomainRequirements⟩

/-- The preparation by a root tail reads only the items of the request, when the tail does. -/
theorem rootPrepare_sameItems {T : PacketTailCore C D ⟨0, hm⟩ 0 g} (hT : TailItemsRead T) (h : R.SameItems R') :
    (rootPrepare hm T R).SameItems (rootPrepare hm T R') :=
  unionReq_sameItems h (hT _ _ _ _ (guardedPart_sameItems h))

theorem rootPrepare_sameBeforeCeiling {T : PacketTailCore C D ⟨0, hm⟩ 0 g} (hT : TailCeilingRead T)
    (h : R.SameBeforeCeiling R') : (rootPrepare hm T R).SameBeforeCeiling (rootPrepare hm T R') :=
  unionReq_sameBeforeCeiling h (hT _ _ _ _ (guardedPart_sameBeforeCeiling h))

end Root

#print axioms unionReq_sameBeforeCeiling
#print axioms leafRoomRequestSelected_sameBeforeCeiling
#print axioms derivTailRequest_sameBeforeCeiling
#print axioms derivSymbolRequest_sameBeforeCeiling
#print axioms derivativeTailCoreOf_itemsRead
#print axioms derivativeTailCoreOf_ceilingRead
#print axioms fringeTailCoreOf_itemsRead
#print axioms fringeTailCoreOf_ceilingRead
#print axioms rootPrepare_sameItems
#print axioms rootPrepare_sameBeforeCeiling
#print axioms tailItemsRead_of_readsItems
#print axioms tailCeilingRead_of_readsBeforeCeiling

end Hilbert16.CleanRoom.JointGrowth
