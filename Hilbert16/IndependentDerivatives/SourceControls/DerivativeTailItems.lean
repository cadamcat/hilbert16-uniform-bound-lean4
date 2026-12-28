import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.IndependentDerivatives.SourceControls.LeafTailItems
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailAlgebraItems
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Derivative tails whose demands read only items

The derivative of a tail asks the tail at the derivative tail request and each later owning symbol at its symbol request, joins
these demands with the request of its root, and cuts the room at labels read from the two requests. The requests read only the
labels, the uses, the transitions and the room of the request, and its words only for their own words. So the derivative tail
reads only items, or only the data before the ceiling, when the tail and the symbols do; so do the derivative coefficients and
the derivative series of a symbol band.
Source: `03-separation.tex:91–112,1107–1116`; `04-calculus.tex:34–77,95–127,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem agreeOnItems_of_sameBeforeCeiling {R R' : PacketRequest m n k b} (h : R.SameBeforeCeiling R') : R.AgreeOnItems R' :=
  ⟨h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations, h.ordinary, h.ordinaryDomainRequirements⟩

section Requests

variable (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
  (slot : ComplexDerivativeSlot (n + k)) {R R' : PacketRequest m n k b}

theorem derivCutLabels_agree {C : PacketCore Tag F n b} {D : PacketData C} {g : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π g) (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) (h : R.AgreeOnItems R') :
    derivCutLabels T slot σ R' = derivCutLabels T slot σ R := by
  have ht : (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R').labels =
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).labels := by
    cases R; cases R'; cases h; dsimp only at *; subst_vars; rfl
  have hs : ∀ q, (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R').labels =
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R).labels := by
    intro q
    cases R; cases R'; cases h; dsimp only at *; subst_vars; rfl
  simp only [derivCutLabels, derivTailCoefficientKeys, derivSymbolCoefficientKeys,
    derivChildUses, ht, hs, h.transitions]

end Requests

/-- The demand of an owning symbol reads only the items of its request. -/
def _root_.Hilbert16.Blueprint.OwningDerivativeSymbol.ReadsItems {C : PacketCore Tag F n b} {i : Fin m} {slot : ComplexDerivativeSlot (n + k)}
    (s : OwningDerivativeSymbol C i slot) : Prop :=
  ∀ (R R' : PacketRequest m n k b) (hR : TailRequest i R) (hR' : TailRequest i R'), R.AgreeOnItems R' →
    (s.demand R hR).AgreeOnItems (s.demand R' hR')

theorem SymbolTail.toSymbol_readsItems {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {slot : ComplexDerivativeSlot (n + k)} {T : SymbolTail C D i slot} (h : T.toPacketTailCore.ReadsItems) :
    T.toSymbol.ReadsItems :=
  fun R R' _ _ e => h R R' _ _ e

section RequestsI

variable (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
  (slot : ComplexDerivativeSlot (n + k)) {R R' : PacketRequest m n k b}

theorem agreeOnItems_derivTailRequest (h : R.AgreeOnItems R') :
    (derivTailRequest V S p π slot R).AgreeOnItems (derivTailRequest V S p π slot R') := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

theorem agreeOnItems_derivSymbolRequest (q : Fin m) (h : R.AgreeOnItems R') :
    (derivSymbolRequest V S p π q R).AgreeOnItems (derivSymbolRequest V S p π q R') := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

theorem agreeOnItems_foldr_unionReq {ι : Type*} (l : List ι) {f f' : ι → PacketRequest m n k b}
    (hf : ∀ a, (f a).AgreeOnItems (f' a)) {X X' : PacketRequest m n k b} (hX : X.AgreeOnItems X') :
    (l.foldr (fun a acc => unionReq (f a) acc) X).AgreeOnItems (l.foldr (fun a acc => unionReq (f' a) acc) X') := by
  induction l with
  | nil => exact hX
  | cons a l ih => exact agreeOnItems_unionReq (hf a) ih

end RequestsI

section TailI

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
  (T : PacketTailCore C D p π g) (slot : ComplexDerivativeSlot (n + k)) (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
  {R R' : PacketRequest m n k b}

theorem symbolDemands_agreeOnItems (hσ : ∀ q h, (σ q h).ReadsItems) (h : R.AgreeOnItems R') :
    (symbolDemands T slot σ R).AgreeOnItems (symbolDemands T slot σ R') := by
  unfold symbolDemands
  exact agreeOnItems_foldr_unionReq (f := symbolDemandAt T slot σ R) (f' := symbolDemandAt T slot σ R') _
    (fun q => hσ q.1 (mem_bandsFrom q.2) _ _ _ _ (agreeOnItems_derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q.1 h))
    (agreeOnItems_tailRequested p π h)

theorem derivLeafDemand_agreeOnItems (hT : T.ReadsItems) (hσ : ∀ q h, (σ q h).ReadsItems) (hR : PrefixTailRequest p π R)
    (hR' : PrefixTailRequest p π R') (h : R.AgreeOnItems R') :
    (derivLeafDemand T slot σ R hR).AgreeOnItems (derivLeafDemand T slot σ R' hR') :=
  agreeOnItems_leafRoomRequestSelected _ (derivCutLabels_agree p π slot T σ h)
    (agreeOnItems_unionReq (agreeOnItems_unionReq (agreeOnItems_tailRequested p π h)
      (hT _ _ _ _ (agreeOnItems_derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot h)))
      (symbolDemands_agreeOnItems T slot σ hσ h))

/-- The derivative tail reads only the items of its request when the tail and the symbols do.
Source: `04-calculus.tex:95–127,356–402`. -/
theorem derivativeTailCoreOf_readsItems (hroot : ∀ sign, reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt p.isLt) π)
    (control : DerivativeProductControl T slot σ) (hT : T.ReadsItems) (hσ : ∀ q h, (σ q h).ReadsItems) :
    (derivativeTailCoreOf T slot σ hroot control).ReadsItems :=
  fun _ _ hR hR' h => derivLeafDemand_agreeOnItems T slot σ hT hσ hR hR' h

end TailI

section BandI

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)

theorem derivativeCoefOf_readsItems (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m) (a : ℝ)
    (hσ : ∀ q h, (σ q h slot).toPacketTailCore.ReadsItems) : (derivativeCoefOf C D i hi slot σ hsource l a).ReadsItems :=
  derivativeTailCoreOf_readsItems _ slot _ (backgroundCoefOf_spec C D i hi l a).2.1
    (derivativeCoefControl C D i hi slot σ l a hsource) (backgroundCoefOf_readsItems C D i hi l a)
    (fun q h => SymbolTail.toSymbol_readsItems (hσ q h))

theorem derivativeSeries_readsItems (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m)
    (hσ : ∀ q h, (σ q h slot).toPacketTailCore.ReadsItems) : (derivativeSeries C D i hi slot σ hsource l).ReadsItems := by
  intro a
  dsimp only [derivativeSeries]
  split
  · exact derivativeCoefOf_readsItems C D i hi slot σ hsource l a hσ
  · exact CoefTail.zero_readsItems

end BandI

/-- The demand of an owning symbol reads only the data of its request fixed before the ceiling. -/
def _root_.Hilbert16.Blueprint.OwningDerivativeSymbol.ReadsBeforeCeiling {C : PacketCore Tag F n b} {i : Fin m} {slot : ComplexDerivativeSlot (n + k)}
    (s : OwningDerivativeSymbol C i slot) : Prop :=
  ∀ (R R' : PacketRequest m n k b) (hR : TailRequest i R) (hR' : TailRequest i R'), R.SameBeforeCeiling R' →
    (s.demand R hR).SameBeforeCeiling (s.demand R' hR')

theorem SymbolTail.toSymbol_readsBeforeCeiling {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {slot : ComplexDerivativeSlot (n + k)} {T : SymbolTail C D i slot} (h : T.toPacketTailCore.ReadsBeforeCeiling) :
    T.toSymbol.ReadsBeforeCeiling :=
  fun R R' _ _ e => h R R' _ _ e

section RequestsC

variable (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
  (slot : ComplexDerivativeSlot (n + k)) {R R' : PacketRequest m n k b}

theorem sameBeforeCeiling_derivTailRequest (h : R.SameBeforeCeiling R') :
    (derivTailRequest V S p π slot R).SameBeforeCeiling (derivTailRequest V S p π slot R') := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

theorem sameBeforeCeiling_derivSymbolRequest (q : Fin m) (h : R.SameBeforeCeiling R') :
    (derivSymbolRequest V S p π q R).SameBeforeCeiling (derivSymbolRequest V S p π q R') := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

theorem sameBeforeCeiling_foldr_unionReq {ι : Type*} (l : List ι) {f f' : ι → PacketRequest m n k b}
    (hf : ∀ a, (f a).SameBeforeCeiling (f' a)) {X X' : PacketRequest m n k b} (hX : X.SameBeforeCeiling X') :
    (l.foldr (fun a acc => unionReq (f a) acc) X).SameBeforeCeiling (l.foldr (fun a acc => unionReq (f' a) acc) X') := by
  induction l with
  | nil => exact hX
  | cons a l ih => exact sameBeforeCeiling_unionReq (hf a) ih

end RequestsC

section TailC

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
  (T : PacketTailCore C D p π g) (slot : ComplexDerivativeSlot (n + k)) (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
  {R R' : PacketRequest m n k b}

theorem symbolDemands_sameBeforeCeiling (hσ : ∀ q h, (σ q h).ReadsBeforeCeiling) (h : R.SameBeforeCeiling R') :
    (symbolDemands T slot σ R).SameBeforeCeiling (symbolDemands T slot σ R') := by
  unfold symbolDemands
  exact sameBeforeCeiling_foldr_unionReq (f := symbolDemandAt T slot σ R) (f' := symbolDemandAt T slot σ R') _
    (fun q => hσ q.1 (mem_bandsFrom q.2) _ _ _ _ (sameBeforeCeiling_derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q.1 h))
    (sameBeforeCeiling_tailRequested p π h)

theorem derivLeafDemand_sameBeforeCeiling (hT : T.ReadsBeforeCeiling) (hσ : ∀ q h, (σ q h).ReadsBeforeCeiling) (hR : PrefixTailRequest p π R)
    (hR' : PrefixTailRequest p π R') (h : R.SameBeforeCeiling R') :
    (derivLeafDemand T slot σ R hR).SameBeforeCeiling (derivLeafDemand T slot σ R' hR') :=
  sameBeforeCeiling_leafRoomRequestSelected _ (derivCutLabels_agree p π slot T σ (agreeOnItems_of_sameBeforeCeiling h))
    (sameBeforeCeiling_unionReq (sameBeforeCeiling_unionReq (sameBeforeCeiling_tailRequested p π h)
      (hT _ _ _ _ (sameBeforeCeiling_derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot h)))
      (symbolDemands_sameBeforeCeiling T slot σ hσ h))

/-- The derivative tail reads only the data of its request fixed before the ceiling when the tail and the symbols do.
Source: `04-calculus.tex:95–127,356–402`. -/
theorem derivativeTailCoreOf_readsBeforeCeiling (hroot : ∀ sign, reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt p.isLt) π)
    (control : DerivativeProductControl T slot σ) (hT : T.ReadsBeforeCeiling) (hσ : ∀ q h, (σ q h).ReadsBeforeCeiling) :
    (derivativeTailCoreOf T slot σ hroot control).ReadsBeforeCeiling :=
  fun _ _ hR hR' h => derivLeafDemand_sameBeforeCeiling T slot σ hT hσ hR hR' h

end TailC

section BandC

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)

theorem derivativeCoefOf_readsBeforeCeiling (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m) (a : ℝ)
    (hσ : ∀ q h, (σ q h slot).toPacketTailCore.ReadsBeforeCeiling) : (derivativeCoefOf C D i hi slot σ hsource l a).ReadsBeforeCeiling :=
  derivativeTailCoreOf_readsBeforeCeiling _ slot _ (backgroundCoefOf_spec C D i hi l a).2.1
    (derivativeCoefControl C D i hi slot σ l a hsource) (backgroundCoefOf_readsBeforeCeiling C D i hi l a)
    (fun q h => SymbolTail.toSymbol_readsBeforeCeiling (hσ q h))

theorem derivativeSeries_readsBeforeCeiling (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m)
    (hσ : ∀ q h, (σ q h slot).toPacketTailCore.ReadsBeforeCeiling) : (derivativeSeries C D i hi slot σ hsource l).ReadsBeforeCeiling := by
  intro a
  dsimp only [derivativeSeries]
  split
  · exact derivativeCoefOf_readsBeforeCeiling C D i hi slot σ hsource l a hσ
  · exact CoefTail.zero_readsBeforeCeiling

end BandC

/-- The demand of an owning symbol names only the domains of its request. -/
def _root_.Hilbert16.Blueprint.OwningDerivativeSymbol.KeepsNamed {C : PacketCore Tag F n b} {i : Fin m}
    {slot : ComplexDerivativeSlot (n + k)} (s : OwningDerivativeSymbol C i slot) : Prop :=
  ∀ (R : PacketRequest m n k b) (hR : TailRequest i R), (s.demand R hR).NamedWithin R

theorem SymbolTail.toSymbol_keepsNamed {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {slot : ComplexDerivativeSlot (n + k)} {T : SymbolTail C D i slot} (h : T.toPacketTailCore.KeepsNamed) :
    T.toSymbol.KeepsNamed :=
  fun R _ => h R _

section RequestsN

theorem derivTailRequest_namedWithin (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m)
    (π : Space p.val) (slot : ComplexDerivativeSlot (n + k)) (R : PacketRequest m n k b) :
    (derivTailRequest V S p π slot R).NamedWithin R := fun _ h => h

theorem derivSymbolRequest_namedWithin (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m)
    (π : Space p.val) (q : Fin m) (R : PacketRequest m n k b) :
    (derivSymbolRequest V S p π q R).NamedWithin R := fun _ h => h

end RequestsN

section TailN

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
  (T : PacketTailCore C D p π g) (slot : ComplexDerivativeSlot (n + k)) (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)

theorem symbolDemands_namedWithin (hσ : ∀ q h, (σ q h).KeepsNamed) (R : PacketRequest m n k b) :
    (symbolDemands T slot σ R).NamedWithin R := by
  unfold symbolDemands
  exact namedWithin_foldr_unionReq _ (f := symbolDemandAt T slot σ R)
    (fun q => (hσ q.1 (mem_bandsFrom q.2) _ _).trans (derivSymbolRequest_namedWithin T.atlas (symAtlas T.atlas σ) p π q.1 R))
    (namedWithin_tailRequested p π)

theorem derivLeafDemand_namedWithin (hT : T.KeepsNamed) (hσ : ∀ q h, (σ q h).KeepsNamed) {R : PacketRequest m n k b}
    (hR : PrefixTailRequest p π R) : (derivLeafDemand T slot σ R hR).NamedWithin R :=
  (leafRoomRequestSelected_namedWithin _ _ _).trans
    (namedWithin_unionReq (namedWithin_unionReq (namedWithin_tailRequested p π)
      ((hT _ _).trans (derivTailRequest_namedWithin T.atlas (symAtlas T.atlas σ) p π slot R)))
      (symbolDemands_namedWithin T slot σ hσ R))

/-- The derivative tail names only the domains of its request when the tail and the symbols do.
Source: `04-calculus.tex:95–127,356–402`. -/
theorem derivativeTailCoreOf_keepsNamed (hroot : ∀ sign, reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt p.isLt) π)
    (control : DerivativeProductControl T slot σ) (hT : T.KeepsNamed) (hσ : ∀ q h, (σ q h).KeepsNamed) :
    (derivativeTailCoreOf T slot σ hroot control).KeepsNamed :=
  fun _ hR => derivLeafDemand_namedWithin T slot σ hT hσ hR

end TailN

section BandN

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)

theorem derivativeCoefOf_keepsNamed (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m) (a : ℝ)
    (hσ : ∀ q h, (σ q h slot).toPacketTailCore.KeepsNamed) : (derivativeCoefOf C D i hi slot σ hsource l a).KeepsNamed :=
  derivativeTailCoreOf_keepsNamed _ slot _ (backgroundCoefOf_spec C D i hi l a).2.1
    (derivativeCoefControl C D i hi slot σ l a hsource) (backgroundCoefOf_keepsNamed C D i hi l a)
    (fun q h => SymbolTail.toSymbol_keepsNamed (hσ q h))

theorem derivativeSeries_keepsNamed (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m)
    (hσ : ∀ q h, (σ q h slot).toPacketTailCore.KeepsNamed) : (derivativeSeries C D i hi slot σ hsource l).KeepsNamed := by
  intro a
  dsimp only [derivativeSeries]
  split
  · exact derivativeCoefOf_keepsNamed C D i hi slot σ hsource l a hσ
  · exact CoefTail.zero_keepsNamed

end BandN

#print axioms derivativeSeries_readsItems
#print axioms derivativeSeries_readsBeforeCeiling
#print axioms derivativeSeries_keepsNamed

end Hilbert16.IndependentDerivatives
