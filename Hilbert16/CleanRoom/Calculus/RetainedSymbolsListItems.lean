import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeKept
import Hilbert16.CleanRoom.Calculus.DerivativeListItems
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsRead
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.Pending.PacketTail
import Hilbert16.IndependentDerivatives.RetainedTailHeld
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundReachable
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundTail
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.BandRootFactors
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.IndependentDerivatives.SourceControls.ExponentialBandControls
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeCore
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesPower
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesZero
import Hilbert16.IndependentDerivatives.SourceControls.PrefixTail
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.SumTail
import Hilbert16.IndependentDerivatives.SourceControls.SymbolBandRoot
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.BandTailItems
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.LeafRoomDemand
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
import Hilbert16.OwningSymbols.Pending.TailCongr
import Hilbert16.OwningSymbols.Pending.TailConst
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.Pending.TailZero
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.DependentConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.GraftedBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveScales
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedDependent
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedMonomials
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedRates
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedScales
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSeries
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesFunctions
/-! # The retained owning symbols read the items of a list, whatever the room

The demands of the tails of the calculus read the labels, the uses, the transitions, the normalizations and the named
ordinary domains of their requests, and their rooms only for their own rooms: the zero, constant, sum and product tails, the
casts, the tail series and their algebra, the band tails with their root estimates, the background, displayed monomial and
derivative tails, and the terminal exponential. Descending from the last band, every retained owning tail and every
retained owning symbol reads only the items of a list of its requests, so the preparation of the derivative construction
with the retained symbols keeps the items of a list, the named domains among them, whatever the rooms of the two requests.
Two choices of the construction are named premises here: the root estimates chosen for the exponential steps
(`ExpRootsListItemsRead`) and the chosen dependent tails (`DependentListItemsRead`); a dependent tail which is the band tail of
the graft of its series reads the items of a list (`graftedDependent_listItemsRead`).
Source: `03-separation.tex:91–112,1107–1116`; `04-calculus.tex:34–77,141–158,245–313,315–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The demand of a tail reads only the items of a list of its request.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,95–127`. -/
def PacketTailCore.ListItemsRead {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
    {root : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π root) : Prop :=
  ∀ (R R' : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (hR' : PrefixTailRequest p π R'), R.SameListItems R' →
    (T.demand R hR).SameListItems (T.demand R' hR')

section Requests

variable {R R' X X' Y Y' : PacketRequest m n k b}

open Classical in
theorem listItems_unionReq (hX : X.SameListItems X') (hY : Y.SameListItems Y') :
    (unionReq X Y).SameListItems (unionReq X' Y') :=
  ⟨congrArg₂ (· ∪ ·) hX.labels hY.labels, congrArg₂ (· ∪ ·) hX.retainedJoins hY.retainedJoins,
    congrArg₂ (· ++ ·) hX.domainUses hY.domainUses, congrArg₂ (· ++ ·) hX.transitions hY.transitions,
    congrArg₂ (· ∪ ·) hX.normalizations hY.normalizations, congrArg₂ (· ++ ·) hX.ordinaryDomainRequirements hY.ordinaryDomainRequirements⟩

theorem listItems_foldl_unionReq {ι : Type*} (l : List ι) {f f' : ι → PacketRequest m n k b}
    (hf : ∀ a, (f a).SameListItems (f' a)) : ∀ {X X' : PacketRequest m n k b}, X.SameListItems X' →
      ((l.map f).foldl unionReq X).SameListItems ((l.map f').foldl unionReq X') := by
  induction l with
  | nil => exact fun hX => hX
  | cons a l ih => exact fun hX => ih (listItems_unionReq hX (hf a))

theorem listItems_tailRequested (p : Fin m) (π : Space p.val) (h : R.SameListItems R') :
    (tailRequested p π R).SameListItems (tailRequested p π R') :=
  ⟨by show R'.labels ∪ _ = R.labels ∪ _; rw [h.labels], h.retainedJoins, h.domainUses, h.transitions, h.normalizations,
    h.ordinaryDomainRequirements⟩

end Requests

end Hilbert16.OwningSymbols

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section RequestsX

variable {R R' : PacketRequest m n k b}

theorem listItems_leafRoomRequest (V : PacketAtlas Tag F n b) (h : R.SameListItems R') :
    (leafRoomRequest V R).SameListItems (leafRoomRequest V R') := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

theorem listItems_leafRoomRequestAll (Vs : List (PacketAtlas Tag F n b)) (h : R.SameListItems R') :
    (leafRoomRequestAll Vs R).SameListItems (leafRoomRequestAll Vs R') := by
  induction Vs with
  | nil => exact h
  | cons V Vs ih => exact listItems_leafRoomRequest V ih

theorem listItems_summandRequest (V₁ V₂ : PacketAtlas Tag F n b) (h : R.SameListItems R') :
    (summandRequest V₁ V₂ R).SameListItems (summandRequest V₁ V₂ R') := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

theorem listItems_factorRequest (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool) (h : R.SameListItems R') :
    (factorRequest V₁ V₂ left R).SameListItems (factorRequest V₁ V₂ left R') := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

end RequestsX

section Requests

variable {R R' : PacketRequest m n k b}

theorem listItems_leafRoomRequestSelected (Vs : List (PacketAtlas Tag F n b))
    {labels labels' : Finset (Bool × PacketLabel m)} (e : labels' = labels) (h : R.SameListItems R') :
    (leafRoomRequestSelected Vs labels R).SameListItems (leafRoomRequestSelected Vs labels' R') := by
  have cut := listItems_leafRoomRequestAll Vs (R := { R with labels := labels }) (R' := { R' with labels := labels' })
    ⟨e, h.retainedJoins, h.domainUses, h.transitions, h.normalizations, h.ordinaryDomainRequirements⟩
  exact ⟨h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations, h.ordinaryDomainRequirements⟩

end Requests

section TailsX

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}

/-- The labels at which a sum cuts its rooms read only the listed items. -/
theorem sumCutLabels_listItems {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π g') {R R' : PacketRequest m n k b}
    (h : R.SameListItems R') : sumCutLabels T₁ T₂ R' = sumCutLabels T₁ T₂ R := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; rfl

/-- The labels at which a product cuts the rooms of a factor read only the listed items. -/
theorem factorCutLabels_listItems (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool) (π : Space p.val)
    {R R' : PacketRequest m n k b} (h : R.SameListItems R') :
    factorCutLabels V₁ V₂ left p π R' = factorCutLabels V₁ V₂ left p π R := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; rfl

theorem zeroTailCoreOf_listItemsRead (π : Space p.val) : (zeroTailCoreOf C D p π).ListItemsRead :=
  fun _ _ _ _ h => listItems_tailRequested p π h

theorem constTailCoreOf_listItemsRead (π : Space p.val) (c : ℂ) : (constTailCoreOf C D p π c).ListItemsRead :=
  fun _ _ _ _ h => listItems_tailRequested p π h

theorem sumTailCoreOf_listItemsRead {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    {T₁ : PacketTailCore C D p π g} {T₂ : PacketTailCore C D p π g'} (h₁ : T₁.ListItemsRead) (h₂ : T₂.ListItemsRead) :
    (sumTailCoreOf T₁ T₂).ListItemsRead := by
  intro R R' hR hR' e
  have hs := listItems_summandRequest T₁.atlas T₂.atlas e
  exact listItems_leafRoomRequestSelected [T₁.atlas, T₂.atlas] (sumCutLabels_listItems T₁ T₂ e)
    (listItems_unionReq (listItems_unionReq (listItems_tailRequested p π e) (h₁ _ _ _ _ hs)) (h₂ _ _ _ _ hs))

open Classical in
theorem productTailCoreOf_listItemsRead {π π' : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    {T₁ : PacketTailCore C D p π g} {T₂ : PacketTailCore C D p π' g'} {hπ : ∀ l, 0 ≤ π l} {hπ' : ∀ l, 0 ≤ π' l}
    {control : TailProductControl T₁ T₂} (h₁ : T₁.ListItemsRead) (h₂ : T₂.ListItemsRead) :
    (productTailCoreOf T₁ T₂ hπ hπ' control).ListItemsRead := by
  intro R R' hR hR' e
  have hl := listItems_factorRequest (normalTailCoreOf T₁).atlas (normalTailCoreOf T₂).atlas true e
  have hr := listItems_factorRequest (normalTailCoreOf T₁).atlas (normalTailCoreOf T₂).atlas false e
  exact listItems_leafRoomRequestSelected _
    (congrArg₂ (· ∪ ·) (factorCutLabels_listItems _ _ true π e) (factorCutLabels_listItems _ _ false π' e))
    (listItems_unionReq (listItems_unionReq (listItems_tailRequested p (π + π') e) (h₁ _ _ _ _ hl))
      (h₂ _ _ _ _ hr))

/-- A coefficient tail whose demand reads only the items of a list. -/
def CoefTail.ListItemsRead {π : Space p.val} (x : CoefTail C D p π) : Prop := x.tail.ListItemsRead

theorem CoefTail.zero_listItemsRead {π : Space p.val} : (CoefTail.zero C D p π).ListItemsRead := zeroTailCoreOf_listItemsRead π

theorem CoefTail.const_listItemsRead {π : Space p.val} {c : ℂ} : (CoefTail.const C D p π c).ListItemsRead :=
  constTailCoreOf_listItemsRead π c

theorem CoefTail.cast_listItemsRead {π π' : Space p.val} {h : π = π'} {x : CoefTail C D p π} (hx : x.ListItemsRead) :
    (CoefTail.cast h x).ListItemsRead := by
  subst h
  exact hx

theorem CoefTail.add_listItemsRead {π : Space p.val} {x y : CoefTail C D p π} (hx : x.ListItemsRead) (hy : y.ListItemsRead) :
    (x.add y).ListItemsRead := sumTailCoreOf_listItemsRead hx hy

theorem CoefTail.mul_listItemsRead {π π' : Space p.val} {x : CoefTail C D p π} {y : CoefTail C D p π'} {hπ : ∀ l, 0 ≤ π l}
    {hπ' : ∀ l, 0 ≤ π' l} {control : TailProductControl x.tail y.tail} (hx : x.ListItemsRead) (hy : y.ListItemsRead) :
    (x.mul y hπ hπ' control).ListItemsRead :=
  productTailCoreOf_listItemsRead (hπ := hπ) (hπ' := hπ') (control := control) hx hy

theorem CoefTail.sum_listItemsRead {π : Space p.val} (xs : List (CoefTail C D p π)) (h : ∀ x ∈ xs, x.ListItemsRead) :
    (CoefTail.sum xs).ListItemsRead := by
  induction xs with
  | nil => exact CoefTail.zero_listItemsRead
  | cons x xs ih => exact CoefTail.add_listItemsRead (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

end TailsX

section SeriesX

variable {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/-- A tail series whose coefficient tails read only the items of a list. -/
def TailSeries.ListItemsRead (x : TailSeries C D i hi) : Prop := ∀ a, (x.coef a).ListItemsRead

namespace TailSeries

theorem zero_listItemsRead : (zero C D i hi).ListItemsRead := fun _ => CoefTail.zero_listItemsRead

theorem add_listItemsRead {x y : TailSeries C D i hi} (hx : x.ListItemsRead) (hy : y.ListItemsRead) : (x.add y).ListItemsRead :=
  fun a => CoefTail.add_listItemsRead (hx a) (hy a)

theorem listSum_listItemsRead (xs : List (TailSeries C D i hi)) (h : ∀ x ∈ xs, x.ListItemsRead) :
    (listSum C D i hi xs).ListItemsRead := by
  induction xs with
  | nil => exact zero_listItemsRead
  | cons x xs ih => exact add_listItemsRead (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem later_listItemsRead {y : CoefTail C D ⟨i.val + 1, hi⟩ 0} (hy : y.ListItemsRead) : (later y).ListItemsRead := by
  intro a
  dsimp only [later]
  split
  · exact CoefTail.cast_listItemsRead hy
  · exact CoefTail.zero_listItemsRead

theorem constant_listItemsRead (c : ℂ) : (constant C D i hi c).ListItemsRead := later_listItemsRead CoefTail.const_listItemsRead

theorem scale_listItemsRead (c : ℂ) {x : TailSeries C D i hi} (hx : x.ListItemsRead) : (scale c x).ListItemsRead := by
  intro a
  dsimp only [scale]
  split
  · exact CoefTail.cast_listItemsRead (CoefTail.mul_listItemsRead CoefTail.const_listItemsRead (hx a))
  · exact CoefTail.zero_listItemsRead

theorem posPart_listItemsRead {x : TailSeries C D i hi} (hx : x.ListItemsRead) : x.posPart.ListItemsRead := by
  intro a
  dsimp only [posPart]
  split
  · exact CoefTail.zero_listItemsRead
  · exact hx a

theorem euler_listItemsRead {x : TailSeries C D i hi} (hx : x.ListItemsRead) : x.euler.ListItemsRead := by
  intro a
  dsimp only [euler]
  split
  · exact CoefTail.cast_listItemsRead (CoefTail.mul_listItemsRead CoefTail.const_listItemsRead (hx a))
  · exact CoefTail.zero_listItemsRead

theorem mul_listItemsRead {x y : TailSeries C D i hi} {control : x.ProductControl y} (hx : x.ListItemsRead)
    (hy : y.ListItemsRead) : (x.mul y control).ListItemsRead := by
  intro a
  apply CoefTail.sum_listItemsRead
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  exact CoefTail.cast_listItemsRead (CoefTail.mul_listItemsRead (hx _) (hy _))

theorem pow_listItemsRead {x : TailSeries C D i hi} (hx : x.ListItemsRead) :
    ∀ (n : ℕ) (control : x.PowerControl n), (x.pow n control).ListItemsRead := by
  intro n
  induction n with
  | zero => exact fun _ => constant_listItemsRead 1
  | succ n ih => exact fun control => mul_listItemsRead (control := control.2 control.1) (ih control.1) hx

theorem locSum_listItemsRead {s : ℕ → TailSeries C D i hi} {δ : ℝ} {hδ : 0 < δ}
    {hs : ∀ n, ∀ a ∈ (s n).support, n * δ ≤ a} (h : ∀ n, (s n).ListItemsRead) : (locSum s δ hδ hs).ListItemsRead := by
  intro a
  apply CoefTail.sum_listItemsRead
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  exact h q a

theorem geom_listItemsRead {x : TailSeries C D i hi} {hx : x.Positive} {control : ∀ n, x.PowerControl n}
    (h : x.ListItemsRead) : (x.geom hx control).ListItemsRead :=
  locSum_listItemsRead fun n => pow_listItemsRead h n (control n)

theorem exp_listItemsRead {x : TailSeries C D i hi} {hx : x.Positive} {control : ∀ n, x.PowerControl n}
    (h : x.ListItemsRead) : (x.exp hx control).ListItemsRead :=
  locSum_listItemsRead fun n => scale_listItemsRead _ (pow_listItemsRead h n (control n))

end TailSeries

end SeriesX

end Hilbert16.OwningSymbols

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

open private joinReqs demandParts childDemand from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Band

variable {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m} {π : Space i.val}
  {root : Bool → LiftedFunction Tag (n + k)} {BD : BandData C D i hi π root}

/-- The demand of band root estimates reads only the items of a list of its request. -/
def BandRootEstimates.ListItemsRead {BA : BandAtlas BD} (RE : BandRootEstimates BA) : Prop :=
  ∀ (R R' : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (hR' : PrefixTailRequest i π R'), R.SameListItems R' →
    (RE.demand R hR).SameListItems (RE.demand R' hR')

theorem bandChildKeys_congr_room (i : Fin m) {R R' : PacketRequest m n k b} (h1 : R'.labels = R.labels)
    (h2 : R'.transitions = R.transitions) (h3 : R'.domainUses = R.domainUses) : bandChildKeys i R' = bandChildKeys i R := by
  unfold bandChildKeys
  rw [h1, h2, h3]

theorem listItems_childReq (i : Fin m) (π : Space i.val) (a : ℝ) {R R' : PacketRequest m n k b} (h : R.SameListItems R') :
    (childReq i π a R).SameListItems (childReq i π a R') :=
  ⟨by dsimp only [childReq]; rw [h.labels], h.retainedJoins,
    by dsimp only [childReq]; rw [h.domainUses],
    by dsimp only [childReq]; rw [h.transitions], h.normalizations, h.ordinaryDomainRequirements⟩

/-- A band tail reads only the items of a list when its root estimates and its child tails do.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,315–354`. -/
theorem bandTailCoreOf_listItemsRead (BA : BandAtlas BD) (RE : BandRootEstimates BA) (hRE : RE.ListItemsRead)
    (hchild : ∀ a, (BD.tail a).ListItemsRead) : (bandTailCoreOf BA RE).ListItemsRead := by
  intro R R' hR hR' h
  change (joinReqs (tailRequested i π R) (demandParts BA RE R hR)).SameListItems
    (joinReqs (tailRequested i π R') (demandParts BA RE R' hR'))
  unfold joinReqs demandParts
  rw [bandChildKeys_congr_room i h.labels h.transitions h.domainUses]
  simp only [List.foldl_cons]
  exact listItems_foldl_unionReq _ (fun a => hchild a _ _ _ _ (listItems_childReq i π a h))
    (listItems_unionReq (listItems_tailRequested i π h) (hRE R R' hR hR' h))

end Band

/-- The demand of the root of a symbol band reads only the items of a list of its request.
Source: `04-calculus.tex:141–158,291–313`. -/
theorem symbolDemand_agreeOnItems_room (C : PacketCore Tag F n b) (i : Fin m) (hi : i.val + 1 < m) {R R' : PacketRequest m n k b}
    (h : R.SameListItems R') : (symbolDemand C i hi R).SameListItems (symbolDemand C i hi R') := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

end Hilbert16.OwningSymbols

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The background tail reads only the items of a list of its request. Source: `04-calculus.tex:141–158`. -/
theorem backgroundTailCoreOf_listItemsRead (C : PacketCore Tag F n b) (D : PacketData C) (l p : Fin m) (π : Space p.val) :
    (backgroundTailCoreOf C D l p π).ListItemsRead := by
  intro R R' _ _ h
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

theorem prefixTailCoreOf_listItemsRead {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
    {root : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π root} (h : T.ListItemsRead) :
    (prefixTailCoreOf T).ListItemsRead := h

theorem backgroundReachableTailCoreOf_listItemsRead (C : PacketCore Tag F n b) (D : PacketData C) (l p : Fin m)
    (π : Space p.val) : (backgroundReachableTailCoreOf C D l p π).ListItemsRead :=
  prefixTailCoreOf_listItemsRead (backgroundTailCoreOf_listItemsRead C D l p π)

theorem congrTailCoreOf_listItemsRead {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
    {g g' : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g} {hp : 0 < p.val}
    {hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign)}
    {hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val}
    {hform : ∀ sign, ∃ f : PacketFormula C, LocalPacketFormula C (g' sign) f} (h : T.ListItemsRead) :
    (congrTailCoreOf T hp hg hind hform).ListItemsRead := h

theorem backgroundCoef_listItemsRead (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (l : Fin m) (a : ℝ) : (backgroundCoef C D i hi l a).ListItemsRead :=
  backgroundReachableTailCoreOf_listItemsRead C D l _ _

theorem backgroundCoefOf_listItemsRead (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (l : Fin m) (a : ℝ) : (backgroundCoefOf C D i hi l a).ListItemsRead :=
  backgroundReachableTailCoreOf_listItemsRead C D l _ _

theorem backgroundSeries_listItemsRead (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (l : Fin m) : (backgroundSeries C D i hi l).ListItemsRead := by
  intro a
  dsimp only [backgroundSeries]
  split
  · exact backgroundCoef_listItemsRead C D i hi l a
  · exact CoefTail.zero_listItemsRead

/-- The displayed monomial tail reads only the items of a list of its request. Source: `04-calculus.tex:245–261,314–350`. -/
theorem displayedMonomialTailCoreOf_listItemsRead (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m) (hp : 0 < p.val)
    (gamma : Space m) (hgamma : ∀ j : Fin m, j.val < p.val → gamma j = 0)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l)) :
    (displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep).ListItemsRead := by
  intro R R' _ _ h
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

end Hilbert16.IndependentDerivatives

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Requests

variable (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
  (slot : ComplexDerivativeSlot (n + k)) {R R' : PacketRequest m n k b}

theorem derivCutLabels_agree_room {C : PacketCore Tag F n b} {D : PacketData C} {g : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π g) (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) (h : R.SameListItems R') :
    derivCutLabels T slot σ R' = derivCutLabels T slot σ R := by
  have ht : derivTailCoefficientKeys T.atlas (symAtlas T.atlas σ) p π slot R' =
      derivTailCoefficientKeys T.atlas (symAtlas T.atlas σ) p π slot R := by
    cases R; cases R'; cases h; dsimp only at *; subst_vars; rfl
  have hs : ∀ q, derivSymbolCoefficientKeys T.atlas (symAtlas T.atlas σ) p π q R' =
      derivSymbolCoefficientKeys T.atlas (symAtlas T.atlas σ) p π q R := by
    intro q
    cases R; cases R'; cases h; dsimp only at *; subst_vars; rfl
  simp only [derivCutLabels, ht, hs]

end Requests

/-- The demand of an owning symbol reads only the items of a list of its request. -/
def _root_.Hilbert16.Blueprint.OwningDerivativeSymbol.ListItemsRead {C : PacketCore Tag F n b} {i : Fin m} {slot : ComplexDerivativeSlot (n + k)}
    (s : OwningDerivativeSymbol C i slot) : Prop :=
  ∀ (R R' : PacketRequest m n k b) (hR : TailRequest i R) (hR' : TailRequest i R'), R.SameListItems R' →
    (s.demand R hR).SameListItems (s.demand R' hR')

theorem SymbolTail.toSymbol_listItemsRead {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {slot : ComplexDerivativeSlot (n + k)} {T : SymbolTail C D i slot} (h : T.toPacketTailCore.ListItemsRead) :
    T.toSymbol.ListItemsRead :=
  fun R R' _ _ e => h R R' _ _ e

section RequestsI

variable (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
  (slot : ComplexDerivativeSlot (n + k)) {R R' : PacketRequest m n k b}

theorem listItems_derivTailRequest (h : R.SameListItems R') :
    (derivTailRequest V S p π slot R).SameListItems (derivTailRequest V S p π slot R') := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

theorem listItems_derivSymbolRequest (q : Fin m) (h : R.SameListItems R') :
    (derivSymbolRequest V S p π q R).SameListItems (derivSymbolRequest V S p π q R') := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

theorem listItems_foldr_unionReq {ι : Type*} (l : List ι) {f f' : ι → PacketRequest m n k b}
    (hf : ∀ a, (f a).SameListItems (f' a)) {X X' : PacketRequest m n k b} (hX : X.SameListItems X') :
    (l.foldr (fun a acc => unionReq (f a) acc) X).SameListItems (l.foldr (fun a acc => unionReq (f' a) acc) X') := by
  induction l with
  | nil => exact hX
  | cons a l ih => exact listItems_unionReq (hf a) ih

end RequestsI

section TailI

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
  (T : PacketTailCore C D p π g) (slot : ComplexDerivativeSlot (n + k)) (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
  {R R' : PacketRequest m n k b}

theorem symbolDemands_agreeOnItems_room (hσ : ∀ q h, (σ q h).ListItemsRead) (h : R.SameListItems R') :
    (symbolDemands T slot σ R).SameListItems (symbolDemands T slot σ R') := by
  unfold symbolDemands
  exact listItems_foldr_unionReq (f := symbolDemandAt T slot σ R) (f' := symbolDemandAt T slot σ R') _
    (fun q => hσ q.1 (mem_bandsFrom q.2) _ _ _ _ (listItems_derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q.1 h))
    (listItems_tailRequested p π h)

theorem derivLeafDemand_agreeOnItems_room (hT : T.ListItemsRead) (hσ : ∀ q h, (σ q h).ListItemsRead) (hR : PrefixTailRequest p π R)
    (hR' : PrefixTailRequest p π R') (h : R.SameListItems R') :
    (derivLeafDemand T slot σ R hR).SameListItems (derivLeafDemand T slot σ R' hR') :=
  listItems_leafRoomRequestSelected _ (derivCutLabels_agree_room p π slot T σ h)
    (listItems_unionReq (listItems_unionReq (listItems_tailRequested p π h)
      (hT _ _ _ _ (listItems_derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot h)))
      (symbolDemands_agreeOnItems_room T slot σ hσ h))

/-- The derivative tail reads only the items of a list of its request when the tail and the symbols do.
Source: `04-calculus.tex:95–127,356–402`. -/
theorem derivativeTailCoreOf_listItemsRead_room (hroot : ∀ sign, reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt p.isLt) π)
    (control : DerivativeProductControl T slot σ) (hT : T.ListItemsRead) (hσ : ∀ q h, (σ q h).ListItemsRead) :
    (derivativeTailCoreOf T slot σ hroot control).ListItemsRead :=
  fun _ _ hR hR' h => derivLeafDemand_agreeOnItems_room T slot σ hT hσ hR hR' h

end TailI

section BandI

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)

theorem derivativeCoefOf_listItemsRead (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m) (a : ℝ)
    (hσ : ∀ q h, (σ q h slot).toPacketTailCore.ListItemsRead) : (derivativeCoefOf C D i hi slot σ hsource l a).ListItemsRead :=
  derivativeTailCoreOf_listItemsRead_room _ slot _ (backgroundCoefOf_spec C D i hi l a).2.1
    (derivativeCoefControl C D i hi slot σ l a hsource) (backgroundCoefOf_listItemsRead C D i hi l a)
    (fun q h => SymbolTail.toSymbol_listItemsRead (hσ q h))

theorem derivativeSeries_listItemsRead (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m)
    (hσ : ∀ q h, (σ q h slot).toPacketTailCore.ListItemsRead) : (derivativeSeries C D i hi slot σ hsource l).ListItemsRead := by
  intro a
  dsimp only [derivativeSeries]
  split
  · exact derivativeCoefOf_listItemsRead C D i hi slot σ hsource l a hσ
  · exact CoefTail.zero_listItemsRead

end BandI

end Hilbert16.IndependentDerivatives

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section SectI

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)

theorem rateIncrement_listItemsRead (Z : Fin m → TailSeries C D i hi) (hZ : ∀ q, (Z q).ListItemsRead) (l : Fin m) :
    (rateIncrement C D i hi Z l).ListItemsRead := by
  refine TailSeries.add_listItemsRead (TailSeries.listSum_listItemsRead _ ?_)
    (TailSeries.posPart_listItemsRead (backgroundSeries_listItemsRead C D i hi l))
  intro x hx
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
  exact TailSeries.scale_listItemsRead _ (TailSeries.posPart_listItemsRead (hZ q))

theorem scaleDescent_listItemsRead (later : LaterScaleSeries C D i hi)
    (hlater : ∀ l hl hdep, (later l hl hdep).val.ListItemsRead) :
    ∀ d l, (scaleDescent C D i hi later d l).val.ListItemsRead := by
  intro d
  induction d with
  | zero => exact fun _ => TailSeries.zero_listItemsRead
  | succ d ih =>
    intro l
    dsimp only [scaleDescent]
    split
    · generalize_proofs
      exact TailSeries.mul_listItemsRead (control := by assumption) (hlater _ _ _)
        (TailSeries.exp_listItemsRead (hx := by assumption) (control := by assumption)
          (rateIncrement_listItemsRead C D i hi _ ih l))
    · exact TailSeries.zero_listItemsRead

variable (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
  (hsource : LaterSlotSources C D i hi slot σ)

theorem affineDescent_listItemsRead (later : LaterScaleSeries C D i hi)
    (hlater : ∀ l hl hdep, (later l hl hdep).val.ListItemsRead) (hσ : ∀ q h, (σ q h slot).toPacketTailCore.ListItemsRead) :
    ∀ d l, (affineDescent C D i hi slot σ hsource later d l).val.1.ListItemsRead ∧
      (affineDescent C D i hi slot σ hsource later d l).val.2.ListItemsRead := by
  intro d
  induction d with
  | zero => exact fun _ => ⟨TailSeries.zero_listItemsRead, TailSeries.zero_listItemsRead⟩
  | succ d ih =>
    intro l
    dsimp only [affineDescent]
    split
    · exact ⟨TailSeries.constant_listItemsRead _, TailSeries.zero_listItemsRead⟩
    · have hA : ∀ x ∈ ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (affineDescent C D i hi slot σ hsource later d q).val.1),
          x.ListItemsRead := by
        intro x hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        exact TailSeries.scale_listItemsRead _ (ih q).1
      have hB : ∀ x ∈ ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (affineDescent C D i hi slot σ hsource later d q).val.2),
          x.ListItemsRead := by
        intro x hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        exact TailSeries.scale_listItemsRead _ (ih q).2
      generalize_proofs
      exact ⟨TailSeries.mul_listItemsRead (control := by assumption) (scaleDescent_listItemsRead C D i hi later hlater m l)
          (TailSeries.add_listItemsRead (TailSeries.listSum_listItemsRead _ hA)
            (derivativeSeries_listItemsRead C D i hi slot σ hsource l hσ)),
        TailSeries.mul_listItemsRead (control := by assumption) (scaleDescent_listItemsRead C D i hi later hlater m l)
          (TailSeries.add_listItemsRead (TailSeries.listSum_listItemsRead _ hB)
            (TailSeries.scale_listItemsRead _ (TailSeries.euler_listItemsRead (backgroundSeries_listItemsRead C D i hi l))))⟩

theorem symbolDescent_listItemsRead (later : LaterScaleSeries C D i hi)
    (hlater : ∀ l hl hdep, (later l hl hdep).val.ListItemsRead) (hσ : ∀ q h, (σ q h slot).toPacketTailCore.ListItemsRead) :
    (symbolDescent C D i hi slot σ hsource later).val.ListItemsRead := by
  have h := affineDescent_listItemsRead C D i hi slot σ hsource later hlater hσ m i
  dsimp only [symbolDescent]
  generalize_proofs
  exact TailSeries.scale_listItemsRead _ (TailSeries.mul_listItemsRead (control := by assumption) h.1
    (TailSeries.geom_listItemsRead (hx := by assumption) (control := by assumption) h.2))

end SectI

end Hilbert16.OwningSymbols

-- the retained owning symbols

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives
open Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The demand of the terminal exponential tail reads the items of a list of its request, whatever its room: it adds the two
roots, the uses and the deeper transitions read from the labels, uses and transitions, and cuts the room.
Source: `04-calculus.tex:141–158,315–354`. -/
theorem expBackgroundLastTailCoreOf_listItemsRead (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    (expBackgroundLastTailCoreOf C D p hp0 hlast l).ListItemsRead := by
  rintro R R' _ _ ⟨h1, h2, h3, h4, h5, h6⟩
  cases R
  cases R'
  dsimp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The background exponential series reads the items of a list when the later coefficient does.
Source: `04-calculus.tex:141–158,314–354`. -/
theorem expBackgroundSeries_listItemsRead (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : p.val + 1 < m) (l : Fin m) (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next) (hI : next.tail.ListItemsRead) :
    (expBackgroundSeries C D p hp l next control).ListItemsRead := by
  dsimp only [expBackgroundSeries]
  generalize_proofs
  exact TailSeries.mul_listItemsRead (control := by assumption) (TailSeries.later_listItemsRead hI)
    (TailSeries.exp_listItemsRead (hx := by assumption) (control := by assumption)
      (TailSeries.posPart_listItemsRead (backgroundSeries_listItemsRead C D p hp l)))

/-- The root estimates chosen for the exponential steps read the items of a list of their requests, whatever their rooms.
Source: `04-calculus.tex:141–158,291–313,315–354`. -/
def ExpRootsListItemsRead (C : PacketCore Tag F n b) (D : PacketData C) : Prop :=
  ∀ (p : Fin m) (hp : p.val + 1 < m) (hp0 : 0 < p.val) (l : Fin m) (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next)
    (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l)),
    (expBackgroundBandEstimates_with_source_controls_items C D p hp hp0 l next control hnext
      (graftBand (expBackgroundBandData C D p hp hp0 l next control))).choose.ListItemsRead

variable (C : PacketCore Tag F n b) (D : PacketData C)

/-- The step tail reads the items of a list when its root estimates and the later coefficient do.
Source: `04-calculus.tex:141–158,315–354`. -/
theorem retainedExpStep_listItemsRead (roots : ExpRootsListItemsRead C D)
    (p : Fin m) (hp : p.val + 1 < m) (hp0 : 0 < p.val) (l : Fin m)
    (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next)
    (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l))
    (hI : next.tail.ListItemsRead) :
    (retainedExpStep C D p hp hp0 l next control hnext).ListItemsRead :=
  bandTailCoreOf_listItemsRead _ _ (roots p hp hp0 l next control hnext)
    (fun a => expBackgroundSeries_listItemsRead C D p hp l next control hI a)

theorem retainedExpCoef_last_listItemsRead (p : Fin m) (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    (retainedExpCoef C D p hp0 l).tail.ListItemsRead := by
  change (retainedExpWithSources C D p hp0 l).val.ListItemsRead
  rw [retainedExpWithSources.eq_def, dif_pos hlast]
  exact expBackgroundLastTailCoreOf_listItemsRead C D p hp0 hlast l

/-- Every retained exponential coefficient reads the items of a list of its requests, when the chosen root estimates do.
Source: `04-calculus.tex:141–158,315–354`. -/
theorem retainedExpCoef_listItemsRead (roots : ExpRootsListItemsRead C D) (p : Fin m) (hp0 : 0 < p.val) (l : Fin m) :
    (retainedExpCoef C D p hp0 l).tail.ListItemsRead := by
  by_cases hlast : p.val + 1 = m
  · exact retainedExpCoef_last_listItemsRead C D p hp0 hlast l
  · have hp : p.val + 1 < m := by have := p.isLt; omega
    have ih := retainedExpCoef_listItemsRead roots (nextBand p hp) (Nat.succ_pos _) l
    rw [retainedExpCoef_step_tail C D p hp0 hp l]
    exact retainedExpStep_listItemsRead C D roots p hp hp0 l _ _ rfl ih
termination_by m - p.val

theorem tailCore_cast_listItemsRead {p : Fin m} {π π' : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
    (h : π = π') {T : PacketTailCore C D p π g} (hT : T.ListItemsRead) :
    (h ▸ T : PacketTailCore C D p π' g).ListItemsRead := by
  subst h
  exact hT

theorem retainedMonomialCoef_listItemsRead (p : Fin m) (hp : 0 < p.val) (γ : Space m)
    (hγ : ∀ j : Fin m, j.val < p.val → γ j = 0) : (retainedMonomialCoef C D p hp γ hγ).tail.ListItemsRead :=
  displayedMonomialTailCoreOf_listItemsRead C D p hp γ hγ _ _

theorem retainedScaleMonomial_listItemsRead (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) :
    (retainedScaleMonomial C D p l hp hl).tail.ListItemsRead :=
  retainedMonomialCoef_listItemsRead C D p hp (laterShiftExponent F l 1)
    (fun j hj => laterShiftExponent_early F l j 1 (Fin.le_iff_val_le_val.mpr (by omega)))

theorem retainedScaleProduct_listItemsRead (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1)
    (hdep : l ∉ Set.range F.freeNode)
    (Texp : PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)))
    (Tmon : PacketTailCore C D p 0 (fun sign => bandMonomial C sign p (laterShiftExponent F l 1)))
    (control : TailProductControl Texp Tmon) (hE : Texp.ListItemsRead) (hM : Tmon.ListItemsRead) :
    (retainedScaleProduct C D p l hp hl hdep Texp Tmon control).ListItemsRead := by
  have hP := tailCore_cast_listItemsRead C D (add_zero (0 : Space p.val))
    (productTailCoreOf_listItemsRead (hπ := fun _ => le_rfl) (hπ' := fun _ => le_rfl) (control := control) hE hM)
  dsimp only [retainedScaleProduct]
  generalize_proofs
  exact congrTailCoreOf_listItemsRead (hp := by assumption) (hg := by assumption) (hind := by assumption)
    (hform := by assumption) hP

theorem retainedScaleCoef_listItemsRead (roots : ExpRootsListItemsRead C D) (p l : Fin m) (hp : 0 < p.val)
    (hl : p.val ≤ l.val + 1) (hdep : l ∉ Set.range F.freeNode) :
    (retainedScaleCoef C D p l hp hl hdep).tail.ListItemsRead := by
  change (retainedScaleProduct C D p l hp hl hdep (retainedExpCoef C D p hp l).tail (retainedScaleMonomial C D p l hp hl).tail
      (retainedScaleControl C D p l hp hl)).ListItemsRead
  exact retainedScaleProduct_listItemsRead C D p l hp hl hdep _ _ (retainedScaleControl C D p l hp hl)
    (retainedExpCoef_listItemsRead C D roots p hp l) (retainedScaleMonomial_listItemsRead C D p l hp hl)

section

variable (i : Fin m) (hi : i.val + 1 < m)

theorem retainedScaleSeries_listItemsRead (roots : ExpRootsListItemsRead C D) (l : Fin m) (hl : i ≤ l)
    (hdep : l ∉ Set.range F.freeNode) : (retainedScaleSeries C D i hi l hl hdep).ListItemsRead :=
  TailSeries.later_listItemsRead (retainedScaleCoef_listItemsRead C D roots (nextBand i hi) l (Nat.succ_pos _)
    (by have := Fin.le_iff_val_le_val.mp hl; change i.val + 1 ≤ l.val + 1; omega) hdep)

variable (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
    (hsource : LaterSlotSources C D i hi slot σ)

/-- The retained symbol series reads the items of a list when the later symbols at the slot and the chosen root estimates
do. Source: `04-calculus.tex:315–354,356–402`. -/
theorem retainedSymbolSeries_listItemsRead (roots : ExpRootsListItemsRead C D)
    (hσ : ∀ q h, (σ q h slot).toPacketTailCore.ListItemsRead) :
    (retainedSymbolSeries C D i hi slot σ hsource).ListItemsRead :=
  symbolDescent_listItemsRead C D i hi slot σ hsource _
    (fun l hl hdep => retainedScaleSeries_listItemsRead C D i hi roots l hl hdep) hσ

end

/-- The chosen dependent owning tails read the items of a list of their requests, whatever their rooms, when the later
symbols at their slot do. Source: `04-calculus.tex:315–402`. -/
def DependentListItemsRead : Prop :=
  ∀ (j : Fin m) (slot : ComplexDerivativeSlot (n + k)) (hi : j.val + 1 < m) (hj : j ∉ Set.range F.freeNode)
    (σ : ∀ q : Fin m, nextBand j hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
    (hsource : LaterSlotSources C D j hi slot σ),
    (∀ q h, (σ q h slot).toPacketTailCore.ListItemsRead) →
      (retainedDependent C D j slot hi hj σ hsource).toPacketTailCore.ListItemsRead

/-- A dependent tail which is the band tail of the graft of its series, with the estimates of the series, reads the items of
a list when the later symbols and the chosen root estimates do. Source: `04-calculus.tex:141–158,315–402`. -/
theorem graftedDependent_listItemsRead (roots : ExpRootsListItemsRead C D) (j : Fin m) (slot : ComplexDerivativeSlot (n + k))
    (hi : j.val + 1 < m) (hj : j ∉ Set.range F.freeNode)
    (σ : ∀ q : Fin m, nextBand j hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
    (hsource : LaterSlotSources C D j hi slot σ) (hσ : ∀ q h, (σ q h slot).toPacketTailCore.ListItemsRead) :
    (bandTailCoreOf
      (graftBand (seriesBandData (symbolBandData C D j hi slot σ hsource) (retainedSymbolSeries C D j hi slot σ hsource)))
      (seriesBandEstimates (symbolBandData C D j hi slot σ hsource) (retainedSymbolSeries C D j hi slot σ hsource)
        (funext (retainedSymbolSeries_same C D j hi slot σ hsource).coefficient)
        (funext fun _ => (retainedSymbolSeries_same C D j hi slot σ hsource).support)
        (symbolBandRootEstimatesOf C D j hi slot σ hsource hj
          (graftBand (symbolBandData C D j hi slot σ hsource))))).ListItemsRead :=
  bandTailCoreOf_listItemsRead _ _ (fun _ _ _ _ h => symbolDemand_agreeOnItems_room C j hi h)
    (fun a => retainedSymbolSeries_listItemsRead C D j hi slot σ hsource roots hσ a)

/-- Every retained owning tail reads the items of a list of its requests, whatever their rooms, when the chosen dependent
tails do. Source: `04-calculus.tex:315–402`. -/
theorem retainedOwningTail_listItemsRead (dependent : DependentListItemsRead C D) (j : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) : (retainedOwningTail C D j slot).toPacketTailCore.ListItemsRead := by
  by_cases hj : j ∈ Set.range F.freeNode
  · rw [retainedOwningTail_free C D j slot hj]
    exact fun _ _ _ _ h => listItems_tailRequested j 0 h
  · have hi := dependent_has_next j hj
    rw [retainedOwningTail_dependent C D j slot hi hj]
    exact dependent j slot hi hj _ (retainedLaterSources C D j hi slot)
      (fun q h => retainedOwningTail_listItemsRead dependent q slot)
termination_by m - j.val
decreasing_by
  have hqv := Fin.le_iff_val_le_val.mp ‹nextBand j _ ≤ q›
  change j.val + 1 ≤ q.val at hqv
  have := j.isLt
  have := q.isLt
  omega

/-- Every retained owning symbol reads the items of a list of its requests, whatever their rooms, when the chosen dependent
tails do. Source: `04-calculus.tex:315–402`. -/
theorem retainedSymbols_listItemsRead (dependent : DependentListItemsRead C D) (j : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) : (retainedSymbols C D j slot).ListItemsRead :=
  SymbolTail.toSymbol_listItemsRead (retainedOwningTail_listItemsRead C D dependent j slot)

end Hilbert16.RetestCompatibility.DerivativePassive

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The fringe tail of the derivative reads the items of a list of its requests, whatever their rooms, when the symbols do.
Source: `04-calculus.tex:95–127,356–402`. -/
theorem derivativeFringeTail_listItemsRead (C : PacketCore Tag F n b) (D : PacketData C) (hm : 0 < m)
    (S : OwningDerivativeSymbols C) (slot : ComplexDerivativeSlot (n + k)) (hsource : SymbolSources C S slot)
    (items : ∀ q, SymbolListItemsRead (S q slot)) : TailListItemsRead (derivativeFringeTail C D hm S slot hsource) :=
  fringeTailCoreOf_listItemsRead hm (derivativeTailCoreOf_listItemsRead _ slot _ _ _ (packetTailCoreOfBase_listItemsRead hm)
    fun q _ => items q)

/-- The preparation of the derivative construction with the retained symbols keeps the items of a list of the request, the
named ordinary domains among them, whatever the rooms, when the chosen dependent tails read the items of a list.
Source: `03-separation.tex:91–112,1107–1116`; `04-calculus.tex:34–77,95–127,356–402`. -/
theorem retainedKeptPrepare_listItems (C : PacketCore Tag F n b) (D : PacketData C) (hm : 0 < m)
    (slot : ComplexDerivativeSlot (n + k)) (hsource : SymbolSources C (retainedSymbols C D) slot)
    (dependent : DependentListItemsRead C D) {R R' : PacketRequest m n k b} (h : R.SameListItems R') :
    ((derivativeKept C D hm (retainedSymbols C D) slot hsource
        (retainedSymbols_derivativeTailHeld C D slot)).evaluationMap.prepare R).SameListItems
      ((derivativeKept C D hm (retainedSymbols C D) slot hsource
        (retainedSymbols_derivativeTailHeld C D slot)).evaluationMap.prepare R') :=
  rootPrepare_listItems hm (derivativeFringeTail_listItemsRead C D hm (retainedSymbols C D) slot hsource
    fun q => retainedSymbols_listItemsRead C D dependent q slot) h

#print axioms derivativeFringeTail_listItemsRead
#print axioms retainedKeptPrepare_listItems
#print axioms Hilbert16.RetestCompatibility.DerivativePassive.retainedSymbols_listItemsRead
#print axioms Hilbert16.RetestCompatibility.DerivativePassive.graftedDependent_listItemsRead

end Hilbert16.CleanRoom.JointGrowth
