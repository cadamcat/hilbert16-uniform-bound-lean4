import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
import Hilbert16.IndependentDerivatives.SourceControls.SumTail
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.LeafRoomDemand
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.TailConst
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.Pending.TailZero
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.RawProductTree
/-! # Coefficient tails and tail series whose demands read only items

The zero and constant tails ask for the request of their root, the sum and product tails join it with the demands of their
summands or factors at the summand or factor requests and cut the room at labels read from those requests, and every tail series
builds its coefficients from these by casts, sums and products. So all of them read only the items of their requests, or only
the data fixed before the ceiling, when their parts do.
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–77,157–158,245–313,315–354`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}


section RequestsX

variable {R R' : PacketRequest m n k b}

theorem agreeOnItems_leafRoomRequest (V : PacketAtlas Tag F n b) (h : R.AgreeOnItems R') :
    (leafRoomRequest V R).AgreeOnItems (leafRoomRequest V R') := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

theorem agreeOnItems_leafRoomRequestAll (Vs : List (PacketAtlas Tag F n b)) (h : R.AgreeOnItems R') :
    (leafRoomRequestAll Vs R).AgreeOnItems (leafRoomRequestAll Vs R') := by
  induction Vs with
  | nil => exact h
  | cons V Vs ih => exact agreeOnItems_leafRoomRequest V ih

theorem agreeOnItems_summandRequest (V₁ V₂ : PacketAtlas Tag F n b) (h : R.AgreeOnItems R') :
    (summandRequest V₁ V₂ R).AgreeOnItems (summandRequest V₁ V₂ R') := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

theorem agreeOnItems_factorRequest (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool) (h : R.AgreeOnItems R') :
    (factorRequest V₁ V₂ left R).AgreeOnItems (factorRequest V₁ V₂ left R') := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

end RequestsX

section RequestsC

variable {R R' : PacketRequest m n k b}

theorem sameBeforeCeiling_leafRoomRequest (V : PacketAtlas Tag F n b) (h : R.SameBeforeCeiling R') :
    (leafRoomRequest V R).SameBeforeCeiling (leafRoomRequest V R') := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

theorem sameBeforeCeiling_leafRoomRequestAll (Vs : List (PacketAtlas Tag F n b)) (h : R.SameBeforeCeiling R') :
    (leafRoomRequestAll Vs R).SameBeforeCeiling (leafRoomRequestAll Vs R') := by
  induction Vs with
  | nil => exact h
  | cons V Vs ih => exact sameBeforeCeiling_leafRoomRequest V ih

theorem sameBeforeCeiling_summandRequest (V₁ V₂ : PacketAtlas Tag F n b) (h : R.SameBeforeCeiling R') :
    (summandRequest V₁ V₂ R).SameBeforeCeiling (summandRequest V₁ V₂ R') := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

theorem sameBeforeCeiling_factorRequest (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool) (h : R.SameBeforeCeiling R') :
    (factorRequest V₁ V₂ left R).SameBeforeCeiling (factorRequest V₁ V₂ left R') := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

end RequestsC

section Requests

variable {R R' : PacketRequest m n k b}

theorem agreeOnItems_leafRoomRequestSelected (Vs : List (PacketAtlas Tag F n b))
    {labels labels' : Finset (Bool × PacketLabel m)} (e : labels' = labels) (h : R.AgreeOnItems R') :
    (leafRoomRequestSelected Vs labels R).AgreeOnItems (leafRoomRequestSelected Vs labels' R') := by
  have cut := agreeOnItems_leafRoomRequestAll Vs (R := { R with labels := labels }) (R' := { R' with labels := labels' })
    ⟨e, h.retainedJoins, h.domainUses, h.transitions, h.normalizations, h.ordinary, h.ordinaryDomainRequirements⟩
  exact ⟨h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations, cut.ordinary, h.ordinaryDomainRequirements⟩

theorem sameBeforeCeiling_leafRoomRequestSelected (Vs : List (PacketAtlas Tag F n b))
    {labels labels' : Finset (Bool × PacketLabel m)} (e : labels' = labels) (h : R.SameBeforeCeiling R') :
    (leafRoomRequestSelected Vs labels R).SameBeforeCeiling (leafRoomRequestSelected Vs labels' R') := by
  have cut := sameBeforeCeiling_leafRoomRequestAll Vs (R := { R with labels := labels }) (R' := { R' with labels := labels' })
    ⟨e, h.retainedJoins, h.domainUses, h.derivatives, h.transitions, h.normalizations, h.jetOrder, h.taylorOrder,
      h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant, h.ordinary, h.ordinaryDomainRequirements⟩
  exact ⟨h.labels, h.retainedJoins, h.domainUses, h.derivatives, h.transitions, h.normalizations, h.jetOrder, h.taylorOrder,
    h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant, cut.ordinary, h.ordinaryDomainRequirements⟩

end Requests

section TailsX

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}

private theorem sumCutLabels_congr {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π g')
    {R R' : PacketRequest m n k b}
    (labels : R'.labels = R.labels) (transitions : R'.transitions = R.transitions) :
    sumCutLabels T₁ T₂ R' = sumCutLabels T₁ T₂ R := by
  simp only [sumCutLabels, summandChildLabels, labels, transitions]

private theorem factorCutLabels_congr (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    (p : Fin m) (π : Space p.val) {R R' : PacketRequest m n k b}
    (labels : R'.labels = R.labels) (transitions : R'.transitions = R.transitions) :
    factorCutLabels V₁ V₂ left p π R' = factorCutLabels V₁ V₂ left p π R := by
  simp only [factorCutLabels, factorListedLabels, factorTransitionLabels, tailRequested, labels, transitions]

theorem zeroTailCoreOf_readsItems (π : Space p.val) : (zeroTailCoreOf C D p π).ReadsItems :=
  fun _ _ _ _ h => agreeOnItems_tailRequested p π h

theorem constTailCoreOf_readsItems (π : Space p.val) (c : ℂ) : (constTailCoreOf C D p π c).ReadsItems :=
  fun _ _ _ _ h => agreeOnItems_tailRequested p π h

theorem sumTailCoreOf_readsItems {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    {T₁ : PacketTailCore C D p π g} {T₂ : PacketTailCore C D p π g'} (h₁ : T₁.ReadsItems) (h₂ : T₂.ReadsItems) :
    (sumTailCoreOf T₁ T₂).ReadsItems := by
  intro R R' hR hR' e
  have hs := agreeOnItems_summandRequest T₁.atlas T₂.atlas e
  exact agreeOnItems_leafRoomRequestSelected [T₁.atlas, T₂.atlas]
    (sumCutLabels_congr T₁ T₂ e.labels e.transitions)
    (agreeOnItems_unionReq (agreeOnItems_unionReq (agreeOnItems_tailRequested p π e) (h₁ _ _ _ _ hs)) (h₂ _ _ _ _ hs))

open Classical in
theorem productTailCoreOf_readsItems {π π' : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    {T₁ : PacketTailCore C D p π g} {T₂ : PacketTailCore C D p π' g'} {hπ : ∀ l, 0 ≤ π l} {hπ' : ∀ l, 0 ≤ π' l}
    {control : TailProductControl T₁ T₂} (h₁ : T₁.ReadsItems) (h₂ : T₂.ReadsItems) :
    (productTailCoreOf T₁ T₂ hπ hπ' control).ReadsItems := by
  intro R R' hR hR' e
  have hl := agreeOnItems_factorRequest (normalTailCoreOf T₁).atlas (normalTailCoreOf T₂).atlas true e
  have hr := agreeOnItems_factorRequest (normalTailCoreOf T₁).atlas (normalTailCoreOf T₂).atlas false e
  exact agreeOnItems_leafRoomRequestSelected _
    (congrArg₂ (· ∪ ·) (factorCutLabels_congr _ _ true p π e.labels e.transitions)
      (factorCutLabels_congr _ _ false p π' e.labels e.transitions))
    (agreeOnItems_unionReq (agreeOnItems_unionReq (agreeOnItems_tailRequested p (π + π') e) (h₁ _ _ _ _ hl))
      (h₂ _ _ _ _ hr))

/-- A coefficient tail whose demand reads only items. -/
def CoefTail.ReadsItems {π : Space p.val} (x : CoefTail C D p π) : Prop := x.tail.ReadsItems

theorem CoefTail.zero_readsItems {π : Space p.val} : (CoefTail.zero C D p π).ReadsItems := zeroTailCoreOf_readsItems π

theorem CoefTail.const_readsItems {π : Space p.val} {c : ℂ} : (CoefTail.const C D p π c).ReadsItems :=
  constTailCoreOf_readsItems π c

theorem CoefTail.cast_readsItems {π π' : Space p.val} {h : π = π'} {x : CoefTail C D p π} (hx : x.ReadsItems) :
    (CoefTail.cast h x).ReadsItems := by
  subst h
  exact hx

theorem CoefTail.add_readsItems {π : Space p.val} {x y : CoefTail C D p π} (hx : x.ReadsItems) (hy : y.ReadsItems) :
    (x.add y).ReadsItems := sumTailCoreOf_readsItems hx hy

theorem CoefTail.mul_readsItems {π π' : Space p.val} {x : CoefTail C D p π} {y : CoefTail C D p π'} {hπ : ∀ l, 0 ≤ π l}
    {hπ' : ∀ l, 0 ≤ π' l} {control : TailProductControl x.tail y.tail} (hx : x.ReadsItems) (hy : y.ReadsItems) :
    (x.mul y hπ hπ' control).ReadsItems :=
  productTailCoreOf_readsItems (hπ := hπ) (hπ' := hπ') (control := control) hx hy

theorem CoefTail.sum_readsItems {π : Space p.val} (xs : List (CoefTail C D p π)) (h : ∀ x ∈ xs, x.ReadsItems) :
    (CoefTail.sum xs).ReadsItems := by
  induction xs with
  | nil => exact CoefTail.zero_readsItems
  | cons x xs ih => exact CoefTail.add_readsItems (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

end TailsX

section SeriesX

variable {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/-- A tail series whose coefficient tails read only items. -/
def TailSeries.ReadsItems (x : TailSeries C D i hi) : Prop := ∀ a, (x.coef a).ReadsItems

namespace TailSeries

theorem zero_readsItems : (zero C D i hi).ReadsItems := fun _ => CoefTail.zero_readsItems

theorem add_readsItems {x y : TailSeries C D i hi} (hx : x.ReadsItems) (hy : y.ReadsItems) : (x.add y).ReadsItems :=
  fun a => CoefTail.add_readsItems (hx a) (hy a)

theorem listSum_readsItems (xs : List (TailSeries C D i hi)) (h : ∀ x ∈ xs, x.ReadsItems) :
    (listSum C D i hi xs).ReadsItems := by
  induction xs with
  | nil => exact zero_readsItems
  | cons x xs ih => exact add_readsItems (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem later_readsItems {y : CoefTail C D ⟨i.val + 1, hi⟩ 0} (hy : y.ReadsItems) : (later y).ReadsItems := by
  intro a
  dsimp only [later]
  split
  · exact CoefTail.cast_readsItems hy
  · exact CoefTail.zero_readsItems

theorem constant_readsItems (c : ℂ) : (constant C D i hi c).ReadsItems := later_readsItems CoefTail.const_readsItems

theorem scale_readsItems (c : ℂ) {x : TailSeries C D i hi} (hx : x.ReadsItems) : (scale c x).ReadsItems := by
  intro a
  dsimp only [scale]
  split
  · exact CoefTail.cast_readsItems (CoefTail.mul_readsItems CoefTail.const_readsItems (hx a))
  · exact CoefTail.zero_readsItems

theorem posPart_readsItems {x : TailSeries C D i hi} (hx : x.ReadsItems) : x.posPart.ReadsItems := by
  intro a
  dsimp only [posPart]
  split
  · exact CoefTail.zero_readsItems
  · exact hx a

theorem euler_readsItems {x : TailSeries C D i hi} (hx : x.ReadsItems) : x.euler.ReadsItems := by
  intro a
  dsimp only [euler]
  split
  · exact CoefTail.cast_readsItems (CoefTail.mul_readsItems CoefTail.const_readsItems (hx a))
  · exact CoefTail.zero_readsItems

theorem mul_readsItems {x y : TailSeries C D i hi} {control : x.ProductControl y} (hx : x.ReadsItems)
    (hy : y.ReadsItems) : (x.mul y control).ReadsItems := by
  intro a
  apply CoefTail.sum_readsItems
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  exact CoefTail.cast_readsItems (CoefTail.mul_readsItems (hx _) (hy _))

theorem pow_readsItems {x : TailSeries C D i hi} (hx : x.ReadsItems) :
    ∀ (n : ℕ) (control : x.PowerControl n), (x.pow n control).ReadsItems := by
  intro n
  induction n with
  | zero => exact fun _ => constant_readsItems 1
  | succ n ih => exact fun control => mul_readsItems (control := control.2 control.1) (ih control.1) hx

theorem locSum_readsItems {s : ℕ → TailSeries C D i hi} {δ : ℝ} {hδ : 0 < δ}
    {hs : ∀ n, ∀ a ∈ (s n).support, n * δ ≤ a} (h : ∀ n, (s n).ReadsItems) : (locSum s δ hδ hs).ReadsItems := by
  intro a
  apply CoefTail.sum_readsItems
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  exact h q a

theorem geom_readsItems {x : TailSeries C D i hi} {hx : x.Positive} {control : ∀ n, x.PowerControl n}
    (h : x.ReadsItems) : (x.geom hx control).ReadsItems :=
  locSum_readsItems fun n => pow_readsItems h n (control n)

theorem exp_readsItems {x : TailSeries C D i hi} {hx : x.Positive} {control : ∀ n, x.PowerControl n}
    (h : x.ReadsItems) : (x.exp hx control).ReadsItems :=
  locSum_readsItems fun n => scale_readsItems _ (pow_readsItems h n (control n))

end TailSeries

end SeriesX

section RequestsN

theorem leafRoomRequest_namedWithin (V : PacketAtlas Tag F n b) (R : PacketRequest m n k b) :
    (leafRoomRequest V R).NamedWithin R := fun _ h => h

theorem leafRoomRequestAll_namedWithin (Vs : List (PacketAtlas Tag F n b)) (R : PacketRequest m n k b) :
    (leafRoomRequestAll Vs R).NamedWithin R := by
  induction Vs with
  | nil => exact PacketRequest.NamedWithin.refl R
  | cons V Vs ih => exact (leafRoomRequest_namedWithin V _).trans ih

theorem summandRequest_namedWithin (V₁ V₂ : PacketAtlas Tag F n b) (R : PacketRequest m n k b) :
    (summandRequest V₁ V₂ R).NamedWithin R := fun _ h => h

theorem factorRequest_namedWithin (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool) (R : PacketRequest m n k b) :
    (factorRequest V₁ V₂ left R).NamedWithin R := fun _ h => h

theorem leafRoomRequestSelected_namedWithin (Vs : List (PacketAtlas Tag F n b)) (labels : Finset (Bool × PacketLabel m))
    (R : PacketRequest m n k b) : (leafRoomRequestSelected Vs labels R).NamedWithin R := fun _ h => h

end RequestsN

section TailsN

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}

theorem zeroTailCoreOf_keepsNamed (π : Space p.val) : (zeroTailCoreOf C D p π).KeepsNamed :=
  fun _ _ => namedWithin_tailRequested p π

theorem constTailCoreOf_keepsNamed (π : Space p.val) (c : ℂ) : (constTailCoreOf C D p π c).KeepsNamed :=
  fun _ _ => namedWithin_tailRequested p π

theorem sumTailCoreOf_keepsNamed {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    {T₁ : PacketTailCore C D p π g} {T₂ : PacketTailCore C D p π g'} (h₁ : T₁.KeepsNamed) (h₂ : T₂.KeepsNamed) :
    (sumTailCoreOf T₁ T₂).KeepsNamed := by
  intro R hR
  have hs := summandRequest_namedWithin T₁.atlas T₂.atlas R
  exact (leafRoomRequestSelected_namedWithin _ _ _).trans
    (namedWithin_unionReq (namedWithin_unionReq (namedWithin_tailRequested p π) ((h₁ _ _).trans hs)) ((h₂ _ _).trans hs))

open Classical in
theorem productTailCoreOf_keepsNamed {π π' : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    {T₁ : PacketTailCore C D p π g} {T₂ : PacketTailCore C D p π' g'} {hπ : ∀ l, 0 ≤ π l} {hπ' : ∀ l, 0 ≤ π' l}
    {control : TailProductControl T₁ T₂} (h₁ : T₁.KeepsNamed) (h₂ : T₂.KeepsNamed) :
    (productTailCoreOf T₁ T₂ hπ hπ' control).KeepsNamed := by
  intro R hR
  have hl := factorRequest_namedWithin (normalTailCoreOf T₁).atlas (normalTailCoreOf T₂).atlas true R
  have hr := factorRequest_namedWithin (normalTailCoreOf T₁).atlas (normalTailCoreOf T₂).atlas false R
  exact (leafRoomRequestSelected_namedWithin _ _ _).trans
    (namedWithin_unionReq (namedWithin_unionReq (namedWithin_tailRequested p (π + π')) ((h₁ _ _).trans hl))
      ((h₂ _ _).trans hr))

/-- A coefficient tail whose demand names only the domains of its requests. -/
def CoefTail.KeepsNamed {π : Space p.val} (x : CoefTail C D p π) : Prop := x.tail.KeepsNamed

theorem CoefTail.zero_keepsNamed {π : Space p.val} : (CoefTail.zero C D p π).KeepsNamed := zeroTailCoreOf_keepsNamed π

theorem CoefTail.const_keepsNamed {π : Space p.val} {c : ℂ} : (CoefTail.const C D p π c).KeepsNamed :=
  constTailCoreOf_keepsNamed π c

theorem CoefTail.cast_keepsNamed {π π' : Space p.val} {h : π = π'} {x : CoefTail C D p π} (hx : x.KeepsNamed) :
    (CoefTail.cast h x).KeepsNamed := by
  subst h
  exact hx

theorem CoefTail.add_keepsNamed {π : Space p.val} {x y : CoefTail C D p π} (hx : x.KeepsNamed) (hy : y.KeepsNamed) :
    (x.add y).KeepsNamed := sumTailCoreOf_keepsNamed hx hy

theorem CoefTail.mul_keepsNamed {π π' : Space p.val} {x : CoefTail C D p π} {y : CoefTail C D p π'} {hπ : ∀ l, 0 ≤ π l}
    {hπ' : ∀ l, 0 ≤ π' l} {control : TailProductControl x.tail y.tail} (hx : x.KeepsNamed) (hy : y.KeepsNamed) :
    (x.mul y hπ hπ' control).KeepsNamed :=
  productTailCoreOf_keepsNamed (hπ := hπ) (hπ' := hπ') (control := control) hx hy

theorem CoefTail.sum_keepsNamed {π : Space p.val} (xs : List (CoefTail C D p π)) (h : ∀ x ∈ xs, x.KeepsNamed) :
    (CoefTail.sum xs).KeepsNamed := by
  induction xs with
  | nil => exact CoefTail.zero_keepsNamed
  | cons x xs ih => exact CoefTail.add_keepsNamed (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

end TailsN

section SeriesN

variable {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/-- A tail series whose coefficient tails name only the domains of their requests. -/
def TailSeries.KeepsNamed (x : TailSeries C D i hi) : Prop := ∀ a, (x.coef a).KeepsNamed

namespace TailSeries

theorem zero_keepsNamed : (zero C D i hi).KeepsNamed := fun _ => CoefTail.zero_keepsNamed

theorem add_keepsNamed {x y : TailSeries C D i hi} (hx : x.KeepsNamed) (hy : y.KeepsNamed) : (x.add y).KeepsNamed :=
  fun a => CoefTail.add_keepsNamed (hx a) (hy a)

theorem listSum_keepsNamed (xs : List (TailSeries C D i hi)) (h : ∀ x ∈ xs, x.KeepsNamed) :
    (listSum C D i hi xs).KeepsNamed := by
  induction xs with
  | nil => exact zero_keepsNamed
  | cons x xs ih => exact add_keepsNamed (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem later_keepsNamed {y : CoefTail C D ⟨i.val + 1, hi⟩ 0} (hy : y.KeepsNamed) : (later y).KeepsNamed := by
  intro a
  dsimp only [later]
  split
  · exact CoefTail.cast_keepsNamed hy
  · exact CoefTail.zero_keepsNamed

theorem constant_keepsNamed (c : ℂ) : (constant C D i hi c).KeepsNamed := later_keepsNamed CoefTail.const_keepsNamed

theorem scale_keepsNamed (c : ℂ) {x : TailSeries C D i hi} (hx : x.KeepsNamed) : (scale c x).KeepsNamed := by
  intro a
  dsimp only [scale]
  split
  · exact CoefTail.cast_keepsNamed (CoefTail.mul_keepsNamed CoefTail.const_keepsNamed (hx a))
  · exact CoefTail.zero_keepsNamed

theorem posPart_keepsNamed {x : TailSeries C D i hi} (hx : x.KeepsNamed) : x.posPart.KeepsNamed := by
  intro a
  dsimp only [posPart]
  split
  · exact CoefTail.zero_keepsNamed
  · exact hx a

theorem euler_keepsNamed {x : TailSeries C D i hi} (hx : x.KeepsNamed) : x.euler.KeepsNamed := by
  intro a
  dsimp only [euler]
  split
  · exact CoefTail.cast_keepsNamed (CoefTail.mul_keepsNamed CoefTail.const_keepsNamed (hx a))
  · exact CoefTail.zero_keepsNamed

theorem mul_keepsNamed {x y : TailSeries C D i hi} {control : x.ProductControl y} (hx : x.KeepsNamed)
    (hy : y.KeepsNamed) : (x.mul y control).KeepsNamed := by
  intro a
  apply CoefTail.sum_keepsNamed
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  exact CoefTail.cast_keepsNamed (CoefTail.mul_keepsNamed (hx _) (hy _))

theorem pow_keepsNamed {x : TailSeries C D i hi} (hx : x.KeepsNamed) :
    ∀ (n : ℕ) (control : x.PowerControl n), (x.pow n control).KeepsNamed := by
  intro n
  induction n with
  | zero => exact fun _ => constant_keepsNamed 1
  | succ n ih => exact fun control => mul_keepsNamed (control := control.2 control.1) (ih control.1) hx

theorem locSum_keepsNamed {s : ℕ → TailSeries C D i hi} {δ : ℝ} {hδ : 0 < δ}
    {hs : ∀ n, ∀ a ∈ (s n).support, n * δ ≤ a} (h : ∀ n, (s n).KeepsNamed) : (locSum s δ hδ hs).KeepsNamed := by
  intro a
  apply CoefTail.sum_keepsNamed
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  exact h q a

theorem geom_keepsNamed {x : TailSeries C D i hi} {hx : x.Positive} {control : ∀ n, x.PowerControl n}
    (h : x.KeepsNamed) : (x.geom hx control).KeepsNamed :=
  locSum_keepsNamed fun n => pow_keepsNamed h n (control n)

theorem exp_keepsNamed {x : TailSeries C D i hi} {hx : x.Positive} {control : ∀ n, x.PowerControl n}
    (h : x.KeepsNamed) : (x.exp hx control).KeepsNamed :=
  locSum_keepsNamed fun n => scale_keepsNamed _ (pow_keepsNamed h n (control n))

end TailSeries

end SeriesN

section TailsC

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}

theorem zeroTailCoreOf_readsBeforeCeiling (π : Space p.val) : (zeroTailCoreOf C D p π).ReadsBeforeCeiling :=
  fun _ _ _ _ h => sameBeforeCeiling_tailRequested p π h

theorem constTailCoreOf_readsBeforeCeiling (π : Space p.val) (c : ℂ) : (constTailCoreOf C D p π c).ReadsBeforeCeiling :=
  fun _ _ _ _ h => sameBeforeCeiling_tailRequested p π h

theorem sumTailCoreOf_readsBeforeCeiling {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    {T₁ : PacketTailCore C D p π g} {T₂ : PacketTailCore C D p π g'} (h₁ : T₁.ReadsBeforeCeiling) (h₂ : T₂.ReadsBeforeCeiling) :
    (sumTailCoreOf T₁ T₂).ReadsBeforeCeiling := by
  intro R R' hR hR' e
  have hs := sameBeforeCeiling_summandRequest T₁.atlas T₂.atlas e
  exact sameBeforeCeiling_leafRoomRequestSelected [T₁.atlas, T₂.atlas]
    (sumCutLabels_congr T₁ T₂ e.labels e.transitions)
    (sameBeforeCeiling_unionReq (sameBeforeCeiling_unionReq (sameBeforeCeiling_tailRequested p π e) (h₁ _ _ _ _ hs)) (h₂ _ _ _ _ hs))

open Classical in
theorem productTailCoreOf_readsBeforeCeiling {π π' : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    {T₁ : PacketTailCore C D p π g} {T₂ : PacketTailCore C D p π' g'} {hπ : ∀ l, 0 ≤ π l} {hπ' : ∀ l, 0 ≤ π' l}
    {control : TailProductControl T₁ T₂} (h₁ : T₁.ReadsBeforeCeiling) (h₂ : T₂.ReadsBeforeCeiling) :
    (productTailCoreOf T₁ T₂ hπ hπ' control).ReadsBeforeCeiling := by
  intro R R' hR hR' e
  have hl := sameBeforeCeiling_factorRequest (normalTailCoreOf T₁).atlas (normalTailCoreOf T₂).atlas true e
  have hr := sameBeforeCeiling_factorRequest (normalTailCoreOf T₁).atlas (normalTailCoreOf T₂).atlas false e
  exact sameBeforeCeiling_leafRoomRequestSelected _
    (congrArg₂ (· ∪ ·) (factorCutLabels_congr _ _ true p π e.labels e.transitions)
      (factorCutLabels_congr _ _ false p π' e.labels e.transitions))
    (sameBeforeCeiling_unionReq (sameBeforeCeiling_unionReq (sameBeforeCeiling_tailRequested p (π + π') e) (h₁ _ _ _ _ hl))
      (h₂ _ _ _ _ hr))

/-- A coefficient tail whose demand reads only the data before the ceiling. -/
def CoefTail.ReadsBeforeCeiling {π : Space p.val} (x : CoefTail C D p π) : Prop := x.tail.ReadsBeforeCeiling

theorem CoefTail.zero_readsBeforeCeiling {π : Space p.val} : (CoefTail.zero C D p π).ReadsBeforeCeiling := zeroTailCoreOf_readsBeforeCeiling π

theorem CoefTail.const_readsBeforeCeiling {π : Space p.val} {c : ℂ} : (CoefTail.const C D p π c).ReadsBeforeCeiling :=
  constTailCoreOf_readsBeforeCeiling π c

theorem CoefTail.cast_readsBeforeCeiling {π π' : Space p.val} {h : π = π'} {x : CoefTail C D p π} (hx : x.ReadsBeforeCeiling) :
    (CoefTail.cast h x).ReadsBeforeCeiling := by
  subst h
  exact hx

theorem CoefTail.add_readsBeforeCeiling {π : Space p.val} {x y : CoefTail C D p π} (hx : x.ReadsBeforeCeiling) (hy : y.ReadsBeforeCeiling) :
    (x.add y).ReadsBeforeCeiling := sumTailCoreOf_readsBeforeCeiling hx hy

theorem CoefTail.mul_readsBeforeCeiling {π π' : Space p.val} {x : CoefTail C D p π} {y : CoefTail C D p π'} {hπ : ∀ l, 0 ≤ π l}
    {hπ' : ∀ l, 0 ≤ π' l} {control : TailProductControl x.tail y.tail} (hx : x.ReadsBeforeCeiling) (hy : y.ReadsBeforeCeiling) :
    (x.mul y hπ hπ' control).ReadsBeforeCeiling :=
  productTailCoreOf_readsBeforeCeiling (hπ := hπ) (hπ' := hπ') (control := control) hx hy

theorem CoefTail.sum_readsBeforeCeiling {π : Space p.val} (xs : List (CoefTail C D p π)) (h : ∀ x ∈ xs, x.ReadsBeforeCeiling) :
    (CoefTail.sum xs).ReadsBeforeCeiling := by
  induction xs with
  | nil => exact CoefTail.zero_readsBeforeCeiling
  | cons x xs ih => exact CoefTail.add_readsBeforeCeiling (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

end TailsC

section SeriesC

variable {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/-- A tail series whose coefficient tails read only items. -/
def TailSeries.ReadsBeforeCeiling (x : TailSeries C D i hi) : Prop := ∀ a, (x.coef a).ReadsBeforeCeiling

namespace TailSeries

theorem zero_readsBeforeCeiling : (zero C D i hi).ReadsBeforeCeiling := fun _ => CoefTail.zero_readsBeforeCeiling

theorem add_readsBeforeCeiling {x y : TailSeries C D i hi} (hx : x.ReadsBeforeCeiling) (hy : y.ReadsBeforeCeiling) : (x.add y).ReadsBeforeCeiling :=
  fun a => CoefTail.add_readsBeforeCeiling (hx a) (hy a)

theorem listSum_readsBeforeCeiling (xs : List (TailSeries C D i hi)) (h : ∀ x ∈ xs, x.ReadsBeforeCeiling) :
    (listSum C D i hi xs).ReadsBeforeCeiling := by
  induction xs with
  | nil => exact zero_readsBeforeCeiling
  | cons x xs ih => exact add_readsBeforeCeiling (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem later_readsBeforeCeiling {y : CoefTail C D ⟨i.val + 1, hi⟩ 0} (hy : y.ReadsBeforeCeiling) : (later y).ReadsBeforeCeiling := by
  intro a
  dsimp only [later]
  split
  · exact CoefTail.cast_readsBeforeCeiling hy
  · exact CoefTail.zero_readsBeforeCeiling

theorem constant_readsBeforeCeiling (c : ℂ) : (constant C D i hi c).ReadsBeforeCeiling := later_readsBeforeCeiling CoefTail.const_readsBeforeCeiling

theorem scale_readsBeforeCeiling (c : ℂ) {x : TailSeries C D i hi} (hx : x.ReadsBeforeCeiling) : (scale c x).ReadsBeforeCeiling := by
  intro a
  dsimp only [scale]
  split
  · exact CoefTail.cast_readsBeforeCeiling (CoefTail.mul_readsBeforeCeiling CoefTail.const_readsBeforeCeiling (hx a))
  · exact CoefTail.zero_readsBeforeCeiling

theorem posPart_readsBeforeCeiling {x : TailSeries C D i hi} (hx : x.ReadsBeforeCeiling) : x.posPart.ReadsBeforeCeiling := by
  intro a
  dsimp only [posPart]
  split
  · exact CoefTail.zero_readsBeforeCeiling
  · exact hx a

theorem euler_readsBeforeCeiling {x : TailSeries C D i hi} (hx : x.ReadsBeforeCeiling) : x.euler.ReadsBeforeCeiling := by
  intro a
  dsimp only [euler]
  split
  · exact CoefTail.cast_readsBeforeCeiling (CoefTail.mul_readsBeforeCeiling CoefTail.const_readsBeforeCeiling (hx a))
  · exact CoefTail.zero_readsBeforeCeiling

theorem mul_readsBeforeCeiling {x y : TailSeries C D i hi} {control : x.ProductControl y} (hx : x.ReadsBeforeCeiling)
    (hy : y.ReadsBeforeCeiling) : (x.mul y control).ReadsBeforeCeiling := by
  intro a
  apply CoefTail.sum_readsBeforeCeiling
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  exact CoefTail.cast_readsBeforeCeiling (CoefTail.mul_readsBeforeCeiling (hx _) (hy _))

theorem pow_readsBeforeCeiling {x : TailSeries C D i hi} (hx : x.ReadsBeforeCeiling) :
    ∀ (n : ℕ) (control : x.PowerControl n), (x.pow n control).ReadsBeforeCeiling := by
  intro n
  induction n with
  | zero => exact fun _ => constant_readsBeforeCeiling 1
  | succ n ih => exact fun control => mul_readsBeforeCeiling (control := control.2 control.1) (ih control.1) hx

theorem locSum_readsBeforeCeiling {s : ℕ → TailSeries C D i hi} {δ : ℝ} {hδ : 0 < δ}
    {hs : ∀ n, ∀ a ∈ (s n).support, n * δ ≤ a} (h : ∀ n, (s n).ReadsBeforeCeiling) : (locSum s δ hδ hs).ReadsBeforeCeiling := by
  intro a
  apply CoefTail.sum_readsBeforeCeiling
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  exact h q a

theorem geom_readsBeforeCeiling {x : TailSeries C D i hi} {hx : x.Positive} {control : ∀ n, x.PowerControl n}
    (h : x.ReadsBeforeCeiling) : (x.geom hx control).ReadsBeforeCeiling :=
  locSum_readsBeforeCeiling fun n => pow_readsBeforeCeiling h n (control n)

theorem exp_readsBeforeCeiling {x : TailSeries C D i hi} {hx : x.Positive} {control : ∀ n, x.PowerControl n}
    (h : x.ReadsBeforeCeiling) : (x.exp hx control).ReadsBeforeCeiling :=
  locSum_readsBeforeCeiling fun n => scale_readsBeforeCeiling _ (pow_readsBeforeCeiling h n (control n))

end TailSeries

end SeriesC

#print axioms productTailCoreOf_readsItems
#print axioms productTailCoreOf_readsBeforeCeiling
#print axioms TailSeries.geom_readsItems
#print axioms TailSeries.exp_readsBeforeCeiling

end Hilbert16.OwningSymbols
