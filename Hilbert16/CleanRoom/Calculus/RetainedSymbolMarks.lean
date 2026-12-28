import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeGerms
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RetainedSymbolGerms
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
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
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.IndependentDerivatives.SourceControls.ZeroTail
import Hilbert16.OwningSymbols.BackgroundAtlas
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.BandTailItems
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.BandAtlas
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
import Hilbert16.OwningSymbols.Pending.FreeSymbolAtlas
import Hilbert16.OwningSymbols.Pending.PreparedSubtreeTail
import Hilbert16.OwningSymbols.Pending.TailCongr
import Hilbert16.OwningSymbols.Pending.TailConst
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.Pending.TailZero
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.SumAtlasDef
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
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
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
/-! # The retained owning symbols keep the marks of their terminal raws

The terminal raws of the tails of the calculus are constants, ordinary coefficients, global zero functions, sums and raw
products of terminal raws, independent jets and the raws of the backgrounds of the scalar at the leaves; each of them has, for
every representative and every mark, a representative at that mark with the same domain and values, when the backgrounds of
the scalar have. The only chosen atlases among them are the restricted background atlases and the atlases of the free nodes:
off their roots their representatives cover the whole space (`RestrictedDomains`, `FreeDomains`). Under these, descending
from the last band, every retained owning symbol keeps the marks of its terminal raws (`retainedSymbols_marks`).
Source: `03-separation.tex:101–103,1107–1115`; `04-calculus.tex:90–109,141–158,245–313,315–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Generic

variable {d : ℕ}

/-- A function with a representative over the whole space at every mark, all over the whole space with the same values,
keeps its marks. -/
theorem marksFree_of_cover {g : LiftedFunction Tag d} (cover : ∀ t, ∃ r, g.tag r = t ∧ g.domain r = univ)
    (all : ∀ r, g.domain r = univ) (value : ∀ r r' x, g.value r x = g.value r' x) : MarksFree g := by
  intro r t
  obtain ⟨r', ht, hd⟩ := cover t
  exact ⟨r', ht, hd.trans (all r).symm, funext fun x => value r' r x⟩

end Generic

section Atlases

variable {C : PacketCore Tag F n b}

/-- The representatives of the restricted background atlases off their prefixes cover the whole space. -/
def RestrictedDomains (C : PacketCore Tag F n b) : Prop :=
  ∀ (l p : Fin m) (π : Space p.val) (sign : Bool) (α : PacketLabel m), ¬ UnderPrefix p π α →
    ∀ r : ((restrictedAtlas C l p π).raw sign α).Representative, ((restrictedAtlas C l p π).raw sign α).domain r = univ

/-- The retained restricted background uses global zero representatives outside the prefix.
Source: `04-calculus.tex:141–158`. -/
theorem restrictedDomains (C : PacketCore Tag F n b) : RestrictedDomains C :=
  restrictedAtlas_other_domain C

/-- The terminal raws of an atlas keep the marks when those of the backgrounds of the scalar do, given the domains of the
restricted background atlases. Source: `03-separation.tex:101–103`; `04-calculus.tex:90–109,141–158`. -/
def AtlasMarks (C : PacketCore Tag F n b) (V : PacketAtlas Tag F n b) : Prop :=
  (∀ l, TerminalMarksFree (C.backgroundAtlas l)) → RestrictedDomains C → TerminalMarksFree V

theorem terminalMarks_of {V : PacketAtlas Tag F n b} (h : ∀ sign ν, MarksFree (V.raw sign (PacketLabel.leaf m ν))) :
    TerminalMarksFree V := h

variable {D : PacketData C} {p : Fin m}

theorem leaf_ne_band (ν : Space m) {q : Fin m} {π : Space q.val} : PacketLabel.leaf m ν ≠ ⟨q.castSucc, π⟩ := by
  intro h
  have := congrArg (fun γ : PacketLabel m => γ.1.val) h
  simp only [PacketLabel.leaf, Fin.val_last, Fin.val_castSucc] at this
  have := q.isLt
  omega

theorem zeroTailCoreOf_marks (π : Space p.val) : AtlasMarks C (OwningSymbols.zeroTailCoreOf C D p π).atlas :=
  fun _ _ => terminalMarks_of fun _ _ => marksFree_constant _

theorem zeroTailCoreOf_marks' (π : Space p.val) : AtlasMarks C (IndependentDerivatives.zeroTailCoreOf C D p π).atlas :=
  fun _ _ => terminalMarks_of fun _ _ => marksFree_constant _

theorem constTailCoreOf_marks (π : Space p.val) (c : ℂ) : AtlasMarks C (constTailCoreOf C D p π c).atlas :=
  fun _ _ => terminalMarks_of fun _ _ => marksFree_constant _

theorem sumTailCoreOf_marks {π : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    {T₁ : PacketTailCore C D p π g} {T₂ : PacketTailCore C D p π h} (h₁ : AtlasMarks C T₁.atlas)
    (h₂ : AtlasMarks C T₂.atlas) : AtlasMarks C (sumTailCoreOf T₁ T₂).atlas := by
  intro bg hR
  refine terminalMarks_of fun sign ν => ?_
  change MarksFree ((sumAtlas T₁.atlas T₂.atlas).raw sign (PacketLabel.leaf m ν))
  rw [(sumAtlas_spec T₁.atlas T₂.atlas).2 sign _]
  exact marksFree_add (h₁ bg hR sign ν) (h₂ bg hR sign ν)

open Classical in
theorem normalTailCoreOf_marks {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g}
    (hT : AtlasMarks C T.atlas) : AtlasMarks C (normalTailCoreOf T).atlas := by
  intro bg hR
  refine terminalMarks_of fun sign ν => ?_
  show MarksFree (if OnPrefixPath p π (PacketLabel.leaf m ν) then T.atlas.raw sign (PacketLabel.leaf m ν) else _)
  split_ifs
  · exact hT bg hR sign ν
  · exact fun r t => ⟨t, rfl, rfl, rfl⟩

theorem productTailCoreOf_marks {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    {T₁ : PacketTailCore C D p π g} {T₂ : PacketTailCore C D p π' h} {hπ : ∀ l, 0 ≤ π l} {hπ' : ∀ l, 0 ≤ π' l}
    {control : TailProductControl T₁ T₂} (h₁ : AtlasMarks C T₁.atlas) (h₂ : AtlasMarks C T₂.atlas) :
    AtlasMarks C (productTailCoreOf T₁ T₂ hπ hπ' control).atlas := by
  intro bg hR
  refine terminalMarks_of fun sign ν => ?_
  have n₁ := normalTailCoreOf_marks h₁ bg hR sign
  have n₂ := normalTailCoreOf_marks h₂ bg hR sign
  change MarksFree ((productAtlas (normalTailCoreOf_spec T₁).2.1 (normalTailCoreOf_spec T₂).2.1).raw sign
    ⟨Fin.last m, ν⟩)
  rw [(productAtlas_spec (normalTailCoreOf_spec T₁).2.1 (normalTailCoreOf_spec T₂).2.1).2.2 sign (Fin.last m) ν
    (leaf_ne_band ν)]
  exact marksFree_rawProduct (fun pr => n₁ _) (fun pr => n₂ _)

end Atlases

section Coefficients

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}

/-- A coefficient tail has the marks of the scalar when its tail does. -/
def CoefMarks {π : Space p.val} (x : CoefTail C D p π) : Prop := AtlasMarks C x.tail.atlas

theorem CoefTail.zero_marks {π : Space p.val} : CoefMarks (CoefTail.zero C D p π) := zeroTailCoreOf_marks π

theorem CoefTail.const_marks {π : Space p.val} {c : ℂ} : CoefMarks (CoefTail.const C D p π c) := constTailCoreOf_marks π c

theorem CoefTail.cast_marks {π π' : Space p.val} {h : π = π'} {x : CoefTail C D p π} (hx : CoefMarks x) :
    CoefMarks (CoefTail.cast h x) := by
  subst h
  exact hx

theorem CoefTail.add_marks {π : Space p.val} {x y : CoefTail C D p π} (hx : CoefMarks x) (hy : CoefMarks y) :
    CoefMarks (x.add y) := sumTailCoreOf_marks hx hy

theorem CoefTail.mul_marks {π π' : Space p.val} {x : CoefTail C D p π} {y : CoefTail C D p π'} {hπ : ∀ l, 0 ≤ π l}
    {hπ' : ∀ l, 0 ≤ π' l} {control : TailProductControl x.tail y.tail} (hx : CoefMarks x) (hy : CoefMarks y) :
    CoefMarks (x.mul y hπ hπ' control) :=
  productTailCoreOf_marks (hπ := hπ) (hπ' := hπ') (control := control) hx hy

theorem CoefTail.sum_marks {π : Space p.val} {xs : List (CoefTail C D p π)} (h : ∀ x ∈ xs, CoefMarks x) :
    CoefMarks (CoefTail.sum xs) := by
  induction xs with
  | nil => exact CoefTail.zero_marks
  | cons x xs ih =>
    exact CoefTail.add_marks (h x (List.mem_cons.mpr (Or.inl rfl))) (ih fun z hz => h z (List.mem_cons.mpr (Or.inr hz)))

end Coefficients

section Series

variable {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/-- A tail series whose coefficient tails have the marks of the scalar. -/
def SeriesMarks (x : TailSeries C D i hi) : Prop := ∀ a, CoefMarks (x.coef a)

theorem TailSeries.zero_marks : SeriesMarks (TailSeries.zero C D i hi) := fun _ => CoefTail.zero_marks

theorem TailSeries.add_marks {x y : TailSeries C D i hi} (hx : SeriesMarks x) (hy : SeriesMarks y) :
    SeriesMarks (x.add y) :=
  fun a => CoefTail.add_marks (hx a) (hy a)

theorem TailSeries.listSum_marks (xs : List (TailSeries C D i hi)) (h : ∀ x ∈ xs, SeriesMarks x) :
    SeriesMarks (TailSeries.listSum C D i hi xs) := by
  induction xs with
  | nil => exact TailSeries.zero_marks
  | cons x xs ih =>
    exact TailSeries.add_marks (h x (List.mem_cons.mpr (Or.inl rfl))) (ih fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))

theorem TailSeries.later_marks {y : CoefTail C D ⟨i.val + 1, hi⟩ 0} (hy : CoefMarks y) : SeriesMarks (TailSeries.later y) := by
  intro a
  dsimp only [TailSeries.later]
  split
  · exact CoefTail.cast_marks hy
  · exact CoefTail.zero_marks

theorem TailSeries.constant_marks (c : ℂ) : SeriesMarks (TailSeries.constant C D i hi c) :=
  TailSeries.later_marks CoefTail.const_marks

theorem TailSeries.scale_marks (c : ℂ) {x : TailSeries C D i hi} (hx : SeriesMarks x) : SeriesMarks (x.scale c) := by
  intro a
  dsimp only [TailSeries.scale]
  split
  · exact CoefTail.cast_marks (CoefTail.mul_marks CoefTail.const_marks (hx a))
  · exact CoefTail.zero_marks

theorem TailSeries.posPart_marks {x : TailSeries C D i hi} (hx : SeriesMarks x) : SeriesMarks x.posPart := by
  intro a
  dsimp only [TailSeries.posPart]
  split
  · exact CoefTail.zero_marks
  · exact hx a

theorem TailSeries.euler_marks {x : TailSeries C D i hi} (hx : SeriesMarks x) : SeriesMarks x.euler := by
  intro a
  dsimp only [TailSeries.euler]
  split
  · exact CoefTail.cast_marks (CoefTail.mul_marks CoefTail.const_marks (hx a))
  · exact CoefTail.zero_marks

theorem TailSeries.mul_marks {x y : TailSeries C D i hi} {control : x.ProductControl y} (hx : SeriesMarks x)
    (hy : SeriesMarks y) : SeriesMarks (x.mul y control) := by
  intro a
  apply CoefTail.sum_marks
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  exact CoefTail.cast_marks (CoefTail.mul_marks (hx _) (hy _))

theorem TailSeries.pow_marks {x : TailSeries C D i hi} (hx : SeriesMarks x) :
    ∀ (n : ℕ) (control : x.PowerControl n), SeriesMarks (x.pow n control) := by
  intro n
  induction n with
  | zero => exact fun _ => TailSeries.constant_marks 1
  | succ n ih => exact fun control => TailSeries.mul_marks (control := control.2 control.1) (ih control.1) hx

theorem TailSeries.locSum_marks {s : ℕ → TailSeries C D i hi} {δ : ℝ} {hδ : 0 < δ}
    {hs : ∀ n, ∀ a ∈ (s n).support, n * δ ≤ a} (h : ∀ n, SeriesMarks (s n)) :
    SeriesMarks (TailSeries.locSum s δ hδ hs) := by
  intro a
  apply CoefTail.sum_marks
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  exact h q a

theorem TailSeries.geom_marks {x : TailSeries C D i hi} {hx : x.Positive} {control : ∀ n, x.PowerControl n}
    (h : SeriesMarks x) : SeriesMarks (x.geom hx control) :=
  TailSeries.locSum_marks fun n => TailSeries.pow_marks h n (control n)

theorem TailSeries.exp_marks {x : TailSeries C D i hi} {hx : x.Positive} {control : ∀ n, x.PowerControl n}
    (h : SeriesMarks x) : SeriesMarks (x.exp hx control) :=
  TailSeries.locSum_marks fun n => TailSeries.scale_marks _ (TailSeries.pow_marks h n (control n))

end Series

section Leaves

variable {C : PacketCore Tag F n b} {D : PacketData C}

open private graftedBandAtlas graftedPacketAtlas graftedRaw zeroLiftedFunction from
  Hilbert16.OwningSymbols.Pending.BandAtlas in
/-- The grafted band atlas keeps the marks when its child tails do: its other terminal raws are global zero functions. -/
theorem graftBand_marks {i : Fin m} {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (hchild : ∀ a, AtlasMarks C (BD.tail a).atlas) :
    AtlasMarks C (Hilbert16.RetestCompatibility.DerivativePassive.graftBand BD).atlas := by
  classical
  intro bg hR
  refine terminalMarks_of fun sign ν => ?_
  change MarksFree (graftedRaw BD sign (PacketLabel.leaf m ν))
  unfold graftedRaw
  split_ifs with hroot hc
  · exact absurd hroot (leaf_ne_band ν)
  · exact hchild _ bg hR sign ν
  · exact fun r t => ⟨t, rfl, rfl, rfl⟩

theorem bandTailCoreOf_marks {i : Fin m} {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA) (e : BA = Hilbert16.RetestCompatibility.DerivativePassive.graftBand BD)
    (hchild : ∀ a, AtlasMarks C (BD.tail a).atlas) : AtlasMarks C (bandTailCoreOf BA RE).atlas := by
  subst e
  exact graftBand_marks BD hchild

theorem backgroundTailCoreOf_marks (l p : Fin m) (π : Space p.val) :
    AtlasMarks C (backgroundTailCoreOf C D l p π).atlas := by
  intro bg hR
  refine terminalMarks_of fun sign ν => ?_
  change MarksFree ((restrictedAtlas C l p π).raw sign (PacketLabel.leaf m ν))
  by_cases h : UnderPrefix p π (PacketLabel.leaf m ν)
  · rw [(restrictedAtlas_spec C l p π).1 sign _ h]
    exact bg l sign ν
  · have other := (restrictedAtlas_spec C l p π).2.1 sign _ h
    exact marksFree_of_cover other.1 (hR l p π sign _ h) (fun r r' x => by rw [other.2 r x, other.2 r' x])

theorem prefixTailCoreOf_marks {p : Fin m} {π : Space p.val} {root : Bool → LiftedFunction Tag (n + k)}
    {T : PacketTailCore C D p π root} (h : AtlasMarks C T.atlas) : AtlasMarks C (prefixTailCoreOf T).atlas := h

theorem backgroundReachableTailCoreOf_marks (l p : Fin m) (π : Space p.val) :
    AtlasMarks C (backgroundReachableTailCoreOf C D l p π).atlas :=
  prefixTailCoreOf_marks (backgroundTailCoreOf_marks l p π)

theorem backgroundCoef_marks (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (a : ℝ) :
    CoefMarks (backgroundCoef C D i hi l a) :=
  backgroundReachableTailCoreOf_marks l _ _

theorem backgroundCoefOf_marks (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (a : ℝ) :
    CoefMarks (backgroundCoefOf C D i hi l a) :=
  backgroundReachableTailCoreOf_marks l _ _

theorem backgroundSeries_marks (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) :
    SeriesMarks (backgroundSeries C D i hi l) := by
  intro a
  dsimp only [backgroundSeries]
  split
  · exact backgroundCoef_marks i hi l a
  · exact CoefTail.zero_marks


open private congrAtlas congrRaw from Hilbert16.OwningSymbols.Pending.TailCongr in
theorem congrTailCoreOf_marks {p : Fin m} {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    {T : PacketTailCore C D p π g} {hp : 0 < p.val} {hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign)}
    {hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val}
    {hform : ∀ sign, ∃ f : Hilbert16.Blueprint.PacketFormula C, LocalPacketFormula C (g' sign) f}
    (h : AtlasMarks C T.atlas) : AtlasMarks C (congrTailCoreOf T hp hg hind hform).atlas := by
  classical
  intro bg hR
  refine terminalMarks_of fun sign ν => ?_
  change MarksFree (congrRaw T.atlas p π g' sign (PacketLabel.leaf m ν))
  unfold congrRaw
  split_ifs with hr
  · exact absurd hr (leaf_ne_band ν)
  · exact h bg hR sign ν

open private restrictedPacketAtlas restrictedRaw from Hilbert16.OwningSymbols.Pending.PreparedSubtreeTail in
theorem displayedMonomialTailCoreOf_marks (p : Fin m) (hp : 0 < p.val) (gamma : Space m)
    (hgamma : ∀ j : Fin m, j.val < p.val → gamma j = 0)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l)) :
    AtlasMarks C (displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep).atlas := by
  classical
  intro bg hR
  refine terminalMarks_of fun sign ν => ?_
  change MarksFree (restrictedRaw (Hilbert16.ExponentialMonomial.displayedCore F C gamma scaleCoeff scaleRep).toPacketAtlas
    p 0 sign (PacketLabel.leaf m ν))
  unfold restrictedRaw
  split_ifs with hu
  · change MarksFree (Hilbert16.ExponentialMonomial.displayedRaw F C gamma scaleCoeff scaleRep sign (PacketLabel.leaf m ν))
    have h0 : (PacketLabel.leaf m ν).1.val ≠ 0 := by
      simp only [PacketLabel.leaf, Fin.val_last]
      have := p.isLt
      omega
    rw [Hilbert16.ExponentialMonomial.displayedRaw_of_leaf F C gamma scaleCoeff scaleRep sign _ rfl h0]
    exact fun r t => ⟨t, rfl, rfl, rfl⟩
  · exact fun r t => ⟨t, rfl, rfl, rfl⟩

end Leaves

section Derivatives

variable {C : PacketCore Tag F n b} {D : PacketData C}

/-- A derivative tail keeps the marks when the tail and the symbols do. -/
theorem derivativeTailCoreOf_marks {p : Fin m} {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
    {T : PacketTailCore C D p π g} {slot : ComplexDerivativeSlot (n + k)}
    {σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot}
    {hroot : ∀ sign, reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt p.isLt) π} {control : DerivativeProductControl T slot σ}
    (hT : AtlasMarks C T.atlas) (hσ : ∀ q h, AtlasMarks C (σ q h).atlas) :
    AtlasMarks C (derivativeTailCoreOf T slot σ hroot control).atlas := by
  intro bg hR
  refine terminalMarks_of fun sign ν => ?_
  change MarksFree ((derivAtlas T slot σ).raw sign (PacketLabel.leaf m ν))
  rw [(derivAtlas_spec T slot σ).2.2.2 sign _]
  refine derivRaw_marksFree _ _ _ _ slot sign (fun μ => hT bg hR sign μ) (fun q μ => ?_) ν
  dsimp only [symAtlas]
  split
  · exact hσ _ _ bg hR sign μ
  · exact hT bg hR sign μ

variable (i : Fin m) (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)

theorem derivativeCoefOf_marks (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m) (a : ℝ)
    (hσ : ∀ q h, AtlasMarks C (σ q h slot).atlas) : CoefMarks (derivativeCoefOf C D i hi slot σ hsource l a) :=
  derivativeTailCoreOf_marks (hroot := (backgroundCoefOf_spec C D i hi l a).2.1)
    (control := derivativeCoefControl C D i hi slot σ l a hsource) (backgroundCoefOf_marks i hi l a) (fun q h => hσ q h)

theorem derivativeSeries_marks (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m)
    (hσ : ∀ q h, AtlasMarks C (σ q h slot).atlas) : SeriesMarks (derivativeSeries C D i hi slot σ hsource l) := by
  intro a
  dsimp only [derivativeSeries]
  split
  · exact derivativeCoefOf_marks i hi slot σ hsource l a hσ
  · exact CoefTail.zero_marks


end Derivatives

section SymbolBands

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)

theorem rateIncrement_marks (Z : Fin m → TailSeries C D i hi) (hZ : ∀ q, SeriesMarks (Z q)) (l : Fin m) :
    SeriesMarks (rateIncrement C D i hi Z l) := by
  refine TailSeries.add_marks (TailSeries.listSum_marks _ ?_) (TailSeries.posPart_marks (backgroundSeries_marks i hi l))
  intro x hx
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
  exact TailSeries.scale_marks _ (TailSeries.posPart_marks (hZ q))

theorem scaleDescent_marks (later : LaterScaleSeries C D i hi) (hlater : ∀ l hl hdep, SeriesMarks (later l hl hdep).val) :
    ∀ d l, SeriesMarks (scaleDescent C D i hi later d l).val := by
  intro d
  induction d with
  | zero => exact fun _ => TailSeries.zero_marks
  | succ d ih =>
    intro l
    dsimp only [scaleDescent]
    split
    · generalize_proofs
      exact TailSeries.mul_marks (control := by assumption) (hlater _ _ _)
        (TailSeries.exp_marks (hx := by assumption) (control := by assumption) (rateIncrement_marks C D i hi _ ih l))
    · exact TailSeries.zero_marks

variable (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
  (hsource : LaterSlotSources C D i hi slot σ)

theorem affineDescent_marks (later : LaterScaleSeries C D i hi) (hlater : ∀ l hl hdep, SeriesMarks (later l hl hdep).val)
    (hσ : ∀ q h, AtlasMarks C (σ q h slot).atlas) :
    ∀ d l, SeriesMarks (affineDescent C D i hi slot σ hsource later d l).val.1 ∧
      SeriesMarks (affineDescent C D i hi slot σ hsource later d l).val.2 := by
  intro d
  induction d with
  | zero => exact fun _ => ⟨TailSeries.zero_marks, TailSeries.zero_marks⟩
  | succ d ih =>
    intro l
    dsimp only [affineDescent]
    split
    · exact ⟨TailSeries.constant_marks _, TailSeries.zero_marks⟩
    · have hA : ∀ x ∈ ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (affineDescent C D i hi slot σ hsource later d q).val.1),
          SeriesMarks x := by
        intro x hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        exact TailSeries.scale_marks _ (ih q).1
      have hB : ∀ x ∈ ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (affineDescent C D i hi slot σ hsource later d q).val.2),
          SeriesMarks x := by
        intro x hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        exact TailSeries.scale_marks _ (ih q).2
      generalize_proofs
      exact ⟨TailSeries.mul_marks (control := by assumption) (scaleDescent_marks C D i hi later hlater m l)
          (TailSeries.add_marks (TailSeries.listSum_marks _ hA) (derivativeSeries_marks i hi slot σ hsource l hσ)),
        TailSeries.mul_marks (control := by assumption) (scaleDescent_marks C D i hi later hlater m l)
          (TailSeries.add_marks (TailSeries.listSum_marks _ hB)
            (TailSeries.scale_marks _ (TailSeries.euler_marks (backgroundSeries_marks i hi l))))⟩

theorem symbolDescent_marks (later : LaterScaleSeries C D i hi) (hlater : ∀ l hl hdep, SeriesMarks (later l hl hdep).val)
    (hσ : ∀ q h, AtlasMarks C (σ q h slot).atlas) :
    SeriesMarks (symbolDescent C D i hi slot σ hsource later).val := by
  have h := affineDescent_marks C D i hi slot σ hsource later hlater hσ m i
  dsimp only [symbolDescent]
  generalize_proofs
  exact TailSeries.scale_marks _ (TailSeries.mul_marks (control := by assumption) h.1
    (TailSeries.geom_marks (hx := by assumption) (control := by assumption) h.2))

end SymbolBands

section Retained

open Hilbert16.RetestCompatibility.DerivativePassive

variable (C : PacketCore Tag F n b) (D : PacketData C)

open private lastExpAtlas lastExpRaw lastExpSeries mkLeafFn LeafFnRep LeafFnRep.mk LeafFnRep.rep leafRepDomain
  LeafCoef.fn from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast in
/-- The terminal exponential tail keeps the marks: its terminal raws are formed from the raws of the background at the
leaves. -/
theorem expBackgroundLastTailCoreOf_marks (p : Fin m) (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    AtlasMarks C (expBackgroundLastTailCoreOf C D p hp0 hlast l).atlas := by
  classical
  intro bg hR
  refine terminalMarks_of fun sign ν => ?_
  change MarksFree (lastExpRaw C p l sign (PacketLabel.leaf m ν))
  unfold lastExpRaw
  split_ifs with h1 h2
  · exact absurd h1 (leaf_ne_band ν)
  · show MarksFree (mkLeafFn C p l sign _ _)
    intro r t
    choose rep htag hdom _ using fun b₀ hb₀ => bg l sign _ (LeafFnRep.rep r b₀ hb₀) t
    refine ⟨LeafFnRep.mk t rep htag, rfl, ?_, rfl⟩
    change leafRepDomain C p l sign _ _ (LeafFnRep.mk t rep htag) = leafRepDomain C p l sign _ _ r
    unfold leafRepDomain
    simp only [hdom]
  · exact marksFree_constant _

theorem expBackgroundSeries_marks (p : Fin m) (hp : p.val + 1 < m) (l : Fin m) (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next) (hI : CoefMarks next) :
    SeriesMarks (expBackgroundSeries C D p hp l next control) := by
  dsimp only [expBackgroundSeries]
  generalize_proofs
  exact TailSeries.mul_marks (control := by assumption) (TailSeries.later_marks hI)
    (TailSeries.exp_marks (hx := by assumption) (control := by assumption)
      (TailSeries.posPart_marks (backgroundSeries_marks p hp l)))

theorem retainedExpStep_marks (p : Fin m) (hp : p.val + 1 < m) (hp0 : 0 < p.val) (l : Fin m)
    (next : CoefTail C D (nextBand p hp) 0) (control : ExpBackgroundProductControl C D p hp l next)
    (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l)) (hI : CoefMarks next) :
    AtlasMarks C (retainedExpStep C D p hp hp0 l next control hnext).atlas :=
  bandTailCoreOf_marks _ _ rfl (fun a => expBackgroundSeries_marks C D p hp l next control hI a)

/-- Every retained exponential coefficient has the marks of the scalar. -/
theorem retainedExpCoef_marks (p : Fin m) (hp0 : 0 < p.val) (l : Fin m) : CoefMarks (retainedExpCoef C D p hp0 l) := by
  by_cases hlast : p.val + 1 = m
  · change AtlasMarks C (retainedExpWithSources C D p hp0 l).val.atlas
    rw [retainedExpWithSources.eq_def, dite_cond_eq_true (eq_true hlast)]
    exact expBackgroundLastTailCoreOf_marks C D p hp0 hlast l
  · have hp : p.val + 1 < m := by have := p.isLt; omega
    have ih := retainedExpCoef_marks (nextBand p hp) (Nat.succ_pos _) l
    change AtlasMarks C (retainedExpCoef C D p hp0 l).tail.atlas
    rw [retainedExpCoef_step_tail C D p hp0 hp l]
    exact retainedExpStep_marks C D p hp hp0 l _ _ rfl ih
termination_by m - p.val

theorem tailCore_cast_marks {p : Fin m} {π π' : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
    (h : π = π') {T : PacketTailCore C D p π g} (hT : AtlasMarks C T.atlas) :
    AtlasMarks C (h ▸ T : PacketTailCore C D p π' g).atlas := by
  subst h
  exact hT

theorem retainedMonomialCoef_marks (p : Fin m) (hp : 0 < p.val) (γ : Space m)
    (hγ : ∀ j : Fin m, j.val < p.val → γ j = 0) : CoefMarks (retainedMonomialCoef C D p hp γ hγ) :=
  displayedMonomialTailCoreOf_marks p hp γ hγ _ _

theorem retainedScaleMonomial_marks (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) :
    CoefMarks (retainedScaleMonomial C D p l hp hl) :=
  retainedMonomialCoef_marks C D p hp (Hilbert16.ExponentialMonomial.laterShiftExponent F l 1)
    (fun j hj => Hilbert16.ExponentialMonomial.laterShiftExponent_early F l j 1 (Fin.le_iff_val_le_val.mpr (by omega)))

theorem retainedScaleProduct_marks (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1)
    (hdep : l ∉ Set.range F.freeNode)
    (Texp : PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)))
    (Tmon : PacketTailCore C D p 0 (fun sign => bandMonomial C sign p (Hilbert16.ExponentialMonomial.laterShiftExponent F l 1)))
    (control : TailProductControl Texp Tmon) (hE : AtlasMarks C Texp.atlas) (hM : AtlasMarks C Tmon.atlas) :
    AtlasMarks C (retainedScaleProduct C D p l hp hl hdep Texp Tmon control).atlas := by
  have hP := tailCore_cast_marks C D (add_zero (0 : Space p.val))
    (productTailCoreOf_marks (hπ := fun _ => le_rfl) (hπ' := fun _ => le_rfl) (control := control) hE hM)
  dsimp only [retainedScaleProduct]
  exact congrTailCoreOf_marks hP

theorem retainedScaleCoef_marks (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) (hdep : l ∉ Set.range F.freeNode) :
    CoefMarks (retainedScaleCoef C D p l hp hl hdep) := by
  change AtlasMarks C (retainedScaleProduct C D p l hp hl hdep (retainedExpCoef C D p hp l).tail
    (retainedScaleMonomial C D p l hp hl).tail (retainedScaleControl C D p l hp hl)).atlas
  exact retainedScaleProduct_marks C D p l hp hl hdep _ _ (retainedScaleControl C D p l hp hl)
    (retainedExpCoef_marks C D p hp l) (retainedScaleMonomial_marks C D p l hp hl)

theorem retainedScaleSeries_marks (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (hl : i ≤ l)
    (hdep : l ∉ Set.range F.freeNode) : SeriesMarks (retainedScaleSeries C D i hi l hl hdep) :=
  TailSeries.later_marks (retainedScaleCoef_marks C D (nextBand i hi) l (Nat.succ_pos _)
    (by have := Fin.le_iff_val_le_val.mp hl; change i.val + 1 ≤ l.val + 1; omega) hdep)

theorem retainedSymbolSeries_marks (i : Fin m) (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
    (hsource : LaterSlotSources C D i hi slot σ) (hσ : ∀ q h, AtlasMarks C (σ q h slot).atlas) :
    SeriesMarks (retainedSymbolSeries C D i hi slot σ hsource) :=
  symbolDescent_marks C D i hi slot σ hsource _ (fun l hl hdep => retainedScaleSeries_marks C D i hi l hl hdep) hσ


/-- The representatives of the atlases of the free nodes off their roots cover the whole space. -/
def FreeDomains : Prop :=
  ∀ (j : Fin m) (slot : ComplexDerivativeSlot (n + k)), j ∈ Set.range F.freeNode → ∀ (sign : Bool) (α : PacketLabel m),
    α ≠ ⟨j.castSucc, 0⟩ → ∀ r : ((retainedOwningTail C D j slot).atlas.raw sign α).Representative,
      ((retainedOwningTail C D j slot).atlas.raw sign α).domain r = univ

/-- The retained free-node atlas uses global constant representatives away from its owning root.
Source: `04-calculus.tex:356–363`. -/
theorem freeDomains : FreeDomains C D := by
  intro j slot free
  rw [retainedOwningTail_free C D j slot free]
  exact (freeSymbolAtlas_exists C j slot free.choose free.choose_spec).some.other_domain

/-- Every retained owning tail keeps the marks of its terminal raws, given the domains of the free atlases. -/
theorem retainedOwningTail_marks (free : FreeDomains C D) (j : Fin m) (slot : ComplexDerivativeSlot (n + k)) :
    AtlasMarks C (retainedOwningTail C D j slot).atlas := by
  by_cases hj : j ∈ Set.range F.freeNode
  · intro _ _
    refine terminalMarks_of fun sign ν => ?_
    have e := retainedOwningTail_free C D j slot hj
    have hne : PacketLabel.leaf m ν ≠ ⟨j.castSucc, 0⟩ := leaf_ne_band ν
    refine marksFree_of_cover ?_ (free j slot hj sign _ hne) ?_
    · rw [e]
      exact FreeSymbolAtlas.other_cover _ sign _ hne
    · rw [e]
      intro r r' x
      exact (FreeSymbolAtlas.other_value _ sign _ hne r x).trans (FreeSymbolAtlas.other_value _ sign _ hne r' x).symm
  · have hi := dependent_has_next j hj
    rw [retainedOwningTail_dependent C D j slot hi hj]
    change AtlasMarks C (retainedDependent C D j slot hi hj _ (retainedLaterSources C D j hi slot)).atlas
    rw [retainedDependent_atlas]
    refine graftBand_marks _ (fun a => ?_)
    exact retainedSymbolSeries_marks C D j hi slot _ (retainedLaterSources C D j hi slot)
      (fun q h => retainedOwningTail_marks free q slot) a
termination_by m - j.val
decreasing_by
  have hqv := Fin.le_iff_val_le_val.mp ‹nextBand j _ ≤ q›
  change j.val + 1 ≤ q.val at hqv
  have := j.isLt
  have := q.isLt
  omega

/-- Every retained owning symbol keeps the marks of its terminal raws when the backgrounds of the scalar do, given the
domains of the chosen free and restricted atlases. Source: `03-separation.tex:101–103`; `04-calculus.tex:90–109,315–402`. -/
theorem retainedSymbols_marks (free : FreeDomains C D) (j : Fin m) (slot : ComplexDerivativeSlot (n + k)) :
    AtlasMarks C (retainedSymbols C D j slot).atlas :=
  retainedOwningTail_marks C D free j slot

end Retained

#print axioms productTailCoreOf_marks
#print axioms graftBand_marks
#print axioms displayedMonomialTailCoreOf_marks
#print axioms expBackgroundLastTailCoreOf_marks
#print axioms retainedSymbols_marks

end Hilbert16.CleanRoom.JointGrowth
