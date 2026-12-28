import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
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
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsListItems
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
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
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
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
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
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
import Hilbert16.PacketCalculus.CurrentMonomial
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
/-! # The retained owning symbols have the germs of the scalar, band by band

The raws of the tails of the calculus in one band are formed from the functions of the scalar in that band: its raws, the raws
of its backgrounds, its backgrounds and its logarithms, by sums, products, raw products, exponentials and independent jets,
or they are constants with a representative over the whole space at every mark. So wherever the scalar has the same germs in
a band at two marks, so have the raws of that depth of the zero, constant, sum, normal and product tails and of their algebra,
of the band, background, congruent, displayed monomial and derivative tails, of the exponential and scale coefficients and,
descending from the last band, of every retained owning symbol (`retainedSymbols_germs`). Hence the explicit derivative of a
member has the same germs in a band wherever the member has (`DerivativeRule.keptAtom_sameGerms_of_member`).
Source: `04-calculus.tex:90–109,141–158,223–241,245–313,315–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Generic

variable {d : ℕ} {t t' : Tag} {y : ComplexSpace d}

/-- A function with a representative over the whole space at every mark, all with the same values, has the same germs at
any two marks. -/
theorem sameGermAt_of_cover {g : LiftedFunction Tag d} (cover : ∀ t, ∃ r, g.tag r = t ∧ g.domain r = univ)
    (value : ∀ r r' x, g.value r x = g.value r' x) : SameGermAt g t t' y := by
  intro r
  obtain ⟨r', ht, hd⟩ := cover t'
  exact ⟨⟨r', by rw [hd]; exact mem_univ y, ht⟩, Eventually.of_forall fun x => value _ _ x⟩

theorem sameGermAt_exp {g : LiftedFunction Tag d} (hg : SameGermAt g t t' y) : SameGermAt (liftedExp g) t t' y := by
  intro r
  obtain ⟨r', h⟩ := hg ⟨r.representative, r.contains, r.same_lift⟩
  exact ⟨⟨r'.representative, r'.contains, r'.same_lift⟩, h.fun_comp Complex.exp⟩

end Generic

section Rooms

variable {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m} {t t' : Tag} {y : ComplexSpace (n + k)}

/-- A common room at the first mark has one at the second mark with the same germs of the logarithms. -/
theorem currentRoom_sameGerms (same : SameGerms C sign j t t' y) (R : CurrentRoom C sign j) (hR : R.lift = t)
    (hy : y ∈ R.domain) : ∃ R' : CurrentRoom C sign j, R'.lift = t' ∧ y ∈ R'.domain ∧
      (∀ i, (C.logarithm sign j i).value (R.logarithm i) =ᶠ[𝓝 y] (C.logarithm sign j i).value (R'.logarithm i)) ∧
      ∀ i, (C.background sign j i).value (R.background i) =ᶠ[𝓝 y] (C.background sign j i).value (R'.background i) := by
  have cover := (R.mem_domain y).mp hy
  choose lg hlg using fun i => same.logarithm i ⟨R.logarithm i, cover.1 i, (R.logarithm_lift i).trans hR⟩
  choose bg hbg using fun i => same.background i ⟨R.background i, cover.2 i, (R.background_lift i).trans hR⟩
  exact ⟨⟨t', fun i => (lg i).representative, fun i => (bg i).representative, fun i => (lg i).same_lift,
    fun i => (bg i).same_lift⟩, rfl, (CurrentRoom.mem_domain _ y).mpr ⟨fun i => (lg i).contains, fun i => (bg i).contains⟩,
    hlg, hbg⟩

theorem sameGermAt_bandMonomial (same : SameGerms C sign j t t' y) (γ : Space m) :
    SameGermAt (bandMonomial C sign j γ) t t' y := by
  intro r
  obtain ⟨R', hR', hy, h, -⟩ := currentRoom_sameGerms same r.representative r.same_lift r.contains
  refine ⟨⟨R', hy, hR'⟩, ?_⟩
  filter_upwards [Filter.eventually_all.mpr h] with x hx
  change Complex.exp (-∑ i, (γ i : ℂ) * Complex.exp ((C.logarithm sign j i).value (r.representative.logarithm i) x)) =
    Complex.exp (-∑ i, (γ i : ℂ) * Complex.exp ((C.logarithm sign j i).value (R'.logarithm i) x))
  simp only [hx]

theorem sameGermAt_owningDerivative (same : SameGerms C sign j t t' y) (slot : ComplexDerivativeSlot (n + k)) :
    SameGermAt (owningDerivativeFunction C sign j slot) t t' y := by
  intro r
  obtain ⟨R', hR', hy, h, -⟩ := currentRoom_sameGerms same r.representative r.same_lift r.contains
  refine ⟨⟨R', hy, hR'⟩, ?_⟩
  have hs : r.representative.scaleValue j =ᶠ[𝓝 y] R'.scaleValue j := (h j).fun_comp Complex.exp
  filter_upwards [independentJet_eventuallyEq hs [slot]] with x hx
  change -complexIndependentJet [slot] (r.representative.scaleValue j) x = -complexIndependentJet [slot] (R'.scaleValue j) x
  rw [hx]

theorem sameGermAt_taylorLifted (same : SameGerms C sign j t t' y) (terms : List (Hilbert16.ExponentialMonomial.TaylorTerm m j.val)) :
    SameGermAt (Hilbert16.ExponentialMonomial.taylorLifted C sign j terms) t t' y := by
  intro r
  have cover := (r.representative.mem_domain y).mp r.contains
  obtain ⟨R', hR', hy, hlog, hbg⟩ := currentRoom_sameGerms same r.representative.room r.same_lift cover.1
  choose fac hfac using fun f : Hilbert16.ExponentialMonomial.termFactors terms =>
    same.backgroundRaw f.1.1 ⟨j.castSucc, f.1.2⟩ rfl
      ⟨r.representative.factor f, cover.2 f, (r.representative.factor_lift f).trans r.same_lift⟩
  let R'' : Hilbert16.ExponentialMonomial.TaylorRoom C sign j terms :=
    ⟨R', fun f => (fac f).representative, fun f => (fac f).same_lift.trans hR'.symm⟩
  refine ⟨⟨R'', (Hilbert16.ExponentialMonomial.TaylorRoom.mem_domain _ y).mpr ⟨hy, fun f => (fac f).contains⟩, hR'⟩, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hlog, Filter.eventually_all.mpr hbg, Filter.eventually_all.mpr hfac]
    with x hl hb hf
  have key : ∀ τ (hτ : τ ∈ terms), r.representative.termValue x τ hτ = R''.termValue x τ hτ := by
    intro τ hτ
    have e1 : (τ.factors.attach.map fun f =>
          r.representative.factorValue x ⟨f.1, Hilbert16.ExponentialMonomial.mem_termFactors hτ f.2⟩) =
        τ.factors.attach.map fun f => R''.factorValue x ⟨f.1, Hilbert16.ExponentialMonomial.mem_termFactors hτ f.2⟩ :=
      List.map_congr_left fun f _ => hf _
    unfold Hilbert16.ExponentialMonomial.TaylorRoom.termValue
    rw [e1]
    simp only [R'', hl, hb]
  change (terms.attach.map fun τ => r.representative.termValue x τ.1 τ.2).sum =
    (terms.attach.map fun τ => R''.termValue x τ.1 τ.2).sum
  rw [List.map_congr_left fun τ _ => key τ.1 τ.2]

end Rooms

section Atlases

variable {C : PacketCore Tag F n b}

/-- In every band the raws of that depth of an atlas have the same germs at two marks wherever the scalar has.
Source: `04-calculus.tex:90–109,223–241`. -/
def AtlasGerms (C : PacketCore Tag F n b) (V : PacketAtlas Tag F n b) : Prop :=
  ∀ sign (j : Fin m) t t' y, SameGerms C sign j t t' y → ∀ β : PacketLabel m, β.1.val = j.val →
    SameGermAt (V.raw sign β) t t' y

variable {D : PacketData C} {p : Fin m}

/-- The root of a tail whose atlas has the germs of the scalar has them in its band. -/
theorem tailRoot_sameGermAt {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g}
    (hT : AtlasGerms C T.atlas) {sign : Bool} {t t' : Tag} {y : ComplexSpace (n + k)} (same : SameGerms C sign p t t' y) :
    SameGermAt (g sign) t t' y := by
  rw [← T.root_eq sign]
  exact hT sign p t t' y same _ rfl

theorem zeroTailCoreOf_germs (π : Space p.val) : AtlasGerms C (OwningSymbols.zeroTailCoreOf C D p π).atlas :=
  fun _ _ _ _ _ _ _ _ => sameGermAt_constant _ _ _ _

theorem zeroTailCoreOf_germs' (π : Space p.val) : AtlasGerms C (IndependentDerivatives.zeroTailCoreOf C D p π).atlas :=
  fun _ _ _ _ _ _ _ _ => sameGermAt_constant _ _ _ _

theorem constTailCoreOf_germs (π : Space p.val) (c : ℂ) : AtlasGerms C (constTailCoreOf C D p π c).atlas :=
  fun _ _ _ _ _ _ _ _ => sameGermAt_constant _ _ _ _

theorem sumTailCoreOf_germs {π : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    {T₁ : PacketTailCore C D p π g} {T₂ : PacketTailCore C D p π h} (h₁ : AtlasGerms C T₁.atlas)
    (h₂ : AtlasGerms C T₂.atlas) : AtlasGerms C (sumTailCoreOf T₁ T₂).atlas := by
  intro sign j t t' y same β hβ
  change SameGermAt ((sumAtlas T₁.atlas T₂.atlas).raw sign β) t t' y
  rw [(sumAtlas_spec T₁.atlas T₂.atlas).2 sign β]
  exact sameGermAt_add (h₁ sign j t t' y same β hβ) (h₂ sign j t t' y same β hβ)

open Classical in
theorem normalTailCoreOf_germs {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g}
    (hT : AtlasGerms C T.atlas) : AtlasGerms C (normalTailCoreOf T).atlas := by
  intro sign j t t' y same β hβ
  show SameGermAt (if OnPrefixPath p π β then T.atlas.raw sign β else _) t t' y
  split_ifs
  · exact hT sign j t t' y same β hβ
  · exact sameGermAt_of_cover (fun t => ⟨t, rfl, rfl⟩) (fun _ _ _ => rfl)

theorem productTailCoreOf_germs {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    {T₁ : PacketTailCore C D p π g} {T₂ : PacketTailCore C D p π' h} {hπ : ∀ l, 0 ≤ π l} {hπ' : ∀ l, 0 ≤ π' l}
    {control : TailProductControl T₁ T₂} (h₁ : AtlasGerms C T₁.atlas) (h₂ : AtlasGerms C T₂.atlas) :
    AtlasGerms C (productTailCoreOf T₁ T₂ hπ hπ' control).atlas := by
  intro sign j t t' y same β hβ
  have n₁ := normalTailCoreOf_germs h₁ sign j t t' y same
  have n₂ := normalTailCoreOf_germs h₂ sign j t t' y same
  change SameGermAt ((productAtlas (normalTailCoreOf_spec T₁).2.1 (normalTailCoreOf_spec T₂).2.1).raw sign β) t t' y
  have spec := productAtlas_spec (normalTailCoreOf_spec T₁).2.1 (normalTailCoreOf_spec T₂).2.1
  obtain ⟨dβ, μ⟩ := β
  dsimp only at hβ
  by_cases root : (⟨dβ, μ⟩ : PacketLabel m) = ⟨p.castSucc, π + π'⟩
  · rw [root, spec.2.1 sign]
    have hp : p.val = j.val := by
      have := congrArg (fun γ : PacketLabel m => γ.1.val) root
      simp only [Fin.val_castSucc] at this
      omega
    exact sameGermAt_mul (n₁ _ (by simp only [Fin.val_castSucc]; omega)) (n₂ _ (by simp only [Fin.val_castSucc]; omega))
  · rw [spec.2.2 sign dβ μ root]
    exact sameGermAt_rawProduct (fun pr => n₁ _ hβ) (fun pr => n₂ _ hβ)

end Atlases

section Coefficients

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}

/-- A coefficient tail has the germs of the scalar when its tail does. -/
def CoefGerms {π : Space p.val} (x : CoefTail C D p π) : Prop := AtlasGerms C x.tail.atlas

theorem CoefTail.zero_germs {π : Space p.val} : CoefGerms (CoefTail.zero C D p π) := zeroTailCoreOf_germs π

theorem CoefTail.const_germs {π : Space p.val} {c : ℂ} : CoefGerms (CoefTail.const C D p π c) := constTailCoreOf_germs π c

theorem CoefTail.cast_germs {π π' : Space p.val} {h : π = π'} {x : CoefTail C D p π} (hx : CoefGerms x) :
    CoefGerms (CoefTail.cast h x) := by
  subst h
  exact hx

theorem CoefTail.add_germs {π : Space p.val} {x y : CoefTail C D p π} (hx : CoefGerms x) (hy : CoefGerms y) :
    CoefGerms (x.add y) := sumTailCoreOf_germs hx hy

theorem CoefTail.mul_germs {π π' : Space p.val} {x : CoefTail C D p π} {y : CoefTail C D p π'} {hπ : ∀ l, 0 ≤ π l}
    {hπ' : ∀ l, 0 ≤ π' l} {control : TailProductControl x.tail y.tail} (hx : CoefGerms x) (hy : CoefGerms y) :
    CoefGerms (x.mul y hπ hπ' control) :=
  productTailCoreOf_germs (hπ := hπ) (hπ' := hπ') (control := control) hx hy

theorem CoefTail.sum_germs {π : Space p.val} {xs : List (CoefTail C D p π)} (h : ∀ x ∈ xs, CoefGerms x) :
    CoefGerms (CoefTail.sum xs) := by
  induction xs with
  | nil => exact CoefTail.zero_germs
  | cons x xs ih =>
    exact CoefTail.add_germs (h x (List.mem_cons.mpr (Or.inl rfl))) (ih fun z hz => h z (List.mem_cons.mpr (Or.inr hz)))

end Coefficients

section Series

variable {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/-- A tail series whose coefficient tails have the germs of the scalar. -/
def SeriesGerms (x : TailSeries C D i hi) : Prop := ∀ a, CoefGerms (x.coef a)

theorem TailSeries.zero_germs : SeriesGerms (TailSeries.zero C D i hi) := fun _ => CoefTail.zero_germs

theorem TailSeries.add_germs {x y : TailSeries C D i hi} (hx : SeriesGerms x) (hy : SeriesGerms y) :
    SeriesGerms (x.add y) :=
  fun a => CoefTail.add_germs (hx a) (hy a)

theorem TailSeries.listSum_germs (xs : List (TailSeries C D i hi)) (h : ∀ x ∈ xs, SeriesGerms x) :
    SeriesGerms (TailSeries.listSum C D i hi xs) := by
  induction xs with
  | nil => exact TailSeries.zero_germs
  | cons x xs ih =>
    exact TailSeries.add_germs (h x (List.mem_cons.mpr (Or.inl rfl))) (ih fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))

theorem TailSeries.later_germs {y : CoefTail C D ⟨i.val + 1, hi⟩ 0} (hy : CoefGerms y) : SeriesGerms (TailSeries.later y) := by
  intro a
  dsimp only [TailSeries.later]
  split
  · exact CoefTail.cast_germs hy
  · exact CoefTail.zero_germs

theorem TailSeries.constant_germs (c : ℂ) : SeriesGerms (TailSeries.constant C D i hi c) :=
  TailSeries.later_germs CoefTail.const_germs

theorem TailSeries.scale_germs (c : ℂ) {x : TailSeries C D i hi} (hx : SeriesGerms x) : SeriesGerms (x.scale c) := by
  intro a
  dsimp only [TailSeries.scale]
  split
  · exact CoefTail.cast_germs (CoefTail.mul_germs CoefTail.const_germs (hx a))
  · exact CoefTail.zero_germs

theorem TailSeries.posPart_germs {x : TailSeries C D i hi} (hx : SeriesGerms x) : SeriesGerms x.posPart := by
  intro a
  dsimp only [TailSeries.posPart]
  split
  · exact CoefTail.zero_germs
  · exact hx a

theorem TailSeries.euler_germs {x : TailSeries C D i hi} (hx : SeriesGerms x) : SeriesGerms x.euler := by
  intro a
  dsimp only [TailSeries.euler]
  split
  · exact CoefTail.cast_germs (CoefTail.mul_germs CoefTail.const_germs (hx a))
  · exact CoefTail.zero_germs

theorem TailSeries.mul_germs {x y : TailSeries C D i hi} {control : x.ProductControl y} (hx : SeriesGerms x)
    (hy : SeriesGerms y) : SeriesGerms (x.mul y control) := by
  intro a
  apply CoefTail.sum_germs
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  exact CoefTail.cast_germs (CoefTail.mul_germs (hx _) (hy _))

theorem TailSeries.pow_germs {x : TailSeries C D i hi} (hx : SeriesGerms x) :
    ∀ (n : ℕ) (control : x.PowerControl n), SeriesGerms (x.pow n control) := by
  intro n
  induction n with
  | zero => exact fun _ => TailSeries.constant_germs 1
  | succ n ih => exact fun control => TailSeries.mul_germs (control := control.2 control.1) (ih control.1) hx

theorem TailSeries.locSum_germs {s : ℕ → TailSeries C D i hi} {δ : ℝ} {hδ : 0 < δ}
    {hs : ∀ n, ∀ a ∈ (s n).support, n * δ ≤ a} (h : ∀ n, SeriesGerms (s n)) :
    SeriesGerms (TailSeries.locSum s δ hδ hs) := by
  intro a
  apply CoefTail.sum_germs
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  exact h q a

theorem TailSeries.geom_germs {x : TailSeries C D i hi} {hx : x.Positive} {control : ∀ n, x.PowerControl n}
    (h : SeriesGerms x) : SeriesGerms (x.geom hx control) :=
  TailSeries.locSum_germs fun n => TailSeries.pow_germs h n (control n)

theorem TailSeries.exp_germs {x : TailSeries C D i hi} {hx : x.Positive} {control : ∀ n, x.PowerControl n}
    (h : SeriesGerms x) : SeriesGerms (x.exp hx control) :=
  TailSeries.locSum_germs fun n => TailSeries.scale_germs _ (TailSeries.pow_germs h n (control n))

end Series

section Leaves

variable {C : PacketCore Tag F n b} {D : PacketData C}

/-- The same germs in the band of the root of a label at that root. -/
theorem sameGerms_of_root {p j : Fin m} {π : Space p.val} {sign : Bool} {t t' : Tag} {y : ComplexSpace (n + k)}
    {β : PacketLabel m} (hroot : β = ⟨p.castSucc, π⟩) (hβ : β.1.val = j.val) (same : SameGerms C sign j t t' y) :
    SameGerms C sign p t t' y := by
  have hpj : p = j := Fin.ext (by rw [hroot] at hβ; simpa only [Fin.val_castSucc] using hβ)
  exact hpj ▸ same

/-- A band atlas has the germs of the scalar when its root has them in its band and its child tails have them. -/
theorem bandAtlas_germs {i : Fin m} {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD)
    (hroot : ∀ sign t t' y, SameGerms C sign i t t' y → SameGermAt (root sign) t t' y)
    (hchild : ∀ a, AtlasGerms C (BD.tail a).atlas) : AtlasGerms C BA.atlas := by
  intro sign j t t' y same β hβ
  by_cases hr : β = ⟨i.castSucc, π⟩
  · rw [hr, BA.root_eq sign]
    exact hroot sign t t' y (sameGerms_of_root hr hβ same)
  · by_cases hc : ∃ a, InChild i π a β
    · obtain ⟨a, ha⟩ := hc
      rw [BA.child_raw sign a β ha]
      exact hchild a sign j t t' y same β hβ
    · have other := BA.other_raw sign β hr (fun a ha => hc ⟨a, ha⟩)
      exact sameGermAt_of_cover other.1 (fun r r' x => by rw [other.2 r x, other.2 r' x])

/-- A band tail has the germs of the scalar when its root has them in its band and its child tails have them. -/
theorem bandTailCoreOf_germs {i : Fin m} {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (hroot : ∀ sign t t' y, SameGerms C sign i t t' y → SameGermAt (root sign) t t' y)
    (hchild : ∀ a, AtlasGerms C (BD.tail a).atlas) : AtlasGerms C (bandTailCoreOf BA RE).atlas :=
  bandAtlas_germs BA hroot hchild

theorem backgroundTailCoreOf_germs (l p : Fin m) (π : Space p.val) :
    AtlasGerms C (backgroundTailCoreOf C D l p π).atlas := by
  intro sign j t t' y same β hβ
  change SameGermAt ((restrictedAtlas C l p π).raw sign β) t t' y
  by_cases h : UnderPrefix p π β
  · rw [(restrictedAtlas_spec C l p π).1 sign β h]
    exact same.backgroundRaw l β hβ
  · have other := (restrictedAtlas_spec C l p π).2.1 sign β h
    exact sameGermAt_of_cover other.1 (fun r r' x => by rw [other.2 r x, other.2 r' x])

theorem prefixTailCoreOf_germs {p : Fin m} {π : Space p.val} {root : Bool → LiftedFunction Tag (n + k)}
    {T : PacketTailCore C D p π root} (h : AtlasGerms C T.atlas) : AtlasGerms C (prefixTailCoreOf T).atlas := h

theorem backgroundReachableTailCoreOf_germs (l p : Fin m) (π : Space p.val) :
    AtlasGerms C (backgroundReachableTailCoreOf C D l p π).atlas :=
  prefixTailCoreOf_germs (backgroundTailCoreOf_germs l p π)

theorem backgroundCoef_germs (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (a : ℝ) :
    CoefGerms (backgroundCoef C D i hi l a) :=
  backgroundReachableTailCoreOf_germs l _ _

theorem backgroundCoefOf_germs (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (a : ℝ) :
    CoefGerms (backgroundCoefOf C D i hi l a) :=
  backgroundReachableTailCoreOf_germs l _ _

theorem backgroundSeries_germs (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) :
    SeriesGerms (backgroundSeries C D i hi l) := by
  intro a
  dsimp only [backgroundSeries]
  split
  · exact backgroundCoef_germs i hi l a
  · exact CoefTail.zero_germs

/-- Two functions with the same germs, one at each mark of the other, have the same germs at two marks together. -/
theorem sameGermAt_of_germEquiv {d : ℕ} {g g' : LiftedFunction Tag d} {t t' : Tag} {y : ComplexSpace d}
    (e : LiftedGermEquiv g g') (h : SameGermAt g t t' y) : SameGermAt g' t t' y := by
  intro r
  obtain ⟨s, hs⟩ := e.1 r.representative y r.contains
  obtain ⟨s', hs'⟩ := h ⟨s.representative, s.contains, s.same_lift.trans r.same_lift⟩
  obtain ⟨r', hr'⟩ := e.2 s'.representative y s'.contains
  exact ⟨⟨r'.representative, r'.contains, r'.same_lift.trans s'.same_lift⟩, (hs.symm.trans hs').trans hr'⟩

open private congrAtlas congrRaw rootLabel from Hilbert16.OwningSymbols.Pending.TailCongr in
theorem congrTailCoreOf_germs {p : Fin m} {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    {T : PacketTailCore C D p π g} {hp : 0 < p.val} {hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign)}
    {hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val}
    {hform : ∀ sign, ∃ f : Hilbert16.Blueprint.PacketFormula C, LocalPacketFormula C (g' sign) f}
    (h : AtlasGerms C T.atlas) :
    AtlasGerms C (congrTailCoreOf T hp hg hind hform).atlas := by
  classical
  intro sign j t t' y same β hβ
  change SameGermAt (congrRaw T.atlas p π g' sign β) t t' y
  unfold congrRaw
  split_ifs with hr
  · exact sameGermAt_of_germEquiv (hg sign) (tailRoot_sameGermAt h (sameGerms_of_root hr hβ same))
  · exact h sign j t t' y same β hβ

open private restrictedPacketAtlas restrictedRaw from Hilbert16.OwningSymbols.Pending.PreparedSubtreeTail in
theorem displayedMonomialTailCoreOf_germs (p : Fin m) (hp : 0 < p.val) (gamma : Space m)
    (hgamma : ∀ j : Fin m, j.val < p.val → gamma j = 0)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l)) :
    AtlasGerms C (displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep).atlas := by
  classical
  intro sign j t t' y same β hβ
  change SameGermAt (restrictedRaw (Hilbert16.ExponentialMonomial.displayedCore F C gamma scaleCoeff scaleRep).toPacketAtlas
    p 0 sign β) t t' y
  unfold restrictedRaw
  split_ifs with hu
  · change SameGermAt (Hilbert16.ExponentialMonomial.displayedRaw F C gamma scaleCoeff scaleRep sign β) t t' y
    have h0 : β.1.val ≠ 0 := by
      obtain ⟨hle, -⟩ := hu
      omega
    have hm : β.1.val ≠ m := by
      have := j.isLt
      omega
    have hband : Hilbert16.ExponentialMonomial.labelBand β hm = j := Fin.ext hβ
    by_cases ha : Hilbert16.ExponentialMonomial.labelAgrees gamma β
    · rw [Hilbert16.ExponentialMonomial.displayedRaw_of_tail F C gamma scaleCoeff scaleRep sign β h0 hm ha]
      rw [hband]
      exact sameGermAt_bandMonomial same _
    · rw [Hilbert16.ExponentialMonomial.displayedRaw_of_offPath F C gamma scaleCoeff scaleRep sign β h0 hm ha]
      have := sameGermAt_taylorLifted (C := C) (sign := sign) (j := Hilbert16.ExponentialMonomial.labelBand β hm)
        (hband ▸ same)
      exact this _
  · exact sameGermAt_of_cover (fun t => ⟨t, rfl, rfl⟩) (fun _ _ _ => rfl)

end Leaves

section Derivatives

variable {C : PacketCore Tag F n b} {D : PacketData C}

/-- A derivative tail has the germs of the scalar when the tail and the symbols have them. -/
theorem derivativeTailCoreOf_germs {p : Fin m} {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
    {T : PacketTailCore C D p π g} {slot : ComplexDerivativeSlot (n + k)}
    {σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot}
    {hroot : ∀ sign, reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt p.isLt) π} {control : DerivativeProductControl T slot σ}
    (hT : AtlasGerms C T.atlas) (hσ : ∀ q h, AtlasGerms C (σ q h).atlas) :
    AtlasGerms C (derivativeTailCoreOf T slot σ hroot control).atlas := by
  intro sign j t t' y same β hβ
  change SameGermAt ((derivAtlas T slot σ).raw sign β) t t' y
  rw [(derivAtlas_spec T slot σ).2.2.2 sign β]
  refine derivRaw_sameGermAt _ _ _ _ slot sign (hT sign j t t' y same) (fun q β' _ hβ' => ?_) hβ
  dsimp only [symAtlas]
  split
  · exact hσ _ _ sign j t t' y same β' hβ'
  · exact hT sign j t t' y same β' hβ'

variable (i : Fin m) (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)

theorem derivativeCoefOf_germs (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m) (a : ℝ)
    (hσ : ∀ q h, AtlasGerms C (σ q h slot).atlas) : CoefGerms (derivativeCoefOf C D i hi slot σ hsource l a) :=
  derivativeTailCoreOf_germs (hroot := (backgroundCoefOf_spec C D i hi l a).2.1)
    (control := derivativeCoefControl C D i hi slot σ l a hsource) (backgroundCoefOf_germs i hi l a) (fun q h => hσ q h)

theorem derivativeSeries_germs (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m)
    (hσ : ∀ q h, AtlasGerms C (σ q h slot).atlas) : SeriesGerms (derivativeSeries C D i hi slot σ hsource l) := by
  intro a
  dsimp only [derivativeSeries]
  split
  · exact derivativeCoefOf_germs i hi slot σ hsource l a hσ
  · exact CoefTail.zero_germs

end Derivatives

section SymbolBands

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)

theorem rateIncrement_germs (Z : Fin m → TailSeries C D i hi) (hZ : ∀ q, SeriesGerms (Z q)) (l : Fin m) :
    SeriesGerms (rateIncrement C D i hi Z l) := by
  refine TailSeries.add_germs (TailSeries.listSum_germs _ ?_) (TailSeries.posPart_germs (backgroundSeries_germs i hi l))
  intro x hx
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
  exact TailSeries.scale_germs _ (TailSeries.posPart_germs (hZ q))

theorem scaleDescent_germs (later : LaterScaleSeries C D i hi) (hlater : ∀ l hl hdep, SeriesGerms (later l hl hdep).val) :
    ∀ d l, SeriesGerms (scaleDescent C D i hi later d l).val := by
  intro d
  induction d with
  | zero => exact fun _ => TailSeries.zero_germs
  | succ d ih =>
    intro l
    dsimp only [scaleDescent]
    split
    · generalize_proofs
      exact TailSeries.mul_germs (control := by assumption) (hlater _ _ _)
        (TailSeries.exp_germs (hx := by assumption) (control := by assumption) (rateIncrement_germs C D i hi _ ih l))
    · exact TailSeries.zero_germs

variable (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
  (hsource : LaterSlotSources C D i hi slot σ)

theorem affineDescent_germs (later : LaterScaleSeries C D i hi) (hlater : ∀ l hl hdep, SeriesGerms (later l hl hdep).val)
    (hσ : ∀ q h, AtlasGerms C (σ q h slot).atlas) :
    ∀ d l, SeriesGerms (affineDescent C D i hi slot σ hsource later d l).val.1 ∧
      SeriesGerms (affineDescent C D i hi slot σ hsource later d l).val.2 := by
  intro d
  induction d with
  | zero => exact fun _ => ⟨TailSeries.zero_germs, TailSeries.zero_germs⟩
  | succ d ih =>
    intro l
    dsimp only [affineDescent]
    split
    · exact ⟨TailSeries.constant_germs _, TailSeries.zero_germs⟩
    · have hA : ∀ x ∈ ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (affineDescent C D i hi slot σ hsource later d q).val.1),
          SeriesGerms x := by
        intro x hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        exact TailSeries.scale_germs _ (ih q).1
      have hB : ∀ x ∈ ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (affineDescent C D i hi slot σ hsource later d q).val.2),
          SeriesGerms x := by
        intro x hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        exact TailSeries.scale_germs _ (ih q).2
      generalize_proofs
      exact ⟨TailSeries.mul_germs (control := by assumption) (scaleDescent_germs C D i hi later hlater m l)
          (TailSeries.add_germs (TailSeries.listSum_germs _ hA) (derivativeSeries_germs i hi slot σ hsource l hσ)),
        TailSeries.mul_germs (control := by assumption) (scaleDescent_germs C D i hi later hlater m l)
          (TailSeries.add_germs (TailSeries.listSum_germs _ hB)
            (TailSeries.scale_germs _ (TailSeries.euler_germs (backgroundSeries_germs i hi l))))⟩

theorem symbolDescent_germs (later : LaterScaleSeries C D i hi) (hlater : ∀ l hl hdep, SeriesGerms (later l hl hdep).val)
    (hσ : ∀ q h, AtlasGerms C (σ q h slot).atlas) :
    SeriesGerms (symbolDescent C D i hi slot σ hsource later).val := by
  have h := affineDescent_germs C D i hi slot σ hsource later hlater hσ m i
  dsimp only [symbolDescent]
  generalize_proofs
  exact TailSeries.scale_germs _ (TailSeries.mul_germs (control := by assumption) h.1
    (TailSeries.geom_germs (hx := by assumption) (control := by assumption) h.2))

end SymbolBands

section Retained

open Hilbert16.RetestCompatibility.DerivativePassive

variable (C : PacketCore Tag F n b) (D : PacketData C)

open private lastExpAtlas lastExpRaw from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast in
/-- The terminal exponential tail has the germs of the scalar. -/
theorem expBackgroundLastTailCoreOf_germs (p : Fin m) (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    AtlasGerms C (expBackgroundLastTailCoreOf C D p hp0 hlast l).atlas := by
  classical
  intro sign j t t' y same β hβ
  change SameGermAt (lastExpRaw C p l sign β) t t' y
  unfold lastExpRaw
  split_ifs with h1 h2
  · exact sameGermAt_exp ((sameGerms_of_root h1 hβ same).background l)
  · exact absurd h2.1 (by have := j.isLt; omega)
  · exact sameGermAt_constant _ _ _ _

theorem expBackgroundSeries_germs (p : Fin m) (hp : p.val + 1 < m) (l : Fin m) (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next) (hI : CoefGerms next) :
    SeriesGerms (expBackgroundSeries C D p hp l next control) := by
  dsimp only [expBackgroundSeries]
  generalize_proofs
  exact TailSeries.mul_germs (control := by assumption) (TailSeries.later_germs hI)
    (TailSeries.exp_germs (hx := by assumption) (control := by assumption)
      (TailSeries.posPart_germs (backgroundSeries_germs p hp l)))

theorem retainedExpStep_germs (p : Fin m) (hp : p.val + 1 < m) (hp0 : 0 < p.val) (l : Fin m)
    (next : CoefTail C D (nextBand p hp) 0) (control : ExpBackgroundProductControl C D p hp l next)
    (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l)) (hI : CoefGerms next) :
    AtlasGerms C (retainedExpStep C D p hp hp0 l next control hnext).atlas :=
  bandTailCoreOf_germs _ _ (fun _ _ _ _ same => sameGermAt_exp (same.background l))
    (fun a => expBackgroundSeries_germs C D p hp l next control hI a)

/-- Every retained exponential coefficient has the germs of the scalar. -/
theorem retainedExpCoef_germs (p : Fin m) (hp0 : 0 < p.val) (l : Fin m) : CoefGerms (retainedExpCoef C D p hp0 l) := by
  by_cases hlast : p.val + 1 = m
  · change AtlasGerms C (retainedExpWithSources C D p hp0 l).val.atlas
    rw [retainedExpWithSources.eq_def, dite_cond_eq_true (eq_true hlast)]
    exact expBackgroundLastTailCoreOf_germs C D p hp0 hlast l
  · have hp : p.val + 1 < m := by have := p.isLt; omega
    have ih := retainedExpCoef_germs (nextBand p hp) (Nat.succ_pos _) l
    change AtlasGerms C (retainedExpCoef C D p hp0 l).tail.atlas
    rw [retainedExpCoef_step_tail C D p hp0 hp l]
    exact retainedExpStep_germs C D p hp hp0 l _ _ rfl ih
termination_by m - p.val

theorem tailCore_cast_germs {p : Fin m} {π π' : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
    (h : π = π') {T : PacketTailCore C D p π g} (hT : AtlasGerms C T.atlas) :
    AtlasGerms C (h ▸ T : PacketTailCore C D p π' g).atlas := by
  subst h
  exact hT

theorem retainedMonomialCoef_germs (p : Fin m) (hp : 0 < p.val) (γ : Space m)
    (hγ : ∀ j : Fin m, j.val < p.val → γ j = 0) : CoefGerms (retainedMonomialCoef C D p hp γ hγ) :=
  displayedMonomialTailCoreOf_germs p hp γ hγ _ _

theorem retainedScaleMonomial_germs (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) :
    CoefGerms (retainedScaleMonomial C D p l hp hl) :=
  retainedMonomialCoef_germs C D p hp (Hilbert16.ExponentialMonomial.laterShiftExponent F l 1)
    (fun j hj => Hilbert16.ExponentialMonomial.laterShiftExponent_early F l j 1 (Fin.le_iff_val_le_val.mpr (by omega)))

theorem retainedScaleProduct_germs (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1)
    (hdep : l ∉ Set.range F.freeNode)
    (Texp : PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)))
    (Tmon : PacketTailCore C D p 0 (fun sign => bandMonomial C sign p (Hilbert16.ExponentialMonomial.laterShiftExponent F l 1)))
    (control : TailProductControl Texp Tmon) (hE : AtlasGerms C Texp.atlas) (hM : AtlasGerms C Tmon.atlas) :
    AtlasGerms C (retainedScaleProduct C D p l hp hl hdep Texp Tmon control).atlas := by
  have hP := tailCore_cast_germs C D (add_zero (0 : Space p.val))
    (productTailCoreOf_germs (hπ := fun _ => le_rfl) (hπ' := fun _ => le_rfl) (control := control) hE hM)
  dsimp only [retainedScaleProduct]
  exact congrTailCoreOf_germs hP

theorem retainedScaleCoef_germs (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) (hdep : l ∉ Set.range F.freeNode) :
    CoefGerms (retainedScaleCoef C D p l hp hl hdep) := by
  change AtlasGerms C (retainedScaleProduct C D p l hp hl hdep (retainedExpCoef C D p hp l).tail
    (retainedScaleMonomial C D p l hp hl).tail (retainedScaleControl C D p l hp hl)).atlas
  exact retainedScaleProduct_germs C D p l hp hl hdep _ _ (retainedScaleControl C D p l hp hl)
    (retainedExpCoef_germs C D p hp l) (retainedScaleMonomial_germs C D p l hp hl)

theorem retainedScaleSeries_germs (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (hl : i ≤ l)
    (hdep : l ∉ Set.range F.freeNode) : SeriesGerms (retainedScaleSeries C D i hi l hl hdep) :=
  TailSeries.later_germs (retainedScaleCoef_germs C D (nextBand i hi) l (Nat.succ_pos _)
    (by have := Fin.le_iff_val_le_val.mp hl; change i.val + 1 ≤ l.val + 1; omega) hdep)

theorem retainedSymbolSeries_germs (i : Fin m) (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
    (hsource : LaterSlotSources C D i hi slot σ) (hσ : ∀ q h, AtlasGerms C (σ q h slot).atlas) :
    SeriesGerms (retainedSymbolSeries C D i hi slot σ hsource) :=
  symbolDescent_germs C D i hi slot σ hsource _ (fun l hl hdep => retainedScaleSeries_germs C D i hi l hl hdep) hσ

/-- The atlas of a free node has the germs of the scalar: the owning derivative at its root, constants elsewhere. -/
theorem freeSymbolAtlas_germs {i : Fin m} {slot : ComplexDerivativeSlot (n + k)} {c : ℂ} (V : FreeSymbolAtlas C i slot c) :
    AtlasGerms C V.atlas := by
  intro sign j t t' y same β hβ
  by_cases hr : β = ⟨i.castSucc, 0⟩
  · rw [hr, V.root sign]
    exact sameGermAt_owningDerivative (sameGerms_of_root hr hβ same) slot
  · obtain := V.other_cover sign β hr
    exact sameGermAt_of_cover (V.other_cover sign β hr)
      (fun r r' x => by rw [V.other_value sign β hr, V.other_value sign β hr])

/-- Every retained owning tail has the germs of the scalar, band by band. -/
theorem retainedOwningTail_germs (j : Fin m) (slot : ComplexDerivativeSlot (n + k)) :
    AtlasGerms C (retainedOwningTail C D j slot).atlas := by
  by_cases hj : j ∈ Set.range F.freeNode
  · rw [retainedOwningTail_free C D j slot hj]
    exact freeSymbolAtlas_germs C _
  · have hi := dependent_has_next j hj
    rw [retainedOwningTail_dependent C D j slot hi hj]
    change AtlasGerms C (retainedDependent C D j slot hi hj _ (retainedLaterSources C D j hi slot)).atlas
    rw [retainedDependent_atlas]
    exact bandAtlas_germs _ (fun _ _ _ _ same => sameGermAt_owningDerivative same slot)
      (fun a => retainedSymbolSeries_germs C D j hi slot _ (retainedLaterSources C D j hi slot)
        (fun q h => retainedOwningTail_germs q slot) a)
termination_by m - j.val
decreasing_by
  have hqv := Fin.le_iff_val_le_val.mp ‹nextBand j _ ≤ q›
  change j.val + 1 ≤ q.val at hqv
  have := j.isLt
  have := q.isLt
  omega

/-- Every retained owning symbol has the germs of the scalar, band by band: wherever the scalar has the same germs in a
band at two marks, so have the raws of that depth of the symbol. Source: `04-calculus.tex:90–109,223–241,315–402`. -/
theorem retainedSymbols_germs (j : Fin m) (slot : ComplexDerivativeSlot (n + k)) :
    AtlasGerms C (retainedSymbols C D j slot).atlas :=
  retainedOwningTail_germs C D j slot

end Retained

namespace DerivativeRule

/-- In one band the explicit derivative of a member has the same germs at two marks wherever the member has: so have the
raws of that depth of the retained owning symbols. Source: `04-calculus.tex:90–109,223–241,356–402`. -/
theorem keptAtom_sameGerms_of_member {C : PacketCore Tag F n b} {P : FrameAtom C}
    {law : Hilbert16.LocalElimination.ComplexDatumLaw P.core} {slot : ComplexDerivativeSlot (n + k)} {sign : Bool}
    {j : Fin m} {t t' : Tag} {y : ComplexSpace (n + k)} (member : SameGerms P.core sign j t t' y) :
    SameGerms (keptAtom P law slot).core sign j t t' y :=
  keptAtom_sameGerms member fun q β _ hβ => retainedSymbols_germs P.core law.choose q slot sign j t t' y member β hβ

end DerivativeRule

#print axioms retainedSymbols_germs
#print axioms DerivativeRule.keptAtom_sameGerms_of_member
#print axioms sameGermAt_taylorLifted
#print axioms TailSeries.exp_germs
#print axioms bandTailCoreOf_germs
#print axioms congrTailCoreOf_germs
#print axioms displayedMonomialTailCoreOf_germs
#print axioms sameGermAt_owningDerivative
#print axioms normalTailCoreOf_germs
#print axioms productTailCoreOf_germs
#print axioms CoefTail.sum_germs

end Hilbert16.CleanRoom.JointGrowth
