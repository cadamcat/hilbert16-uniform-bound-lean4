import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficientSeries
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.InstalledSeriesTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.DerivativeSeriesInputSources
import Hilbert16.IndependentDerivatives.SourceControls.Pending.RateIncrementSources
import Hilbert16.IndependentDerivatives.SourceControls.Pending.ScaleSeriesSources
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesAdd
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesConstant
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesEuler
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesExponential
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesFiniteSum
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesGeometric
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesPower
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesProduct
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesScale
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesZero
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.Pending.BackgroundDemandMono
import Hilbert16.OwningSymbols.Pending.BackgroundDemandShape
import Hilbert16.OwningSymbols.Pending.BackgroundDemandSpec
import Hilbert16.OwningSymbols.Pending.BackgroundEvalWeaken
import Hilbert16.OwningSymbols.Pending.BackgroundGrowth
import Hilbert16.OwningSymbols.Pending.BackgroundItemFits
import Hilbert16.OwningSymbols.Pending.BackgroundLabelBounds
import Hilbert16.OwningSymbols.Pending.BackgroundTransitions
import Hilbert16.OwningSymbols.Pending.LeafRoomMono
import Hilbert16.OwningSymbols.Pending.LeafRoomSpec
import Hilbert16.OwningSymbols.Pending.OpenBackgroundDemandFloor
import Hilbert16.OwningSymbols.Pending.OwningFirstCentral
import Hilbert16.OwningSymbols.Pending.OwningIndependence
import Hilbert16.OwningSymbols.Pending.RestrictedAtlasFormula
import Hilbert16.OwningSymbols.Pending.TailBoundsRestrict
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The band series of a dependent owning symbol

At a dependent node `i` with `i + 1 < m`, write `Z_l = Z_{l,i}`, `W = W_i`,
`b_l` for the current backgrounds and `β^l_a` for their band-`i` children, so that
`b_l = ∑_a W^a β^l_a` up to the transition remainder. Differentiating,
`D b_l = ∑_a W^a (D β^l_a - a β^l_a X)` with `X = D Z_i`, and descending from the
last node, `D Z_l = A_l + B_l X`: for a free node `A_l` is the derivative of its
coordinate and `B_l = 0`; for a dependent node
`A_l = Z_l (∑_{q>l} a_lq A_q + ∑_a W^a D β^l_a)` and
`B_l = Z_l (∑_{q>l} a_lq B_q - ∑_{a>0} a W^a β^l_a)`. At `l = i` this gives
`X (1 - B_i) = A_i` with `B_i` of strictly positive order, so the symbol
`D log W_i = -X` has the series `-A_i ∑_n B_i^n`. The scales are expanded by the
rate differences: `Z_{l,i} = Z_{l,i+1} exp(∑_{q>l} a_lq (Z_{q,i} - Z_{q,i+1}) +
(b_l - b_{l,i+1}))`, the increments having strictly positive order.
Every coefficient is a finite sum of products of tails at band `i + 1` of the
background children, of their derivatives (using the later symbols), and of the
later-band scales of the dependent nodes `l ≥ i`.
Source: 04-calculus.tex:141–158,315–354,363–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)

open Hilbert16.IndependentDerivatives

/-- At each dependent node, use its chosen later scale and the comparison
for its coefficients. Source: 04-calculus.tex:315–354,356–402,407–429. -/
abbrev LaterScaleSeries :=
  ∀ l : Fin m, i ≤ l → l ∉ Set.range F.freeNode →
    {s : TailSeries C D i hi // TailSeriesSourceControls s}

/-- Choose the actual later scale coefficients with their estimates.
Source: 04-calculus.tex:315–354,356–402,407–429. -/
def laterScaleInput : LaterScaleSeries C D i hi :=
  fun l hl hdep => ⟨scaleSeries C D i hi l hl hdep,
    scaleSeries_source_controls C D i hi l hl hdep⟩

open Classical in
/-- Each descending step retains the estimates of the selected scale
and those of every power of the rate increment. The product only uses
pairs of exponents occurring in the two factors.
Source: 04-calculus.tex:245–313,315–354,356–402,407–429. -/
def scaleDescent (later : LaterScaleSeries C D i hi) :
    ℕ → Fin m → {s : TailSeries C D i hi // TailSeriesSourceControls s}
  | 0 => fun _ => ⟨TailSeries.zero C D i hi, tailSeriesZero_source_controls C D i hi⟩
  | d + 1 => fun l =>
    if h : i ≤ l ∧ l ∉ Set.range F.freeNode then
      let S := later l h.1 h.2
      let Z := fun q => (scaleDescent later d q).val
      let inc := rateIncrement C D i hi Z l
      let pos := rateIncrement_positive C D i hi Z l
      let src := rateIncrement_source_controls C D i hi Z
        (fun q => (scaleDescent later d q).property) l
      let expSrc := tailSeriesExp_source_controls inc pos src
      ⟨S.val.mul (inc.exp pos (seriesPowerControl src))
          (seriesProductControl S.property expSrc),
        tailSeriesMul_source_controls _ _ S.property expSrc⟩
    else ⟨TailSeries.zero C D i hi, tailSeriesZero_source_controls C D i hi⟩

/-- The current scales after the indicated number of descending steps.
Source: 04-calculus.tex:315–354,356–402. -/
def stageZ (d : ℕ) (l : Fin m) : TailSeries C D i hi :=
  (scaleDescent C D i hi (laterScaleInput C D i hi) d l).val

open Classical in
/-- The slot derivative of the coordinate of a free node. -/
def freeSlotConstant (slot : ComplexDerivativeSlot (n + k)) (l : Fin m) : ℂ :=
  if h : l ∈ Set.range F.freeNode then
    complexIndependentJet [slot] (fun x : ComplexSpace (n + k) => x (Fin.natAdd n h.choose)) 0
  else 0

variable (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k),
      SymbolTail C D q s) (hsource : LaterSlotSources C D i hi slot σ)

/-- Source comparison for the finite linear sum over the strictly later
nodes. Source: 04-calculus.tex:315–354,356–402,407–429. -/
theorem laterLinearSources (l : Fin m) (Z : Fin m → TailSeries C D i hi)
    (src : ∀ q, TailSeriesSourceControls (Z q)) :
    TailSeriesSourceControls
      (TailSeries.listSum C D i hi ((Finset.univ.filter (l < ·)).toList.map fun q =>
        TailSeries.scale (F.coefficient l q : ℂ) (Z q))) := by
  apply tailSeriesFiniteSum_source_controls
  intro x hx
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
  exact tailSeriesScale_source_controls _ _ (src q)

open Classical in
/-- The pair of coefficients of the affine derivative equation, including
the comparisons of the two products. In the dependent case the second
factor of the slope product has positive order, since it is a sum of
earlier slopes and the Euler derivative of the positive increment.
Source: 04-calculus.tex:315–354,356–402,407–429. -/
def affineDescent (later : LaterScaleSeries C D i hi) :
    ℕ → Fin m → {s : TailSeries C D i hi × TailSeries C D i hi //
      TailSeriesSourceControls s.1 ∧ TailSeriesSourceControls s.2 ∧ s.2.Positive}
  | 0 => fun _ => ⟨(TailSeries.zero C D i hi, TailSeries.zero C D i hi),
      tailSeriesZero_source_controls C D i hi, tailSeriesZero_source_controls C D i hi,
      TailSeries.zero_positive⟩
  | d + 1 => fun l =>
    if l ∈ Set.range F.freeNode then
      ⟨(TailSeries.constant C D i hi (freeSlotConstant (F := F) slot l), TailSeries.zero C D i hi),
        tailSeriesConstant_source_controls C D i hi _, tailSeriesZero_source_controls C D i hi,
        TailSeries.zero_positive⟩
    else
      let Z := scaleDescent C D i hi later m l
      let prev := affineDescent later d
      let A := fun q => (prev q).val.1
      let B := fun q => (prev q).val.2
      let a := TailSeries.add
        (TailSeries.listSum C D i hi ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (A q)))
        (derivativeSeries C D i hi slot σ hsource l)
      let b' := TailSeries.add
        (TailSeries.listSum C D i hi ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (B q)))
        (TailSeries.scale (-1) (backgroundSeries C D i hi l).euler)
      have ha : TailSeriesSourceControls a := tailSeriesAdd_source_controls _ _
        (laterLinearSources C D i hi l A (fun q => (prev q).property.1))
        (derivativeSeries_from_source_controls C D i hi slot σ hsource l)
      have hb : TailSeriesSourceControls b' := tailSeriesAdd_source_controls _ _
        (laterLinearSources C D i hi l B (fun q => (prev q).property.2.1))
        (tailSeriesScale_source_controls (-1) _
          (tailSeriesEuler_source_controls (backgroundSeries C D i hi l)
            (fun v => ⟨fun _ => 1, fun _ => zero_lt_one,
              backgroundSeries_factorTransport C D i hi l v, backgroundSeries_backstep C D i hi l v⟩)))
      have pos : b'.Positive := by
        refine TailSeries.add_positive (TailSeries.listSum_positive _ ?_)
          (TailSeries.scale_positive _ (TailSeries.euler_positive _))
        intro x hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        exact TailSeries.scale_positive _ (prev q).property.2.2
      ⟨(Z.val.mul a (seriesProductControl Z.property ha),
         Z.val.mul b' (seriesProductControl Z.property hb)),
        tailSeriesMul_source_controls _ _ Z.property ha,
        tailSeriesMul_source_controls _ _ Z.property hb,
        TailSeries.mul_positive_right _ pos (seriesProductControl Z.property hb)⟩

/-- The pair giving the derivative of a scale as an affine function
of the owning derivative. Source: 04-calculus.tex:315–354,356–402. -/
def stageAB (d : ℕ) (l : Fin m) : TailSeries C D i hi × TailSeries C D i hi :=
  (affineDescent C D i hi slot σ hsource (laterScaleInput C D i hi) d l).val

/-- The slope has positive order at every depth.
Source: 04-calculus.tex:315–354,356–402. -/
theorem stageB_positive (d : ℕ) (l : Fin m) :
    (stageAB C D i hi slot σ hsource d l).2.Positive :=
  (affineDescent C D i hi slot σ hsource (laterScaleInput C D i hi) d l).property.2.2

/-- The finite geometric inverse and final product on the selected
coefficients of the affine equation. Source: 04-calculus.tex:315–354,356–402,407–429. -/
def symbolDescent (later : LaterScaleSeries C D i hi) :
    {s : TailSeries C D i hi // TailSeriesSourceControls s} :=
  let ab := affineDescent C D i hi slot σ hsource later m i
  let src := ab.property.2.1
  let pos := ab.property.2.2
  let geom := ab.val.2.geom pos (seriesPowerControl src)
  have hg : TailSeriesSourceControls geom := tailSeriesGeom_source_controls _ pos src
  ⟨TailSeries.scale (-1) (ab.val.1.mul geom (seriesProductControl ab.property.1 hg)),
    tailSeriesScale_source_controls (-1) _
      (tailSeriesMul_source_controls _ _ ab.property.1 hg)⟩

/-- The band series of the owning derivative, given by the negative
intercept times the geometric series of the slope.
Source: 04-calculus.tex:315–354,356–402. -/
def symbolSeries : TailSeries C D i hi :=
  (symbolDescent C D i hi slot σ hsource (laterScaleInput C D i hi)).val

/-- The band data of a dependent owning symbol: the children and coefficient
tails of its band series. Source: 04-calculus.tex:315–354,363–390. -/
def symbolBandData :
    BandData C D i hi 0 (fun sign => owningDerivativeFunction C sign i slot) where
  children := fun _ => (symbolSeries C D i hi slot σ hsource).support
  children_left_finite := fun _ M => (symbolSeries C D i hi slot σ hsource).left_finite M
  coefficient := fun a => ((symbolSeries C D i hi slot σ hsource).coef a).fn
  tail := fun a => ((symbolSeries C D i hi slot σ hsource).coef a).tail
  tail_keeps := fun a => ((symbolSeries C D i hi slot σ hsource).coef a).keeps
  absent := fun sign a ha => (symbolSeries C D i hi slot σ hsource).absent_value a ha sign
  absent_tail := fun sign a ha ν => by
    rw [(symbolSeries C D i hi slot σ hsource).absent_array a ha]
    rfl
  root_formula := fun sign =>
    ⟨owningSymbolFormula C sign i slot, owningDerivative_local_formula C sign i slot⟩
  root_independent := fun sign => owningDerivative_independent C sign i slot
  first := fun h => owningDerivative_first_central C i h slot

theorem symbolBandData_nonneg :
    ∀ sign a, a ∈ (symbolBandData C D i hi slot σ hsource).children sign → 0 ≤ a :=
  fun _ a ha => (symbolSeries C D i hi slot σ hsource).nonneg a ha

end

end Hilbert16.OwningSymbols
