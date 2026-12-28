import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BandTerms
import Hilbert16.CleanRoom.DerivativeTerms
import Hilbert16.CleanRoom.GraftTerms
import Hilbert16.CleanRoom.RawTerms
import Hilbert16.CleanRoom.SeriesTerms
import Hilbert16.CleanRoom.TailTerms
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficientSeries
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.InstalledSeriesTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.DerivativeSeriesInputSources
import Hilbert16.IndependentDerivatives.SourceControls.Pending.RateIncrementSources
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesAdd
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesEuler
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesExponential
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesGeometric
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesPower
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesProduct
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesScale
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesZero
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.Pending.FreeSymbolAtlas
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.DependentConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.GraftedBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveScales
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedDependent
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedRates
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSeries
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSeries
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesBand
/-! # The mixed coefficients in the descending symbol calculation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
open Hilbert16.RetestCompatibility.DerivativePassive

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} {D : PacketData C}

theorem AtlasTerms.free {i : Fin m} {slot : ComplexDerivativeSlot (n+k)} {z : ℂ}
    (A : FreeSymbolAtlas C i slot z) : AtlasTerms C A.atlas := by
  intro sign j α
  by_cases eq : (⟨j,α⟩ : PacketLabel m) = ⟨i.castSucc,0⟩
  · cases eq
    rw [A.root]
    exact HasTerms.owning C sign i slot
  · exact HasTerms.global (A.other_cover sign _ eq) (A.other_value sign _ eq)

theorem AtlasTerms.selectedFree (C : PacketCore T F n b) (D : PacketData C)
    (j : Fin m) (slot : ComplexDerivativeSlot (n+k)) (free : j ∈ Set.range F.freeNode) :
    AtlasTerms C (selectedFreeTail C D j slot free).atlas := by
  exact AtlasTerms.free
    (freeSymbolAtlas_exists C j slot free.choose free.choose_spec).some

theorem AtlasTerms.deriv {p : Fin m} {π : Space p.val} {g : Bool → LiftedFunction T (n+k)}
    (A : PacketTailCore C D p π g) (ha : AtlasTerms C A.atlas)
    (slot : ComplexDerivativeSlot (n+k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    (terms : ∀ q h, AtlasTerms C (σ q h).atlas) :
    AtlasTerms C (derivAtlas A slot σ) := by
  intro sign j α
  rw [(derivAtlas_spec A slot σ).2.2.2]
  apply ha.derivative
  intro q
  unfold symAtlas
  split
  · exact terms q _
  · exact ha

section

variable (C : PacketCore T F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
  (slot : ComplexDerivativeSlot (n+k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n+k),
    SymbolTail C D q s)

/-- The terms use the actual slot sources of the chosen later symbols,
04-calculus.tex:356–402,407–429. -/
theorem SeriesTerms.derivative (hsource : LaterSlotSources C D i hi slot σ)
    (terms : ∀ q h, AtlasTerms C (σ q h slot).atlas) (l : Fin m) :
    SeriesTerms (derivativeSeries C D i hi slot σ hsource l) := by
  intro a
  simp only [derivativeSeries]
  split
  · exact AtlasTerms.deriv
      (Hilbert16.IndependentDerivatives.backgroundCoefOf C D i hi l a).tail
      (AtlasTerms.restricted C l (nextBand i hi) (childPrefix i a)) slot
      (fun q h => (σ q h slot).toSymbol) terms
  · exact CoefficientTerms.zero _ _ _ _

theorem SeriesTerms.rates (Z : Fin m → TailSeries C D i hi)
    (terms : ∀ q, SeriesTerms (Z q)) (l : Fin m) :
    SeriesTerms (retainedRateIncrement C D i hi Z l) := by
  unfold retainedRateIncrement
  apply SeriesTerms.add _ (SeriesTerms.background C D i hi l).posPart
  apply SeriesTerms.listSum
  intro t ht
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
  exact (terms q).posPart.scale _

variable (scales : ∀ l hl hd, SeriesTerms (retainedScaleSeries C D i hi l hl hd))

include scales in
theorem SeriesTerms.rates_stage (d : ℕ) (l : Fin m) :
    SeriesTerms (retainedStageZ C D i hi d l) := by
  induction d generalizing l with
  | zero => exact SeriesTerms.zero _ _ _ _
  | succ d ih =>
    simp only [retainedStageZ, scaleDescent]
    split
    · rename_i h
      have src := IndependentDerivatives.rateIncrement_source_controls C D i hi
        (retainedStageZ C D i hi d)
        (fun q => (scaleDescent C D i hi (retainedScaleInput C D i hi) d q).property) l
      have pos := retainedRateIncrement_positive C D i hi (retainedStageZ C D i hi d) l
      exact (scales l h.1 h.2).mul
        ((SeriesTerms.rates C D i hi _ ih l).exp pos (IndependentDerivatives.seriesPowerControl src))
        (IndependentDerivatives.seriesProductControl
          (retainedScaleSeries_sources C D i hi l h.1 h.2)
          (IndependentDerivatives.tailSeriesExp_source_controls _ pos src))
    · exact SeriesTerms.zero _ _ _ _

variable (hsource : LaterSlotSources C D i hi slot σ)

open Hilbert16.IndependentDerivatives in
include scales in
/-- Each multiplication is that of the affine derivative calculation on
the actual retained inputs. Source: 04-calculus.tex:315–354,356–402,407–429. -/
theorem SeriesTerms.affine (terms : ∀ q h, AtlasTerms C (σ q h slot).atlas)
    (d : ℕ) (l : Fin m) :
    SeriesTerms (retainedStageAB C D i hi slot σ hsource d l).1 ∧
    SeriesTerms (retainedStageAB C D i hi slot σ hsource d l).2 := by
  induction d generalizing l with
  | zero => exact ⟨SeriesTerms.zero _ _ _ _,SeriesTerms.zero _ _ _ _⟩
  | succ d ih =>
    simp only [retainedStageAB, affineDescent]
    split
    · exact ⟨SeriesTerms.constant _ _ _ _ _, SeriesTerms.zero _ _ _ _⟩
    have hz := SeriesTerms.rates_stage C D i hi scales m l
    let prev := affineDescent C D i hi slot σ hsource (retainedScaleInput C D i hi) d
    have hs := (scaleDescent C D i hi (retainedScaleInput C D i hi) m l).property
    constructor
    · refine hz.mul ?_ (seriesProductControl hs (tailSeriesAdd_source_controls _ _
        (laterLinearSources C D i hi l (fun q => (prev q).val.1) (fun q => (prev q).property.1))
        (derivativeSeries_from_source_controls C D i hi slot σ hsource l)))
      apply SeriesTerms.add _ (SeriesTerms.derivative C D i hi slot σ hsource terms l)
      apply SeriesTerms.listSum
      intro t ht
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
      exact (ih q).1.scale _
    · refine hz.mul ?_ (seriesProductControl hs (tailSeriesAdd_source_controls _ _
        (laterLinearSources C D i hi l (fun q => (prev q).val.2) (fun q => (prev q).property.2.1))
        (tailSeriesScale_source_controls (-1) _
          (tailSeriesEuler_source_controls (backgroundSeries C D i hi l)
            (fun v => ⟨fun _ => 1, fun _ => zero_lt_one,
              backgroundSeries_factorTransport C D i hi l v, backgroundSeries_backstep C D i hi l v⟩)))))
      apply SeriesTerms.add _ ((SeriesTerms.background C D i hi l).euler.scale (-1))
      apply SeriesTerms.listSum
      intro t ht
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
      exact (ih q).2.scale _

include scales in
/-- The selected dependent symbol uses the two affine coefficient
families and the geometric inverse built on the later slot.
Source: 04-calculus.tex:315–354,356–402,407–429. -/
theorem AtlasTerms.dependent (terms : ∀ q h, AtlasTerms C (σ q h slot).atlas)
    (hd : i ∉ Set.range F.freeNode) :
    AtlasTerms C (retainedDependent C D i slot hi hd σ hsource).atlas := by
  rw [retainedDependent_atlas]
  have h := SeriesTerms.affine C D i hi slot σ scales hsource terms m i
  let ab := affineDescent C D i hi slot σ hsource (retainedScaleInput C D i hi) m i
  have pos := retainedStageB_positive C D i hi slot σ hsource m i
  have hg := IndependentDerivatives.tailSeriesGeom_source_controls _ pos ab.property.2.1
  have series : SeriesTerms (retainedSymbolSeries C D i hi slot σ hsource) :=
    (h.1.mul (h.2.geom pos (IndependentDerivatives.seriesPowerControl ab.property.2.1))
      (IndependentDerivatives.seriesProductControl ab.property.1 hg)).scale (-1)
  exact series.graft (symbolBandData C D i hi slot σ hsource) (fun sign => HasTerms.owning C sign i slot)

end

#print axioms AtlasTerms.selectedFree
#print axioms AtlasTerms.dependent

end Hilbert16.CleanRoom.Calculation
