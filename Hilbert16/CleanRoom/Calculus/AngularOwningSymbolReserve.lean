import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReserve
import Hilbert16.CleanRoom.Calculus.AngularDerivativeReserveTransport
import Hilbert16.CleanRoom.Calculus.AngularRetainedScaleReserve
import Hilbert16.CleanRoom.Calculus.AngularSeriesReserve
import Hilbert16.CleanRoom.Calculus.AngularSeriesReserveOperators
import Hilbert16.CleanRoom.Calculus.AngularTailReserveTransport
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.IndependentDerivatives.SourceControls.FreeTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesPower
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesZero
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.SymbolBandRoot
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.FreeSymbolAtlas
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.TailSideAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.DependentConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.GraftedBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedDependent
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedRates
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSeries
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesFunctions
/-! # The source reserve of the original owning symbols

The affine recursion, its geometric inverse and each later coefficient
use the original selected tails. At a finite request the source reserve
pays the finite product depth of those calculations.
Source: 04-calculus.tex:315–402,407–429,513–527.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives
open Hilbert16.RetestCompatibility.DerivativePassive Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)

private theorem linearList_hasReserve (l : Fin m) (s : Fin m → TailSeries C D i hi)
    (source : ∀ q, TailSeriesHasReserve (s q)) :
    TailSeriesHasReserve (TailSeries.listSum C D i hi ((Finset.univ.filter (l < ·)).toList.map
      fun q => (s q).scale (F.coefficient l q : ℂ))) := by
  apply tailSeriesListSum_hasReserve
  intro t ht
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp ht
  exact tailSeriesScale_hasReserve _ _ (source q)

/-- Descend through the actual later scales and their exponential increments. -/
theorem retainedStageZ_hasReserve (d : ℕ) (l : Fin m) :
    TailSeriesHasReserve (retainedStageZ C D i hi d l) := by
  classical
  induction d generalizing l with
  | zero => exact tailSeriesZero_hasReserve
  | succ d ih =>
    by_cases h : i ≤ l ∧ l ∉ Set.range F.freeNode
    · simp only [retainedStageZ, scaleDescent, dite_eq_left h]
      apply tailSeriesMul_hasReserve
      · exact retainedScaleSeries_hasReserve C D i hi l h.1 h.2
      · apply tailSeriesExp_hasReserve
        unfold rateIncrement
        apply tailSeriesAdd_hasReserve
        · exact linearList_hasReserve C D i hi l _ (fun q => tailSeriesPosPart_hasReserve _ (ih q))
        · exact tailSeriesPosPart_hasReserve _ (backgroundSeries_hasReserve C D i hi l)
    · simp only [retainedStageZ, scaleDescent, dite_eq_right h]
      exact tailSeriesZero_hasReserve

variable (slot : ComplexDerivativeSlot (n+k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n+k), SymbolTail C D q s)
  (source : LaterSlotSources C D i hi slot σ)
  (depth : ∀ q : Fin m, nextBand i hi ≤ q → PacketRequest m n k b → ℕ)
  (later : ∀ q h, TailReserveTransport (σ q h slot).toPacketTailCore (depth q h))

include later in
private theorem derivativeSeries_hasReserve (l : Fin m) :
    TailSeriesHasReserve (derivativeSeries C D i hi slot σ source l) := by
  classical
  intro a
  by_cases ha : a ∈ (backgroundSeries C D i hi l).support
  · simp only [derivativeSeries, ite_eq_left ha, derivativeCoef]
    let T := (backgroundCoefOf C D i hi l a).tail
    let S := fun q h => (σ q h slot).toSymbol
    have pay := derivativeTailReserveTransport T slot S
      (backgroundCoefOf_spec C D i hi l a).2.1 (derivativeCoefControl C D i hi slot σ l a source)
      (fun _ => 0) depth (tailReserveTransport_of_unit (backgroundCoefOf_spec C D i hi l a).2.2.2.2)
      (fun q h => SymbolReserveTransport.of_tail (σ q h slot) (later q h))
    refine ⟨fun R => derivativeReserveDepth T slot S (fun _ => 0) depth R + 1, ?_⟩
    intro R hR hG W hW ι A E B K growth side
    obtain ⟨out, measured, _⟩ := pay R hR hG W hW ι A E B K growth side
    exact ⟨out, measured⟩
  · simp only [derivativeSeries, ite_eq_right ha]
    exact coefTailZero_hasReserve

include later in
private theorem retainedStageAB_hasReserve (d : ℕ) (l : Fin m) :
    TailSeriesHasReserve (retainedStageAB C D i hi slot σ source d l).1 ∧
      TailSeriesHasReserve (retainedStageAB C D i hi slot σ source d l).2 := by
  classical
  induction d generalizing l with
  | zero => exact ⟨tailSeriesZero_hasReserve, tailSeriesZero_hasReserve⟩
  | succ d ih =>
    by_cases h : l ∈ Set.range F.freeNode
    · simp only [retainedStageAB, affineDescent, ite_eq_left h]
      exact ⟨tailSeriesConstant_hasReserve _, tailSeriesZero_hasReserve⟩
    · simp only [retainedStageAB, affineDescent, ite_eq_right h]
      have hZ := retainedStageZ_hasReserve C D i hi m l
      constructor
      · apply tailSeriesMul_hasReserve _ _ _ hZ
        apply tailSeriesAdd_hasReserve
        · exact linearList_hasReserve C D i hi l _ (fun q => (ih q).1)
        · exact derivativeSeries_hasReserve C D i hi slot σ source depth later l
      · apply tailSeriesMul_hasReserve _ _ _ hZ
        apply tailSeriesAdd_hasReserve
        · exact linearList_hasReserve C D i hi l _ (fun q => (ih q).2)
        · exact tailSeriesScale_hasReserve _ _ (tailSeriesEuler_hasReserve _
            (backgroundSeries_hasReserve C D i hi l))

include later in
/-- Each coefficient of the selected owning series retains a finite
power of the input reserve before receiving any controlled family. -/
theorem retainedSymbolSeries_hasReserve :
    TailSeriesHasReserve (retainedSymbolSeries C D i hi slot σ source) := by
  have ab := retainedStageAB_hasReserve C D i hi slot σ source depth later m i
  simp only [retainedSymbolSeries, symbolDescent]
  apply tailSeriesScale_hasReserve
  apply tailSeriesMul_hasReserve _ _ _ ab.1
  exact tailSeriesGeom_hasReserve _ ab.2 _ _

include later in
theorem retainedDependent_hasReserve (hdep : i ∉ Set.range F.freeNode) :
    ∃ d, TailReserveTransport (retainedDependent C D i slot hi hdep σ source).toPacketTailCore d := by
  let BD := symbolBandData C D i hi slot σ source
  let s := retainedSymbolSeries C D i hi slot σ source
  let BD' := seriesBandData BD s
  have hs := retainedSymbolSeries_same C D i hi slot σ source
  have hf : (fun a => (s.coef a).fn) = BD.coefficient := funext hs.coefficient
  have hc : (fun _ : Bool => s.support) = BD.children := funext (fun _ => hs.support)
  let Q := symbolBandRootEstimatesOf C D i hi slot σ source hdep (graftBand BD)
  let BA := graftBand BD'
  let RE := seriesBandEstimates BD s hf hc Q
  have root : BandRootReserveTransport RE (fun _ => 1) :=
    bandRootEstimatesTransport_reserve Q (graftBand_raw_eq BD BD' hf) (graftBand_children_eq BD BD' hc)
      (symbolBandRoot_reserveTransport C D i hi slot σ source hdep (graftBand BD))
  have hs' := retainedSymbolSeries_hasReserve C D i hi slot σ source depth later
  choose d child using hs'
  have eq : (retainedDependent C D i slot hi hdep σ source).toPacketTailCore = bandTailCoreOf BA RE :=
    (retainedDependent_with_sources_items C D i slot hi hdep σ source).choose_spec.2.2.2
  rw [eq]
  exact ⟨_, bandTail_reserveTransport BA RE _ d root child⟩

end

/-- All the selected owning tails read the original source reserve. The
recursion is only over the remaining flag bands. -/
theorem retainedOwningTail_hasReserve (C : PacketCore Tag F n b) (D : PacketData C)
    (j : Fin m) (slot : ComplexDerivativeSlot (n+k)) :
    ∃ depth, TailReserveTransport (retainedOwningTail C D j slot).toPacketTailCore depth := by
  by_cases hj : j ∈ Set.range F.freeNode
  · rw [retainedOwningTail_free C D j slot hj]
    exact ⟨_, tailReserveTransport_of_unit (freeSymbolTail_factorTransport C D j slot hj.choose hj.choose_spec
      (freeSymbolAtlas_exists C j slot hj.choose hj.choose_spec).some)⟩
  · let hi := dependent_has_next j hj
    have children (q : Fin m) (hq : nextBand j hi ≤ q) :=
      retainedOwningTail_hasReserve C D q slot
    choose depth paid using children
    rw [retainedOwningTail_dependent C D j slot hi hj]
    exact retainedDependent_hasReserve C D j hi slot _ _ depth paid hj
termination_by m - j.val
decreasing_by
  have hqv := Fin.le_iff_val_le_val.mp ‹nextBand j hi ≤ q›
  change j.val + 1 ≤ q.val at hqv
  have := q.isLt
  omega

/-- The selected symbols used by a prepared derivative retain their source
fraction at the finite depth of the actual requests of their own tails. -/
theorem retainedSymbols_hasReserve (C : PacketCore Tag F n b) (D : PacketData C)
    (slot : ComplexDerivativeSlot (n+k)) :
    ∃ depth : Fin m → PacketRequest m n k b → ℕ,
      ∀ j, SymbolReserveTransport (retainedSymbols C D j slot) (depth j) := by
  choose depth hdepth using fun j => retainedOwningTail_hasReserve C D j slot
  exact ⟨depth, fun j => SymbolReserveTransport.of_tail (retainedOwningTail C D j slot) (hdepth j)⟩

#print axioms retainedStageZ_hasReserve
#print axioms retainedSymbolSeries_hasReserve
#print axioms retainedOwningTail_hasReserve
#print axioms retainedSymbols_hasReserve

end Hilbert16.CleanRoom
