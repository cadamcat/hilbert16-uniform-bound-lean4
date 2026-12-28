import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.BandBackstep
import Hilbert16.IndependentDerivatives.SourceControls.BandRootFactors
import Hilbert16.IndependentDerivatives.SourceControls.BandSourceFactors
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.Pending.BandFactorMinimum
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesFactorChoices
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.SymbolBandRoot
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.BandTailItems
import Hilbert16.OwningSymbols.BandTailSide
import Hilbert16.OwningSymbols.Pending.BandNonneg
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailAlgebraItems
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.TailSideAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.BandEvaluation
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.BandRootTransport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.DependentConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.GraftPath
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.GraftedBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSeriesItems
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSide
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSeries
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesFunctions
/-! # Dependent owning tails with all internal coefficient recipes retained -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.IndependentDerivatives
open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section
variable (C : PacketCore Tag F n b) (D : PacketData C)
    (j : Fin m) (slot : ComplexDerivativeSlot (n + k)) (hi : j.val + 1 < m)
    (hj : j ∉ Set.range F.freeNode)
    (σ : ∀ q : Fin m, nextBand j hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k),
      SymbolTail C D q s) (hsource : LaterSlotSources C D j hi slot σ)

include hj in
/-- The selected graft has the original raw functions through the first
child level. Its actual coefficient tails and root estimates jointly
supply a positive comparison for each request. The tail is the band tail of
the graft with the estimates of the series.
Source: 04-calculus.tex:315–354,356–402,407–429. The original finite formulas are retained on longer
backward intervals, 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,315–354,356–402. -/
theorem retainedDependent_with_sources_items :
    ∃ T : SymbolTail C D j slot, (T.atlas =
      (graftBand (seriesBandData (symbolBandData C D j hi slot σ hsource)
        (retainedSymbolSeries C D j hi slot σ hsource))).atlas ∧
      ∃ theta : PacketRequest m n k b → ℝ, (∀ R, 0 < theta R) ∧
        TailFactorTransport T.toPacketTailCore theta ∧ TailBackstepStable T.toPacketTailCore) ∧
      ((∀ q h, (σ q h slot).toPacketTailCore.ReadsItems ∧ (σ q h slot).toPacketTailCore.ReadsBeforeCeiling) →
        T.toPacketTailCore.ReadsItems ∧ T.toPacketTailCore.ReadsBeforeCeiling) ∧
      ((∀ q h, (σ q h slot).toPacketTailCore.SideBeforeCeiling) → T.toPacketTailCore.SideBeforeCeiling) ∧
      T.toPacketTailCore = bandTailCoreOf
        (graftBand (seriesBandData (symbolBandData C D j hi slot σ hsource)
          (retainedSymbolSeries C D j hi slot σ hsource)))
        (seriesBandEstimates (symbolBandData C D j hi slot σ hsource) (retainedSymbolSeries C D j hi slot σ hsource)
          (funext (retainedSymbolSeries_same C D j hi slot σ hsource).coefficient)
          (funext fun _ => (retainedSymbolSeries_same C D j hi slot σ hsource).support)
          (symbolBandRootEstimatesOf C D j hi slot σ hsource hj (graftBand (symbolBandData C D j hi slot σ hsource)))) := by
  let BD := symbolBandData C D j hi slot σ hsource
  let s := retainedSymbolSeries C D j hi slot σ hsource
  let BD' := seriesBandData BD s
  have hs := retainedSymbolSeries_same C D j hi slot σ hsource
  have hf : (fun a => (s.coef a).fn) = BD.coefficient := funext hs.coefficient
  have hc : (fun _ : Bool => s.support) = BD.children := funext (fun _ => hs.support)
  let Q := symbolBandRootEstimatesOf C D j hi slot σ hsource hj (graftBand BD)
  let BA := graftBand BD'
  let RE := seriesBandEstimates BD s hf hc Q
  have root : BandRootFactorTransport RE (fun _ => 1 / 2) :=
    bandRootEstimatesTransport_factor Q (graftBand_raw_eq BD BD' hf)
      (graftBand_children_eq BD BD' hc) _
      (symbolBandRoot_factorTransport C D j hi slot σ hsource hj (graftBand BD))
  let T : SymbolTail C D j slot := {
    toPacketTailCore := bandTailCoreOf BA RE
    nonneg := bandAtlas_nonneg BA (fun _ a ha => s.nonneg a ha)
    zero_reachable := fun sign q hq => graftBand_path BD' sign q (Fin.lt_def.mp hq)
    keeps := bandTailCoreOf_keepsOrders BA RE }
  obtain ⟨θ, hθ, child⟩ := tailSeriesSourceFactors_exists s
    (retainedSymbolSeries_sources C D j hi slot σ hsource)
  refine ⟨T, ⟨rfl, bandSourceFactor j 0 (fun _ => 1 / 2) θ, ?_, ?_, ?_⟩, fun hσ => ?_, fun hσ => ?_, rfl⟩
  · intro R
    exact (bandSourceFactor_spec j 0 (fun _ => (1 / 2 : ℝ)) θ R
      (by norm_num) (fun a _ => hθ a (childReq j 0 a R))).1
  · exact bandTail_factorTransport BA RE (fun _ => (1 / 2 : ℝ)) θ
      (fun _ => by norm_num) hθ root child
  · have st : RootBackstepStable Q := symbolBandRoot_backstep C D j hi slot σ hsource hj (graftBand BD)
    have rootStable : RootBackstepStable RE := by
      refine ⟨st.demand, ?_, st.side, ?_⟩
      swap
      · intro R hR W hW U E z cover sign α used
        have le : α.1.val ≤ j.val + 1 := by
          rcases used.requestedMainLabel with label | ⟨u, hu, _, _, rfl, _⟩
          · exact bandPart_label_le R sign α label
          · exact bandPart_use_le R u hu
        change z ∈ bandEvalDomain (j.val + 1) (Q.evaluate R hR W hW U E) sign α
        rw [bandEvalDomain, if_pos le]
        exact st.covers R hR W hW U E z cover sign α used
      intro R hR c hC hX W hW hW' U E
      let X := R.withBackstep c hC
      funext sign α
      change bandEvalDomain (j.val + 1) (Q.evaluate X hX W hW' U E) sign α =
        bandEvalDomain (j.val + 1) (Q.evaluate R hR W hW U E) sign α
      unfold bandEvalDomain
      rw [st.domain R hR c hC hX W hW hW' U E]
    exact bandTail_backstep BA RE rootStable
      (tailSeries_backstep (retainedSymbolSeries_sources C D j hi slot σ hsource))
  · have hs := retainedSymbolSeries_reads C D j hi slot σ hsource hσ
    exact ⟨bandTailCoreOf_readsItems BA RE (fun _ _ _ _ h => symbolDemand_agreeOnItems C j hi h) (fun a => hs.1 a),
      bandTailCoreOf_readsBeforeCeiling BA RE (fun _ _ _ _ h => symbolDemand_sameBeforeCeiling C j hi h) (fun a => hs.2 a)⟩
  · exact bandTailCoreOf_sideBeforeCeiling BA RE (symbolBandRootSideNeed_beforeCeiling C D j hi slot σ hsource hj)
      (fun a => retainedSymbolSeries_sideBeforeCeiling C D j hi slot σ hsource hσ a)

include hj in
/-- The selected graft has the original raw functions through the first
child level. Its actual coefficient tails and root estimates jointly
supply a positive comparison for each request.
Source: 04-calculus.tex:315–354,356–402,407–429. -/
theorem retainedDependent_with_sources :
    ∃ T : SymbolTail C D j slot, T.atlas =
      (graftBand (seriesBandData (symbolBandData C D j hi slot σ hsource)
        (retainedSymbolSeries C D j hi slot σ hsource))).atlas ∧
      ∃ theta : PacketRequest m n k b → ℝ, (∀ R, 0 < theta R) ∧
        TailFactorTransport T.toPacketTailCore theta ∧ TailBackstepStable T.toPacketTailCore := by
  obtain ⟨T, h, _⟩ := retainedDependent_with_sources_items C D j slot hi hj σ hsource
  exact ⟨T, h⟩

/-- Choose the dependent symbol together with its original sources.
Source: 04-calculus.tex:356–402,407–429. -/
def retainedDependent : SymbolTail C D j slot :=
  (retainedDependent_with_sources_items C D j slot hi hj σ hsource).choose

/-- The selected series gives the whole atlas of the dependent symbol.
Source: 04-calculus.tex:315–354,356–390. -/
theorem retainedDependent_atlas :
    (retainedDependent C D j slot hi hj σ hsource).atlas =
      (graftBand (seriesBandData (symbolBandData C D j hi slot σ hsource)
        (retainedSymbolSeries C D j hi slot σ hsource))).atlas :=
  (retainedDependent_with_sources_items C D j slot hi hj σ hsource).choose_spec.1.1

include hj in
/-- The full graft realizes the retained coefficient series.
Source: 04-calculus.tex:315–354,356–390. -/
theorem retainedDependent_exists :
    ∃ T : SymbolTail C D j slot, T.atlas =
      (graftBand (seriesBandData (symbolBandData C D j hi slot σ hsource)
        (retainedSymbolSeries C D j hi slot σ hsource))).atlas :=
  ⟨retainedDependent C D j slot hi hj σ hsource,
    retainedDependent_atlas C D j slot hi hj σ hsource⟩

/-- The array is the coefficient projection of the selected graft.
Source: 04-calculus.tex:362–385. -/
theorem retainedDependent_array (sign : Bool) (ν : Retest.FlagExponent m) :
    ((retainedDependent C D j slot hi hj σ hsource).atlas.tree.array sign).coeff ν =
      if ∀ (q : Fin m) (_ : q.val < j.val), exponentCoordinates m ν q = 0 then
        ((((retainedSymbolSeries C D j hi slot σ hsource).coef
          (exponentCoordinates m ν j)).tail.atlas.tree.array sign).coeff ν)
      else 0 := by
  rw [retainedDependent_atlas]
  exact (graftBand (seriesBandData (symbolBandData C D j hi slot σ hsource)
    (retainedSymbolSeries C D j hi slot σ hsource))).array sign ν

/-- The chosen dependent symbol reads only the items of its requests, and only their data before the ceiling, when the later
symbols at its slot do. Source: 04-calculus.tex:141–158,315–402. -/
theorem retainedDependent_reads
    (hσ : ∀ q h, (σ q h slot).toPacketTailCore.ReadsItems ∧ (σ q h slot).toPacketTailCore.ReadsBeforeCeiling) :
    (retainedDependent C D j slot hi hj σ hsource).toPacketTailCore.ReadsItems ∧
      (retainedDependent C D j slot hi hj σ hsource).toPacketTailCore.ReadsBeforeCeiling :=
  (retainedDependent_with_sources_items C D j slot hi hj σ hsource).choose_spec.2.1 hσ

/-- The chosen dependent symbol has a side need before the ceiling when the later symbols at its slot do.
Source: 04-calculus.tex:141–158,315–402,407–429. -/
theorem retainedDependent_sideBeforeCeiling (hσ : ∀ q h, (σ q h slot).toPacketTailCore.SideBeforeCeiling) :
    (retainedDependent C D j slot hi hj σ hsource).toPacketTailCore.SideBeforeCeiling :=
  (retainedDependent_with_sources_items C D j slot hi hj σ hsource).choose_spec.2.2.1 hσ

/-- The selected dependent symbol names only the domains of its requests when the later coefficients do.
Source: `04-calculus.tex:141–158,315–402`. -/
theorem retainedDependent_keepsNamed (hσ : ∀ q h, (σ q h slot).toPacketTailCore.KeepsNamed) :
    (retainedDependent C D j slot hi hj σ hsource).toPacketTailCore.KeepsNamed := by
  have tail := (retainedDependent_with_sources_items C D j slot hi hj σ hsource).choose_spec.2.2.2
  change (retainedDependent C D j slot hi hj σ hsource).toPacketTailCore = _ at tail
  rw [tail]
  exact bandTailCoreOf_keepsNamed _ _ (fun R _ => symbolDemand_namedWithin C j hi R)
    (fun a => retainedSymbolSeries_keepsNamed C D j hi slot σ hsource hσ a)

end

end Hilbert16.RetestCompatibility.DerivativePassive
