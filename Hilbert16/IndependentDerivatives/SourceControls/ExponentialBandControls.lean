import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.BandBackstep
import Hilbert16.IndependentDerivatives.SourceControls.BandRootFactors
import Hilbert16.IndependentDerivatives.SourceControls.BandSourceFactors
import Hilbert16.IndependentDerivatives.SourceControls.Pending.BandFactorMinimum
import Hilbert16.IndependentDerivatives.SourceControls.Pending.ExponentialSeries
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesFactorChoices
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.BandTailItems
import Hilbert16.OwningSymbols.ExpBackgroundBand
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.ExpBackgroundEval
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.Pending.BackgroundSeriesApprox
import Hilbert16.OwningSymbols.Pending.BandAtlas
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.ExpBackgroundApprox
import Hilbert16.OwningSymbols.Pending.ExpBackgroundEvalWeaken
import Hilbert16.OwningSymbols.Pending.ExpBackgroundGrowth
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLabelBounds
import Hilbert16.OwningSymbols.Pending.ExpBackgroundTransitions
import Hilbert16.OwningSymbols.Pending.OpenSymbolDemandFloor
import Hilbert16.OwningSymbols.Pending.SymbolDemandItemFits
import Hilbert16.OwningSymbols.Pending.SymbolDemandMono
import Hilbert16.OwningSymbols.Pending.SymbolDemandShape
import Hilbert16.OwningSymbols.Pending.SymbolDemandSpec
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
/-! # Background exponential bands with retained original sources

Source: 03-separation.tex:174–204; 04-calculus.tex:315–354,356–402,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m) (hp : p.val + 1 < m)
  (hp0 : 0 < p.val) (l : Fin m) (next : CoefTail C D (nextBand p hp) 0)
  (control : ExpBackgroundProductControl C D p hp l next)

/-- Construct the full root estimates from the original exponential source
selection together with the same analytic and transition bounds. A longer
backward interval on the same test keeps the root and factor domains. Their
demand is the demand of the owning symbol at the band.
Source: 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,95–109,315–354. -/
theorem expBackgroundBandEstimates_with_source_controls_items
    (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l))
    (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control)) :
    ∃ RE : BandRootEstimates BA, (BandRootFactorTransport RE (fun _ => (1 / 2 : ℝ)) ∧
      RootBackstepStable RE) ∧ RE.ReadsItems ∧ RE.ReadsBeforeCeiling ∧ NeedBeforeCeiling RE.sideNeed ∧
      ∀ R hR, RE.demand R hR = symbolDemand C p hp R := by
  obtain ⟨growth, hgr, hgs, hgrowth⟩ := expBackgroundGrowth_exists C D p hp hp0 l next control
  obtain ⟨sideNeed, hsn, hback, hceil, htr⟩ := expBackgroundTransitions_exists C D p hp hp0 l next control hnext
    (expBackgroundApprox_exists C D p hp l next control (backgroundSeries_approx_items C D p hp l) hnext)
  have spec := symbolDemand_spec C p hp
  let RE : BandRootEstimates BA := {
    demand := fun R _ => symbolDemand C p hp R
    demand_root := fun R _ sign => spec.root R sign
    demand_guarded := fun R _ h => spec.guarded R h
    demand_band := fun R _ => spec.band R
    demand_only := fun R _ => spec.only R
    demand_loose := fun R _ => spec.loose R
    demand_orders := fun R _ => ⟨rfl, rfl⟩
    demand_raiseSideWeight := fun R _ W => spec.raiseSideWeight R W
    demand_transitions := fun L R _ _ => symbolDemand_transitions C p hp L R
    demand_growthExtension := fun L R _ _ h => spec.growthExtension L R h
    demand_mono := fun _ _ _ _ h => symbolDemand_mono C p hp h
    demand_itemFits := (symbolDemand_itemFits C p hp).elim fun X hX => ⟨X, fun L R _ _ h => hX L R h⟩
    demand_floor := (symbolDemand_open_floor C C.labelDomains_open C.useDomains_open p hp).elim fun Lst h => ⟨Lst, h.1, h.2.1, fun E _ hE => h.2.2 E hE⟩
    evaluate := fun R hR W hW T E => expBackgroundEval C D p hp hp0 l next control BA R hR W hW T E
    evaluate_weaken := fun R hR W W' hW hW' h hB T E =>
      expBackgroundEval_weaken C D p hp hp0 l next control BA R hR W W' hW hW' h hB T E
    demand_sameShape := fun _ _ _ _ h => symbolDemand_sameShape C p hp h
    growth_sameShape := hgs
    growth := growth
    growth_raiseSideWeight := hgr
    growthOfBase := hgrowth BA
    sideNeed := sideNeed
    sideNeed_raiseSideWeight := hsn
    bounds := by
      intro R hR hG W hW ι A E B K hK hside
      obtain ⟨LB, _⟩ := expBackgroundLabelBounds_with_source_controls_exists C D p hp hp0 l next control
        BA R hR hG W hW ι A E B K hK
      obtain ⟨H, hH, K', ⟨hT⟩⟩ := htr BA R hR hG W hW ι A E B K hK hside
      exact ⟨{
        toTailLabelBoundsOn := LB
        transitionThreshold := H
        transitionThreshold_expressions := hH
        transitionConstant := K'
        transition := hT }⟩ }
  have stable : RootBackstepStable RE := by
    refine ⟨fun _ _ _ _ _ => rfl, ?_, hback,
      fun R hR W hw U E _ _ _ _ used =>
        expBackgroundEval_covers C D p hp hp0 l next control BA R hR W hw U E used⟩
    intro R hR c hc hX W hW hW' T E
    let X := R.withBackstep c hc
    change (expBackgroundEval C D p hp hp0 l next control BA X hX W hW' T E).domain =
      (expBackgroundEval C D p hp hp0 l next control BA R hR W hW T E).domain
    funext sign α
    by_cases hroot : α = ⟨p.castSucc, 0⟩
    · subst α
      exact ((expBackgroundEval_spec C D p hp hp0 l next control BA X hX W hW' T E).1 sign).trans
        ((expBackgroundEval_spec C D p hp hp0 l next control BA R hR W hW T E).1 sign).symm
    · have hleft := expBackgroundEval_domain_off C D p hp hp0 l next control BA X hX W hW' T E
      have hright := expBackgroundEval_domain_off C D p hp hp0 l next control BA R hR W hW T E
      by_cases hband : α.1.val = p.val
      · exact (hleft.1 sign α hroot hband).trans (hright.1 sign α hroot hband).symm
      · exact (hleft.2 sign α hroot hband).trans (hright.2 sign α hroot hband).symm
  refine ⟨RE, ⟨?_, stable⟩, fun _ _ _ _ h => symbolDemand_agreeOnItems C p hp h,
    fun _ _ _ _ h => symbolDemand_sameBeforeCeiling C p hp h, hceil, fun _ _ => rfl⟩
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨LB, hLB⟩ := expBackgroundLabelBounds_with_source_controls_exists C D p hp hp0 l next control
    BA R hR hG W hW ι A E B K hK
  obtain ⟨H, hH, K', ⟨hT⟩⟩ := htr BA R hR hG W hW ι A E B K hK hside
  exact ⟨{
    toTailLabelBoundsOn := LB
    transitionThreshold := H
    transitionThreshold_expressions := hH
    transitionConstant := K'
    transition := hT }, hLB⟩


/-- Construct the full root estimates from the original exponential source
selection together with the same analytic and transition bounds.
Source: 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,95–109,315–354. -/
theorem expBackgroundBandEstimates_with_source_controls
    (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l))
    (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control)) :
    ∃ RE : BandRootEstimates BA, BandRootFactorTransport RE (fun _ => (1 / 2 : ℝ)) ∧
      RootBackstepStable RE := by
  obtain ⟨RE, h, _⟩ := expBackgroundBandEstimates_with_source_controls_items C D p hp hp0 l next control hnext BA
  exact ⟨RE, h⟩

include hp0 in
/-- Assemble the actual exponential band from its certified later coefficient.
The finite request fixes the minimum of the root and requested child factors
before choosing any controlled family or differentiated bounds. The original finite formulas are retained on longer
backward intervals, 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,315–354,356–402. -/
theorem expBackgroundTail_step_with_source_controls
    (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l))
    (hsource : CoefTailSourceControls next) :
    ∃ T : PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)),
      T.KeepsOrders ∧ ∃ theta : PacketRequest m n k b → ℝ,
        (∀ R, 0 < theta R) ∧ TailFactorTransport T theta ∧ TailBackstepStable T := by
  have control := expBackgroundProductControl_of_source C D p hp l next hsource
  obtain ⟨BA⟩ := bandAtlas_exists (expBackgroundBandData C D p hp hp0 l next control)
  obtain ⟨RE, hRE, stable⟩ := expBackgroundBandEstimates_with_source_controls C D p hp hp0 l next control hnext BA
  obtain ⟨thetaChild, hpositiveChild, hchild⟩ := tailSeriesSourceFactors_exists
    (expBackgroundSeries C D p hp l next control)
    (expBackgroundSeries_source_controls C D p hp l next hsource)
  refine ⟨bandTailCoreOf BA RE, bandTailCoreOf_keepsOrders BA RE,
    bandSourceFactor p 0 (fun _ => (1 / 2 : ℝ)) thetaChild, ?_, ?_, ?_⟩
  · intro R
    exact (bandSourceFactor_spec p 0 (fun _ => (1 / 2 : ℝ)) thetaChild R
      (by norm_num) (fun a _ => hpositiveChild a (childReq p 0 a R))).1
  · exact bandTail_factorTransport BA RE (fun _ => (1 / 2 : ℝ)) thetaChild
      (fun _ => by norm_num) hpositiveChild hRE hchild
  · exact bandTail_backstep BA RE stable (tailSeries_backstep
      (expBackgroundSeries_source_controls C D p hp l next hsource))

end

end Hilbert16.IndependentDerivatives
