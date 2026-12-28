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
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.BandRootFactors
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.Pending.RetainedOriginFactors
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.Pending.OpenSymbolDemandFloor
import Hilbert16.OwningSymbols.Pending.SymbolDemandItemFits
import Hilbert16.OwningSymbols.Pending.SymbolDemandMono
import Hilbert16.OwningSymbols.Pending.SymbolDemandShape
import Hilbert16.OwningSymbols.Pending.SymbolDemandSpec
import Hilbert16.OwningSymbols.Pending.SymbolEvalWeaken
import Hilbert16.OwningSymbols.Pending.SymbolEvaluation
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.SymbolEstimates
import Hilbert16.OwningSymbols.SymbolSourceOrigins
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
/-! # Full symbol-band root estimates with retained source origins

Source: 03-separation.tex:91–205; 04-calculus.tex:101–158,356–402,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
  (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ slot' : ComplexDerivativeSlot (n + k),
    SymbolTail C D q slot')
  (hsource : LaterSlotSources C D i hi slot σ)
  (hdep : i ∉ Set.range F.freeNode)

/-- The original transition supplier fixes the side requirement before the family. -/
def symbolBandRootSideNeed : PacketRequest m n k b → ℝ → ℝ :=
  (symbolTransitions_exists_items C D i hi slot σ hsource hdep).choose

/-- The side requirement reads only the data of the request fixed before the ceiling.
Source: 04-calculus.tex:101–109,141–158,315–390,458–481. -/
theorem symbolBandRootSideNeed_beforeCeiling : NeedBeforeCeiling (symbolBandRootSideNeed C D i hi slot σ hsource hdep) :=
  (symbolTransitions_exists_items C D i hi slot σ hsource hdep).choose_spec.2.2.1

/-- Choose full band bounds together with the exact origins of their sources.
The original label-bound and transition suppliers use the same atlas,
request, evaluation and differentiated input bounds. -/
def symbolBandRootBoundsOf (BA : BandAtlas (symbolBandData C D i hi slot σ hsource))
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i 0 R) (hG : TailUsesGuarded R)
    (W : PacketRequest m n k b) (hW : (symbolDemand C i hi R).Refines W) (ι : Type)
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E) (K : ℝ)
    (hK : PacketLabelGrowth A E (symbolDemand C i hi R) K)
    (hside : symbolBandRootSideNeed C D i hi slot σ hsource hdep R K ≤ R.minimumSideWeight) :
    {TB : OwningSymbols.TailBoundsOn (bandPart i 0 R) BA.atlas A E B
        (fun a => symbolEval C D i hi slot σ hsource BA R hR W hW (A.test a) (E a)) //
      TailLabelBoundsRetainedOrigins B TB.toTailLabelBoundsOn} := by
  let LB := Classical.choice (symbolLabelBounds_with_retainedOrigins_exists C D i hi slot σ hsource hdep
    BA R hR hG W hW ι A E B K hK)
  have transitions :=
    (symbolTransitions_exists_items C D i hi slot σ hsource hdep).choose_spec.2.2.2
      BA R hR hG W hW ι A E B K hK hside
  exact ⟨{
    toTailLabelBoundsOn := LB.val
    transitionThreshold := transitions.choose
    transitionThreshold_expressions := transitions.choose_spec.1
    transitionConstant := transitions.choose_spec.2.choose
    transition := Classical.choice transitions.choose_spec.2.choose_spec }, LB.property⟩

/-- The full original band-root structure with internally paired bounds.
Demand, evaluation, growth, side requirements and every transition retain
their original formulas. -/
def symbolBandRootEstimatesOf (BA : BandAtlas (symbolBandData C D i hi slot σ hsource)) :
    BandRootEstimates BA := by
  have growthData := (symbolGrowth_exists C D i hi slot σ hsource hdep).choose_spec
  have spec := symbolDemand_spec C i hi
  exact {
    demand := fun R _ => symbolDemand C i hi R
    demand_root := fun R _ sign => spec.root R sign
    demand_guarded := fun R _ h => spec.guarded R h
    demand_band := fun R _ => spec.band R
    demand_only := fun R _ => spec.only R
    demand_loose := fun R _ => spec.loose R
    demand_orders := fun R _ => ⟨rfl, rfl⟩
    demand_raiseSideWeight := fun R _ W => spec.raiseSideWeight R W
    demand_transitions := fun L R _ _ => symbolDemand_transitions C i hi L R
    demand_growthExtension := fun L R _ _ h => spec.growthExtension L R h
    demand_mono := fun _ _ _ _ h => symbolDemand_mono C i hi h
    demand_itemFits := (symbolDemand_itemFits C i hi).elim fun X hX =>
      ⟨X, fun L R _ _ h => hX L R h⟩
    demand_floor :=
      (symbolDemand_open_floor C C.labelDomains_open C.useDomains_open i hi).elim fun Lst h =>
        ⟨Lst, h.1, h.2.1, fun E _ hE => h.2.2 E hE⟩
    evaluate := fun R hR W hW T E => symbolEval C D i hi slot σ hsource BA R hR W hW T E
    evaluate_weaken := fun R hR W W' hW hW' h hB T E =>
      symbolEvaluation_weaken C D i hi slot σ hsource BA R hR W W' hW hW' h hB T E
    demand_sameShape := fun _ _ _ _ h => symbolDemand_sameShape C i hi h
    growth_sameShape := growthData.2.1
    growth := (symbolGrowth_exists C D i hi slot σ hsource hdep).choose
    growth_raiseSideWeight := growthData.1
    growthOfBase := growthData.2.2 BA
    sideNeed := symbolBandRootSideNeed C D i hi slot σ hsource hdep
    sideNeed_raiseSideWeight := (symbolTransitions_exists_items C D i hi slot σ hsource hdep).choose_spec.1
    bounds := fun R hR hG W hW ι A E B K hK hside =>
      ⟨(symbolBandRootBoundsOf C D i hi slot σ hsource hdep BA R hR hG W hW ι A E B K hK hside).val⟩ }

/-- The selected symbol reads its original root room and the same prescribed
domains away from that root on the longer interval.
Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77,95–109,356–402. -/
theorem symbolBandRoot_backstep (BA : BandAtlas (symbolBandData C D i hi slot σ hsource)) :
    RootBackstepStable (symbolBandRootEstimatesOf C D i hi slot σ hsource hdep BA) := by
  refine ⟨fun _ _ _ _ _ => rfl, ?_,
    (symbolTransitions_exists_items C D i hi slot σ hsource hdep).choose_spec.2.1,
    fun R hR W hw U E _ _ _ _ used => symbolEval_covers C D i hi slot σ hsource BA R hR W hw U E used⟩
  intro R hR c hc hX W hW hW' T E
  let X := R.withBackstep c hc
  change (symbolEvaluation_exists C D i hi slot σ hsource BA X hX W hW' T E).choose.domain =
    (symbolEvaluation_exists C D i hi slot σ hsource BA R hR W hW T E).choose.domain
  have hs := (symbolEvaluation_exists C D i hi slot σ hsource BA X hX W hW' T E).choose_spec
  have hs' := (symbolEvaluation_exists C D i hi slot σ hsource BA R hR W hW T E).choose_spec
  funext sign α
  by_cases hroot : α = ⟨i.castSucc, 0⟩
  · subst α
    exact (hs.1 sign).trans (hs'.1 sign).symm
  · by_cases hband : α.1.val = i.val
    · exact (hs.2.2.2.1 sign α hroot hband).trans (hs'.2.2.2.1 sign α hroot hband).symm
    · exact (hs.2.2.2.2 sign α hroot hband).trans (hs'.2.2.2.2 sign α hroot hband).symm

/-- On this literal full root, select bounds and half-factor certificates
together. The factor precedes all requests, families and input bounds. -/
theorem symbolBandRoot_factorTransport (BA : BandAtlas (symbolBandData C D i hi slot σ hsource)) :
    BandRootFactorTransport (symbolBandRootEstimatesOf C D i hi slot σ hsource hdep BA)
      (fun _ => (1 / 2 : ℝ)) := by
  intro R hR hG W hW ι A E B K hK hside
  let selected := symbolBandRootBoundsOf C D i hi slot σ hsource hdep BA
    R hR hG W hW ι A E B K hK hside
  exact ⟨selected.val, retainedOrigins_half_factors B selected.val.toTailLabelBoundsOn
    selected.property⟩

end

end Hilbert16.IndependentDerivatives
