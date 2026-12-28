import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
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
import Hilbert16.OwningSymbols.Pending.ExpBackgroundSources
import Hilbert16.OwningSymbols.Pending.ExpBackgroundTransitions
import Hilbert16.OwningSymbols.Pending.OpenSymbolDemandFloor
import Hilbert16.OwningSymbols.Pending.SymbolDemandFloor
import Hilbert16.OwningSymbols.Pending.SymbolDemandItemFits
import Hilbert16.OwningSymbols.Pending.SymbolDemandMono
import Hilbert16.OwningSymbols.Pending.SymbolDemandShape
import Hilbert16.OwningSymbols.Pending.SymbolDemandSpec
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
/-!
# One band of a background exponential

Source: 04-calculus.tex:101–158,315–354.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m) (hp : p.val + 1 < m)
  (hp0 : 0 < p.val) (l : Fin m) (next : CoefTail C D (nextBand p hp) 0)
  (control : ExpBackgroundProductControl C D p hp l next)

/-- The band estimates of every grafted atlas of the background exponential.
Source: 04-calculus.tex:101–158,315–354. -/
theorem expBackgroundBandEstimates (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l))
    (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control)) :
    Nonempty (BandRootEstimates BA) := by
  obtain ⟨growth, hgr, hgs, hgrowth⟩ := expBackgroundGrowth_exists C D p hp hp0 l next control
  obtain ⟨sideNeed, hsn, _, -, htr⟩ := expBackgroundTransitions_exists C D p hp hp0 l next control hnext
    (expBackgroundApprox_exists C D p hp l next control (backgroundSeries_approx_items C D p hp l) hnext)
  have spec := symbolDemand_spec C p hp
  refine ⟨{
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
    bounds := ?_ }⟩
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨LB⟩ := expBackgroundLabelBounds_exists C D p hp hp0 l next control
    (expBackgroundSources_exists C D p hp hp0 l next control) BA R hR hG W hW ι A E B K hK
  obtain ⟨H, hH, K', ⟨hT⟩⟩ := htr BA R hR hG W hW ι A E B K hK hside
  exact ⟨{
    toTailLabelBoundsOn := LB
    transitionThreshold := H
    transitionThreshold_expressions := hH
    transitionConstant := K'
    transition := hT }⟩

include hp0 control in
/-- One band of the background exponential: from the tail of `e^{b_{l,p+1}}`, the tail of
`e^{b_{l,p}}`. Source: 04-calculus.tex:141–158,315–354. -/
theorem expBackgroundTail_step (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l)) :
    ∃ T : PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)),
      T.KeepsOrders := by
  obtain ⟨BA⟩ := bandAtlas_exists (expBackgroundBandData C D p hp hp0 l next control)
  obtain ⟨RE⟩ := expBackgroundBandEstimates C D p hp hp0 l next control hnext BA
  obtain ⟨T, -, hTk⟩ := tailCore_of_band BA RE
  exact ⟨T, hTk⟩

end

end Hilbert16.OwningSymbols
