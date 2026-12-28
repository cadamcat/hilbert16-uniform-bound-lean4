import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.BandRootFactors
import Hilbert16.IndependentDerivatives.SourceControls.ExponentialBandControls
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.BandTailItems
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.Pending.ArithmeticDemandUnderPrefix
import Hilbert16.OwningSymbols.Pending.BackgroundSeriesHeldWithZeros
import Hilbert16.OwningSymbols.Pending.BackgroundSeriesPrefixes
import Hilbert16.OwningSymbols.Pending.BandDemandUnderPrefix
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.BandTailHeldEntries
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Pending.BandTerminalOrigins
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
import Hilbert16.OwningSymbols.Pending.LastExponentialRequestPrefixes
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.SeriesHeldWithZeros
import Hilbert16.OwningSymbols.Pending.SeriesRequestPrefixes
import Hilbert16.OwningSymbols.Pending.SymbolRootOwnedEntries
import Hilbert16.OwningSymbols.Pending.SymbolRootRequestPrefix
import Hilbert16.OwningSymbols.Pending.TailHeldWithZerosAdapters
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.GraftedBand
/-! # Held demands and common prefixes of the background exponential bands

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304,315–354.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem expBackgroundSeries_preservesZeroRequestPrefix (C : PacketCore Tag F n b)
    (D : PacketData C) {j p : Fin m} (hp : p.val + 1 < m) (earlier : j ≤ p) (l : Fin m)
    (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next)
    (later : next.tail.PreservesRequestPrefix j 0) :
    (expBackgroundSeries C D p hp l next control).PreservesZeroRequestPrefix j :=
  TailSeries.mul_preservesZeroRequestPrefix earlier control
    (TailSeries.later_preservesZeroRequestPrefix earlier later)
    (TailSeries.exp_preservesZeroRequestPrefix earlier
      (TailSeries.posPart_preservesZeroRequestPrefix earlier
        (backgroundSeries_preservesZeroRequestPrefix earlier l)) _ _)

theorem expBackgroundBandTail_preservesZeroRequestPrefix (C : PacketCore Tag F n b) (D : PacketData C)
    {j p : Fin m} (hp : p.val + 1 < m) (hp0 : 0 < p.val) (earlier : j ≤ p) (l : Fin m)
    (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next)
    (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l))
    (later : next.tail.PreservesRequestPrefix j 0) :
    let BA := graftBand (expBackgroundBandData C D p hp hp0 l next control)
    (bandTailCoreOf BA (expBackgroundBandEstimates_with_source_controls_items
      C D p hp hp0 l next control hnext BA).choose).PreservesRequestPrefix j 0 := by
  let BA := graftBand (expBackgroundBandData C D p hp hp0 l next control)
  let root := expBackgroundBandEstimates_with_source_controls_items C D p hp hp0 l next control hnext BA
  change (bandTailCoreOf BA root.choose).PreservesRequestPrefix j 0
  intro R hR input
  have demand := root.choose_spec.2.2.2.2 R hR
  have rootPrefix : UnderPrefix j 0 (⟨p.castSucc, 0⟩ : PacketLabel m) :=
    ⟨Fin.le_iff_val_le_val.mp earlier, fun _ => rfl⟩
  have series := expBackgroundSeries_preservesZeroRequestPrefix C D hp earlier l next control later
  change RequestUnderPrefix j 0 (bandDemand BA root.choose R hR)
  refine bandDemand_underPrefix BA root.choose rootPrefix (fun a => series a) R hR input ?_
  rw [demand]
  exact symbolDemand_underZeroPrefix C hp earlier input

theorem expBackgroundLastTailCoreOf_heldWithZeros (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (positive : 0 < p.val) (last : p.val + 1 = m) :
    (expBackgroundLastTailCoreOf C D p positive last l).HeldWithZeros := by
  apply PacketTailCore.HeldRequestLaws.withFixedZeros
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L R _ hR _ kept _
    exact (lastExpDemand_heldDemandsKept C p l last hR kept).2
  · intro L R _ _ _ _ _ j joined _ input
    let earlier := { L with retainedJoins := {j} }
    have atJoin : HeldOwnedEntryPrefixes earlier R := by
      intro k picked
      have eq : k = j := Finset.mem_singleton.mp picked
      subst k
      exact input
    exact lastExpDemand_keepsOwnedEntryPrefixes C p l last (L := earlier) atJoin j (Finset.mem_singleton_self j)
  · intro R hR
    exact tailRequested_labelsAtOrAfter hR
  · intro R _
    exact lastExpDemand_terminalLabelsFrom C p l R
  · intro R _
    exact lastExpDemand_earlierUsesFrom C p l R

theorem expBackgroundBandTail_heldWithZeros (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : p.val + 1 < m) (positive : 0 < p.val) (l : Fin m)
    (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next)
    (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l))
    (nextPrefix : next.tail.PreservesRequestPrefix p 0) (nextLaws : next.HeldWithZeros) :
    let BA := graftBand (expBackgroundBandData C D p hp positive l next control)
    (bandTailCoreOf BA (expBackgroundBandEstimates_with_source_controls_items
      C D p hp positive l next control hnext BA).choose).HeldWithZeros := by
  let BA := graftBand (expBackgroundBandData C D p hp positive l next control)
  let root := expBackgroundBandEstimates_with_source_controls_items C D p hp positive l next control hnext BA
  have rootDemand := root.choose_spec.2.2.2.2
  have series : (expBackgroundSeries C D p hp l next control).HeldWithZeros :=
    TailSeries.mul_heldWithZeros control (TailSeries.later_heldWithZeros nextLaws)
      (TailSeries.exp_heldWithZeros
        (TailSeries.posPart_heldWithZeros (backgroundSeries_heldWithZeros C D p hp l)) _ _)
  have within := expBackgroundSeries_preservesZeroRequestPrefix C D hp (le_refl p) l next control nextPrefix
  change (bandTailCoreOf BA root.choose).HeldWithZeros
  exact bandTailCoreOf_heldWithZeros_of_symbolDemand BA root.choose
    (BandParentEntries.of_childPreservation _ within) rootDemand series

#print axioms expBackgroundBandTail_preservesZeroRequestPrefix
#print axioms expBackgroundLastTailCoreOf_heldWithZeros
#print axioms expBackgroundBandTail_heldWithZeros

end Hilbert16.RetestCompatibility.DerivativePassive
