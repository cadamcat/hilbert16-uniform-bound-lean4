import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestAffineDescent
import Hilbert16.CleanRoom.Tools.RetestDerivativeStep
import Hilbert16.CleanRoom.Tools.RetestFreeSymbols
import Hilbert16.CleanRoom.Tools.RetestGraftedSeries
import Hilbert16.CleanRoom.Tools.RetestScaleDescent
import Hilbert16.CleanRoom.Tools.RetestSymbolBackground
import Hilbert16.CleanRoom.Tools.RetestSymbolDerivative
import Hilbert16.CleanRoom.Tools.RetestTailArithmeticCompare
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.DependentConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveScales
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedRates
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The retained owning symbols from the actual later-scale factors -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols Hilbert16.LocalElimination
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {C : PacketCore E.Tag E.F E.n E.b} {C' : PacketCore D.Tag D.F D.n D.b}
  (old : ComplexDatumLaw C) (new : ComplexDatumLaw C') (slot : Fin (E.n+E.k))

/-- The selected symbols have retained arrays if the retained dependent
backgrounds and the actual later-scale factors have retained arrays.
The affine derivative equation uses strictly later symbols, so the
comparison descends through the retained nodes. -/
theorem symbols_series_of_scale_factors
    (background : ∀ l ∉ range E.F.freeNode, ∀ sign,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (scaleFactors : ∀ (i : Fin E.m) (dep : i ∉ range E.F.freeNode)
      (hi : i.val+1 < E.m) (hi' : (p.node i).val+1 < D.m)
      (l : Fin E.m) (hl : i ≤ l) (d : l ∉ range E.F.freeNode)
      (hl' : p.node i ≤ p.node l) (d' : p.node l ∉ range D.F.freeNode),
      p.TailSeriesRetained (retainedScaleSeries C old.choose i hi l hl d)
        (retainedScaleSeries C' new.choose (p.node i) hi' (p.node l) hl' d')) :
    ∀ (i : Fin E.m) (sign : Bool),
      ((Calculation.symbols C' new (p.node i) (p.position slot,false)).atlas.tree.array sign).toHahnSeries =
        p.reindexSeries ((Calculation.symbols C old i (slot,false)).atlas.tree.array sign).toHahnSeries := by
  intro i
  induction eq : E.m-i.val using Nat.strong_induction_on generalizing i with
  | _ rank ih =>
    intro sign
    by_cases free : i ∈ range E.F.freeNode
    · obtain ⟨l,rfl⟩ := free
      exact p.symbols_free_series old new slot l sign
    · have hi := dependent_has_next i free
      have hi' := dependent_has_next (p.node i) (p.dependent i free)
      let L := old.choose
      let L' := new.choose
      let σ := fun q (_ : nextBand i hi ≤ q) t => retainedOwningTail C L q t
      let σ' := fun q (_ : nextBand (p.node i) hi' ≤ q) t => retainedOwningTail C' L' q t
      let src := retainedLaterSources C L i hi (slot,false)
      let src' := retainedLaterSources C' L' (p.node i) hi' (p.position slot,false)
      let later := retainedScaleInput C L i hi
      let later' := retainedScaleInput C' L' (p.node i) hi'
      have bg (l : Fin E.m) (d : l ∉ range E.F.freeNode) :=
        p.backgroundSeries_retained L L' i hi hi' l (background l d)
      have der (l : Fin E.m) (d : l ∉ range E.F.freeNode) :
          p.TailSeriesRetained (derivativeSeries C L i hi (slot,false) σ src l)
            (derivativeSeries C' L' (p.node i) hi' (p.position slot,false) σ' src' (p.node l)) := by
        apply p.derivativeSeries_retained L L' i hi hi' slot σ σ' src src' l (background l d)
        intro q hq hq' sign
        have earlier : E.m-q.val < rank := by
          rw [← eq]
          change i.val+1 ≤ q.val at hq
          omega
        exact ih (E.m-q.val) earlier q rfl sign
      have size : E.m ≤ D.m := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.node.toEmbedding
      have scales (l : Fin E.m) (d : l ∉ range E.F.freeNode) :
          p.TailSeriesRetained (scaleDescent C L i hi later E.m l).val
            (scaleDescent C' L' (p.node i) hi' later' D.m (p.node l)).val := by
        apply p.scaleDescent_retained L L' i hi hi' later later'
          (scaleFactors i free hi hi') bg l E.m D.m <;> omega
      have symbol := p.symbolDescent_retained L L' i hi hi' slot σ σ' src src' later later' scales bg der
      apply p.symbols_dependent_series_of_coefficients old new i free slot sign hi hi'
      intro a
      exact symbol a sign

#print axioms symbols_series_of_scale_factors

end Hilbert16.CleanRoom.Retention
