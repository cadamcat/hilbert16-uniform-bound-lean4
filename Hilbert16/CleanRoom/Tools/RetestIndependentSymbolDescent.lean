import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestDerivativeStep
import Hilbert16.CleanRoom.Tools.RetestIndependentAffineDescent
import Hilbert16.CleanRoom.Tools.RetestIndependentScaleDescent
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestIndependentSymbolBackground
import Hilbert16.CleanRoom.Tools.RetestIndependentSymbolDerivative
import Hilbert16.CleanRoom.Tools.RetestIndependentSymbolGraft
import Hilbert16.CleanRoom.Tools.RetestIndependentTailArithmetic
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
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
  {r : ℕ} {u : Space r} {TU TW : Type}
  {C : PacketCore TU E.F (E.n+r) (Fin.append E.b u)}
  {C' : PacketCore TW D.F (D.n+r) (Fin.append D.b u)}
  (π : Space (D.n+r) →L[ℝ] Space (E.n+r)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  (old : PacketData C) (new : PacketData C') (slot : Fin r) (imaginary : Bool)

/-- The selected symbols have retained arrays if the retained dependent
backgrounds and the actual later-scale factors have retained arrays.
The affine derivative equation uses strictly later symbols, so the
comparison descends through the retained nodes. -/
theorem independentSymbols_series_of_scale_factors
    (select : ∀ (t : Space D.n) (x : Space r), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (background : ∀ l ∉ range E.F.freeNode, ∀ sign,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (scaleFactors : ∀ (i : Fin E.m) (dep : i ∉ range E.F.freeNode)
      (hi : i.val+1 < E.m) (hi' : (p.node i).val+1 < D.m)
      (l : Fin E.m) (hl : i ≤ l) (d : l ∉ range E.F.freeNode)
      (hl' : p.node i ≤ p.node l) (d' : p.node l ∉ range D.F.freeNode),
      p.IndependentTailSeriesRetained π base (retainedScaleSeries C old i hi l hl d)
        (retainedScaleSeries C' new (p.node i) hi' (p.node l) hl' d')) :
    ∀ (i : Fin E.m) (sign : Bool),
      ((retainedSymbols C' new (p.node i) (unknownDerivativeSlot D.n D.k slot imaginary)).atlas.tree.array sign).toHahnSeries =
        p.independentReindexSeries π base ((retainedSymbols C old i (unknownDerivativeSlot E.n E.k slot imaginary)).atlas.tree.array sign).toHahnSeries := by
  intro i
  induction eq : E.m-i.val using Nat.strong_induction_on generalizing i with
  | _ rank ih =>
    intro sign
    by_cases free : i ∈ range E.F.freeNode
    · obtain ⟨l,rfl⟩ := free
      have oldZero := retainedSymbols_free_zero C old l (Fin.natAdd E.n slot) imaginary
      have newZero := retainedSymbols_free_zero C' new (p.free l) (Fin.natAdd D.n slot) imaginary
      have zeroSeries {N M : ℕ} {a : Space N} (T : PacketTree M N a) (h : T.array.IsZero) :
          (T.array sign).toHahnSeries = 0 := by
        apply HahnSeries.ext
        funext g
        exact h sign g
      rw [p.freeNode,unknownDerivativeSlot,unknownDerivativeSlot,zeroSeries _ oldZero,zeroSeries _ newZero,map_zero]
    · have hi := dependent_has_next i free
      have hi' := dependent_has_next (p.node i) (p.dependent i free)
      let L := old
      let L' := new
      let σ := fun q (_ : nextBand i hi ≤ q) t => retainedOwningTail C L q t
      let σ' := fun q (_ : nextBand (p.node i) hi' ≤ q) t => retainedOwningTail C' L' q t
      let src := retainedLaterSources C L i hi (unknownDerivativeSlot E.n E.k slot imaginary)
      let src' := retainedLaterSources C' L' (p.node i) hi' (unknownDerivativeSlot D.n D.k slot imaginary)
      let later := retainedScaleInput C L i hi
      let later' := retainedScaleInput C' L' (p.node i) hi'
      have bg (l : Fin E.m) (d : l ∉ range E.F.freeNode) :=
        p.independentBackgroundSeries_retained π base L L' i hi hi' l (background l d)
      have der (l : Fin E.m) (d : l ∉ range E.F.freeNode) :
          p.IndependentTailSeriesRetained π base (derivativeSeries C L i hi (unknownDerivativeSlot E.n E.k slot imaginary) σ src l)
            (derivativeSeries C' L' (p.node i) hi' (unknownDerivativeSlot D.n D.k slot imaginary) σ' src' (p.node l)) := by
        apply p.independentDerivativeSeries_retained π base L L' i hi hi' slot imaginary σ σ' src src' select l (background l d)
        intro q hq hq' sign
        have earlier : E.m-q.val < rank := by
          rw [← eq]
          change i.val+1 ≤ q.val at hq
          omega
        exact ih (E.m-q.val) earlier q rfl sign
      have size : E.m ≤ D.m := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.node.toEmbedding
      have scales (l : Fin E.m) (d : l ∉ range E.F.freeNode) :
          p.IndependentTailSeriesRetained π base (scaleDescent C L i hi later E.m l).val
            (scaleDescent C' L' (p.node i) hi' later' D.m (p.node l)).val := by
        apply p.independentScaleDescent_retained π base L L' i hi hi' later later'
          (scaleFactors i free hi hi') bg l E.m D.m <;> omega
      have symbol := p.independentSymbolDescent_retained π base L L' i hi hi' slot imaginary σ σ' src src' later later' scales bg der
      apply p.independentSymbols_dependent_series_of_coefficients π base old new i free slot imaginary sign hi hi'
      intro a
      exact symbol a sign

#print axioms independentSymbols_series_of_scale_factors

end Hilbert16.CleanRoom.Retention
