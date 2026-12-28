import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestDerivativeArrays
import Hilbert16.CleanRoom.Tools.RetestFreeSymbols
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained arrays of the actual independent derivative operation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {C Q : PacketCore E.Tag E.F E.n E.b} {C' Q' : PacketCore D.Tag D.F D.n D.b}

/-- The selected derivative uses the full formal monomial rule of its
actual owning symbols. The free symbols have already been compared,
so only the dependent symbol arrays have to be supplied. -/
theorem derivativeStep_series_of_dependent_symbols
    (retained : ∀ sign, (C'.tree.array sign).toHahnSeries = p.reindexSeries (C.tree.array sign).toHahnSeries)
    (i : Fin (E.n+E.k)) (old : Calculation.derivativeStep C i Q)
    (new : Calculation.derivativeStep C' (p.position i) Q')
    (dependent : ∀ (L : ComplexDatumLaw C) (L' : ComplexDatumLaw C') (j : Fin E.m),
      j ∉ range E.F.freeNode → ∀ sign,
        ((Calculation.symbols C' L' (p.node j) (p.position i,false)).atlas.tree.array sign).toHahnSeries =
          p.reindexSeries ((Calculation.symbols C L j (i,false)).atlas.tree.array sign).toHahnSeries) :
    ∀ sign, (Q'.tree.array sign).toHahnSeries = p.reindexSeries (Q.tree.array sign).toHahnSeries := by
  obtain ⟨L,rfl⟩ := old
  obtain ⟨L',rfl⟩ := new
  intro sign
  change ((Calculation.selectedDerivative C' L' (p.position i)).core.tree.array sign).toHahnSeries =
    p.reindexSeries (((Calculation.selectedDerivative C L i).core.tree.array sign).toHahnSeries)
  rw [(Calculation.selectedDerivative C' L' (p.position i)).formal,
    (Calculation.selectedDerivative C L i).formal]
  apply p.differentiatedArraySeries_of_symbols _ _ i sign (retained sign)
  intro j
  by_cases free : j ∈ range E.F.freeNode
  · obtain ⟨l,rfl⟩ := free
    exact p.symbols_free_series L L' i l sign
  · exact dependent L L' j free sign

/-- A packet with only independent scale nodes needs no dependent
symbol hypothesis for its actual retained derivative operation. -/
theorem derivativeStep_series_of_free_nodes
    (free : Function.Surjective E.F.freeNode)
    (retained : ∀ sign, (C'.tree.array sign).toHahnSeries = p.reindexSeries (C.tree.array sign).toHahnSeries)
    (i : Fin (E.n+E.k)) (old : Calculation.derivativeStep C i Q)
    (new : Calculation.derivativeStep C' (p.position i) Q') :
    ∀ sign, (Q'.tree.array sign).toHahnSeries = p.reindexSeries (Q.tree.array sign).toHahnSeries :=
  p.derivativeStep_series_of_dependent_symbols retained i old new
    (fun _ _ j dep => (dep (free j)).elim)

#print axioms derivativeStep_series_of_dependent_symbols
#print axioms derivativeStep_series_of_free_nodes

end Hilbert16.CleanRoom.Retention
