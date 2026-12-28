import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.RawTaylorFibers
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.GraphArrays
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestFormalCorrectionPolynomial
import Hilbert16.CleanRoom.Tools.RetestFormalMatrixRegular
import Hilbert16.CleanRoom.Tools.RetestFormalOwningSlices
import Hilbert16.CleanRoom.Tools.RetestFormalTailReads
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestIndependentUnknownArrays
import Hilbert16.CleanRoom.Tools.RetestPureOwningCorrection
import Hilbert16.CleanRoom.Tools.RetestPureRawTaylorArray
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # Formal compatibility of the pure owning Taylor arrays -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D) {q : ℕ} {u : Space q}
  (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  {TU TW : Type}
  {PU : OrdinaryImplicitProblem TU E.F E.n q E.b u} {PW : OrdinaryImplicitProblem TW D.F D.n q D.b u}
  {SU : RealSquarePacketSystem PU} {SW : RealSquarePacketSystem PW}
  (U : PacketTree E.m (E.n+q) (Fin.append E.b u)) (V : PacketTree D.m (D.n+q) (Fin.append D.b u))
  (j : Fin E.m) (sign : Bool)
  (symbolsU : OwningDerivativeSymbols SU.context) (symbolsW : OwningDerivativeSymbols SW.context)

local notation "oldSeries" => HahnSeries (FlagExponent E.m) (ComplexOrdinaryGerm (Fin.append E.b u))
local notation "newSeries" => HahnSeries (FlagExponent D.m) (ComplexOrdinaryGerm (Fin.append D.b u))
local notation "reindex" => p.independentReindexSeries π base

/-- The selected pure full correction arrays compare under retained
independent inputs by the regular formal Jacobian inverse identity. -/
theorem pureOwningCorrectionArray_compare
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (symbols : p.IndependentOwningSymbols π base symbolsU symbolsW) (a : ℝ) (i : Fin q) :
    (formalOwningCorrectionArray symbolsW sign (p.node j) a i).val.toHahnSeries =
      reindex (formalOwningCorrectionArray symbolsU sign j a i).val.toHahnSeries := by
  rw [formalOwningCorrectionArray_series,formalOwningCorrectionArray_series]
  exact p.formalOwningCorrectionSeries_compare π base symbolsU symbolsW select eqs sign j (symbols sign)
    _ _ (formalOwningInverse_right symbolsU sign j) (formalOwningInverse_left symbolsW sign (p.node j)) a i

/-- Original full pure raw Taylor weights respect retained independent
input reindexing at a matched owning band. -/
theorem pureRawTaylorWeight_compare
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (arrays : p.IndependentArrays π base U V)
    (symbols : p.IndependentOwningSymbols π base symbolsU symbolsW)
    (c : FlagExponent 1 × List (FlagExponent 1)) :
    (pureRawTaylorWeight symbolsW V (p.node j) sign c).toHahnSeries =
      reindex (pureRawTaylorWeight symbolsU U j sign c).toHahnSeries := by
  change Retest.CoefficientArray.toHahnSeriesHom (pureRawTaylorWeight symbolsW V (p.node j) sign c) =
    reindex (Retest.CoefficientArray.toHahnSeriesHom (pureRawTaylorWeight symbolsU U j sign c))
  simp only [pureRawTaylorWeight,map_sum,map_mul,map_prod,Retest.CoefficientArray.toHahnSeriesHom_apply,
    p.independentReindex_constant π base]
  apply Finset.sum_congr rfl
  intro color _
  rw [p.unknownArrayJet_series π base symbolsU symbolsW select sign (List.ofFn color)
    (p.owningSliceArray_retained π base arrays sign j (ofLex c.1).1) (symbols sign)]
  simp only [p.pureOwningCorrectionArray_compare π base j sign symbolsU symbolsW select eqs symbols]

/-- The full pure raw coefficient respects the retained formal map even
if the two finite syntactic collision sets differ. -/
theorem pureRawTaylorArray_compare
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (arrays : p.IndependentArrays π base U V)
    (symbols : p.IndependentOwningSymbols π base symbolsU symbolsW) (a : ℝ) :
    (pureRawTaylorArray symbolsW V (p.node j) sign a).toHahnSeries =
      reindex (pureRawTaylorArray symbolsU U j sign a).toHahnSeries := by
  classical
  let X := rawOwningTaylorFiber U (fullOwningSeeds PU sign j) sign j 0 a
  let Y := rawOwningTaylorFiber V (fullOwningSeeds PW sign (p.node j)) sign (p.node j) 0 a
  let w := fun c => (pureRawTaylorWeight symbolsW V (p.node j) sign c).toHahnSeries
  let v := fun c => reindex (pureRawTaylorWeight symbolsU U j sign c).toHahnSeries
  have newZero (c) (old : c ∈ X) (fresh : c ∉ Y) : w c = 0 := by
    have read := (mem_rawOwningTaylorFiber U (fullOwningSeeds PU sign j) sign j 0 a c).mp old
    have absent : (ofLex c.1).1 ∉ V.children sign (p.node j) 0 ∨
        ∃ g ∈ c.2, g ∉ implicitPositiveClosure (fullOwningSeeds PW sign (p.node j)) := by
      by_contra! h
      exact fresh ((mem_rawOwningTaylorFiber V (fullOwningSeeds PW sign (p.node j)) sign (p.node j) 0 a c).mpr
        ⟨h.1,h.2,read.2.2⟩)
    dsimp only [w]
    rw [pureRawTaylorWeight_absent symbolsW V (p.node j) sign c absent,Retest.CoefficientArray.toHahnSeries_zero]
  have oldZero (c) (new : c ∈ Y) (fresh : c ∉ X) : v c = 0 := by
    have read := (mem_rawOwningTaylorFiber V (fullOwningSeeds PW sign (p.node j)) sign (p.node j) 0 a c).mp new
    have absent : (ofLex c.1).1 ∉ U.children sign j 0 ∨
        ∃ g ∈ c.2, g ∉ implicitPositiveClosure (fullOwningSeeds PU sign j) := by
      by_contra! h
      exact fresh ((mem_rawOwningTaylorFiber U (fullOwningSeeds PU sign j) sign j 0 a c).mpr
        ⟨h.1,h.2,read.2.2⟩)
    dsimp only [v]
    rw [pureRawTaylorWeight_absent symbolsU U j sign c absent,Retest.CoefficientArray.toHahnSeries_zero,map_zero]
  have compare (c) : w c = v c := p.pureRawTaylorWeight_compare π base U V j sign symbolsU symbolsW
    select eqs arrays symbols c
  change Retest.CoefficientArray.toHahnSeriesHom (pureRawTaylorArray symbolsW V (p.node j) sign a) =
    reindex (Retest.CoefficientArray.toHahnSeriesHom (pureRawTaylorArray symbolsU U j sign a))
  simp only [pureRawTaylorArray,map_sum,Retest.CoefficientArray.toHahnSeriesHom_apply]
  change ∑ c ∈ Y, w c = ∑ c ∈ X, v c
  calc
    _ = ∑ c ∈ X ∪ Y, w c := Finset.sum_subset Finset.subset_union_right (by
      intro c hc hn
      exact newZero c ((Finset.mem_union.mp hc).resolve_right hn) hn)
    _ = ∑ c ∈ X ∪ Y, v c := Finset.sum_congr rfl (fun c _ => compare c)
    _ = _ := (Finset.sum_subset Finset.subset_union_left (by
      intro c hc hn
      exact oldZero c ((Finset.mem_union.mp hc).resolve_left hn) hn)).symm

#print axioms pureOwningCorrectionArray_compare
#print axioms pureRawTaylorWeight_compare
#print axioms pureRawTaylorArray_compare

end Hilbert16.CleanRoom.Retention
