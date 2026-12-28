import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.Tools.RetestFormalInsertedCorrection
import Hilbert16.CleanRoom.Tools.RetestFormalMatrixRegular
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestPureOwningCorrection
import Hilbert16.CleanRoom.Tools.RetestPureRawCompare
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # Pure graph extraction at an inserted owning band -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical Hilbert16.Retest

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

/-- Without any formal correction, the pure finite Taylor sum is
exactly its original normalized owning slice. -/
theorem pureRawTaylorArray_of_zeroCorrections (symbols : OwningDerivativeSymbols S.context)
    (T : PacketTree m (n+q) (Fin.append b u)) (j : Fin m) (a : ℝ) (sign : Bool)
    (zero : ∀ g ∈ implicitPositiveClosure (fullOwningSeeds P sign j), ∀ i,
      (formalOwningCorrectionArray symbols sign j (ofLex g).1 i).val = 0) :
    pureRawTaylorArray symbols T j sign a = owningSliceArray T sign j a := by
  let fiber := rawOwningTaylorFiber T (fullOwningSeeds P sign j) sign j 0 a
  let c₀ : FlagExponent 1 × List (FlagExponent 1) := (owningExponent a,[])
  have nil_unique (c : FlagExponent 1 × List (FlagExponent 1)) (mem : c ∈ fiber) (nil : c.2 = []) : c = c₀ := by
    have read := (mem_rawOwningTaylorFiber T (fullOwningSeeds P sign j) sign j 0 a c).mp mem
    have eq : c.1 = owningExponent a := by simpa [nil] using read.2.2
    exact Prod.ext eq nil
  have nonempty_zero (c : FlagExponent 1 × List (FlagExponent 1)) (mem : c ∈ fiber) (other : c ≠ c₀) :
      pureRawTaylorWeight symbols T j sign c = 0 := by
    have nonempty : c.2 ≠ [] := fun nil => other (nil_unique c mem nil)
    obtain ⟨g,w,read⟩ := List.exists_cons_of_ne_nil nonempty
    have hg : g ∈ c.2 := by rw [read]; exact List.mem_cons_self
    have rule := (mem_rawOwningTaylorFiber T (fullOwningSeeds P sign j) sign j 0 a c).mp mem
    obtain ⟨t,readG⟩ := List.mem_iff_get.mp hg
    unfold pureRawTaylorWeight
    apply Finset.sum_eq_zero
    intro color _
    have factor : (formalOwningCorrectionArray symbols sign j (ofLex (c.2.get t)).1 (color t)).val = 0 := by
      rw [readG]
      exact zero g (rule.2.1 g hg) (color t)
    rw [Finset.prod_eq_zero (Finset.mem_univ t) factor,mul_zero]
  have selected : pureRawTaylorWeight symbols T j sign c₀ = owningSliceArray T sign j a := by
    unfold pureRawTaylorWeight
    dsimp [c₀]
    rw [Fintype.sum_unique]
    have one : tailScalarGerm (Fin.append b u) 1 = 1 := by
      apply Subtype.ext
      rfl
    simp [unknownArrayJet,one,owningExponent]
  by_cases present : a ∈ T.children sign j 0
  · have mem : c₀ ∈ fiber := (mem_rawOwningTaylorFiber T (fullOwningSeeds P sign j) sign j 0 a c₀).mpr
      ⟨present,fun _ h => (List.not_mem_nil h).elim,by simp [c₀]⟩
    unfold pureRawTaylorArray
    rw [Finset.sum_eq_single c₀ (fun c hc hne => nonempty_zero c hc hne) (fun hn => (hn mem).elim),selected]
  · rw [owningSliceArray_absent T sign j a present]
    unfold pureRawTaylorArray
    apply Finset.sum_eq_zero
    intro c mem
    apply nonempty_zero c mem
    intro eq
    subst c
    exact present ((mem_rawOwningTaylorFiber T (fullOwningSeeds P sign j) sign j 0 a c₀).mp mem).1

#print axioms pureRawTaylorArray_of_zeroCorrections

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D) {q : ℕ} {u : Space q}
  (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  {TU TW : Type}
  {PU : OrdinaryImplicitProblem TU E.F E.n q E.b u} {PW : OrdinaryImplicitProblem TW D.F D.n q D.b u}
  {SU : RealSquarePacketSystem PU} {SW : RealSquarePacketSystem PW}

/-- A fresh band has no formal correction of any exponent, and its
pure original raw Taylor arrays are just the original slices. -/
theorem pureRawTaylorArray_inserted (symbolsW : OwningDerivativeSymbols SW.context)
    (U : PacketTree E.m (E.n+q) (Fin.append E.b u))
    (V : PacketTree D.m (D.n+q) (Fin.append D.b u))
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (arrays : p.IndependentArrays π base U V)
    (j : Fin D.m) (fresh : j ∉ range p.node) (a : ℝ) (sign : Bool) :
    (pureRawTaylorArray symbolsW V j sign a).toHahnSeries =
      owningSlice j a (p.independentReindexSeries π base ((U.array sign).toHahnSeries)) := by
  have zeroCorrection (g : FlagExponent 1) (row : Fin q) :
      (formalOwningCorrectionArray symbolsW sign j (ofLex g).1 row).val = 0 := by
    apply Retest.CoefficientArray.toHahnSeries_injective
    rw [formalOwningCorrectionArray_series,Retest.CoefficientArray.toHahnSeries_zero]
    exact p.formalOwningCorrectionSeries_inserted π base eqs symbolsW sign j fresh _ _ row
  rw [pureRawTaylorArray_of_zeroCorrections _ _ _ _ _ (fun g _ row => zeroCorrection g row),
    owningSliceArray_series,(p.independentArrays_iff_series π base _ _).mp arrays sign]

/-- Provided each extracted retained coordinate has been erased, the
zero slice of the fresh band has the full retained original array. -/
theorem pureRawTaylorArray_inserted_zero (symbolsW : OwningDerivativeSymbols SW.context)
    (U : PacketTree E.m (E.n+q) (Fin.append E.b u))
    (V : PacketTree D.m (D.n+q) (Fin.append D.b u))
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (arrays : p.IndependentArrays π base U V)
    (j : Fin D.m) (fresh : j ∉ range p.node)
    (before : ∀ sign ν, (U.array sign).coeff ν ≠ 0 → ∀ l : Fin E.m, (p.node l).val < j.val →
      exponentCoordinates E.m ν l = 0) :
    p.IndependentArrays π base U (pureRawTaylorTree symbolsW V j 0) := by
  apply (p.independentArrays_iff_series π base _ _).mpr
  intro sign
  change (pureRawTaylorArray symbolsW V j sign 0).toHahnSeries = _
  rw [p.pureRawTaylorArray_inserted π base symbolsW U V eqs arrays j fresh 0 sign]
  apply p.independentReindex_owningSlice_inserted_zero π base j fresh
  intro ν hn l hl
  apply before sign ν hn l
  have ne : (p.node l).val ≠ j.val := fun eq => fresh ⟨l,Fin.ext eq⟩
  omega

/-- Every nonzero slice of the fresh band has zero full pure array. -/
theorem pureRawTaylorArray_inserted_nonzero (symbolsW : OwningDerivativeSymbols SW.context)
    (U : PacketTree E.m (E.n+q) (Fin.append E.b u))
    (V : PacketTree D.m (D.n+q) (Fin.append D.b u))
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (arrays : p.IndependentArrays π base U V)
    (j : Fin D.m) (fresh : j ∉ range p.node) (a : ℝ) (ne : a ≠ 0) (sign : Bool) :
    (pureRawTaylorTree symbolsW V j a).array sign = 0 := by
  apply Retest.CoefficientArray.toHahnSeries_injective
  change (pureRawTaylorArray symbolsW V j sign a).toHahnSeries = _
  rw [p.pureRawTaylorArray_inserted π base symbolsW U V eqs arrays j fresh a sign,
    p.independentReindex_owningSlice_inserted_nonzero π base j fresh a ne,
    Retest.CoefficientArray.toHahnSeries_zero]

#print axioms pureRawTaylorArray_inserted_zero
#print axioms pureRawTaylorArray_inserted_nonzero

end Hilbert16.CleanRoom.Retention
