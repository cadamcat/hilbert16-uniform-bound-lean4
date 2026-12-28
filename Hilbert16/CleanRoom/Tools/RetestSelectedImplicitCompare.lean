import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ChildIndex
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestFormalCorrectionPolynomial
import Hilbert16.CleanRoom.Tools.RetestFormalInsertedCorrection
import Hilbert16.CleanRoom.Tools.RetestFormalMatrixRegular
import Hilbert16.CleanRoom.Tools.RetestFormalRawExtraction
import Hilbert16.CleanRoom.Tools.RetestFormalTailReads
import Hilbert16.CleanRoom.Tools.RetestImplicitBackgroundInputRules
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestImplicitOldRules
import Hilbert16.CleanRoom.Tools.RetestIndependentOwningSymbols
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestSelectedImplicitReads
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The finite array identities commute across selected implicit libraries -/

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
  {tailsU : AmbientCoefficientTails SU} {tailsW : AmbientCoefficientTails SW}
  {basisU : OldImplicitTailBasis SU} {basisW : OldImplicitTailBasis SW}
  {LU : OldImplicitTailLibrary SU tailsU basisU} {LW : OldImplicitTailLibrary SW tailsW basisW}

/-- The selected original library comparisons follow from the formal
correction reads, the selected raw reads and the two symbol identities. -/
theorem oldTailRetainedRule_of_selectedReads (symbolsU : OwningDerivativeSymbols SU.context)
    (symbolsW : OwningDerivativeSymbols SW.context)
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (symbols : p.IndependentOwningSymbols π base symbolsU symbolsW)
    (readU : AmbientCorrectionFormalRead symbolsU tailsU) (readW : AmbientCorrectionFormalRead symbolsW tailsW)
    (rawU : LU.SelectedLibraryRawRead symbolsU) (rawW : LW.SelectedLibraryRawRead symbolsW) :
    p.OldTailRetainedRule LU LW π base := by
  intro i i' pair j hs ht a
  apply (p.independentArrays_iff_series π base _ _).mpr
  intro sign
  rw [rawU i j hs a sign,rawW i' (p.node j) ht a sign]
  exact p.formalRawTaylorCoefficient_compare π base (LU.atlas i).tree (LW.atlas i').tree j sign symbolsU symbolsW tailsU tailsW
    select pair.2 (symbols sign) (p.ambientCorrectionFormal_compare π base symbolsU symbolsW select eqs symbols readU readW sign j)
    (readU.absent symbolsU sign j) (readW.absent symbolsW sign (p.node j)) a

/-- The selected original library has only its zero-position slice at
an unused inserted band. -/
theorem oldTailInsertedRule_of_selectedReads (symbolsW : OwningDerivativeSymbols SW.context)
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (readW : AmbientCorrectionFormalRead symbolsW tailsW) (rawW : LW.SelectedLibraryRawRead symbolsW) :
    p.OldTailInsertedRule LU LW π base := by
  intro i i' pair j fresh start
  have series := (p.independentArrays_iff_series π base _ _).mp pair.2
  have zeroCorrection (sign : Bool) (g : FlagExponent 1) (row : Fin q) :
      (tailsW j (ofLex g).1 row).atlas.tree.array sign = 0 := by
    apply Retest.CoefficientArray.toHahnSeries_injective
    rw [readW,Retest.CoefficientArray.toHahnSeries_zero]
    exact p.formalOwningCorrectionSeries_inserted π base eqs symbolsW sign j fresh _ _ row
  have slice (a : ℝ) (sign : Bool) :
      ((LW.atlas (LW.childIndex i' j start a)).tree.array sign).toHahnSeries =
        owningSlice j a (p.independentReindexSeries π base ((LU.atlas i).tree.array sign).toHahnSeries) := by
    rw [rawW i' j start a sign,
      formalRawTaylorCoefficient_of_zeroCorrections _ _ _ _ _ _ (fun g _ row => zeroCorrection sign g row),
      owningSliceArray_series,series sign]
  constructor
  · apply (p.independentArrays_iff_series π base _ _).mpr
    intro sign
    rw [slice]
    apply p.independentReindex_owningSlice_inserted_zero π base j fresh
    intro ν hn l hl
    have ne : (p.node l).val ≠ j.val := fun eq => fresh ⟨l,Fin.ext eq⟩
    have earlier : l.val < (LU.start i).val := (pair.1 l).mpr (by rw [start]; change (p.node l).val < j.val; omega)
    exact (LU.atlas i).earlier_zero sign ν hn l earlier
  · intro a nonzero sign ν
    have h := (slice a sign).trans (p.independentReindex_owningSlice_inserted_nonzero π base j fresh a nonzero _)
    exact congrArg (fun Z => Z.coeff ν) h

#print axioms oldTailRetainedRule_of_selectedReads
#print axioms oldTailInsertedRule_of_selectedReads

end Hilbert16.CleanRoom.Retention

namespace Hilbert16.CleanRoom
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}

/-- The full retained-background implicit coefficient rule follows from
the actual original ambient correction and raw Taylor array reads. -/
theorem retainedImplicitInputRulesForSelectedLibraries_proof :
    RetainedImplicitInputRulesForSelectedLibraries source := by
  intro E D p TU TW q u PU PW SU SW π base select eqs bg tailsU tailsW basisU basisW LU LW selectedU selectedW
  obtain ⟨correctionU,rawU⟩ := selectedU
  obtain ⟨correctionW,rawW⟩ := selectedW
  let symbolsU := retainedSymbols SU.context SU.contextData
  let symbolsW := retainedSymbols SW.context SW.contextData
  exact ⟨p.oldTailRetainedRule_of_selectedReads π base symbolsU symbolsW select eqs
      (p.independentOwningSymbols_of_backgrounds π base select bg) correctionU correctionW rawU rawW,
    p.oldTailInsertedRule_of_selectedReads π base symbolsW eqs correctionW rawW,
    OldImplicitTailLibrary.SelectedLibraryRawRead.zeroRule LW symbolsW rawW⟩

#print axioms retainedImplicitInputRulesForSelectedLibraries_proof

end Hilbert16.CleanRoom
