import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ChildIndex
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.RawTaylorCoefficientTails.RawTaylorCoefficientTail
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.ScalarGraphSources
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
import Hilbert16.CleanRoom.Tools.RetestImplicitBackgroundNonterminal
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestImplicitOldRules
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Reduction of the original implicit library operations to full formal reads -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical Hilbert16.Retest

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

/-- The selected ambient correction tails have the full later signed
series of their finite original independent coefficient polynomials. -/
def AmbientCorrectionFormalRead (symbols : OwningDerivativeSymbols S.context) (tails : AmbientCoefficientTails S) : Prop :=
  ∀ sign j a i, ((tails j a i).atlas.tree.array sign).toHahnSeries =
    formalOwningCorrectionSeries symbols sign j (formalOwningInverse symbols sign j) a i

/-- The selected original raw Taylor tails retain the complete finite
Taylor collision formula as signed later arrays. -/
def RawTaylorFormalRead (symbols : OwningDerivativeSymbols S.context) (tails : AmbientCoefficientTails S) : Prop :=
  ∀ {start : Fin (m+1)} {V : LaterTailAtlas Tag F (n+q) (Fin.append b u) start}
    (D : LaterTailData S.context V) (j : Fin m) (hs : start = j.castSucc) (a : ℝ)
    (K : RawTaylorCoefficientTail S V j 0 a) (sign : Bool),
    K.atlas.tree.array sign = formalRawTaylorCoefficient symbols V.tree j a sign tails

variable {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}

/-- The actual selected child of a library is the tail of the raw
coefficient at that same original prefix. -/
theorem OldImplicitTailLibrary.formal_child_read (L : OldImplicitTailLibrary S tails basis)
    (symbols : OwningDerivativeSymbols S.context) (read : RawTaylorFormalRead symbols tails)
    (i : L.Index) (j : Fin m) (start : L.start i = j.castSucc) (a : ℝ) (sign : Bool) :
    (L.atlas (L.childIndex i j start a)).tree.array sign =
      formalRawTaylorCoefficient symbols (L.atlas i).tree j a sign tails := by
  have valid : IsLaterTailLabel (L.start i) ⟨j.castSucc,0⟩ := ⟨by rw [start],fun _ _ => rfl⟩
  let K := L.coefficient i j 0 valid a
  have tree : (L.atlas (L.childIndex i j start a)).tree = K.atlas.tree :=
    LaterTailAtlas.tree_of_heq (L.coefficient_start i j 0 valid a) (L.coefficient_atlas i j 0 valid a)
  rw [tree]
  exact read (L.data i) j start a K sign

/-- The complete formal correction read removes every absent positive
increment from the actual ambient tail. -/
theorem AmbientCorrectionFormalRead.absent (symbols : OwningDerivativeSymbols S.context)
    (read : AmbientCorrectionFormalRead symbols tails) (sign : Bool) (j : Fin m)
    (g : FlagExponent 1) (out : g ∉ implicitPositiveClosure (fullOwningSeeds P sign j)) (i : Fin q) :
    (tails j (ofLex g).1 i).atlas.tree.array sign = 0 := by
  apply Retest.CoefficientArray.toHahnSeries_injective
  rw [read,Retest.CoefficientArray.toHahnSeries_zero]
  exact formalOwningCorrectionSeries_absent symbols sign j _ _ i (by rwa [owningExponent_head])

/-- The exact formal raw read propagates zero arrays through every
selected original coefficient operation. -/
theorem OldImplicitTailLibrary.zeroRule_of_formal (L : OldImplicitTailLibrary S tails basis)
    (symbols : OwningDerivativeSymbols S.context) (read : RawTaylorFormalRead symbols tails) : L.ZeroRule := by
  intro i j start a zero sign ν
  have h : (L.atlas i).tree.array sign = 0 := by
    apply Retest.CoefficientArray.ext
    funext g
    exact zero sign g
  rw [L.formal_child_read symbols read i j start a sign,formalRawTaylorCoefficient_zero _ _ _ _ _ _ h]
  rfl

#print axioms OldImplicitTailLibrary.formal_child_read
#print axioms OldImplicitTailLibrary.zeroRule_of_formal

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
  {tailsU : AmbientCoefficientTails SU} {tailsW : AmbientCoefficientTails SW}
  {basisU : OldImplicitTailBasis SU} {basisW : OldImplicitTailBasis SW}
  {LU : OldImplicitTailLibrary SU tailsU basisU} {LW : OldImplicitTailLibrary SW tailsW basisW}

/-- Both independent real and imaginary owning symbols retain the
original signed arrays at every retained band. -/
def IndependentOwningSymbols (symbolsU : OwningDerivativeSymbols SU.context)
    (symbolsW : OwningDerivativeSymbols SW.context) : Prop :=
  ∀ sign i l imaginary,
    ((symbolsW (p.node l) (unknownDerivativeSlot D.n D.k i imaginary)).atlas.tree.array sign).toHahnSeries =
      p.independentReindexSeries π base ((symbolsU l (unknownDerivativeSlot E.n E.k i imaginary)).atlas.tree.array sign).toHahnSeries

/-- Once their original formal reads are established, the fixed
ambient corrections compare across each retained band. -/
theorem ambientCorrectionFormal_compare (symbolsU : OwningDerivativeSymbols SU.context)
    (symbolsW : OwningDerivativeSymbols SW.context)
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (symbols : p.IndependentOwningSymbols π base symbolsU symbolsW)
    (readU : AmbientCorrectionFormalRead symbolsU tailsU) (readW : AmbientCorrectionFormalRead symbolsW tailsW)
    (sign : Bool) (j : Fin E.m) (a : ℝ) (i : Fin q) :
    ((tailsW (p.node j) a i).atlas.tree.array sign).toHahnSeries =
      p.independentReindexSeries π base ((tailsU j a i).atlas.tree.array sign).toHahnSeries := by
  rw [readU,readW]
  exact p.formalOwningCorrectionSeries_compare π base symbolsU symbolsW select eqs sign j (symbols sign)
    _ _ (formalOwningInverse_right symbolsU sign j) (formalOwningInverse_left symbolsW sign (p.node j)) a i

/-- The selected original library comparisons follow from the formal
correction reads, the original raw reads and the two symbol identities. -/
theorem oldTailRetainedRule_of_formal (symbolsU : OwningDerivativeSymbols SU.context)
    (symbolsW : OwningDerivativeSymbols SW.context)
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (symbols : p.IndependentOwningSymbols π base symbolsU symbolsW)
    (readU : AmbientCorrectionFormalRead symbolsU tailsU) (readW : AmbientCorrectionFormalRead symbolsW tailsW)
    (rawU : RawTaylorFormalRead symbolsU tailsU) (rawW : RawTaylorFormalRead symbolsW tailsW) :
    p.OldTailRetainedRule LU LW π base := by
  intro i i' pair j hs ht a
  apply (p.independentArrays_iff_series π base _ _).mpr
  intro sign
  rw [LU.formal_child_read symbolsU rawU i j hs a sign,LW.formal_child_read symbolsW rawW i' (p.node j) ht a sign]
  exact p.formalRawTaylorCoefficient_compare π base (LU.atlas i).tree (LW.atlas i').tree j sign symbolsU symbolsW tailsU tailsW
    select pair.2 (symbols sign) (p.ambientCorrectionFormal_compare π base symbolsU symbolsW select eqs symbols readU readW sign j)
    (readU.absent symbolsU sign j) (readW.absent symbolsW sign (p.node j)) a

/-- The selected original library has only its zero-position slice at
an unused inserted band. -/
theorem oldTailInsertedRule_of_formal (symbolsW : OwningDerivativeSymbols SW.context)
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (readW : AmbientCorrectionFormalRead symbolsW tailsW) (rawW : RawTaylorFormalRead symbolsW tailsW) :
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
    rw [LW.formal_child_read symbolsW rawW i' j start a sign,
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

#print axioms ambientCorrectionFormal_compare
#print axioms oldTailRetainedRule_of_formal
#print axioms oldTailInsertedRule_of_formal

end Hilbert16.CleanRoom.Retention
