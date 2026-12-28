import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.LiftedOwningCoefficients
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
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
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestOwningPolynomialSeeds
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-! # No formal owning correction is needed at an unused inserted band -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical Hilbert16.Retest

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

private def emptyOwningSeeds : PositiveImplicitSeeds 1 where
  support := ∅
  prefixLeftFinite := Retest.PrefixLeftFinite.of_finite Set.finite_empty
  positive := by simp

/-- If every positive original equation child has zero full formal array,
the correction polynomial is identically zero at every exponent. -/
theorem formalOwningCorrectionSeries_zero_slices (symbols : OwningDerivativeSymbols S.context)
    (sign : Bool) (j : Fin m)
    (inverse : Matrix (Fin q) (Fin q) (HahnSeries (FlagExponent m) (ComplexOrdinaryGerm (Fin.append b u))))
    (zero : ∀ a ≠ 0, ∀ i, owningSliceArray (P.equation i).tree sign j a = 0)
    (a : ℝ) (i : Fin q) : formalOwningCorrectionSeries symbols sign j inverse a i = 0 := by
  let E := emptyOwningSeeds
  let value := formalOwningAtomSeries symbols sign j inverse
  have vanished (v : ℝ) (absent : owningExponent v ∉ insert 0 E.support)
      (h : ℕ) (color : Fin h → Fin q) (row : Fin q) : value (.tensor v h color row) = 0 := by
    have ne : v ≠ 0 := by
      intro eq
      subst v
      exact absent (Or.inl rfl)
    change formalOwningTensorSeries symbols sign j v h color row = 0
    simp [formalOwningTensorSeries,ne,zero v ne,unknownArrayJet_zero,Retest.CoefficientArray.toHahnSeries_zero]
  have all := owningCoefficientPolynomial_eval₂_zeroSeeds (S := E) (T := fullOwningSeeds P sign j)
    (tailScalarSeriesHom m (Fin.append b u)) (Set.empty_subset _) value vanished (owningExponent a) i
  have no : owningExponent a ∉ implicitPositiveClosure E := by
    simp [implicitPositiveClosure,E,emptyOwningSeeds]
  unfold formalOwningCorrectionSeries
  rw [← all,owningCoefficientPolynomial_zero _ _ no,map_zero]

#print axioms formalOwningCorrectionSeries_zero_slices

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D) {q : ℕ} {u : Space q}
  (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  {TU TW : Type}
  {PU : OrdinaryImplicitProblem TU E.F E.n q E.b u} {PW : OrdinaryImplicitProblem TW D.F D.n q D.b u}
  {SW : RealSquarePacketSystem PW}

/-- All full original equation slices at a nonzero exponent of a fresh
band vanish under retention. -/
theorem independentEquationSlice_inserted_nonzero
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (sign : Bool) (j : Fin D.m) (fresh : j ∉ range p.node) (a : ℝ) (nonzero : a ≠ 0) (i : Fin q) :
    owningSliceArray (PW.equation i).tree sign j a = 0 := by
  apply Retest.CoefficientArray.toHahnSeries_injective
  rw [owningSliceArray_series,Retest.CoefficientArray.toHahnSeries_zero,
    (p.independentArrays_iff_series π base _ _).mp (eqs i) sign]
  exact p.independentReindex_owningSlice_inserted_nonzero π base j fresh a nonzero _

/-- All formal correction arrays vanish at an inserted original band,
regardless of the syntactic zero exponents of its equation trees. -/
theorem formalOwningCorrectionSeries_inserted
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (symbols : OwningDerivativeSymbols SW.context) (sign : Bool) (j : Fin D.m) (fresh : j ∉ range p.node)
    (inverse : Matrix (Fin q) (Fin q) (HahnSeries (FlagExponent D.m) (ComplexOrdinaryGerm (Fin.append D.b u))))
    (a : ℝ) (i : Fin q) : formalOwningCorrectionSeries symbols sign j inverse a i = 0 :=
  formalOwningCorrectionSeries_zero_slices symbols sign j inverse
    (fun v ne row => p.independentEquationSlice_inserted_nonzero π base eqs sign j fresh v ne row) a i

#print axioms formalOwningCorrectionSeries_inserted

end Hilbert16.CleanRoom.Retention
