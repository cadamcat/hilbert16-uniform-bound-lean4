import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.RawTaylorFibers
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.GraphArrays
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Tools.RetestFormalCorrectionPolynomial
import Hilbert16.CleanRoom.Tools.RetestFormalMatrixRegular
import Hilbert16.CleanRoom.Tools.RetestFormalRawExtraction
import Hilbert16.CleanRoom.Tools.RetestPureOwningCorrection
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # Pure original raw Taylor coefficients at one owning depth -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical Hilbert16.Retest

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context)
  (T : PacketTree m (n+q) (Fin.append b u)) (j : Fin m) (sign : Bool)

local notation "Array" => Hilbert16.Retest.CoefficientArray m (ComplexOrdinaryGerm (Fin.append b u))
local notation "ZeroPrefix" => zeroBeforeArraySubring m (j.val+1) (ComplexOrdinaryGerm (Fin.append b u))

theorem pureRawTaylorWeight_zeroBefore (c : FlagExponent 1 × List (FlagExponent 1)) :
    pureRawTaylorWeight symbols T j sign c ∈ ZeroPrefix := by
  unfold pureRawTaylorWeight
  apply (ZeroPrefix).sum_mem
  intro color _
  apply (ZeroPrefix).mul_mem ((ZeroPrefix).mul_mem (constantHom_mem_zeroBeforeArray _ _)
    (unknownArrayJet_zeroBefore symbols _ sign _ _ (owningSliceArray_zeroBefore sign j T _)))
  exact (ZeroPrefix).prod_mem fun t _ => (formalOwningCorrectionArray symbols sign j (ofLex (c.2.get t)).1 (color t)).property

theorem pureRawTaylorArray_zeroBefore (a : ℝ) : pureRawTaylorArray symbols T j sign a ∈ ZeroPrefix := by
  unfold pureRawTaylorArray
  exact (ZeroPrefix).sum_mem fun c _ => pureRawTaylorWeight_zeroBefore symbols T j sign c

/-- If an actual formal correction construction has already been
selected, its arrays give exactly the pure raw Taylor coefficient. -/
theorem pureRawTaylorArray_of_actual (tails : AmbientCoefficientTails S)
    (correction : ∀ a i, ((tails j a i).atlas.tree.array sign).toHahnSeries =
      formalOwningCorrectionSeries symbols sign j (formalOwningInverse symbols sign j) a i) (a : ℝ) :
    pureRawTaylorArray symbols T j sign a = formalRawTaylorCoefficient symbols T j a sign tails := by
  unfold pureRawTaylorArray formalRawTaylorCoefficient
  apply Finset.sum_congr rfl
  intro c _
  unfold pureRawTaylorWeight formalRawTaylorWeight
  apply Finset.sum_congr rfl
  intro color _
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  apply Hilbert16.Retest.CoefficientArray.toHahnSeries_injective
  rw [formalOwningCorrectionArray_series,correction]

#print axioms pureRawTaylorArray_zeroBefore
#print axioms pureRawTaylorArray_absent
#print axioms pureRawTaylorArray_zero
#print axioms pureRawTaylorArray_of_actual

end Hilbert16.Blueprint
