import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.GraphArrays
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Tools.RetestFormalCorrectionPolynomial
import Hilbert16.CleanRoom.Tools.RetestFormalMatrixInverse
import Hilbert16.CleanRoom.Tools.RetestFormalMatrixRegular
import Hilbert16.CleanRoom.Tools.RetestFormalZeroBefore
import Hilbert16.CleanRoom.Tools.RetestPrefixSeriesInverse
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # Pure formal later arrays of regular owning corrections -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical Hilbert16.Retest

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (sign : Bool) (j : Fin m)

local notation "Array" => Hilbert16.Retest.CoefficientArray m (ComplexOrdinaryGerm (Fin.append b u))
local notation "ZeroPrefix" => zeroBeforeArraySubring m (j.val+1) (ComplexOrdinaryGerm (Fin.append b u))
local notation "Series" => HahnSeries (FlagExponent m) (ComplexOrdinaryGerm (Fin.append b u))

theorem formalOwningTensorArray_series (a : ℝ) (h : ℕ) (color : Fin h → Fin q) (i : Fin q) :
    (formalOwningTensorArray symbols sign j a h color i).val.toHahnSeries = formalOwningTensorSeries symbols sign j a h color i := by
  unfold formalOwningTensorArray formalOwningTensorSeries
  split_ifs with hzero
  · exact Hilbert16.Retest.CoefficientArray.toHahnSeries_zero
  · rw [Hilbert16.Retest.CoefficientArray.toHahnSeries_mul]
    rfl

def formalOwningArrayHom : ZeroPrefix →+* Series :=
  Hilbert16.Retest.CoefficientArray.toHahnSeriesHom.comp (ZeroPrefix).subtype

theorem formalOwningMatrixArray_series :
    (formalOwningArrayHom (n := n) (q := q) (b := b) (u := u) j).mapMatrix (formalOwningMatrixArray symbols sign j) = formalOwningMatrix symbols sign j := by
  apply Matrix.ext
  intro i l
  exact formalOwningTensorArray_series symbols sign j 0 1 (fun _ => l) i

/-- The ordinary determinant coefficient is a unit already in the
original complex analytic germ ring, by limiting regularity. -/
theorem formalOwningDeterminant_constant_unit :
    IsUnit ((formalOwningMatrix symbols sign j).det.coeff 0) := by
  let R := ComplexOrdinaryGerm (Fin.append b u)
  let H := nonnegativeHahnSubring m R
  let M : Matrix (Fin q) (Fin q) H := fun i l => ⟨formalOwningMatrix symbols sign j i l,
    formalOwningMatrix_nonnegative symbols sign j i l⟩
  let ρ := nonnegativeHahnConstant m R
  let ε := ordinaryGermValueHom (Fin.append b u)
  have raw : H.subtype.mapMatrix M = formalOwningMatrix symbols sign j := rfl
  have values : (ε.comp ρ).mapMatrix M =
      (fun i l : Fin q => (fderiv ℝ (fun x => P.limitingEquation (Fin.append b x)) u (Pi.single l 1) i : ℂ)) := by
    apply Matrix.ext
    intro i l
    exact formalOwningMatrix_base symbols sign j i l
  have nonzero : ε (ρ M.det) ≠ 0 := by
    change (ε.comp ρ) M.det ≠ 0
    rw [(ε.comp ρ).map_det,values]
    exact limitingJacobian_det_ne_zero P
  have unit := ordinaryGerm_isUnit_of_value (ρ M.det) nonzero
  rw [← raw,← H.subtype.map_det]
  exact unit

/-- The actual formal ambient Jacobian is invertible within the
normalized successive-prefix coefficient arrays. Neither evaluation
nor regularity on arbitrary complex paid points is needed here. -/
theorem formalOwningMatrixArray_isUnit : IsUnit (formalOwningMatrixArray symbols sign j) := by
  let M := formalOwningMatrixArray symbols sign j
  let X : Array := M.det.val
  have series : X.toHahnSeries = (formalOwningMatrix symbols sign j).det := by
    change (formalOwningArrayHom (n := n) (q := q) (b := b) (u := u) j) M.det = _
    rw [(formalOwningArrayHom (n := n) (q := q) (b := b) (u := u) j).map_det]
    rw [show M = formalOwningMatrixArray symbols sign j from rfl,formalOwningMatrixArray_series]
  have nonnegative : ∀ g ∈ X.toHahnSeries.support, 0 ≤ g := by
    let H := nonnegativeHahnSubring m (ComplexOrdinaryGerm (Fin.append b u))
    let A : Matrix (Fin q) (Fin q) H := fun i l => ⟨formalOwningMatrix symbols sign j i l,
      formalOwningMatrix_nonnegative symbols sign j i l⟩
    have raw : H.subtype.mapMatrix A = formalOwningMatrix symbols sign j := rfl
    rw [series,← raw,← H.subtype.map_det]
    exact A.det.property
  have constant : IsUnit (X.coeff 0) := by
    change IsUnit (X.toHahnSeries.coeff 0)
    rw [series]
    exact formalOwningDeterminant_constant_unit symbols sign j
  have nonzero : X.coeff 0 ≠ 0 := constant.ne_zero
  obtain ⟨Y,inverse,support⟩ := X.inverse_exists_onSubmonoid (zeroBeforeExponents (j.val+1)) M.det.property nonnegative nonzero constant
  let U : ZeroPrefix := ⟨Y,support⟩
  have product : M.det * U = 1 := by
    apply Subtype.ext
    apply Hilbert16.Retest.CoefficientArray.toHahnSeries_injective
    change (X * Y).toHahnSeries = (1 : Array).toHahnSeries
    rw [Hilbert16.Retest.CoefficientArray.toHahnSeries_mul,inverse,Hilbert16.Retest.CoefficientArray.toHahnSeries_one]
    have unit : IsUnit X.toHahnSeries := by rw [series]; exact (Matrix.isUnit_iff_isUnit_det _).mp (formalOwningMatrix_isUnit symbols sign j)
    exact Ring.mul_inverse_cancel _ unit
  exact (Matrix.isUnit_iff_isUnit_det M).mpr (IsUnit.of_mul_eq_one U product)

theorem formalOwningInverseArray_series :
    (formalOwningArrayHom (n := n) (q := q) (b := b) (u := u) j).mapMatrix (formalOwningInverseArray symbols sign j) = formalOwningInverse symbols sign j := by
  have right : formalOwningMatrixArray symbols sign j * formalOwningInverseArray symbols sign j = 1 :=
    Ring.mul_inverse_cancel _ (formalOwningMatrixArray_isUnit symbols sign j)
  have mapped := congrArg (formalOwningArrayHom (n := n) (q := q) (b := b) (u := u) j).mapMatrix right
  rw [map_mul,map_one,formalOwningMatrixArray_series] at mapped
  calc
    (formalOwningArrayHom (n := n) (q := q) (b := b) (u := u) j).mapMatrix (formalOwningInverseArray symbols sign j) =
        1 * (formalOwningArrayHom (n := n) (q := q) (b := b) (u := u) j).mapMatrix (formalOwningInverseArray symbols sign j) := (one_mul _).symm
    _ = (formalOwningInverse symbols sign j * formalOwningMatrix symbols sign j) *
        (formalOwningArrayHom (n := n) (q := q) (b := b) (u := u) j).mapMatrix (formalOwningInverseArray symbols sign j) := by rw [formalOwningInverse_left]
    _ = _ := by rw [mul_assoc,mapped,mul_one]

theorem formalOwningCorrectionArray_series (a : ℝ) (i : Fin q) :
    (formalOwningCorrectionArray symbols sign j a i).val.toHahnSeries =
      formalOwningCorrectionSeries symbols sign j (formalOwningInverse symbols sign j) a i := by
  let H := formalOwningArrayHom (n := n) (q := q) (b := b) (u := u) j
  change H (formalOwningCorrectionArray symbols sign j a i) = _
  unfold formalOwningCorrectionArray formalOwningCorrectionSeries
  rw [MvPolynomial.map_eval₂Hom]
  have scalar : H.comp (formalOwningScalarArrayHom (n := n) (q := q) (b := b) (u := u) j) =
      tailScalarSeriesHom m (Fin.append b u) := by
    apply RingHom.ext
    intro c
    rfl
  have atoms : (fun atom => H (formalOwningAtomArray symbols sign j atom)) =
      formalOwningAtomSeries symbols sign j (formalOwningInverse symbols sign j) := by
    funext atom
    cases atom with
    | tensor a h color i => exact formalOwningTensorArray_series symbols sign j a h color i
    | inverse i l =>
      exact congrArg (fun M : Matrix (Fin q) (Fin q) Series => M i l)
        (formalOwningInverseArray_series symbols sign j)
  rw [scalar,atoms]

#print axioms formalOwningCorrectionArray_series
#print axioms formalOwningCorrectionArray_absent

#print axioms formalOwningTensorArray_series
#print axioms formalOwningMatrixArray_isUnit
#print axioms formalOwningInverseArray_series

end Hilbert16.Blueprint
