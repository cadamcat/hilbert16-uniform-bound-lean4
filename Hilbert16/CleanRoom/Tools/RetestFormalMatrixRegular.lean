import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Tools.RetestFormalCorrectionPolynomial
import Hilbert16.CleanRoom.Tools.RetestFormalMatrixInverse
import Hilbert16.Retest.PrefixSupport
/-! # The regular ambient inverse exists over the full formal coefficient ring -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical Hilbert16.Retest

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

local notation "series" => HahnSeries (FlagExponent m) (ComplexOrdinaryGerm (Fin.append b u))

/-- The selected regular ordinary limiting Jacobian is nonsingular over
complex scalars as well. -/
theorem limitingJacobian_det_ne_zero (P : OrdinaryImplicitProblem Tag F n q b u) :
    Matrix.det (fun i l : Fin q => (fderiv ℝ (fun x => P.limitingEquation (Fin.append b x)) u (Pi.single l 1) i : ℂ)) ≠ 0 := by
  let J := fderiv ℝ (fun x => P.limitingEquation (Fin.append b x)) u
  let M : Matrix (Fin q) (Fin q) ℝ := fun i l => J (Pi.single l 1) i
  have act (v : Space q) : M.mulVec v = J v := by
    funext i
    have expand : (∑ l : Fin q, v l • (Pi.single l 1 : Space q)) = v := by
      funext l
      rw [Finset.sum_apply,Finset.sum_eq_single l]
      · simp
      · intro r _ ne
        simp [Pi.single_apply,Ne.symm ne]
      · simp
    conv_rhs => rw [← expand]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,M]
    apply Finset.sum_congr rfl
    intro l _
    exact mul_comm _ _
  have inj : Function.Injective M.mulVec := by
    intro v w eq
    exact P.limiting_regular.1 ((act v).symm.trans (eq.trans (act w)))
  have unit : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp inj
  have ne : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp unit).ne_zero
  change (Complex.ofRealHom.mapMatrix M).det ≠ 0
  rw [← Complex.ofRealHom.map_det]
  change (M.det : ℂ) ≠ 0
  exact_mod_cast ne

/-- The determinant has a unit ordinary coefficient since all formal
Jacobian entries are nonnegative and their base values are the original
regular limiting Jacobian. -/
theorem formalOwningMatrix_isUnit (symbols : OwningDerivativeSymbols S.context) (sign : Bool)
    (j : Fin m) : IsUnit (formalOwningMatrix symbols sign j) := by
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
  have unit : IsUnit (ρ M.det) := ordinaryGerm_isUnit_of_value _ nonzero
  have ne : (M.det).val.coeff 0 ≠ 0 := by
    intro eq
    exact nonzero (by change ε ((M.det).val.coeff 0) = 0; rw [eq,map_zero])
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [← raw,← H.subtype.map_det]
  exact nonnegativeHahn_isUnit M.det ne unit

/-- The inverse used in the full formal coefficient recursion. -/
def formalOwningInverse (symbols : OwningDerivativeSymbols S.context) (sign : Bool)
    (j : Fin m) : Matrix (Fin q) (Fin q) series :=
  Ring.inverse (formalOwningMatrix symbols sign j)

theorem formalOwningInverse_right (symbols : OwningDerivativeSymbols S.context) (sign : Bool) (j : Fin m) :
    formalOwningMatrix symbols sign j * formalOwningInverse symbols sign j = 1 :=
  Ring.mul_inverse_cancel _ (formalOwningMatrix_isUnit symbols sign j)

theorem formalOwningInverse_left (symbols : OwningDerivativeSymbols S.context) (sign : Bool) (j : Fin m) :
    formalOwningInverse symbols sign j * formalOwningMatrix symbols sign j = 1 :=
  Ring.inverse_mul_cancel _ (formalOwningMatrix_isUnit symbols sign j)

#print axioms formalOwningMatrix_isUnit
#print axioms formalOwningInverse_right
#print axioms formalOwningInverse_left

end Hilbert16.Blueprint
