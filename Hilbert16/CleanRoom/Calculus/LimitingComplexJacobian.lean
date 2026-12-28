import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComplexUnknownJacobian
import Hilbert16.CleanRoom.Calculus.RealCentralDerivative
import Hilbert16.TerminalModels.RealFactorCharts
/-! # The complex-linear extension of the limiting real Jacobian -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.TerminalModels

variable {q : ℕ}

private def complexExtension (L : Space q →L[ℝ] Space q) :
    ComplexSpace q →ₗ[ℂ] ComplexSpace q where
  toFun x := ∑ j : Fin q, x j • complexifyLinear q (L (Pi.single j (1 : ℝ)))
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

private theorem complexExtension_real (L : Space q →L[ℝ] Space q) (x : Space q) :
    complexExtension L (complexifyLinear q x) = complexifyLinear q (L x) := by
  classical
  have split : (∑ j : Fin q, x j • (Pi.single j 1 : Space q)) = x := by
    funext l
    rw [Finset.sum_apply, Finset.sum_eq_single l]
    · simp
    · intro j _ h
      simp [h, Ne.symm h]
    · simp
  conv_rhs => rw [← split, map_sum, map_sum]
  change (∑ j : Fin q, (complexifyLinear q x) j • complexifyLinear q (L (Pi.single j 1))) = _
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_smul]
  change (x j : ℂ) • complexifyLinear q (L (Pi.single j 1)) =
    x j • complexifyLinear q (L (Pi.single j 1))
  rw [Complex.coe_smul]

private theorem splitRealImag (x : ComplexSpace q) :
    x = complexifyLinear q (fun j => (x j).re) + Complex.I • complexifyLinear q (fun j => (x j).im) := by
  funext j
  change x j = ((x j).re : ℂ) + Complex.I * ((x j).im : ℂ)
  rw [mul_comm]
  exact (Complex.re_add_im (x j)).symm

/-- The complex linearization is the actual extension of the
equivalence of the regular real limiting square.
Source: `04-calculus.tex:889–906,1012–1029`. -/
def limitingComplexJacobian (J : Space q ≃L[ℝ] Space q) : ComplexSpace q ≃L[ℂ] ComplexSpace q := by
  let L := complexExtension J.toContinuousLinearMap
  let R := complexExtension J.symm.toContinuousLinearMap
  have left (z : ComplexSpace q) : R (L z) = z := by
    conv_lhs => rw [splitRealImag z]
    simp only [map_add, map_smul]
    change complexExtension J.symm.toContinuousLinearMap
        (complexExtension J.toContinuousLinearMap (complexifyLinear q (fun i => (z i).re))) +
      Complex.I • complexExtension J.symm.toContinuousLinearMap
        (complexExtension J.toContinuousLinearMap (complexifyLinear q (fun i => (z i).im))) = z
    simp only [complexExtension_real, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    exact (splitRealImag z).symm
  have right (z : ComplexSpace q) : L (R z) = z := by
    conv_lhs => rw [splitRealImag z]
    simp only [map_add, map_smul]
    change complexExtension J.toContinuousLinearMap
        (complexExtension J.symm.toContinuousLinearMap (complexifyLinear q (fun i => (z i).re))) +
      Complex.I • complexExtension J.toContinuousLinearMap
        (complexExtension J.symm.toContinuousLinearMap (complexifyLinear q (fun i => (z i).im))) = z
    simp only [complexExtension_real, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    exact (splitRealImag z).symm
  exact {
    toLinearEquiv := LinearEquiv.ofLinearMap L R (LinearMap.ext right) (LinearMap.ext left)
    continuous_toFun := L.toContinuousLinearMap.continuous
    continuous_invFun := R.toContinuousLinearMap.continuous
  }

theorem limitingComplexJacobian_real (J : Space q ≃L[ℝ] Space q) (x : Space q) :
    limitingComplexJacobian J (complexifyLinear q x) = complexifyLinear q (J x) :=
  complexExtension_real J.toContinuousLinearMap x

#print axioms limitingComplexJacobian
#print axioms limitingComplexJacobian_real

end Hilbert16.CleanRoom
