import Hilbert16.Blueprint.Controls
import Hilbert16.ImplicitRoots.RealBranch
/-! # The complex-linear part of the actual unknown Jacobian -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.ImplicitRoots

variable {q : ℕ}

private def wirtingerPart (L : ComplexSpace q →L[ℝ] ComplexSpace q) (x : ComplexSpace q) :
    ComplexSpace q := (1 / 2 : ℂ) • (L x - Complex.I • L (Complex.I • x))

private theorem wirtingerPart_add (L : ComplexSpace q →L[ℝ] ComplexSpace q) (x y : ComplexSpace q) :
    wirtingerPart L (x + y) = wirtingerPart L x + wirtingerPart L y := by
  simp only [wirtingerPart, smul_add, map_add, smul_sub]
  abel

private theorem wirtingerPart_real_smul (L : ComplexSpace q →L[ℝ] ComplexSpace q)
    (r : ℝ) (x : ComplexSpace q) : wirtingerPart L (r • x) = r • wirtingerPart L x := by
  simp only [wirtingerPart, smul_comm Complex.I r, map_smul, smul_sub, smul_comm (1 / 2 : ℂ) r]

private theorem wirtingerPart_I (L : ComplexSpace q →L[ℝ] ComplexSpace q) (x : ComplexSpace q) :
    wirtingerPart L (Complex.I • x) = Complex.I • wirtingerPart L x := by
  have square : Complex.I • (Complex.I • x) = -x := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  funext j
  simp only [wirtingerPart, square, map_neg, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
  linear_combination ((L (Complex.I • x)) j / 2) * Complex.I_mul_I

/-- The first Wirtinger derivative is the complex-linear part of the
actual real derivative. Source: `04-calculus.tex:1012–1029`. -/
def complexUnknownJacobian (L : ComplexSpace q →L[ℝ] ComplexSpace q) :
    ComplexSpace q →L[ℂ] ComplexSpace q :=
  LinearMap.toContinuousLinearMap {
    toFun := wirtingerPart L
    map_add' := wirtingerPart_add L
    map_smul' := fun c x => by
      change wirtingerPart L (c • x) = c • wirtingerPart L x
      have split (v : ComplexSpace q) : c • v = c.re • v + c.im • (Complex.I • v) := by
        rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
      rw [split x, wirtingerPart_add, wirtingerPart_real_smul, wirtingerPart_real_smul, wirtingerPart_I,
        split (wirtingerPart L x)] }

theorem complexUnknownJacobian_apply (L : ComplexSpace q →L[ℝ] ComplexSpace q) (x : ComplexSpace q) :
    complexUnknownJacobian L x = (1 / 2 : ℂ) • (L x - Complex.I • L (Complex.I • x)) := rfl

/-- The projection to the complex-linear derivative does not increase
operator norm. Source: `04-calculus.tex:1012–1029`. -/
theorem complexUnknownJacobian_norm_le (L : ComplexSpace q →L[ℝ] ComplexSpace q) :
    ‖complexUnknownJacobian L‖ ≤ ‖L‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [complexUnknownJacobian_apply, norm_smul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖L x‖ + ‖Complex.I • L (Complex.I • x)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (‖L‖ * ‖x‖ + ‖L‖ * ‖x‖) := by
      simp only [norm_smul, Complex.norm_I, one_mul]
      have rotated : ‖L (Complex.I • x)‖ ≤ ‖L‖ * ‖x‖ := by
        simpa only [norm_smul, Complex.norm_I, one_mul] using L.le_opNorm (Complex.I • x)
      exact mul_le_mul_of_nonneg_left (add_le_add (L.le_opNorm _) rotated) (by norm_num)
    _ = ‖L‖ * ‖x‖ := by ring

#print axioms complexUnknownJacobian_norm_le

end Hilbert16.CleanRoom
