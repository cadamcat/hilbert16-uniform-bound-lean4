import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationCoefficients
/-! # Real affine relations in the common interpolation system -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped BigOperators

variable {n : ℕ}

/-- A real linear equation in the ordinary coordinates. -/
def interpolationRealForm (w : Space n) : Space n →ₗ[ℝ] ℝ where
  toFun x := ∑ j, w j * x j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]

/-- The same real equation on complex ordinary coordinates. -/
def interpolationComplexForm (w : Space n) : ComplexSpace n →ₗ[ℂ] ℂ where
  toFun x := ∑ j, (w j : ℂ) * x j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]

@[simp] theorem interpolationComplexForm_real (w x : Space n) :
    interpolationComplexForm w (fun j => (x j : ℂ)) = (interpolationRealForm w x : ℂ) := by
  simp [interpolationComplexForm, interpolationRealForm]

@[simp] theorem interpolationComplexForm_re (w : Space n) (x : ComplexSpace n) :
    (interpolationComplexForm w x).re = interpolationRealForm w (fun j => (x j).re) := by
  simp [interpolationComplexForm, interpolationRealForm, Complex.mul_re]

@[simp] theorem interpolationComplexForm_im (w : Space n) (x : ComplexSpace n) :
    (interpolationComplexForm w x).im = interpolationRealForm w (fun j => (x j).im) := by
  simp [interpolationComplexForm, interpolationRealForm, Complex.mul_im]

/-- The triangular solve stays in the kernel of every real linear equation
satisfied by the offset and the prescribed positive jets. The same scalar
basis matrix is used for every coordinate. Source: 04-calculus.tex:715–727. -/
theorem interpolation_jetCoeff_kernel (L : Space n →ₗ[ℝ] ℝ)
    (c c₀ : ℝ) (jet : ℕ → Space n) (δ : Space n) (M : ℕ)
    (hδ : L δ = 0) (hjet : ∀ a, 0 < a → a ≤ M → L (jet a) = 0) :
    ∀ a, a ≤ M → L (jetCoeff c c₀ jet δ a) = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha
    rw [jetCoeff]
    split_ifs with hzero
    · exact map_zero L
    · rw [map_smul, map_sub, map_sub, map_smul, map_sum, hδ,
        hjet a (Nat.pos_of_ne_zero hzero) ha]
      have hsum : (∑ i : Fin a,
          L (iteratedDeriv a (basisR c c₀ i) 0 • jetCoeff c c₀ jet δ i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [map_smul, ih i i.isLt (Nat.le_trans (Nat.le_of_lt i.isLt) ha), smul_zero]
      rw [hsum]
      simp

end Hilbert16.InversePackets.DatumEstimates
