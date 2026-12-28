import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PreparedCapLargeDisk
import Hilbert16.CleanRoom.Calculus.PreparedEntireFreePath
/-! # The cap calibrated at the actual real column -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The retained free logarithm on the real ray is precisely the
complexification of the real reference. Source:
`02-flags.tex:289–336,352–364`. -/
theorem FreePath.freeLog_ofReal (P : FreePath F) {t : ℝ} (past : P.start < t) (l : Fin k) :
    P.freeLog (t : ℂ) l = (P.referenceLog (F.freeNode l) t : ℂ) := by
  apply Complex.ext
  · simpa only [Complex.ofReal_re] using (P.free_agreement l t past).symm
  · simpa only [Complex.ofReal_im] using P.freeLog_real t past l

/-- At a column whose real terminal logarithm dominates the paid
backstep, the fixed cap tuning gives the needed real lower bound.
Source: `02-flags.tex:305–322,426–447`. -/
theorem FreePath.cap_tuning_lower_at (P : FreePath F) (child : Fin k) {B t η : ℝ}
    (tuning : Real.rpow (P.scale (F.freeNode child) (P.anchor - B)) (-(1 / 4 : ℝ)) ≤ η)
    (pastPaid : P.referenceLog (F.freeNode child) (P.anchor - B) ≤ P.referenceLog (F.freeNode child) t) :
    Real.exp (3 * P.referenceLog (F.freeNode child) t / 4) ≤
      η * Real.exp (P.referenceLog (F.freeNode child) t) := by
  let f := P.referenceLog (F.freeNode child) t
  change (Real.exp (P.referenceLog (F.freeNode child) (P.anchor - B))) ^ (-(1 / 4 : ℝ)) ≤ η at tuning
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] at tuning
  calc
    _ = Real.exp (-(f / 4)) * Real.exp f := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      have bound : Real.exp (-(f / 4)) ≤ η :=
        (Real.exp_le_exp.mpr (by dsimp only [f]; linarith only [pastPaid])).trans tuning
      exact mul_le_mul_of_nonneg_right bound (Real.exp_pos _).le

/-- Rewrite the exact capped increment using its positive real values
at the sampled column. This retains both the actual free clock and
its complex dependence on the terminal logarithm.
Source: `02-flags.tex:305–322,426–447,519–532`. -/
theorem FreePath.cap_formula_at (P : FreePath F) (l next child : Fin k) {t x₀ η : ℝ}
    (past : P.start < t)
    (formula : ∀ z : ℂ,
      let a := (x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ))
      let b := (η : ℂ) * Complex.exp (P.freeLog z child)
      P.freeLog z l = P.freeLog z next + b * (1 - Complex.exp (-(a / b)))) :
    let x := x₀ * Real.exp (t - P.anchor)
    let y := η * Real.exp (P.referenceLog (F.freeNode child) t)
    let X := fun z => (x : ℂ) * Complex.exp (z - (t : ℂ))
    let Y := fun z => (y : ℂ) * Complex.exp (P.freeLog z child - P.freeLog (t : ℂ) child)
    (∀ z : ℂ, P.freeLog z l - P.freeLog z next = Y z * (1 - Complex.exp (-(X z / Y z)))) ∧
      P.referenceLog (F.freeNode l) t - P.referenceLog (F.freeNode next) t =
        y * (1 - Real.exp (-(x / y))) := by
  intro x y X Y
  have xEq (z : ℂ) : X z = (x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ)) := by
    dsimp only [X, x]
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_sub, mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have yEq (z : ℂ) : Y z = (η : ℂ) * Complex.exp (P.freeLog z child) := by
    dsimp only [Y, y]
    rw [Complex.ofReal_mul, Complex.ofReal_exp, FreePath.freeLog_ofReal P past child, mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have normalized (z : ℂ) : P.freeLog z l - P.freeLog z next =
      Y z * (1 - Complex.exp (-(X z / Y z))) := by
    rw [xEq z, yEq z, formula z]
    ring
  refine ⟨normalized, ?_⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, ← FreePath.freeLog_ofReal P past l, ← FreePath.freeLog_ofReal P past next, normalized]
  dsimp only [X, Y]
  simp only [sub_self, Complex.exp_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg]

#print axioms FreePath.freeLog_ofReal
#print axioms FreePath.cap_tuning_lower_at
#print axioms FreePath.cap_formula_at

end Hilbert16.CleanRoom
