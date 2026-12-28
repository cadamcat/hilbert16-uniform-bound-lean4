import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PreparedReferenceTail
/-! # A common lower coefficient along a prepared leading chain -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

private def inverseLeadingMass (F : FlagSignature m k) : ℝ :=
  1 + ∑ i, ∑ j, |F.coefficient i j|⁻¹

/-- All positive leading coefficients of the flag have one strictly
positive lower fraction. It is fixed before any background or chamber
is prepared. Source: `02-flags.tex:33–49,419–424,449–454`. -/
theorem leadingCoefficient_commonLower (F : FlagSignature m k) :
    ∃ a : ℝ, 0 < a ∧ ∀ i j, 0 < F.coefficient i j → a ≤ F.coefficient i j / 2 := by
  let B := inverseLeadingMass F
  have Bpos : 0 < B := by dsimp only [B, inverseLeadingMass]; positivity
  refine ⟨1 / (2 * B), by positivity, ?_⟩
  intro i j positive
  have rowNonnegative (l : Fin m) : 0 ≤ ∑ c, |F.coefficient l c|⁻¹ :=
    Finset.sum_nonneg fun c _ => inv_nonneg.mpr (abs_nonneg _)
  have inverse : (F.coefficient i j)⁻¹ ≤ B := calc
    _ = |F.coefficient i j|⁻¹ := by rw [abs_of_pos positive]
    _ ≤ ∑ l, |F.coefficient i l|⁻¹ := Finset.single_le_sum
      (fun l _ => inv_nonneg.mpr (abs_nonneg (F.coefficient i l))) (Finset.mem_univ j)
    _ ≤ ∑ a, ∑ l, |F.coefficient a l|⁻¹ :=
      Finset.single_le_sum (fun a _ => rowNonnegative a) (Finset.mem_univ i)
    _ ≤ B := by dsimp only [B, inverseLeadingMass]; linarith
  have paid := mul_le_mul_of_nonneg_right inverse positive.le
  rw [inv_mul_cancel₀ positive.ne'] at paid
  apply (div_le_iff₀ (show 0 < 2 * B by positivity)).mpr
  linarith only [paid]

/-- At sufficiently large later logarithms, the first positive
coefficient's contribution pays the next step of the real tower
comparison. Source: `02-flags.tex:419–424,449–467`. -/
theorem leadingRow_pays_boundary_step {a f v nextLog nextSpeed : ℝ} (ha : 0 < a)
    (floor : max 1 (2 * Real.log (8 / a)) ≤ f) (speedOne : 1 ≤ v)
    (logBound : a * Real.exp f ≤ nextLog)
    (rateBound : a * (Real.exp f * v) ≤ nextSpeed) :
    8 * Real.exp (f / 4) ≤ nextLog ∧ Real.exp (f / 4) ≤ nextSpeed := by
  have one : 1 ≤ f := (le_max_left _ _).trans floor
  have large := (le_max_right 1 _).trans floor
  have expLarge := Real.exp_le_exp.mpr
    (show Real.log (8 / a) ≤ 3 * f / 4 by linarith only [large, one])
  rw [Real.exp_log (show 0 < 8 / a by positivity)] at expLarge
  have largeCoefficient : 8 ≤ a * Real.exp (3 * f / 4) :=
    ((div_le_iff₀ ha).mp expLarge).trans_eq (mul_comm _ _)
  have next : 8 * Real.exp (f / 4) ≤ a * Real.exp f := calc
    _ ≤ (a * Real.exp (3 * f / 4)) * Real.exp (f / 4) :=
      mul_le_mul_of_nonneg_right largeCoefficient (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add, show 3 * f / 4 + f / 4 = f by ring]
  have nextRate : a * Real.exp f ≤ nextSpeed := by
    have grow := mul_le_mul_of_nonneg_left speedOne (show 0 ≤ a * Real.exp f by positivity)
    rw [mul_one, mul_assoc] at grow
    exact grow.trans rateBound
  exact ⟨next.trans logBound, (by nlinarith only [(Real.exp_pos (f / 4)).le, next, nextRate])⟩

#print axioms leadingCoefficient_commonLower
#print axioms leadingRow_pays_boundary_step

end Hilbert16.CleanRoom
