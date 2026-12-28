import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CorrectedStrips
import Hilbert16.CleanRoom.Calculus.FlatTwoPointStrips
import Hilbert16.CleanRoom.Calculus.TwoPointStrips
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Strip interpolation at a second real column

A flat Gaussian correction preserves a complex target and the ordinary jets
at its real part while prescribing the ordinary value at a nearby real
column. Higher-order agreement at the first column pays for the denominator
of the correction. Source: `03-separation.tex:149–172`;
`04-calculus.tex:101–127,695–786,1077–1086`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

private def columnFactor (N : ℕ) (u v h : ℝ) : ℝ :=
  (v - u) ^ N * ((v - u) ^ 2 + h ^ 2) * Real.exp (-(v - u) ^ 2)

private theorem flatCorrection_realColumn (N : ℕ) (u v h α : ℝ) :
    flatCorrection N u h α 0 v = (columnFactor N u v h * α : ℝ) := by
  simp only [flatCorrection, secondCorrection, columnFactor, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_zero,
    zero_mul, add_zero]
  ring

private theorem abs_columnFactor_lower (N : ℕ) (u v h : ℝ) (close : |v - u| ≤ 1) :
    |v - u| ^ (N + 2) * Real.exp (-1) ≤ |columnFactor N u v h| := by
  have sq : |v - u| ^ 2 = (v - u) ^ 2 := sq_abs _
  have small : (v - u) ^ 2 ≤ 1 := by
    rw [← sq, ← one_pow 2]
    exact pow_le_pow_left₀ (abs_nonneg _) close 2
  have he : Real.exp (-1) ≤ Real.exp (-(v - u) ^ 2) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [columnFactor, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (v - u) ^ 2 + h ^ 2),
    abs_of_pos (Real.exp_pos _), pow_add, sq]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg h)) (by positivity))
    he (Real.exp_pos _).le (by positivity)

private theorem columnAmplitude_bound (N : ℕ) (u v h B d : ℝ) (close : |v - u| ≤ 1)
    (defect : |d| ≤ B * |v - u| ^ (N + 3)) :
    |d / columnFactor N u v h| ≤ (Real.exp 1 * B) * |v - u| := by
  by_cases same : v = u
  · subst v
    have d0 : d = 0 := abs_eq_zero.mp (le_antisymm (by simpa using defect) (abs_nonneg d))
    simp [d0]
  have gap : 0 < |v - u| := abs_pos.mpr (sub_ne_zero.mpr same)
  have lower := abs_columnFactor_lower N u v h close
  have positive : 0 < |v - u| ^ (N + 2) * Real.exp (-1) := by positivity
  rw [abs_div]
  calc |d| / |columnFactor N u v h| ≤
      (B * |v - u| ^ (N + 3)) / (|v - u| ^ (N + 2) * Real.exp (-1)) :=
      div_le_div₀ ((abs_nonneg d).trans defect) defect positive lower
    _ = _ := by
      rw [show N + 3 = N + 2 + 1 by omega, pow_succ, Real.exp_neg]
      field_simp [gap.ne', (Real.exp_pos 1).ne']

/-- A flat correction which matches the real target at a second column and
preserves the first complex target and the jets at its real part. Its size is
bounded by a constant times the distance between the columns. -/
theorem horizontalPointStrips {r : ℕ} {c : Space r} {κ : Type} (O : StripTests r c κ)
    (narrow : O.width ≤ 1) (N : ℕ) (u v h : κ → ℝ) (target : κ → Space r)
    (heights : ∀ a, |h a| ≤ 1) {B : ℝ} (B0 : 0 ≤ B)
    (close : ∀ a, |v a - u a| ≤ 1)
    (defect : ∀ a j, |target a j - O.reference a (v a) j| ≤ B * |v a - u a| ^ (N + 3)) :
    ∃ ψ : StripCorrections r κ,
      ψ.centre = u ∧
      (∀ a, ψ.size a ≤ flatConstant N * (r * (Real.exp 1 * B)) * |v a - u a|) ∧
      (∀ a, (correctedStrips O ψ narrow).value a (u a + Complex.I * h a) =
        O.value a (u a + Complex.I * h a)) ∧
      (∀ a, (correctedStrips O ψ narrow).value a (v a) = fun j => (target a j : ℂ)) ∧
      ∀ a j e, e < N → realJet e (fun x => ((correctedStrips O ψ narrow).reference a x j : ℂ)) (u a) =
        realJet e (fun x => (O.reference a x j : ℂ)) (u a) := by
  let d (a : κ) (j : Fin r) := target a j - O.reference a (v a) j
  let α (a : κ) (j : Fin r) := d a j / columnFactor N (u a) (v a) (h a)
  have le (a : κ) (j : Fin r) : |α a j| ≤ (Real.exp 1 * B) * |v a - u a| :=
    columnAmplitude_bound N (u a) (v a) (h a) B (d a j) (close a) (defect a j)
  let ψ := flatCorrections N u h heights α (fun _ _ => 0) (Real.exp 1 * B) (fun a j => by
    simpa only [abs_zero, add_zero, mul_one] using (le a j).trans
      (mul_le_mul_of_nonneg_left (close a) (mul_nonneg (Real.exp_pos 1).le B0)))
  refine ⟨ψ, rfl, ?_, ?_, ?_, ?_⟩
  · intro a
    have sum : ∑ j : Fin r, |α a j| ≤ r * ((Real.exp 1 * B) * |v a - u a|) := by
      exact (Finset.sum_le_sum fun j _ => le a j).trans_eq (by simp)
    change flatConstant N * ∑ j : Fin r, (|α a j| + |(0 : ℝ)|) ≤ _
    simpa only [abs_zero, add_zero, mul_assoc] using mul_le_mul_of_nonneg_left sum (flatConstant_nonneg N)
  · intro a
    rw [correctedStrips_value]
    funext j
    change _ + flatCorrection N (u a) (h a) (α a j) 0 (u a + Complex.I * h a) = _
    rw [flatCorrection_first, add_zero]
  · intro a
    rw [correctedStrips_value]
    funext j
    change O.value a (v a) j + flatCorrection N (u a) (h a) (α a j) 0 (v a) = _
    rw [flatCorrection_realColumn]
    have hfactor : columnFactor N (u a) (v a) (h a) * α a j = d a j := by
      by_cases same : v a = u a
      · have d0 : target a j - O.reference a (v a) j = 0 :=
          abs_eq_zero.mp (le_antisymm (by simpa [same] using defect a j) (abs_nonneg _))
        simp [α, d, d0]
      · have gap : 0 < |v a - u a| := abs_pos.mpr (sub_ne_zero.mpr same)
        have lower := abs_columnFactor_lower N (u a) (v a) (h a) (close a)
        have hpos : 0 < |v a - u a| ^ (N + 2) * Real.exp (-1) := by positivity
        have nz := abs_pos.mp (hpos.trans_le lower)
        exact mul_div_cancel₀ _ nz
    have onReal : ((v a : ℝ) : ℂ) ∈ (O.test 0 a).domain := by
      rw [O.test_domain]
      change |((v a : ℝ) : ℂ).im| < O.width
      simpa using O.width_positive
    have same := (O.test 0 a).real_agreement (v a) onReal
    rw [O.test_value, O.test_reference] at same
    rw [hfactor, congrFun same j]
    simp only [d, Complex.ofReal_sub]
    ring
  · intro a j e he
    rw [correctedStrips_realJet]
    change _ + realJet e (fun t : ℝ => flatCorrection N (u a) (h a) (α a j) 0 t) (u a) = _
    rw [realJet_flatCorrection _ _ _ _ _ he, add_zero]

#print axioms horizontalPointStrips

end Hilbert16.CleanRoom
