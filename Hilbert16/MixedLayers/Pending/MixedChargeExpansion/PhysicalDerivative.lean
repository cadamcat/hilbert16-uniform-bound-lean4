import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.CoefficientSlices
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.RecipeShape
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
/-! # The product rule for one physical-clock recipe term -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def physicalDerivativeValue {S : MixedSpec} (R : MixedComplexRecipe S) (p : ℕ)
    (z : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ) (d : ℂ) : ℂ :=
  let μ := R.monomial p
  let b := R.coefficient p z.2 z.1.1 z.1.2
  let E := Complex.exp (-(μ.rate 0 : ℂ) * z.1.1) * Complex.exp (-(μ.rate 1 : ℂ) * z.1.2)
  d * E * z.1.1 ^ μ.clockPower 0 * (z.1.1⁻¹) ^ μ.inversePower 0 +
    (-(μ.rate 0 : ℂ) * vL) * b * E * z.1.1 ^ μ.clockPower 0 * (z.1.1⁻¹) ^ μ.inversePower 0 +
    ((μ.clockPower 0 : ℂ) * vL) * b * E * z.1.1 ^ (μ.clockPower 0 - 1) * (z.1.1⁻¹) ^ μ.inversePower 0 +
    (-(μ.inversePower 0 : ℂ) * vL) * b * E * z.1.1 ^ μ.clockPower 0 * (z.1.1⁻¹) ^ (μ.inversePower 0 + 1) +
    (-(μ.rate 1 : ℂ) * vW) * b * E * z.1.1 ^ μ.clockPower 0 * (z.1.1⁻¹) ^ μ.inversePower 0

set_option maxHeartbeats 400000 in
theorem physical_child_sum {S : MixedSpec} (R : MixedComplexRecipe S) (p : ℕ)
    (z v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ)
    (hc : simpleMonomial (R.monomial p)) :
    (∑ k : Fin 11, physicalTerm (MixedComplexRecipe.derivative v vL vW R) (11 * p + k) z) =
      physicalDerivativeValue R p z vL vW
        ((MixedComplexRecipe.derivative v vL vW R).coefficient (11 * p) z.2 z.1.1 z.1.2) := by
  obtain ⟨hc, hi, hd, he⟩ := hc
  have hdiv (k : Fin 11) : (11 * p + (k : ℕ)) / 11 = p := by omega
  have hmod (k : Fin 11) : (11 * p + (k : ℕ)) % 11 = k := by omega
  simp only [physicalTerm, MixedComplexRecipe.derivative, hdiv, hmod, monomialShift_rate]
  simp only [Fin.sum_univ_succ]
  norm_num [physicalDerivativeValue, mixedMonomialFactor, mixedMonomialShift, Function.update,
    hc, hi, hd, he]
  ring

theorem physical_line_hasDeriv {S : MixedSpec} (R : MixedComplexRecipe S) (p : ℕ)
    (z v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ)
    (hvL : v.1.1 = (vL : ℂ)) (hvW : v.1.2 = (vW : ℂ))
    (hF : DifferentiableAt ℂ
      (fun y : MixedCoefficientPoint S × ℂ × ℂ => R.coefficient p y.1 y.2.1 y.2.2)
      (z.2, z.1.1, z.1.2)) (hLne : z.1.1 ≠ 0) :
    HasDerivAt (fun t : ℂ => physicalTerm R p (z + t • v))
      (physicalDerivativeValue R p z vL vW
        ((MixedComplexRecipe.derivative v vL vW R).coefficient (11 * p) z.2 z.1.1 z.1.2)) 0 := by
  have hcoef : HasDerivAt (fun t : ℂ =>
      R.coefficient p (z + t • v).2 (z + t • v).1.1 (z + t • v).1.2)
      ((MixedComplexRecipe.derivative v vL vW R).coefficient (11 * p) z.2 z.1.1 z.1.2) 0 :=
    coefficient_line_hasDeriv R p z v vL vW hF
  have hL : HasDerivAt (fun t : ℂ => (z + t • v).1.1) v.1.1 0 := by
    change HasDerivAt (fun t : ℂ => z.1.1 + t * v.1.1) v.1.1 0
    apply HasDerivAt.const_add
    simpa only [one_mul] using! (hasDerivAt_id' (0 : ℂ)).mul_const v.1.1
  have hW : HasDerivAt (fun t : ℂ => (z + t • v).1.2) v.1.2 0 := by
    change HasDerivAt (fun t : ℂ => z.1.2 + t * v.1.2) v.1.2 0
    apply HasDerivAt.const_add
    simpa only [one_mul] using! (hasDerivAt_id' (0 : ℂ)).mul_const v.1.2
  have hE₀ := (hL.const_mul (-((R.monomial p).rate 0 : ℂ))).cexp
  have hE₁ := (hW.const_mul (-((R.monomial p).rate 1 : ℂ))).cexp
  have hInv := hL.inv (by simpa using hLne)
  have hm := (((hcoef.mul hE₀).mul hE₁).mul (hL.pow ((R.monomial p).clockPower 0))).mul
    (hInv.pow ((R.monomial p).inversePower 0))
  simp only [zero_smul, add_zero] at hm
  convert hm using 1
  · rfl
  · dsimp [physicalDerivativeValue]
    simp only [div_eq_mul_inv, inv_pow, hvL, hvW, zero_smul, zero_mul, add_zero]
    cases hq : (R.monomial p).inversePower 0 with
    | zero => simp only [Nat.cast_zero]; ring
    | succ q => simp only [Nat.succ_eq_add_one, Nat.add_one_sub_one, pow_succ]; ring

theorem physical_line_children {S : MixedSpec} (R : MixedComplexRecipe S) (p : ℕ)
    (z v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ)
    (hvL : v.1.1 = (vL : ℂ)) (hvW : v.1.2 = (vW : ℂ))
    (hc : simpleMonomial (R.monomial p))
    (hF : DifferentiableAt ℂ
      (fun y : MixedCoefficientPoint S × ℂ × ℂ => R.coefficient p y.1 y.2.1 y.2.2)
      (z.2, z.1.1, z.1.2)) (hLne : z.1.1 ≠ 0) :
    HasDerivAt (fun t : ℂ => physicalTerm R p (z + t • v))
      (∑ k : Fin 11, physicalTerm (MixedComplexRecipe.derivative v vL vW R) (11 * p + k) z) 0 := by
  rw [physical_child_sum R p z v vL vW hc]
  exact physical_line_hasDeriv R p z v vL vW hvL hvW hF hLne

end Hilbert16.MixedLayers.MixedChargeExpansion
