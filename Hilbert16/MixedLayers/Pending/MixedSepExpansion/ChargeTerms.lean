import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.JetInvariants
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.RecipeNumbering
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Individual charge terms and their derivative blocks -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def chargeTerm {S : MixedSpec} (R : MixedComplexRecipe S) (c₀ ν : ℝ) (p : ℕ)
    (q : (ℂ × ℂ) × MixedCoefficientPoint S) : ℂ := by
  classical
  exact if (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν ∧
      (R.monomial p).clockPower 1 = 0 ∧ (R.monomial p).inversePower 1 = 0 then
    R.coefficient p q.2 0 0 * monomialValue c₀ q.1.1 q.1.2 (R.monomial p) else 0

def bareChargeTerm {S : MixedSpec} (R : MixedComplexRecipe S) (c₀ ν : ℝ) (p : ℕ)
    (q : (ℂ × ℂ) × MixedCoefficientPoint S) : ℂ := by
  classical
  exact if (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν then
    R.coefficient p q.2 0 0 * monomialValue c₀ q.1.1 q.1.2 (R.monomial p) else 0

theorem chargeFunction_eq_tsum {S : MixedSpec} (R : MixedComplexRecipe S) (c₀ ν : ℝ)
    (q : (ℂ × ℂ) × MixedCoefficientPoint S) :
    mixedSepChargeFunction R c₀ ν q = ∑' p, chargeTerm R c₀ ν p q := by
  classical
  unfold mixedSepChargeFunction
  apply tsum_congr
  intro p
  unfold chargeTerm
  split_ifs
  · unfold monomialValue
    ring
  · rfl

theorem chargeTerm_eq_bare {S : MixedSpec} {R : MixedComplexRecipe S}
    (hR : SecondClockSupported R) (c₀ ν : ℝ) (p : ℕ)
    (q : (ℂ × ℂ) × MixedCoefficientPoint S) :
    chargeTerm R c₀ ν p q = bareChargeTerm R c₀ ν p q := by
  classical
  rcases hR p with hgood | hzero
  · simp only [chargeTerm, bareChargeTerm, hgood.1, hgood.2, true_and, and_true]
  · simp only [chargeTerm, bareChargeTerm, hzero, zero_mul, ite_self]

theorem derivative_block_sum {S : MixedSpec} {R : MixedComplexRecipe S}
    (hR : ClockIndependent R) (c₀ ν vL vW : ℝ) (vx : MixedCoefficientPoint S)
    (p : ℕ) (q : (ℂ × ℂ) × MixedCoefficientPoint S) :
    (∑ k : Fin 11, bareChargeTerm
      (MixedComplexRecipe.derivative (((vL : ℂ), (vW : ℂ)), vx) vL vW R)
        c₀ ν (11 * p + k) q) =
      if (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν then
        fderiv ℂ (fun y => R.coefficient p y 0 0) q.2 vx *
          monomialValue c₀ q.1.1 q.1.2 (R.monomial p) +
        R.coefficient p q.2 0 0 *
          ∑ k : Fin 11, mixedMonomialFactor (R.monomial p) vL vW k *
            monomialValue c₀ q.1.1 q.1.2 (mixedMonomialShift (R.monomial p) k)
      else 0 := by
  classical
  have hdiv (k : Fin 11) : (11 * p + k) / 11 = p := by omega
  have hmod (k : Fin 11) : (11 * p + k) % 11 = (k : ℕ) := by omega
  unfold bareChargeTerm
  simp only [MixedComplexRecipe.derivative, hdiv, hmod, shift_rate]
  by_cases hc : (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν
  · simp only [hc, if_true]
    have hcoef (k : Fin 11) := derivative_coefficient_of_independent hR
      (((vL : ℂ), (vW : ℂ)), vx) vL vW (11 * p + k) q.2 0 0
    simp only [MixedComplexRecipe.derivative, hdiv, hmod] at hcoef
    simp_rw [hcoef]
    simp [Fin.sum_univ_succ, mixedMonomialShift, mixedMonomialFactor, monomialValue]
    <;> ring
  · simp only [hc, if_false, Finset.sum_const_zero]

end Hilbert16.MixedLayers.MixedSepExpansion
