import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ChargeTerms
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.JetInvariants
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.MonomialDerivative
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.RecipeNumbering
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Directional derivatives of individual numbered charge terms -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem coefficient_line_hasDerivAt {S : MixedSpec} (f : MixedCoefficientPoint S → ℂ)
    (x vx : MixedCoefficientPoint S) (hf : DifferentiableAt ℂ f x) :
    HasDerivAt (fun t : ℂ => f (x + t • vx)) (fderiv ℂ f x vx) 0 := by
  have hline : HasDerivAt (fun t : ℂ => x + t • vx) vx 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const vx).const_add x
  simpa only [Function.comp_def] using
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)

theorem bareChargeTerm_hasDerivAt {S : MixedSpec} {R : MixedComplexRecipe S}
    (hR : ClockIndependent R) (hS : SecondClockSupported R)
    (c₀ ν vL vW : ℝ) (vx : MixedCoefficientPoint S) (p : ℕ)
    (q : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hslope : (R.monomial p).slope = c₀)
    (hL : q.1.1 ≠ 0) (hH : q.1.2 - (c₀ : ℂ) * q.1.1 ≠ 0)
    (hcoef : DifferentiableAt ℂ (fun x => R.coefficient p x 0 0) q.2) :
    HasDerivAt (fun t : ℂ => bareChargeTerm R c₀ ν p
      (q + t • (((vL : ℂ), (vW : ℂ)), vx)))
      (∑ k : Fin 11, bareChargeTerm
        (MixedComplexRecipe.derivative (((vL : ℂ), (vW : ℂ)), vx) vL vW R)
          c₀ ν (11 * p + k) q) 0 := by
  classical
  rw [derivative_block_sum hR]
  by_cases hc : (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν
  · simp only [hc, if_true]
    rcases hS p with hgood | hzero
    · have hc' := coefficient_line_hasDerivAt (fun x => R.coefficient p x 0 0) q.2 vx hcoef
      have hm := monomialValue_hasDerivAt c₀ vL vW (R.monomial p) hslope hgood.1 hgood.2
        q.1.1 q.1.2 hL hH
      simpa only [bareChargeTerm, hc, if_true, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Pi.mul_apply, zero_mul, zero_smul,
        add_zero] using! hc'.fun_mul hm
    · simp only [hzero, fderiv_const_apply, ContinuousLinearMap.zero_apply, zero_mul, zero_add]
      simpa only [bareChargeTerm, hc, if_true, hzero, zero_mul] using
        hasDerivAt_const (0 : ℂ) (0 : ℂ)
  · simp only [hc, if_false]
    simpa only [bareChargeTerm, hc, if_false] using hasDerivAt_const (0 : ℂ) (0 : ℂ)

theorem chargeTerm_hasDerivAt {S : MixedSpec} {R : MixedComplexRecipe S}
    (hR : ClockIndependent R) (hS : SecondClockSupported R)
    (c₀ ν vL vW : ℝ) (vx : MixedCoefficientPoint S) (p : ℕ)
    (q : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hslope : (R.monomial p).slope = c₀)
    (hL : q.1.1 ≠ 0) (hH : q.1.2 - (c₀ : ℂ) * q.1.1 ≠ 0)
    (hcoef : DifferentiableAt ℂ (fun x => R.coefficient p x 0 0) q.2) :
    HasDerivAt (fun t : ℂ => chargeTerm R c₀ ν p
      (q + t • (((vL : ℂ), (vW : ℂ)), vx)))
      (∑ k : Fin 11, chargeTerm
        (MixedComplexRecipe.derivative (((vL : ℂ), (vW : ℂ)), vx) vL vW R)
          c₀ ν (11 * p + k) q) 0 := by
  simp_rw [chargeTerm_eq_bare hS,
    chargeTerm_eq_bare (second_clock_derivative hS _ vL vW)]
  exact bareChargeTerm_hasDerivAt hR hS c₀ ν vL vW vx p q hslope hL hH hcoef

end Hilbert16.MixedLayers.MixedSepExpansion
