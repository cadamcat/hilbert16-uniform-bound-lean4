import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryMonomialDerivative
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryTerms
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.BlockDerivative
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.JetInvariants
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
/-! # The eleven recipe slots as independent directional derivatives -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem auxiliary_derivative_term {S : MixedSpec} {R : MixedComplexRecipe S}
    (hR : ClockIndependent R) (c₀ ν vL vW : ℝ) (vx : MixedCoefficientPoint S)
    (p : ℕ) (k : Fin 11) (q : AuxiliaryPoint S) :
    auxiliaryChargeTerm (MixedComplexRecipe.derivative (((vL : ℂ), (vW : ℂ)), vx) vL vW R)
      c₀ ν (11 * p + k) q =
      if (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν then
        (if (k : ℕ) = 0 then fderiv ℂ (fun y => R.coefficient p y 0 0) q.2 vx
          else mixedMonomialFactor (R.monomial p) vL vW k * R.coefficient p q.2 0 0) *
            auxiliaryMonomial q.1 (mixedMonomialShift (R.monomial p) k)
      else 0 := by
  classical
  have hdiv : (11 * p + k) / 11 = p := by omega
  have hmod : (11 * p + k) % 11 = (k : ℕ) := by omega
  unfold auxiliaryChargeTerm
  rw [derivative_coefficient_of_independent hR]
  simp only [MixedComplexRecipe.derivative, hdiv, hmod, shift_rate]

theorem auxiliaryChargeTerm_hasDerivAt {S : MixedSpec} {R : MixedComplexRecipe S}
    (hR : ClockIndependent R) (hS : SecondClockSupported R)
    (c₀ ν vL vW : ℝ) (vx : MixedCoefficientPoint S) (p : ℕ) (k : Fin 11)
    (q : AuxiliaryPoint S) (hslope : (R.monomial p).slope = c₀)
    (hL : q.1 3 ≠ 0) (hH : q.1 5 ≠ 0)
    (hcoef : DifferentiableAt ℂ (fun x => R.coefficient p x 0 0) q.2) :
    HasDerivAt (fun t : ℂ => auxiliaryChargeTerm R c₀ ν p
      (q + t • auxiliaryDirection c₀ vL vW vx k))
      (auxiliaryChargeTerm
        (MixedComplexRecipe.derivative (((vL : ℂ), (vW : ℂ)), vx) vL vW R)
          c₀ ν (11 * p + k) q) 0 := by
  classical
  rw [auxiliary_derivative_term hR]
  by_cases hc : (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν
  · simp only [hc, if_true]
    rcases hS p with hgood | hzero
    · have hcoeff := coefficient_line_hasDerivAt (fun x => R.coefficient p x 0 0)
        q.2 (if (k : ℕ) = 0 then vx else 0) hcoef
      have hmono := auxiliaryMonomial_hasDerivAt c₀ vL vW (R.monomial p) hslope
        hgood.1 hgood.2 q.1 hL hH k
      have hh := hcoeff.fun_mul hmono
      simp only [zero_smul, add_zero] at hh
      have hd : (fderiv ℂ (fun x => R.coefficient p x 0 0) q.2
          (if (k : ℕ) = 0 then vx else 0) * auxiliaryMonomial q.1 (R.monomial p) +
          R.coefficient p q.2 0 0 * (mixedMonomialFactor (R.monomial p) vL vW k *
            auxiliaryMonomial q.1 (mixedMonomialShift (R.monomial p) k))) =
          (if (k : ℕ) = 0 then fderiv ℂ (fun y => R.coefficient p y 0 0) q.2 vx
            else mixedMonomialFactor (R.monomial p) vL vW k * R.coefficient p q.2 0 0) *
              auxiliaryMonomial q.1 (mixedMonomialShift (R.monomial p) k) := by
        by_cases hk : (k : ℕ) = 0
        · have hk' : k = 0 := Fin.ext hk
          subst k
          simp [mixedMonomialFactor, mixedMonomialShift]
        · simp only [hk, if_false, ContinuousLinearMap.map_zero, zero_mul, zero_add]
          ring
      rw [hd] at hh
      simpa only [auxiliaryChargeTerm, hc, if_true, auxiliaryDirection, Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd] using! hh
    · simp only [hzero, fderiv_const_apply, ContinuousLinearMap.zero_apply, mul_zero,
        ite_self, zero_mul]
      simpa only [auxiliaryChargeTerm, hc, if_true, hzero, zero_mul] using
        hasDerivAt_const (0 : ℂ) (0 : ℂ)
  · simp only [hc, if_false]
    simpa only [auxiliaryChargeTerm, hc, if_false] using hasDerivAt_const (0 : ℂ) (0 : ℂ)

theorem line_derivative_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x v : E} {d : ℂ} (hf : DifferentiableAt ℂ f x)
    (hd : HasDerivAt (fun t : ℂ => f (x + t • v)) d 0) : d = fderiv ℂ f x v := by
  have hline : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
  have hh := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  exact hd.unique hh

end Hilbert16.MixedLayers.MixedSepExpansion
