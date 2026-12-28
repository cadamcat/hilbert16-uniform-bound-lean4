import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryTerms
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.JetCoefficientAnalytic
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Analyticity of the auxiliary separated charge arrays -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem auxiliaryMonomial_analyticAt (μ : MixedMonomial) (z : Fin 6 → ℂ)
    (hL : z 3 ≠ 0) (hH : z 5 ≠ 0) : AnalyticAt ℂ (fun w => auxiliaryMonomial w μ) z := by
  have hc (j : Fin 6) : AnalyticAt ℂ (fun w : Fin 6 → ℂ => w j) z :=
    (ContinuousLinearMap.proj j : (Fin 6 → ℂ) →L[ℂ] ℂ).analyticAt z
  have he : AnalyticAt ℂ (fun w : Fin 6 → ℂ =>
      -(μ.rate 0 : ℂ) * w 0 - (μ.rate 1 : ℂ) * w 1) z :=
    (analyticAt_const.mul (hc 0)).sub (analyticAt_const.mul (hc 1))
  have hh := (((he.cexp.mul ((hc 2).pow (μ.clockPower 0))).mul
    (((hc 3).inv hL).pow (μ.inversePower 0))).mul ((hc 4).pow μ.detuningPower)).mul
      (((hc 5).inv hH).pow μ.inverseDetuningPower)
  simpa only [auxiliaryMonomial, Pi.mul_apply, Pi.sub_apply, Pi.inv_apply, Pi.pow_apply]
    using! hh

theorem auxiliaryChargeTerm_analyticAt {S : MixedSpec} (R : MixedComplexRecipe S) (c₀ ν : ℝ)
    (p : ℕ) (q : AuxiliaryPoint S) (hL : q.1 3 ≠ 0) (hH : q.1 5 ≠ 0)
    (hcoef : AnalyticAt ℂ (fun x => R.coefficient p x 0 0) q.2) :
    AnalyticAt ℂ (auxiliaryChargeTerm R c₀ ν p) q := by
  classical
  unfold auxiliaryChargeTerm
  split_ifs
  · exact (hcoef.comp analyticAt_snd).mul
      ((auxiliaryMonomial_analyticAt _ _ hL hH).comp analyticAt_fst)
  · exact analyticAt_const

end Hilbert16.MixedLayers.MixedSepExpansion
