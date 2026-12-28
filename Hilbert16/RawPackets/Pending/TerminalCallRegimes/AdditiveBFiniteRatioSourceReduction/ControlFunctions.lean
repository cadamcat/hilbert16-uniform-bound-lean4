import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ActionLimits
import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Bounded scalar controls for three additive action segments

The physical cut heights and the old outer action clock are distinct
controls. Every fixed signed power has room at its own finite limit.
Source: 10-terminal.tex:530–555,890–945; 11-counting.tex:734–767.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

def controlCenter (δ M : ℝ) : Space 3 := ![δ, M, 0]

def controlBase (i : Fin 5) (x : Space 3) : ℝ :=
  ![1, boundedActionTime (x 0, x 2) 1,
    boundedActionTime (x 0, x 1 - x 2) 1,
    boundedActionTime (x 0, x 1) 1, 1 + x 1] i

def controlNumerator (i : Fin 3) (x : Space 3) : ℝ := ![x 0, x 2, x 1 - 2 * x 2] i

private theorem controlTime_analytic (δ M : ℝ) (hδ : |δ| < 1 / 4)
    (f : Space 3 → ℝ) (hf : AnalyticAt ℝ f (controlCenter δ M))
    (hf₀ : 0 ≤ f (controlCenter δ M)) :
    AnalyticAt ℝ (fun x : Space 3 => boundedActionTime (x 0, f x) 1) (controlCenter δ M) := by
  have hm : ((δ, f (controlCenter δ M)), (1 : ℝ)) ∈ boundedActionTimeDomain :=
    ⟨hδ, by change (3 / 4 : ℝ) < 1 + f (controlCenter δ M) * 1; linarith⟩
  have hd : AnalyticAt ℝ (fun x : Space 3 => x 0) (controlCenter δ M) :=
    (ContinuousLinearMap.proj 0 : Space 3 →L[ℝ] ℝ).analyticAt _
  exact (analyticOnNhd_boundedActionTime _ hm).comp
    (f := fun x : Space 3 => ((x 0, f x), (1 : ℝ)))
    ((hd.prod hf).prod analyticAt_const)

theorem controlBase_positive (δ M : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (i : Fin 5) :
    0 < controlBase i (controlCenter δ M) := by
  have htime : 0 < boundedActionTime (δ, M) 1 :=
    zero_lt_one.trans_le (boundedActionTime_ge_one δ M 1 hδ hM zero_le_one)
  fin_cases i <;> simp [controlBase, controlCenter, boundedActionTime_zero δ 1 hδ]
  · exact htime
  · exact htime
  · linarith only [hM]

theorem controlBase_analytic (δ M : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (i : Fin 5) :
    AnalyticAt ℝ (controlBase i) (controlCenter δ M) := by
  have h₁ : AnalyticAt ℝ (fun x : Space 3 => x 1) (controlCenter δ M) :=
    (ContinuousLinearMap.proj 1 : Space 3 →L[ℝ] ℝ).analyticAt _
  have h₂ : AnalyticAt ℝ (fun x : Space 3 => x 2) (controlCenter δ M) :=
    (ContinuousLinearMap.proj 2 : Space 3 →L[ℝ] ℝ).analyticAt _
  fin_cases i
  · exact analyticAt_const
  · exact controlTime_analytic δ M hδ _ h₂ (by simp [controlCenter])
  · exact controlTime_analytic δ M hδ _ (h₁.sub h₂) (by simpa [controlCenter] using hM)
  · exact controlTime_analytic δ M hδ _ h₁ (by simpa [controlCenter] using hM)
  · exact analyticAt_const.add h₁

theorem controlNumerator_analytic (δ M : ℝ) (i : Fin 3) :
    AnalyticAt ℝ (controlNumerator i) (controlCenter δ M) := by
  have hc (j : Fin 3) : AnalyticAt ℝ (fun x : Space 3 => x j) (controlCenter δ M) :=
    (ContinuousLinearMap.proj j : Space 3 →L[ℝ] ℝ).analyticAt _
  fin_cases i
  · exact hc 0
  · exact hc 2
  · exact (hc 1).sub (analyticAt_const.mul (hc 2))

theorem controlPower_analytic (δ M : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M)
    (i j : Fin 5) (r : ℚ) :
    AnalyticAt ℝ (fun x => Real.rpow (controlBase i x / controlBase j x) (r : ℝ))
      (controlCenter δ M) := by
  exact analyticAt_positive_rpow _ _ _
    ((controlBase_analytic δ M hδ hM i).div (controlBase_analytic δ M hδ hM j)
      (controlBase_positive δ M hδ hM j).ne')
    (div_pos (controlBase_positive δ M hδ hM i) (controlBase_positive δ M hδ hM j))

theorem controlQuotient_analytic (δ M : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M)
    (i : Fin 3) (j : Fin 5) :
    AnalyticAt ℝ (fun x => controlNumerator i x / controlBase j x) (controlCenter δ M) :=
  (controlNumerator_analytic δ M i).div (controlBase_analytic δ M hδ hM j)
    (controlBase_positive δ M hδ hM j).ne'

end Hilbert16.RawPackets.AdditiveBActionNormalization
