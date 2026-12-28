import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastHomologicalDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Source: `08-mixed.tex:836–850,1084–1092`.

Split m=0, where the term is zero. For m>=1, product-room membership gives norm(h)<rho and parameter membership in U. The supplied hdivisor applies since norm(a*h)<=1/2<=m/2, hence the rational multiplier is analytic at this point. Compose hf m with the parameter projection and multiply by the state coordinate power. Domain U need not be open for this termwise assertion.
Constants: hdivisor is an explicit input; one common h disk with norm(a)*rho<=1/2 works for ALL positive state degrees. -/
theorem stateHomologicalTerm_analytic (S : MixedSpec)
    (a : ℂ) (rho rv : ℝ) (U : Set (ComplexSpace S.ordinaryDimension))
    (hrho : 0 < rho) (hsep : ‖a‖ * rho ≤ 1 / 2)
    (hdivisor : ∀ (h : ℂ) (m : ℕ), 1 ≤ m → ‖a * h‖ ≤ (m : ℝ) / 2 →
      a * h - (m : ℂ) ≠ 0 ∧ ‖h / (a * h - (m : ℂ))‖ ≤ 2 * ‖h‖ / (m : ℝ))
    (f : ℕ → ComplexSpace S.ordinaryDimension → ℂ)
    (hf : ∀ m, AnalyticOnNhd ℂ (f m) U) (m : ℕ) :
    AnalyticOnNhd ℂ (stateHomologicalTerm S a f m) (stateHomologicalRoom S rho rv U) := by
  intro x hx
  by_cases hm0 : m = 0
  · subst m
    have hzero : stateHomologicalTerm S a f 0 = fun _ => (0 : ℂ) := by
      funext y
      simp [stateHomologicalTerm, stateHomologicalMultiplier]
    rw [hzero]
    exact analyticAt_const
  · have hmpos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hx' : x.1 ∈ Metric.ball (0 : ℂ) rho ∧
        x.2.1 ∈ Metric.ball (0 : ℂ) rv ∧ x.2.2 ∈ U := by
      simpa [stateHomologicalRoom, Set.mem_prod] using hx
    have hh : ‖x.1‖ < rho := by
      simpa [Metric.mem_ball] using hx'.1
    have hmul_bound : ‖a * x.1‖ ≤ (m : ℝ) / 2 := by
      rw [norm_mul]
      calc
        ‖a‖ * ‖x.1‖ ≤ ‖a‖ * rho :=
          mul_le_mul_of_nonneg_left hh.le (norm_nonneg a)
        _ ≤ 1 / 2 := hsep
        _ ≤ (m : ℝ) / 2 := by
          have hmreal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
          linarith
    have hden_ne : a * x.1 - (m : ℂ) ≠ 0 :=
      (hdivisor x.1 m hmpos hmul_bound).1
    have hnum : AnalyticAt ℂ (fun y : StateHomologicalPoint S => y.1) x :=
      analyticAt_fst
    have hden : AnalyticAt ℂ
        (fun y : StateHomologicalPoint S => a * y.1 - (m : ℂ)) x := by
      exact (analyticAt_const.mul analyticAt_fst).sub analyticAt_const
    have hquot : AnalyticAt ℂ
        (fun y : StateHomologicalPoint S => y.1 / (a * y.1 - (m : ℂ))) x :=
      hnum.div hden hden_ne
    have hmult : AnalyticAt ℂ
        (fun y : StateHomologicalPoint S => stateHomologicalMultiplier a m y.1) x := by
      simpa [stateHomologicalMultiplier, hm0] using hquot
    have hfParam : AnalyticAt ℂ
        (fun y : ℂ × ComplexSpace S.ordinaryDimension => f m y.2) x.2 := by
      exact (hf m x.2.2 hx'.2.2).comp analyticAt_snd
    have hf' : AnalyticAt ℂ
        (fun y : StateHomologicalPoint S => f m y.2.2) x := by
      exact hfParam.comp analyticAt_snd
    have hstate : AnalyticAt ℂ
        (fun y : StateHomologicalPoint S => y.2.1) x :=
      analyticAt_fst.comp analyticAt_snd
    change AnalyticAt ℂ
      (fun y : StateHomologicalPoint S =>
        stateHomologicalMultiplier a m y.1 * f m y.2.2 * y.2.1 ^ m) x
    exact (hmult.mul hf').mul (hstate.pow m)

end Hilbert16.MixedLayers
