import Hilbert16.MixedLayers.FastHomologicalDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:836–850,1084–1092,1130–1135`.

At m=0 the multiplier is0. Otherwise m>=1 and norm(h)<rho. The hypotheses imply norm(a*h)<=1/2<=m/2; apply hdivisor. Its bound2*norm(h)/m is at most2*norm(h), since m>=1, and then at most2*rho. Keep m as a real cast in divisions.
Constants: common bound2*rho for ALL state degrees, exact omitted degree0; supplied divisor callback avoids proof dependency. -/
theorem stateHomologicalMultiplier_bound_on_disk (a : ℂ) (rho : ℝ)
    (hrho : 0 < rho) (hsep : ‖a‖ * rho ≤ 1 / 2)
    (hdivisor : ∀ (h : ℂ) (m : ℕ), 1 ≤ m → ‖a * h‖ ≤ (m : ℝ) / 2 →
      a * h - (m : ℂ) ≠ 0 ∧ ‖h / (a * h - (m : ℂ))‖ ≤ 2 * ‖h‖ / (m : ℝ)) :
    ∀ h ∈ Metric.ball (0 : ℂ) rho, ∀ m : ℕ,
      ‖stateHomologicalMultiplier a m h‖ ≤ 2 * rho := by
  intro h hh m
  by_cases hm0 : m = 0
  · have hrho_nonneg : 0 ≤ 2 * rho := by positivity
    simpa [stateHomologicalMultiplier, hm0] using hrho_nonneg
  · have hm : 1 ≤ m := by omega
    have hmreal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hh_lt : ‖h‖ < rho := by
      simpa [Metric.mem_ball, dist_zero_right] using hh
    have hmul : ‖a * h‖ ≤ 1 / 2 := by
      calc
        ‖a * h‖ = ‖a‖ * ‖h‖ := norm_mul _ _
        _ ≤ ‖a‖ * rho := mul_le_mul_of_nonneg_left hh_lt.le (norm_nonneg a)
        _ ≤ 1 / 2 := hsep
    have hmhalf : (1 : ℝ) / 2 ≤ (m : ℝ) / 2 :=
      div_le_div_of_nonneg_right hmreal (by norm_num)
    have hquot := (hdivisor h m hm (hmul.trans hmhalf)).2
    have hdenom : 2 * ‖h‖ / (m : ℝ) ≤ 2 * rho := by
      calc
        2 * ‖h‖ / (m : ℝ) ≤ 2 * ‖h‖ / 1 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hmreal
        _ = 2 * ‖h‖ := by norm_num
        _ ≤ 2 * rho := by nlinarith [hh_lt]
    simpa [stateHomologicalMultiplier, hm0] using hquot.trans hdenom

end Hilbert16.MixedLayers
