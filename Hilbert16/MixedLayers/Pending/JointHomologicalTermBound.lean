import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastHomologicalDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Source: `08-mixed.tex:836–850,1084–1092`.

At m=0 the term is zero. At positive m use hdivisor, norm(h)<rho and m>=1 to bound the multiplier by2*rho. Product-room membership gives (h,eta) in the joint coefficient domain. Apply hf at that pair, bound the state monomial by rv^m, and multiply nonnegative bounds.
Constants: the majorant b_m is uniform in BOTH h and eta; SAME final state radius, hdivisor explicit. -/
theorem stateJointHomologicalTerm_bound (S : MixedSpec)
    (a : ℂ) (rho rv : ℝ) (U : Set (ComplexSpace S.ordinaryDimension))
    (hrho : 0 < rho) (hrv : 0 < rv) (hsep : ‖a‖ * rho ≤ 1 / 2)
    (hdivisor : ∀ (h : ℂ) (m : ℕ), 1 ≤ m → ‖a * h‖ ≤ (m : ℝ) / 2 →
      a * h - (m : ℂ) ≠ 0 ∧ ‖h / (a * h - (m : ℂ))‖ ≤ 2 * ‖h‖ / (m : ℝ))
    (f : ℕ → (ℂ × ComplexSpace S.ordinaryDimension) → ℂ) (b : ℕ → ℝ)
    (hb : ∀ m, 0 ≤ b m)
    (hf : ∀ m y, y ∈ Metric.ball (0 : ℂ) rho ×ˢ U → ‖f m y‖ ≤ b m) :
    ∀ m x, x ∈ stateHomologicalRoom S rho rv U →
      ‖stateJointHomologicalTerm S a f m x‖ ≤ (2 * rho) * (b m * rv ^ m) := by
  intro m x hx
  by_cases hm : m = 0
  · subst m
    change ‖stateHomologicalMultiplier a 0 x.1 * f 0 (x.1, x.2.2) * x.2.1 ^ 0‖ ≤
      (2 * rho) * (b 0 * rv ^ 0)
    simp [stateHomologicalMultiplier]
    nlinarith [hrho, hb 0]
  · have hm' : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hh : x.1 ∈ Metric.ball (0 : ℂ) rho := hx.1
    have hs : x.2.1 ∈ Metric.ball (0 : ℂ) rv := hx.2.1
    have heta : x.2.2 ∈ U := hx.2.2
    have hh_norm : ‖x.1‖ < rho := by
      simpa [Metric.mem_ball, dist_eq_norm] using hh
    have hs_norm_lt : ‖x.2.1‖ < rv := by
      simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hs_norm : ‖x.2.1‖ ≤ rv := hs_norm_lt.le
    have hmreal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'
    have hmpos : 0 < (m : ℝ) := lt_of_lt_of_le zero_lt_one hmreal
    have hdiv : ‖a * x.1‖ ≤ (m : ℝ) / 2 := by
      calc
        ‖a * x.1‖ = ‖a‖ * ‖x.1‖ := norm_mul _ _
        _ ≤ ‖a‖ * rho := mul_le_mul_of_nonneg_left hh_norm.le (norm_nonneg _)
        _ ≤ 1 / 2 := hsep
        _ ≤ (m : ℝ) / 2 := by nlinarith
    have hmult_bound :
        ‖stateHomologicalMultiplier a m x.1‖ ≤ 2 * rho := by
      rw [stateHomologicalMultiplier]
      simp only [if_neg hm]
      calc
        ‖x.1 / (a * x.1 - (m : ℂ))‖ ≤ 2 * ‖x.1‖ / (m : ℝ) :=
          (hdivisor x.1 m hm' hdiv).2
        _ ≤ 2 * ‖x.1‖ := by
          apply (div_le_iff₀ hmpos).2
          have hnonneg : 0 ≤ 2 * ‖x.1‖ := by positivity
          nlinarith
        _ ≤ 2 * rho := by nlinarith
    have hinput : ‖f m (x.1, x.2.2)‖ ≤ b m :=
      hf m (x.1, x.2.2) ⟨hh, heta⟩
    have hstate : ‖x.2.1‖ ^ m ≤ rv ^ m := by
      exact pow_le_pow_left₀ (norm_nonneg _) hs_norm m
    change ‖stateHomologicalMultiplier a m x.1 * f m (x.1, x.2.2) *
      x.2.1 ^ m‖ ≤ (2 * rho) * (b m * rv ^ m)
    rw [norm_mul, norm_mul, norm_pow]
    calc
      ‖stateHomologicalMultiplier a m x.1‖ * ‖f m (x.1, x.2.2)‖ *
          ‖x.2.1‖ ^ m =
          ‖stateHomologicalMultiplier a m x.1‖ *
            (‖f m (x.1, x.2.2)‖ * ‖x.2.1‖ ^ m) := by ring
      _ ≤ (2 * rho) *
          (‖f m (x.1, x.2.2)‖ * ‖x.2.1‖ ^ m) := by
        exact mul_le_mul_of_nonneg_right hmult_bound
          (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
      _ ≤ (2 * rho) * (b m * rv ^ m) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hinput hstate (pow_nonneg (norm_nonneg _) _)
          (le_trans (norm_nonneg _) hinput)

end Hilbert16.MixedLayers
