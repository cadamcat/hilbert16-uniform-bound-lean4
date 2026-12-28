import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastHomologicalDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Source: `08-mixed.tex:836–850,1084–1092`.

Split m=0. For m>=1, use the supplied hdivisor and norm(h)<rho to bound the multiplier by2*rho/m<=2*rho. Bound f by b m and the state monomial by rv^m from product-room membership. Multiply the nonnegative inequalities. Keep the omitted m=0 term zero.
Constants: hdivisor is an explicit input; normal majorant(2*rho)*b_m*rv^m on the SAME positive state radius; rho independent of m. -/
theorem stateHomologicalTerm_bound (S : MixedSpec)
    (a : ℂ) (rho rv : ℝ) (U : Set (ComplexSpace S.ordinaryDimension))
    (hrho : 0 < rho) (hrv : 0 < rv) (hsep : ‖a‖ * rho ≤ 1 / 2)
    (hdivisor : ∀ (h : ℂ) (m : ℕ), 1 ≤ m → ‖a * h‖ ≤ (m : ℝ) / 2 →
      a * h - (m : ℂ) ≠ 0 ∧ ‖h / (a * h - (m : ℂ))‖ ≤ 2 * ‖h‖ / (m : ℝ))
    (f : ℕ → ComplexSpace S.ordinaryDimension → ℂ) (b : ℕ → ℝ)
    (hb : ∀ m, 0 ≤ b m) (hf : ∀ m eta, eta ∈ U → ‖f m eta‖ ≤ b m) :
    ∀ m x, x ∈ stateHomologicalRoom S rho rv U →
      ‖stateHomologicalTerm S a f m x‖ ≤ (2 * rho) * (b m * rv ^ m) := by
  intro m x hx
  by_cases hm0 : m = 0
  · subst m
    have hnonneg : 0 ≤ (2 * rho) * (b 0 * rv ^ 0) := by
      exact mul_nonneg (by positivity)
        (mul_nonneg (hb 0) (pow_nonneg (le_of_lt hrv) 0))
    simpa [stateHomologicalTerm, stateHomologicalMultiplier] using hnonneg
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    rcases hx with ⟨hh, hv, heta⟩
    have hhnorm : ‖x.1‖ < rho := by simpa using hh
    have hvnorm : ‖x.2.1‖ < rv := by simpa using hv
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmRpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le zero_lt_one hmR
    have hmul : ‖a * x.1‖ ≤ (m : ℝ) / 2 := by
      have hmul' : ‖a * x.1‖ ≤ 1 / 2 := by
        calc
          ‖a * x.1‖ = ‖a‖ * ‖x.1‖ := norm_mul _ _
          _ ≤ ‖a‖ * rho := mul_le_mul_of_nonneg_left (le_of_lt hhnorm) (norm_nonneg _)
          _ ≤ 1 / 2 := hsep
      exact hmul'.trans (by nlinarith)
    have hdiv := (hdivisor x.1 m hm hmul).2
    have hdiv_le : (2 * ‖x.1‖) / (m : ℝ) ≤ 2 * rho := by
      rw [div_le_iff₀ hmRpos]
      have hprod : 0 ≤ (2 * rho) * ((m : ℝ) - 1) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hmR)
      nlinarith [le_of_lt hhnorm]
    have hmult : ‖stateHomologicalMultiplier a m x.1‖ ≤ 2 * rho := by
      have hformula : stateHomologicalMultiplier a m x.1 =
          x.1 / (a * x.1 - (m : ℂ)) := by
        simp [stateHomologicalMultiplier, hm0]
      rw [hformula]
      exact hdiv.trans hdiv_le
    have hpow : ‖x.2.1‖ ^ m ≤ rv ^ m := by
      exact pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hvnorm) m
    have hterm : ‖stateHomologicalTerm S a f m x‖ =
        ‖stateHomologicalMultiplier a m x.1‖ * ‖f m x.2.2‖ * ‖x.2.1‖ ^ m := by
      simp [stateHomologicalTerm, norm_mul, norm_pow, mul_assoc]
    calc
      ‖stateHomologicalTerm S a f m x‖ =
          ‖stateHomologicalMultiplier a m x.1‖ * ‖f m x.2.2‖ * ‖x.2.1‖ ^ m := hterm
      _ ≤ (2 * rho) * (b m * rv ^ m) := by
        have hcoeff : ‖stateHomologicalMultiplier a m x.1‖ * ‖f m x.2.2‖ ≤
            (2 * rho) * b m :=
          mul_le_mul hmult (hf m x.2.2 heta) (norm_nonneg _) (by positivity)
        calc
          ‖stateHomologicalMultiplier a m x.1‖ * ‖f m x.2.2‖ * ‖x.2.1‖ ^ m =
              (‖stateHomologicalMultiplier a m x.1‖ * ‖f m x.2.2‖) * ‖x.2.1‖ ^ m := by ring
          _ ≤ ((2 * rho) * b m) * ‖x.2.1‖ ^ m :=
            mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (norm_nonneg _) _)
          _ ≤ ((2 * rho) * b m) * rv ^ m :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg (by positivity) (hb m))
          _ = (2 * rho) * (b m * rv ^ m) := by ring

end Hilbert16.MixedLayers
