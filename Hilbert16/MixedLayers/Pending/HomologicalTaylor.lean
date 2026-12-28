import Hilbert16.MixedLayers.FastHomologicalDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Source: `08-mixed.tex:836–850,1084–1092`.

Rewrite the multiplier near zero as -(h/m)*(1-(a/m)*h)^(-1). The geometric power series gives coefficient0=0 and coefficient q>=1 equal to -a^(q-1)/m^q. Identify normalized iterated derivatives via the analytic power-series coefficient API. Alternatively differentiate the reciprocal affine function and use the linear-factor Leibniz formula. Handle a=0 without dividing by a.
Constants: m>=1 supplies the only nonzero constant divisor; every fixed q, no q-dependent radius in the statement. -/
theorem stateHomologicalMultiplier_coefficient (a : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℕ) :
    iteratedDeriv q (stateHomologicalMultiplier a m) 0 / (q.factorial : ℂ) =
      if q = 0 then 0 else -(a ^ (q - 1)) / (m : ℂ) ^ q := by
  have hm0 : m ≠ 0 := by omega
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  cases q with
  | zero =>
      simp [stateHomologicalMultiplier, hm0]
  | succ n =>
      by_cases ha : a = 0
      · subst a
        have hfun : stateHomologicalMultiplier 0 m =
            fun z : ℂ => z * (-(m : ℂ))⁻¹ := by
          funext z
          simp [stateHomologicalMultiplier, hm0, div_eq_mul_inv]
        by_cases hn : n = 0
        · subst n
          rw [hfun, iteratedDeriv_mul_const_field]
          rw [iteratedDeriv_fun_id_zero]
          norm_num
          field_simp [hmC]
        · have hn0 : n ≠ 0 := hn
          rw [hfun, iteratedDeriv_mul_const_field]
          rw [iteratedDeriv_fun_id_zero]
          simp [hn0]
      · let c : ℂ := -((m : ℂ) * a⁻¹)
        let g : ℂ → ℂ := fun z => ((m : ℂ) - a * z)⁻¹
        have hden0 : (m : ℂ) - a * (0 : ℂ) ≠ 0 := by simpa using hmC
        have hden : ∀ᶠ z : ℂ in nhds (0 : ℂ), (m : ℂ) - a * z ≠ 0 := by
          have hcont : ContinuousAt (fun z : ℂ => (m : ℂ) - a * z) 0 := by fun_prop
          exact hcont.eventually_ne hden0
        have hlocal : stateHomologicalMultiplier a m =ᶠ[nhds (0 : ℂ)]
            (fun z => a⁻¹ + c * g z) := by
          filter_upwards [hden] with z hz
          have hzExact : -(z * a) + (m : ℂ) ≠ 0 := by
            intro hzero
            apply hz
            calc
              (m : ℂ) - a * z = -(z * a) + (m : ℂ) := by ring
              _ = 0 := hzero
          simp only [stateHomologicalMultiplier, if_neg hm0]
          dsimp [c, g]
          rw [show a * z - (m : ℂ) = -((m : ℂ) - a * z) by ring, div_neg]
          field_simp [hz, hzExact, ha]
          rw [← mul_inv_cancel₀ hzExact]
          ring
        have hderivEq := Filter.EventuallyEq.iteratedDeriv_eq (n + 1) hlocal
        have hinv : iteratedDeriv (n + 1) g 0 =
            ((n + 1).factorial : ℂ) * a ^ (n + 1) *
              ((m : ℂ) ^ (n + 2))⁻¹ := by
          have hlin := congrFun (iter_deriv_inv_linear (n + 1) (-a) (m : ℂ)) 0
          have hpow : (-1 : ℂ) ^ (n + 1) * (-a) ^ (n + 1) = a ^ (n + 1) := by
            rw [← mul_pow]
            simp
          have hpow' : (-1 : ℂ) ^ (n + 1) * ((n + 1).factorial : ℂ) *
              (-a) ^ (n + 1) = ((n + 1).factorial : ℂ) * a ^ (n + 1) := by
            calc
              _ = ((n + 1).factorial : ℂ) *
                  ((-1 : ℂ) ^ (n + 1) * (-a) ^ (n + 1)) := by ring
              _ = _ := by rw [hpow]
          have hexp : (-1 : ℤ) - ((n + 1 : ℕ) : ℤ) = -((n + 2 : ℕ) : ℤ) := by omega
          have hg : g = fun z : ℂ => ((-a) * z + (m : ℂ))⁻¹ := by
            funext z
            ring
          rw [hg]
          rw [iteratedDeriv_eq_iterate]
          change deriv^[n + 1] (fun z : ℂ => ((-a) * z + (m : ℂ))⁻¹) 0 = _
          rw [hlin, hpow', hexp, zpow_neg, zpow_natCast]
          simp only [mul_zero, zero_add]
        have hregular : iteratedDeriv (n + 1) (fun z => a⁻¹ + c * g z) 0 =
            c * (((n + 1).factorial : ℂ) * a ^ (n + 1) *
              ((m : ℂ) ^ (n + 2))⁻¹) := by
          rw [iteratedDeriv_const_add (by omega) (a⁻¹),
            iteratedDeriv_const_mul_field, hinv]
        have haPow : a ^ (n + 1) = a ^ n * a := by rw [pow_succ]
        have hmPow : (m : ℂ) ^ (n + 2) = (m : ℂ) ^ (n + 1) * (m : ℂ) := by
          rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
        rw [hderivEq, hregular]
        change (c * (((n + 1).factorial : ℂ) * a ^ (n + 1) *
          ((m : ℂ) ^ (n + 2))⁻¹)) / ((n + 1).factorial : ℂ) =
          -(a ^ n) / (m : ℂ) ^ (n + 1)
        dsimp [c]
        rw [haPow, hmPow]
        field_simp [ha, hmC]
        simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))]

end Hilbert16.MixedLayers
