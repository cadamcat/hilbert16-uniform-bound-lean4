import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Cauchy's formula for an exponential over a power of a linear factor
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex

/- Proof sketch. Let `F k w := ∮ z in C(c, ρ), (z - w) ^ (-(k : ℤ)) • exp (z * L)` for
`w ∈ ball c ρ`. For `k = 1` the Cauchy integral formula
(`two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable` or
`DiffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul`) gives `2πi * exp (w * L)`.
`hasDerivAt_circleIntegral_sub_zpow_smul` differentiates `F k` in `w`, giving
`F (k + 1) = (deriv (F k)) / k`; by induction `F k w = 2πi * L ^ (k-1) * exp (w L) / (k-1)!`.
Apply at `w = -v` (`‖-v - c‖ = ‖c + v‖ < ρ`) and rewrite `(z + v) ^ k⁻¹ = (z - (-v)) ^ (-k)`. -/
/-- Circle integral of `exp (z L) / (z + v) ^ k` around a circle enclosing `-v`. -/
theorem circleIntegral_exp_mul_inv_pow (L c v : ℂ) {ρ : ℝ} (k : ℕ) (hk : 1 ≤ k)
    (hin : ‖c + v‖ < ρ) :
    (∮ z in C(c, ρ), Complex.exp (z * L) * ((z + v) ^ k)⁻¹) =
      2 * Real.pi * I * (L ^ (k - 1) * Complex.exp (-v * L) / ((k - 1).factorial : ℂ)) := by
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt hin
  let F : ℕ → ℂ → ℂ := fun n w =>
    ∮ z in C(c, ρ), (z - w) ^ (-(n : ℤ)) • Complex.exp (z * L)
  have hci : CircleIntegrable (fun z : ℂ => Complex.exp (z * L)) c ρ := by
    have hc : Continuous (fun z : ℂ => Complex.exp (z * L)) := by fun_prop
    exact hc.continuousOn.circleIntegrable hρ.le
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (z * L)) (Metric.closedBall c ρ) := by
    fun_prop
  have hformula : ∀ n : ℕ, 1 ≤ n → ∀ w ∈ Metric.ball c ρ,
      F n w =
        2 * Real.pi * I * (L ^ (n - 1) * Complex.exp (w * L) / ((n - 1).factorial : ℂ)) := by
    intro n
    induction n with
    | zero => intro hn; omega
    | succ n ih =>
        intro hn w hw
        by_cases hn0 : n = 0
        · subst n
          have hbase := hdiff.circleIntegral_sub_inv_smul hw
          simpa [F] using hbase
        · have hnpos : 1 ≤ n := by omega
          have hprev := ih hnpos w hw
          have hw' : dist w c < ρ := by simpa [Metric.mem_ball] using hw
          have hnot : w ∉ Metric.sphere c |ρ| := by
            intro hs
            have heq : dist w c = |ρ| := Metric.mem_sphere.mp hs
            rw [abs_of_pos hρ] at heq
            exact (not_lt_of_ge (le_of_eq heq.symm)) hw'
          have hderiv₀ := hasDerivAt_circleIntegral_sub_zpow_smul
            (f := fun z : ℂ => Complex.exp (z * L)) (R := ρ) (c := c) (w := w)
            (n := -(n : ℤ)) hci hnot
          have hexpZ : -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) := by ring
          let a : ℂ := (2 * Real.pi * I) * (L ^ (n - 1) / ((n - 1).factorial : ℂ))
          have hlocal : (fun x : ℂ => F n x) =ᶠ[nhds w]
              (fun x => a * Complex.exp (x * L)) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hw] with x hx
            rw [ih hnpos x hx]
            simp only [a]
            ring
          have hlin : HasDerivAt (fun x : ℂ => x * L) L w := by
            simpa using (hasDerivAt_id w).mul_const L
          have hexp : HasDerivAt (fun x : ℂ => Complex.exp (x * L))
              (Complex.exp (w * L) * L) w := by
            exact (hasDerivAt_exp (w * L)).comp w hlin
          have hderiv₂ : HasDerivAt (fun x : ℂ => F n x)
              (a * (Complex.exp (w * L) * L)) w :=
            (hexp.const_mul a).congr_of_eventuallyEq hlocal
          have hscalar : (n : ℂ) * F (n + 1) w =
              a * (Complex.exp (w * L) * L) := by
            calc
              (n : ℂ) * F (n + 1) w = deriv (fun x : ℂ => F n x) w := by
                simpa only [F, Int.cast_neg, Int.natCast_succ, neg_add_rev,
                  Int.cast_natCast, smul_eq_mul, neg_neg, hexpZ] using hderiv₀.deriv.symm
              _ = a * (Complex.exp (w * L) * L) := hderiv₂.deriv
          have hfactNat : n.factorial = n * (n - 1).factorial := by
            rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
            simp [Nat.sub_add_cancel hnpos]
          have hfact : (n.factorial : ℂ) = (n : ℂ) * ((n - 1).factorial : ℂ) := by
            exact_mod_cast hfactNat
          have hnne : (n : ℂ) ≠ 0 := by
            exact_mod_cast (Nat.ne_of_gt (by omega : 0 < n))
          have hfacne : ((n - 1).factorial : ℂ) ≠ 0 := by
            exact_mod_cast (Nat.factorial_ne_zero (n - 1))
          have hnext : F (n + 1) w =
              2 * Real.pi * I * (L ^ n * Complex.exp (w * L) / (n.factorial : ℂ)) := by
            apply (mul_left_cancel₀ hnne)
            calc
              (n : ℂ) * F (n + 1) w = a * (Complex.exp (w * L) * L) := hscalar
              _ = (n : ℂ) * (2 * Real.pi * I *
                  (L ^ n * Complex.exp (w * L) / (n.factorial : ℂ))) := by
                rw [hfact]
                simp only [a, div_eq_mul_inv]
                field_simp [hnne, hfacne]
                calc
                  L ^ (n - 1) * L = L ^ ((n - 1) + 1) := by rw [pow_succ]
                  _ = L ^ n := by congr 1; omega
          simpa [Nat.succ_eq_add_one] using hnext
  have hw : -v ∈ Metric.ball c ρ := by
    have hd : dist (-v) c = ‖c + v‖ := by
      rw [dist_eq_norm, show -v - c = -(c + v) by abel, norm_neg]
    rw [Metric.mem_ball, hd]
    exact hin
  simpa [F, sub_neg_eq_add, zpow_neg, zpow_natCast, smul_eq_mul, mul_comm] using
    hformula k hk (-v) hw

end Hilbert16.MixedLayers
