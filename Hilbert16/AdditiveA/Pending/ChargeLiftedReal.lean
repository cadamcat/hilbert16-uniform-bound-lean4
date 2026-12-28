import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeLifted
import Hilbert16.Blueprint.Controls
/-! # The lifted charge terms at a real logarithm -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint
open scoped BigOperators

variable {a : ℕ}

/-- For `z ≠ 0`, the power `z ^ (j / d)` is the exponential of `log z * (j / d)`. -/
private theorem chargeLiftedReal_power_log {d : ℕ} {z : ℂ} (hz : z ≠ 0) (j : ℤ) :
    chargePower d j z = Complex.exp (Complex.log z * ((j : ℂ) / d)) := by
  unfold chargePower
  exact Complex.cpow_def_of_ne_zero hz _

/-- For `Q > 0` real, the power `Q ^ (j / d)` is `exp (j * Λ / d)` with `Λ = log Q` real. -/
private theorem chargeLiftedReal_power {d : ℕ} {Q : ℝ} (hQ : 0 < Q) (j : ℤ) :
    chargePower d j (Q : ℂ) = Complex.exp ((j : ℂ) * (Real.log Q : ℂ) / d) := by
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [chargeLiftedReal_power_log hQc, Complex.ofReal_log hQ.le]
  congr 1
  ring

/-- For `Q > 0` real, `exp (-log Q) = Q⁻¹`. -/
private theorem chargeLiftedReal_exp_neg {Q : ℝ} (hQ : 0 < Q) :
    Complex.exp (-(Real.log Q : ℂ)) = (Q : ℂ)⁻¹ := by
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [Complex.exp_neg, Complex.ofReal_log hQ.le, Complex.exp_log hQc]

/-- The lifted prefactor at `Λ = log Q` is the prefactor at `Q`. -/
private theorem chargeLiftedReal_prefactor {d : ℕ} {q : ℂ} {Q : ℝ} (hQ : 0 < Q)
    (π : ℤ × ℤ × ℕ × ℕ) :
    chargeLiftedPrefactor d π q (Real.log Q : ℂ) = chargePrefactor d π q (Q : ℂ) := by
  unfold chargeLiftedPrefactor chargePrefactor
  rw [chargeLiftedReal_power hQ, ← Complex.ofReal_log hQ.le]

/-- The lifted analytic arguments at `Λ = log Q` are the arguments at `Q`. -/
private theorem chargeLiftedReal_arguments (d : ℕ) {q : ℂ} (hq : q ≠ 0) {Q : ℝ} (hQ : 0 < Q) :
    chargeLiftedArguments d q (Real.log Q : ℂ) = chargeArguments d q (Q : ℂ) := by
  have hlog : (Real.log Q : ℂ) = Complex.log (Q : ℂ) := Complex.ofReal_log hQ.le
  funext i
  fin_cases i
  · show Complex.exp ((Complex.log q - (Real.log Q : ℂ)) / d) =
      chargePower d 1 q * chargePower d (-1) (Q : ℂ)
    rw [chargeLiftedReal_power_log hq, chargeLiftedReal_power hQ, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · show Complex.exp ((Complex.log q - (Real.log Q : ℂ)) / d) * ((Real.log Q : ℂ) - Complex.log q) =
      chargePower d 1 q * chargePower d (-1) (Q : ℂ) * (Complex.log (Q : ℂ) - Complex.log q)
    rw [← hlog, chargeLiftedReal_power_log hq, chargeLiftedReal_power hQ, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · show Complex.exp (-(Real.log Q : ℂ) / d) * (Real.log Q : ℂ) =
      chargePower d (-1) (Q : ℂ) * Complex.log (Q : ℂ)
    rw [← hlog, chargeLiftedReal_power hQ]
    congr 2
    push_cast
    ring
  · show Complex.exp (-(Real.log Q : ℂ) / d) * Complex.log q =
      chargePower d (-1) (Q : ℂ) * Complex.log q
    rw [chargeLiftedReal_power hQ]
    congr 2
    push_cast
    ring
  · show Complex.exp (-Complex.log q / d) * Complex.log q = chargePower d (-1) q * Complex.log q
    rw [chargeLiftedReal_power_log hq]
    congr 2
    push_cast
    ring

/- Proof sketch. For `Q > 0` real, `Complex.log (Q : ℂ) = (Real.log Q : ℂ)` (`Complex.ofReal_log`), and for
`z ≠ 0`, `z ^ w = Complex.exp (Complex.log z * w)` (`Complex.cpow_def_of_ne_zero`). So
`chargePower d j Q = Complex.exp (j * Real.log Q / d)`, `chargePower d j q = Complex.exp (log q * j / d)`
(`hq`), and `(Q : ℂ)⁻¹ = Complex.exp (-Real.log Q)` (`Complex.exp_neg`, `Complex.exp_log`). Then
(1) `chargeArguments d q Q = chargeLiftedArguments d q (Real.log Q)`: `funext i; fin_cases i`, each
component by `← Complex.exp_add` and `ring_nf` of the exponents (component `0`:
`log q * (1/d) + log Q * (-1/d) = (log q - log Q) / d`; component `4`: `log q * (-1/d) = -log q / d`).
(2) The fringe terms: `Finset.sum_congr` over `π` and `j`; `chargePrefactor d π q Q =
chargeLiftedPrefactor d π q (Real.log Q)` by the same rewriting, `Q⁻¹ ^ j = exp (-log Q) ^ j`, and the
arguments by (1).
(3) The bounded terms: `chargeBoundedPrefactor d π Q = exp (π.1 * log Q / d) * log Q ^ π.2`,
`chargePower d (-1) Q = exp (-log Q / d)`. If `d = 0` both sides use `(j : ℂ) / 0 = 0`
(`div_zero`) and `exp 0 = 1 = z ^ 0`. Source: `06-additive.tex:1173–1196,1211–1252`. -/
/-- At a real logarithm `Λ = log Q` of a positive outer clock the lifted charge arguments, fringe
terms and bounded terms are the actual ones at `Q`. Source: `06-additive.tex:1173–1196,1211–1252`. -/
theorem chargeLifted_real (d : ℕ) {q : ℂ} (hq : q ≠ 0) {Q : ℝ} (hQ : 0 < Q) :
    chargeLiftedArguments d q (Real.log Q) = chargeArguments d q Q ∧
    (∀ (prefactors : Finset (ℤ × ℤ × ℕ × ℕ))
        (fringe : ℤ × ℤ × ℕ × ℕ → ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
        (J : ℕ) (R : ℝ) (w : ComplexSpace a),
      chargeLiftedFringeTerm d prefactors fringe J R q (Real.log Q) w =
        chargeFringeTerm d prefactors fringe J R q Q w) ∧
    (∀ (N : ℕ) (prefactors : Finset (ℤ × ℕ))
        (c : ℤ × ℕ → (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ) (w : ComplexSpace a),
      chargeLiftedBoundedTerm d N prefactors c q (Real.log Q) w =
        chargeBoundedTerm d N prefactors c q Q w) := by
  have hlog : (Real.log Q : ℂ) = Complex.log (Q : ℂ) := Complex.ofReal_log hQ.le
  have hargs := chargeLiftedReal_arguments d hq hQ
  refine ⟨hargs, ?_, ?_⟩
  · intro prefactors fringe J R w
    unfold chargeLiftedFringeTerm chargeFringeTerm
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [chargeLiftedReal_prefactor hQ π]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hargs, chargeLiftedReal_exp_neg hQ]
  · intro N prefactors c w
    unfold chargeLiftedBoundedTerm chargeBoundedTerm
    refine Finset.sum_congr rfl fun π _ => ?_
    have hB : chargeBoundedPrefactor d π (Q : ℂ) =
        Complex.exp ((π.1 : ℂ) * (Real.log Q : ℂ) / d) * (Real.log Q : ℂ) ^ π.2 := by
      unfold chargeBoundedPrefactor
      rw [chargeLiftedReal_power hQ, ← hlog]
    have hneg : chargePower d (-1) (Q : ℂ) = Complex.exp (-(Real.log Q : ℂ) / d) := by
      rw [chargeLiftedReal_power hQ]
      congr 1
      push_cast
      ring
    rw [hB, hneg, ← hlog]

end Hilbert16.AdditiveA
