import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
/-! # Polynomial bounds of the explicit charge prefactors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The norm of the complex power `z ^ (j / d)` of a nonzero base is `‖z‖ ^ (j / d)`. -/
private lemma norm_chargePower_of_ne_zero (d : ℕ) (j : ℤ) {z : ℂ} (hz : z ≠ 0) :
    ‖chargePower d j z‖ = ‖z‖ ^ ((j : ℝ) / (d : ℝ)) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  unfold chargePower
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp]
  have hre : (Complex.log z * ((j : ℂ) / (d : ℂ))).re = Real.log ‖z‖ * ((j : ℝ) / (d : ℝ)) := by
    have hdiv : ((j : ℂ) / (d : ℂ)) = (((j : ℝ) / (d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv, mul_comm, Complex.re_ofReal_mul, Complex.log_re, mul_comm]
  rw [hre, ← Real.rpow_def_of_pos hzn]

/-- The norm of the complex logarithm is at most `|log ‖z‖| + π`. -/
private lemma norm_complex_log_le_abs_log_add_pi {z : ℂ} :
    ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
  calc ‖Complex.log z‖
      = ‖((Complex.log z).re : ℂ) + ((Complex.log z).im : ℂ) * Complex.I‖ := by
          rw [Complex.re_add_im]
    _ ≤ ‖((Complex.log z).re : ℂ)‖ + ‖((Complex.log z).im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |Real.log ‖z‖| + |z.arg| := by
          rw [Complex.log_re, Complex.log_im, Complex.norm_real, Real.norm_eq_abs,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    _ ≤ |Real.log ‖z‖| + Real.pi := by linarith [Complex.abs_arg_le_pi z]

/-- A real power of a base `r` with `1 ≤ r ≤ x`, and exponent of absolute value at most
a natural number `M`, is at most `(1 + x) ^ M`. -/
private lemma rpow_le_one_add_pow_of_le {r x s : ℝ} {M : ℕ} (hr : 1 ≤ r) (hrx : r ≤ x)
    (hsM : |s| ≤ (M : ℝ)) : r ^ s ≤ (1 + x) ^ M := by
  have h0 : (0 : ℝ) ≤ |s| := abs_nonneg s
  calc r ^ s ≤ r ^ |s| := Real.rpow_le_rpow_of_exponent_le hr (le_abs_self s)
    _ ≤ x ^ |s| := Real.rpow_le_rpow (by linarith) hrx h0
    _ ≤ (1 + x) ^ |s| := Real.rpow_le_rpow (by linarith) (by linarith) h0
    _ ≤ (1 + x) ^ (M : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hsM
    _ = (1 + x) ^ M := Real.rpow_natCast _ M

/-- The complex logarithm of a number `z` with `1 ≤ ‖z‖ ≤ ‖Q‖` has norm at most
`4 (1 + ‖Q‖)`. -/
private lemma norm_log_le_four_mul_one_add {z Q : ℂ} (hz : 1 ≤ ‖z‖) (hzQ : ‖z‖ ≤ ‖Q‖) :
    ‖Complex.log z‖ ≤ 4 * (1 + ‖Q‖) := by
  have h1 : 0 ≤ Real.log ‖z‖ := Real.log_nonneg hz
  have h2 : Real.log ‖z‖ ≤ ‖z‖ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h3 : ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi := norm_complex_log_le_abs_log_add_pi
  rw [abs_of_nonneg h1] at h3
  have h4 : Real.pi ≤ 4 := Real.pi_le_four
  linarith [norm_nonneg Q]

/-- The explicit prefactor `q^{α/d} Q^{β/d} (log q)^e (log Q)^f` is polynomially bounded in `|Q|`
for `1 ≤ |q| ≤ |Q|`.

Proof sketch: `chargePrefactor`, `chargePower` (`ChargeData.lean:80–90`). For `z ≠ 0` and real
`s`, `‖z ^ (s : ℂ)‖ = ‖z‖ ^ s` (`Complex.norm_cpow_eq_rpow_re_of_ne_zero`, or
`Complex.abs_cpow_real`); with `1 ≤ ‖q‖ ≤ ‖Q‖`, `‖q‖ ^ s ≤ ‖Q‖ ^ |s| ≤ (1 + ‖Q‖) ^ N` for
`N ≥ |s|` (`Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_natCast`). `‖log z‖ ≤ |Real.log ‖z‖| + π
≤ ‖z‖ + π ≤ 4 (1 + ‖Q‖)` for `1 ≤ ‖z‖ ≤ ‖Q‖` (`Complex.norm_log_le`-type bound via
`Complex.log_re`, `Complex.log_im`, `Complex.abs_arg_le_pi`, `Real.log_le_sub_one_of_pos`). Take
`N := ⌈|α|/d⌉₊ + ⌈|β|/d⌉₊ + e + f` and `C := 4 ^ (e + f)`.
Source: `06-additive.tex:1173–1196`. -/
theorem norm_chargePrefactor_le (d : ℕ) (hd : 0 < d) (π : ℤ × ℤ × ℕ × ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ q Q : ℂ, 1 ≤ ‖q‖ → ‖q‖ ≤ ‖Q‖ →
      ‖chargePrefactor d π q Q‖ ≤ C * (1 + ‖Q‖) ^ N := by
  refine ⟨4 ^ (π.2.2.1 + π.2.2.2), by positivity,
    ⌈|(π.1 : ℝ) / d|⌉₊ + ⌈|(π.2.1 : ℝ) / d|⌉₊ + π.2.2.1 + π.2.2.2, ?_⟩
  intro q Q hq hqQ
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hq
    linarith
  have hQ1 : 1 ≤ ‖Q‖ := le_trans hq hqQ
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hQ1
    linarith
  unfold chargePrefactor
  simp only [norm_mul, norm_pow]
  rw [norm_chargePower_of_ne_zero d _ hq0, norm_chargePower_of_ne_zero d _ hQ0]
  have hA := rpow_le_one_add_pow_of_le hq hqQ (Nat.le_ceil |(π.1 : ℝ) / d|)
  have hB := rpow_le_one_add_pow_of_le hQ1 le_rfl (Nat.le_ceil |(π.2.1 : ℝ) / d|)
  have hP : ‖Complex.log q‖ ^ π.2.2.1 ≤ (4 * (1 + ‖Q‖)) ^ π.2.2.1 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_log_le_four_mul_one_add hq hqQ) _
  have hR : ‖Complex.log Q‖ ^ π.2.2.2 ≤ (4 * (1 + ‖Q‖)) ^ π.2.2.2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_log_le_four_mul_one_add hQ1 le_rfl) _
  have key := mul_le_mul (mul_le_mul (mul_le_mul hA hB (by positivity) (by positivity))
    hP (by positivity) (by positivity)) hR (by positivity) (by positivity)
  refine key.trans (le_of_eq ?_)
  simp only [mul_pow, pow_add]
  ring

end Hilbert16.AdditiveA
