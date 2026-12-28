import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrTrunc
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerPointMem
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Split
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.FormalPrimitives.Truncation
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Gevrey tails of the formal slope primitive at the anchor -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Closed form of the finite sum `∑ j (1/2)^j` over `[m, M)`. -/
private lemma tail_sum_Ico_le (m M : ℕ) :
    ∑ j ∈ Finset.Ico m M, (j : ℝ) * (1 / 2 : ℝ) ^ j ≤ 2 * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m := by
  have key : ∀ N, m ≤ N → ∑ j ∈ Finset.Ico m N, (j : ℝ) * (1 / 2 : ℝ) ^ j =
      2 * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m - 2 * ((N : ℝ) + 1) * (1 / 2 : ℝ) ^ N := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      rw [Finset.sum_Ico_succ_top hN, ih]
      push_cast
      rw [pow_succ]
      ring
  rcases le_total m M with h | h
  · rw [key M h]
    have : 0 ≤ 2 * ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ M := by positivity
    linarith
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]
    positivity

/-- A power of a small ratio: `R^e s^(-e) ≤ 2^(-e)` when `s < 2R` and `e ≤ 0`. -/
private lemma tail_rpow_le_two {R s e : ℝ} (hR : 0 < R) (hs : 0 < s) (hs2 : s < 2 * R)
    (he : e ≤ 0) : R ^ e * s ^ (-e) ≤ 2 ^ (-e) := by
  have h1 : s ^ (-e) ≤ (2 * R) ^ (-e) := Real.rpow_le_rpow hs.le hs2.le (by linarith)
  rw [Real.mul_rpow (by norm_num) hR.le] at h1
  have h2 : R ^ e * R ^ (-e) = 1 := by
    rw [← Real.rpow_add hR]; simp
  calc R ^ e * s ^ (-e) ≤ R ^ e * (2 ^ (-e) * R ^ (-e)) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hR.le e)
    _ = 2 ^ (-e) * (R ^ e * R ^ (-e)) := by ring
    _ = 2 ^ (-e) := by rw [h2, mul_one]

/-- The reciprocal anchor times `1 + |log R - log q|` is at most five, for `3 ≤ |q| < 2R`. -/
private lemma tail_v_bound {R : ℝ} {q : ℂ} (hR : 0 < R) (hq3 : 3 ≤ ‖q‖) (hq2 : ‖q‖ < 2 * R) :
    R⁻¹ * (1 + ‖(Real.log R : ℂ) - Complex.log q‖) ≤ 5 := by
  have hqpos : 0 < ‖q‖ := by linarith
  have hRne : R ≠ 0 := hR.ne'
  have hRhalf : (3 : ℝ) / 2 < R := by linarith
  have hRinv : R⁻¹ ≤ 2 / 3 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hR (by norm_num)]; linarith
  have hRinv0 : 0 ≤ R⁻¹ := inv_nonneg.2 hR.le
  have hre : ((Real.log R : ℂ) - Complex.log q).re = Real.log R - Real.log ‖q‖ := by
    simp [Complex.log_re]
  have him : |((Real.log R : ℂ) - Complex.log q).im| ≤ 4 := by
    have h1 : ((Real.log R : ℂ) - Complex.log q).im = -(Complex.log q).im := by simp
    rw [h1, abs_neg, Complex.log_im]
    exact (Complex.abs_arg_le_pi q).trans Real.pi_le_four
  have hnorm : ‖(Real.log R : ℂ) - Complex.log q‖ ≤ |Real.log R - Real.log ‖q‖| + 4 := by
    have h := Complex.norm_le_abs_re_add_abs_im ((Real.log R : ℂ) - Complex.log q)
    rw [hre] at h
    linarith
  have ha1 : Real.log R - Real.log ‖q‖ ≤ R / ‖q‖ := by
    have h := Real.log_le_sub_one_of_pos (div_pos hR hqpos)
    rw [Real.log_div hR.ne' hqpos.ne'] at h
    have : R / ‖q‖ - 1 ≤ R / ‖q‖ := by linarith
    linarith
  have ha2 : Real.log ‖q‖ - Real.log R ≤ ‖q‖ / R := by
    have h := Real.log_le_sub_one_of_pos (div_pos hqpos hR)
    rw [Real.log_div hqpos.ne' hR.ne'] at h
    have : ‖q‖ / R - 1 ≤ ‖q‖ / R := by linarith
    linarith
  have habs : |Real.log R - Real.log ‖q‖| ≤ R / ‖q‖ + ‖q‖ / R := by
    rw [abs_le]
    have h0 : 0 ≤ R / ‖q‖ := div_nonneg hR.le hqpos.le
    have h0' : 0 ≤ ‖q‖ / R := div_nonneg hqpos.le hR.le
    constructor <;> linarith
  have hq1 : R⁻¹ * (R / ‖q‖) = 1 / ‖q‖ := by
    field_simp
  have hq2 : R⁻¹ * (‖q‖ / R) ≤ 4 / 3 := by
    have h : ‖q‖ / R ≤ 2 := by rw [div_le_iff₀ hR]; linarith
    have := mul_le_mul_of_nonneg_left h hRinv0
    linarith
  have hq3' : 1 / ‖q‖ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hq3
  have hv : 1 + ‖(Real.log R : ℂ) - Complex.log q‖ ≤ 5 + (R / ‖q‖ + ‖q‖ / R) := by
    linarith
  calc R⁻¹ * (1 + ‖(Real.log R : ℂ) - Complex.log q‖)
      ≤ R⁻¹ * (5 + (R / ‖q‖ + ‖q‖ / R)) := mul_le_mul_of_nonneg_left hv hRinv0
    _ = 5 * R⁻¹ + R⁻¹ * (R / ‖q‖) + R⁻¹ * (‖q‖ / R) := by ring
    _ ≤ 5 * (2 / 3) + 1 / 3 + 4 / 3 := by rw [hq1]; linarith
    _ = 5 := by norm_num

/-- The modulus of `exp (e * log w)` for a rational exponent and `w ≠ 0` is `‖w‖ ^ e`. -/
private lemma tail_norm_exp_mul_log {e : ℚ} {w : ℂ} (hw : w ≠ 0) :
    ‖Complex.exp ((e : ℂ) * Complex.log w)‖ = ‖w‖ ^ (e : ℝ) := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos (norm_pos_iff.2 hw)]
  congr 1
  simp only [Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, Complex.log_re]
  ring

/-- The modulus of `exp (e * (log R - log q))` for nonzero `R` and `q`. -/
private lemma tail_norm_exp_mul_log_sub {e : ℚ} {R q : ℂ} (hR : R ≠ 0) (hq : q ≠ 0) :
    ‖Complex.exp ((e : ℂ) * (Complex.log R - Complex.log q))‖ =
      ‖R‖ ^ (e : ℝ) * ‖q‖ ^ (-(e : ℝ)) := by
  have h : (e : ℂ) * (Complex.log R - Complex.log q) =
      (e : ℂ) * Complex.log R + ((-e : ℚ) : ℂ) * Complex.log q := by
    push_cast; ring
  rw [h, Complex.exp_add, norm_mul, tail_norm_exp_mul_log hR, tail_norm_exp_mul_log hq,
    Rat.cast_neg]

/-- At the anchor the truncation of the formal slope primitive is a finite sum of polynomial values,
since the word degree of the single slope entry is zero. -/
private lemma tail_truncation_eq {S : SlowProfileList} {p : ℕ} {A : AdditiveSlowSeries S p 1}
    (F : FormalSlowPrimitives A) (hdeg : ∀ e, A.degree e = 0) (J : ℕ) (R : ℝ) (q : ℂ)
    (x : ComplexSpace (S.count + 1 + p)) :
    F.truncation 0 1 J x (Real.log R : ℂ) (Complex.log q) =
      ∑ j ∈ Finset.range J, Complex.exp (-(Real.log R : ℂ)) ^ j *
        (F.polynomial 0 1 j x).eval ((Real.log R : ℂ) - Complex.log q) := by
  have h0 : (slowWordDegree A.degree 0 1 : ℂ) = 0 := by
    simp [slowWordDegree, hdeg]
  unfold FormalSlowPrimitives.truncation
  rw [h0, zero_mul, Complex.exp_zero, one_mul]

/-- The value at `v` of the degree-one polynomial `P_j` of the formal slope primitive is bounded by its
Gevrey weight times `1 + |v|`. -/
private lemma tail_eval_le {S : SlowProfileList} {p : ℕ} {A : AdditiveSlowSeries S p 1}
    (F : FormalSlowPrimitives A) {x : ComplexSpace (S.count + 1 + p)} {j : ℕ} {v : ℂ}
    (hprof : ‖(fun a : Fin (S.count + 1) => x (Fin.castAdd p a))‖ < F.profileRadius)
    (hpar : ‖(fun a : Fin p => x (Fin.natAdd (S.count + 1) a)) - A.parameterCenter‖ <
      F.parameterRadius) :
    ‖(F.polynomial 0 1 j x).eval v‖ ≤ F.constant ^ (j + 1) * (j.factorial : ℝ) * (1 + ‖v‖) := by
  have hdeg : (F.polynomial 0 1 j x).natDegree < 2 := by
    have := F.log_degree 0 1 j x (by norm_num) le_rfl hprof hpar
    omega
  have hgev := F.gevrey 0 1 j x (by norm_num) le_rfl hprof hpar
  have hsum : ‖(F.polynomial 0 1 j x).coeff 0‖ + ‖(F.polynomial 0 1 j x).coeff 1‖ ≤
      F.constant ^ (j + 1) * (j.factorial : ℝ) := by
    have h := hgev
    norm_num [Finset.sum_range_succ] at h
    linarith
  rw [Polynomial.eval_eq_sum_range' hdeg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
  calc ‖(F.polynomial 0 1 j x).coeff 0 + (F.polynomial 0 1 j x).coeff 1 * v‖
      ≤ ‖(F.polynomial 0 1 j x).coeff 0‖ + ‖(F.polynomial 0 1 j x).coeff 1 * v‖ := norm_add_le _ _
    _ = ‖(F.polynomial 0 1 j x).coeff 0‖ + ‖(F.polynomial 0 1 j x).coeff 1‖ * ‖v‖ := by
        rw [norm_mul]
    _ ≤ (‖(F.polynomial 0 1 j x).coeff 0‖ + ‖(F.polynomial 0 1 j x).coeff 1‖) * (1 + ‖v‖) := by
        nlinarith [norm_nonneg v, norm_nonneg ((F.polynomial 0 1 j x).coeff 0),
          norm_nonneg ((F.polynomial 0 1 j x).coeff 1),
          mul_nonneg (norm_nonneg ((F.polynomial 0 1 j x).coeff 0)) (norm_nonneg v)]
    _ ≤ F.constant ^ (j + 1) * (j.factorial : ℝ) * (1 + ‖v‖) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)

/-- One term of the finite sum at the anchor: `(R⁻¹)^j` times the polynomial value, bounded by a
geometric weight `10 c² j (1/2)^j` once `c M ≤ R/2` for `M ≥ j`. -/
private lemma tail_term_le {S : SlowProfileList} {p : ℕ} {A : AdditiveSlowSeries S p 1}
    (F : FormalSlowPrimitives A) {x : ComplexSpace (S.count + 1 + p)} {R : ℝ} {q : ℂ} {M : ℝ}
    {j : ℕ} (hR : 0 < R) (hj : 1 ≤ j) (hjM : (j : ℝ) ≤ M) (hcM : F.constant * M ≤ R / 2)
    (hprof : ‖(fun a : Fin (S.count + 1) => x (Fin.castAdd p a))‖ < F.profileRadius)
    (hpar : ‖(fun a : Fin p => x (Fin.natAdd (S.count + 1) a)) - A.parameterCenter‖ <
      F.parameterRadius)
    (hv : R⁻¹ * (1 + ‖(Real.log R : ℂ) - Complex.log q‖) ≤ 5) :
    ‖Complex.exp (-(Real.log R : ℂ)) ^ j *
        (F.polynomial 0 1 j x).eval ((Real.log R : ℂ) - Complex.log q)‖ ≤
      10 * F.constant ^ 2 * ((j : ℝ) * (1 / 2 : ℝ) ^ j) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  push_cast at hjM
  have hexp : ‖Complex.exp (-(Real.log R : ℂ))‖ = R⁻¹ := by
    rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_neg, Real.exp_log hR]
  have hc0 : 0 ≤ F.constant := F.constant_positive.le
  have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hM0 : 0 ≤ M := by linarith
  have hRinv0 : 0 ≤ R⁻¹ := inv_nonneg.2 hR.le
  have hev := tail_eval_le F hprof hpar (v := (Real.log R : ℂ) - Complex.log q) (j := k + 1)
  have hfac : ((k + 1).factorial : ℝ) ≤ ((k : ℝ) + 1) * M ^ k := by
    rw [Nat.factorial_succ]
    push_cast
    have h1 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    have h2 : (k : ℝ) ^ k ≤ M ^ k := pow_le_pow_left₀ hkR (by linarith) k
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  have hcM' : F.constant * M * R⁻¹ ≤ 1 / 2 := by
    have h : F.constant * M * R⁻¹ = (F.constant * M) / R := by ring
    rw [h, div_le_iff₀ hR]
    linarith
  have hpow : (F.constant * M * R⁻¹) ^ k ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_left₀ (mul_nonneg (mul_nonneg hc0 hM0) hRinv0) hcM' k
  have hvnn : 0 ≤ 1 + ‖(Real.log R : ℂ) - Complex.log q‖ := by positivity
  rw [norm_mul, norm_pow, hexp]
  calc R⁻¹ ^ (k + 1) * ‖(F.polynomial 0 1 (k + 1) x).eval ((Real.log R : ℂ) - Complex.log q)‖
      ≤ R⁻¹ ^ (k + 1) * (F.constant ^ (k + 1 + 1) * ((k + 1).factorial : ℝ) *
          (1 + ‖(Real.log R : ℂ) - Complex.log q‖)) :=
        mul_le_mul_of_nonneg_left hev (pow_nonneg hRinv0 _)
    _ ≤ R⁻¹ ^ (k + 1) * (F.constant ^ (k + 1 + 1) * (((k : ℝ) + 1) * M ^ k) *
          (1 + ‖(Real.log R : ℂ) - Complex.log q‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfac (pow_nonneg hc0 _)) hvnn)
          (pow_nonneg hRinv0 _)
    _ = F.constant ^ 2 * ((k : ℝ) + 1) * (F.constant * M * R⁻¹) ^ k *
          (R⁻¹ * (1 + ‖(Real.log R : ℂ) - Complex.log q‖)) := by ring
    _ ≤ F.constant ^ 2 * ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k * 5 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hv
          (mul_nonneg hRinv0 hvnn) (by positivity)
    _ = 10 * F.constant ^ 2 * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) := by
        push_cast
        ring

/-- The modulus of `exp (-e log w)` for a rational exponent and `w ≠ 0` is `‖w‖ ^ (-e)`. -/
private lemma tail_norm_exp_neg_mul_log {e : ℚ} {w : ℂ} (hw : w ≠ 0) :
    ‖Complex.exp (-((e : ℚ) : ℂ) * Complex.log w)‖ = ‖w‖ ^ (-(e : ℝ)) := by
  have h := tail_norm_exp_mul_log (e := -e) hw
  push_cast at h
  exact h

/-- The positive slot: `‖z ^ N exp(-e log q)‖ R^e ≤ M^e` when `‖z‖^d R ≤ M ‖q‖` and `N = d e`. -/
private lemma tail_slot_norm_le {z q : ℂ} {N d : ℕ} {R M : ℝ} {e : ℚ} (hq : q ≠ 0) (hR : 0 < R)
    (he : 0 ≤ (e : ℝ)) (hN : (N : ℝ) = (d : ℝ) * (e : ℝ)) (hM : ‖z‖ ^ d * R ≤ M * ‖q‖) :
    ‖z ^ N * Complex.exp (-((e : ℚ) : ℂ) * Complex.log q)‖ * R ^ (e : ℝ) ≤ M ^ (e : ℝ) := by
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq
  have hzn : 0 ≤ ‖z‖ := norm_nonneg z
  have hX0 : 0 ≤ ‖z‖ ^ d * R / ‖q‖ := div_nonneg (by positivity) hqn.le
  have hXM : ‖z‖ ^ d * R / ‖q‖ ≤ M := (div_le_iff₀ hqn).2 hM
  have hkey : (‖z‖ ^ d * R / ‖q‖) ^ (e : ℝ) = ‖z‖ ^ N * ‖q‖ ^ (-(e : ℝ)) * R ^ (e : ℝ) := by
    rw [Real.div_rpow (by positivity) hqn.le, Real.mul_rpow (by positivity) hR.le,
      Real.rpow_neg hqn.le, ← Real.rpow_natCast ‖z‖ d, ← Real.rpow_mul hzn, ← hN,
      Real.rpow_natCast]
    ring
  rw [norm_mul, norm_pow, tail_norm_exp_neg_mul_log hq, ← hkey]
  exact Real.rpow_le_rpow hX0 hXM he

/-- The principal factor of a slow entry with nonnegative exponent: its modulus is `R ^ e`. -/
private lemma tail_principal_nonneg {R : ℝ} {q : ℂ} {e : ℚ} (hR : 0 < R) (he : 0 ≤ e) :
    ‖Complex.exp ((e : ℂ) * (if 0 < e then Complex.log (R : ℂ)
      else Complex.log (R : ℂ) - Complex.log q))‖ = R ^ (e : ℝ) := by
  by_cases hpos : 0 < e
  · rw [if_pos hpos, tail_norm_exp_mul_log (w := (R : ℂ)) (Complex.ofReal_ne_zero.2 hR.ne'),
      Complex.norm_real, Real.norm_of_nonneg hR.le]
  · have h0 : e = 0 := le_antisymm (not_lt.1 hpos) he
    rw [if_neg hpos, h0]
    simp

/-- The principal factor of a slow entry with negative exponent: its modulus is `R ^ e ‖q‖^(-e)`. -/
private lemma tail_principal_neg {R : ℝ} {q : ℂ} {e : ℚ} (hR : 0 < R) (hq : q ≠ 0) (he : e < 0) :
    ‖Complex.exp ((e : ℂ) * (if 0 < e then Complex.log (R : ℂ)
      else Complex.log (R : ℂ) - Complex.log q))‖ = R ^ (e : ℝ) * ‖q‖ ^ (-(e : ℝ)) := by
  rw [if_neg (not_lt.2 he.le),
    tail_norm_exp_mul_log_sub (Complex.ofReal_ne_zero.2 hR.ne') hq, Complex.norm_real,
    Real.norm_of_nonneg hR.le]

/-- Each `|e_j|` is at most the natural exponent bound of the room data. -/
private lemma tail_exponent_abs_le (S : AdditiveASpec) (j : Fin S.slow.count) :
    |((S.slow.exponent j : ℚ) : ℝ)| ≤ (additiveARoomExponentBound (additiveARoomData S) : ℝ) := by
  have h1 : ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ ≤ additiveARoomExponentBound (additiveARoomData S) :=
    Finset.single_le_sum (f := fun j : Fin S.slow.count => ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact (Nat.le_ceil _).trans (by exact_mod_cast h1)

/-- Constants of the charge room: an exponent bound `E`, a box bound `M ≥ 256` for `(8 r)^d` and
`K = M ^ E` with `c' K ≤ 1/2000`, from the core fraction. -/
private lemma tail_core {S : AdditiveASpec} {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {d : ℕ} {r : ℝ}
    (hd : d = additiveASlowDenominator S) (hr : r = additiveAChargeRadius d) :
    ∃ (E : ℕ) (M K : ℝ), 256 ≤ M ∧ 1 ≤ K ∧ K = M ^ E ∧ c' * K ≤ 1 / 2000 ∧
      ∀ j : Fin S.slow.count, |((S.slow.exponent j : ℚ) : ℝ)| ≤ (E : ℝ) := by
  have hd1 : 1 ≤ d := hd ▸ additiveASlowDenominator_pos S
  have hr_def : r = 16 * (d : ℝ) + 32 := by rw [hr]; rfl
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hr32 : (32 : ℝ) ≤ r := by rw [hr_def]; linarith
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ, E = additiveARoomExponentBound (additiveARoomData S) :=
    ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (8 * r) ^ d := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hMdef]; exact one_le_pow₀ (by linarith)
  have hM256 : 256 ≤ M := by
    rw [hMdef]
    have h := le_self_pow₀ (show (1 : ℝ) ≤ 8 * r by linarith) (show d ≠ 0 by omega)
    linarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = M ^ E := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hKdef]; exact one_le_pow₀ hM1
  have hEb : ∀ j : Fin S.slow.count, |((S.slow.exponent j : ℚ) : ℝ)| ≤ (E : ℝ) := fun j => by
    rw [hEdef]; exact tail_exponent_abs_le S j
  have hcc' : c' ≤ passageFraction (additiveARoomData S) / (8 * r) ^ (d * (1 + E)) := by
    rw [hEdef, hr, hd]; exact hcc
  have hpF : passageFraction (additiveARoomData S) ≤ 1 / 2000 := by
    unfold passageFraction; exact min_le_left _ _
  have hQpos : 0 < (8 * r) ^ (d * (1 + E)) := pow_pos (by linarith) _
  have hcQ := (le_div_iff₀ hQpos).1 hcc'
  have hQ : (8 * r) ^ (d * (1 + E)) = K * M := by
    rw [hKdef, hMdef, pow_mul, add_comm, pow_succ]
  have hcK : c' * K ≤ 1 / 2000 := by
    have h1 : c' * K ≤ c' * (K * M) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hM1) hc'.le
    rw [hQ] at hcQ
    linarith
  exact ⟨E, M, K, hM256, hK1, hKdef, hcK, hEb⟩

/-- The positive power `d e` of the profile ratio of a nonnegative slow exponent. -/
private lemma tail_innerPositivePower_cast (S : AdditiveASpec) (j : Fin S.slow.count)
    (hj : 0 ≤ S.slow.exponent j) :
    ((innerPositivePower S j : ℕ) : ℝ) =
      (additiveASlowDenominator S : ℝ) * ((S.slow.exponent j : ℚ) : ℝ) := by
  obtain ⟨k, hk⟩ := additiveASlowDenominator_dvd S j
  have hkey : S.slow.exponent j * (additiveASlowDenominator S : ℚ) =
      ((((S.slow.exponent j).num * (k : ℤ)) : ℤ) : ℚ) := by
    rw [hk]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hnn : 0 ≤ (S.slow.exponent j).num * (k : ℤ) :=
    mul_nonneg (Rat.num_nonneg.2 hj) (by positivity)
  have hN : ((innerPositivePower S j : ℕ) : ℤ) = (S.slow.exponent j).num * (k : ℤ) := by
    unfold innerPositivePower
    rw [hkey, Rat.num_intCast, Int.toNat_of_nonneg hnn]
  have hQ : ((innerPositivePower S j : ℕ) : ℚ) =
      S.slow.exponent j * (additiveASlowDenominator S : ℚ) := by
    rw [hkey]
    exact_mod_cast hN
  have hR := congrArg (fun q : ℚ => (q : ℝ)) hQ
  push_cast at hR
  linarith

/-- The principal arguments of the inner point lie in the formal domain: every profile slot is below
`8 P.profileRadius` and the ordinary parameters are within `8 P.parameterRadius` of the center. -/
private lemma tail_domain {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S))
    {θ₀ α₀ : ℝ} (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀)
    {a : ℕ} {K₀ : ScalarKernel a} (C : AdditiveACertificate K₀ S) (upper : Bool) {κ R : ℝ}
    {q z : ℂ} {w : ComplexSpace a} {d : ℕ} {r : ℝ}
    (hd : d = additiveASlowDenominator S) (hr : r = additiveAChargeRadius d)
    (hz : InnerValid θ₀ α₀ upper d r R q z)
    (hw : w ∈ additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))) :
    ‖(fun i : Fin (S.slow.count + 1) => principalFormalArguments S q (R : ℂ)
        (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w))
        (Fin.castAdd S.ordinaryDimension i))‖ < 8 * P.profileRadius ∧
    ‖(fun i : Fin S.ordinaryDimension => principalFormalArguments S q (R : ℂ)
        (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w))
        (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ <
      8 * P.parameterRadius := by
  obtain ⟨E, M, K, hM256, hK1, hKdef, hcK, hEb⟩ := tail_core hc' hcc hd hr
  subst hd
  subst hr
  unfold InnerValid at hz
  obtain ⟨hqin, hq2R, -, hzd⟩ := hz
  obtain ⟨hθq, -⟩ : θ₀ < q.re ∧ -(α₀ * q.re) < (if upper then q.im else -q.im) := hqin
  have hθ3 : (3 : ℝ) ≤ θ₀ := by linarith [le_max_left 1 L.geometry.threshold]
  have hq3 : 3 ≤ ‖q‖ := by linarith [Complex.re_le_norm q]
  have hqpos : 0 < ‖q‖ := by linarith
  have hqne : q ≠ 0 := norm_pos_iff.1 hqpos
  have hR : 0 < R := by linarith
  have hzM : ‖z‖ ^ additiveASlowDenominator S * R ≤ M * ‖q‖ := by
    have h1 : 128 * ‖q‖ ≤ M * ‖q‖ := mul_le_mul_of_nonneg_right (by linarith) hqpos.le
    linarith
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = min (min P.profileRadius A.formal.fiberRadius)
      L.geometry.tilt := ⟨_, rfl⟩
  have hm_pos : 0 < m := by
    rw [hmdef]
    exact lt_min (lt_min P.profileRadius_positive A.formal.fiberRadius_positive)
      L.geometry.tilt_positive
  have hm_P : m ≤ P.profileRadius := by
    rw [hmdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hw' : additiveAComplexBoundedCLM C w ∈ additiveABoundedBox S (7 / 4 * (c' * m))
      (7 / 4 * (c' * P.parameterRadius)) := by
    rw [hmdef]; exact hw.1
  set y := additiveAComplexBoundedCLM C w with hydef
  simp only [additiveABoundedBox, Set.mem_ofPred_eq] at hw'
  obtain ⟨hδ, hχ, -, hη⟩ := hw'
  have hχj : ∀ j : Fin S.slow.count, ‖y.2.1 j‖ ≤ 7 / 4 * (c' * m) := fun j =>
    (norm_le_pi_norm y.2.1 j).trans hχ.le
  have hρ0 : 0 ≤ 7 / 4 * (c' * m) := by
    have := mul_nonneg hc'.le hm_pos.le
    linarith
  have hsmall : 7 / 4 * (c' * m) * (2 * K) < 8 * P.profileRadius := by
    have h2 : m * (c' * K) ≤ m * (1 / 2000) := mul_le_mul_of_nonneg_left hcK hm_pos.le
    have h3 : 7 / 4 * (c' * m) * (2 * K) = 7 / 2 * (m * (c' * K)) := by ring
    rw [h3]
    linarith [P.profileRadius_positive]
  have hB0 : 0 ≤ 7 / 4 * (c' * m) * (2 * K) := mul_nonneg hρ0 (by linarith)
  -- the slot of a slow entry with negative exponent
  have hneg_slot : ∀ j : Fin S.slow.count, S.slow.exponent j < 0 →
      ‖y.2.1 j * (1 : ℂ) * Complex.exp ((S.slow.exponent j : ℂ) *
        (if 0 < S.slow.exponent j then Complex.log (R : ℂ)
          else Complex.log (R : ℂ) - Complex.log q))‖ ≤ 7 / 4 * (c' * m) * (2 * K) := by
    intro j he
    rw [norm_mul, norm_mul, norm_one, mul_one, tail_principal_neg hR hqne he]
    have hT : R ^ ((S.slow.exponent j : ℚ) : ℝ) * ‖q‖ ^ (-((S.slow.exponent j : ℚ) : ℝ)) ≤ K := by
      have h1 : (2 : ℝ) ^ (-((S.slow.exponent j : ℚ) : ℝ)) ≤ (2 : ℝ) ^ (E : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith [neg_le_abs ((S.slow.exponent j : ℚ) : ℝ), hEb j])
      rw [Real.rpow_natCast] at h1
      have h2 : (2 : ℝ) ^ E ≤ M ^ E := pow_le_pow_left₀ (by norm_num) (by linarith) E
      have h3 := tail_rpow_le_two (s := ‖q‖) hR hqpos hq2R
        (show ((S.slow.exponent j : ℚ) : ℝ) ≤ 0 by exact_mod_cast he.le)
      rw [hKdef]
      linarith
    have hX0 : 0 ≤ R ^ ((S.slow.exponent j : ℚ) : ℝ) * ‖q‖ ^ (-((S.slow.exponent j : ℚ) : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg (norm_nonneg q) _)
    calc ‖y.2.1 j‖ * (R ^ ((S.slow.exponent j : ℚ) : ℝ) * ‖q‖ ^ (-((S.slow.exponent j : ℚ) : ℝ)))
        ≤ 7 / 4 * (c' * m) * K := mul_le_mul (hχj j) hT hX0 hρ0
      _ ≤ 7 / 4 * (c' * m) * (2 * K) := mul_le_mul_of_nonneg_left (by linarith) hρ0
  have hM1 : (1 : ℝ) ≤ M := by linarith
  -- the slot of a slow entry with nonnegative exponent
  have hpos_slot : ∀ j : Fin S.slow.count, 0 ≤ S.slow.exponent j →
      ‖y.2.1 j * (z ^ innerPositivePower S j *
          Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)) *
        Complex.exp ((S.slow.exponent j : ℂ) * (if 0 < S.slow.exponent j then Complex.log (R : ℂ)
          else Complex.log (R : ℂ) - Complex.log q))‖ ≤ 7 / 4 * (c' * m) * (2 * K) := by
    intro j he
    rw [norm_mul, norm_mul, tail_principal_nonneg hR he, mul_assoc]
    have hMe : M ^ ((S.slow.exponent j : ℚ) : ℝ) ≤ K := by
      have hEj : ((S.slow.exponent j : ℚ) : ℝ) ≤ (E : ℝ) := (le_abs_self _).trans (hEb j)
      rw [hKdef, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hM1 hEj
    have hslotv := tail_slot_norm_le (z := z) (q := q) (N := innerPositivePower S j)
      (d := additiveASlowDenominator S) (R := R) (M := M) (e := S.slow.exponent j) hqne hR
      (by exact_mod_cast he) (tail_innerPositivePower_cast S j he) hzM
    calc ‖y.2.1 j‖ * (‖z ^ innerPositivePower S j *
          Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)‖ *
          R ^ ((S.slow.exponent j : ℚ) : ℝ))
        ≤ 7 / 4 * (c' * m) * K :=
          mul_le_mul (hχj j) (hslotv.trans hMe)
            (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hR.le _)) hρ0
      _ ≤ 7 / 4 * (c' * m) * (2 * K) := mul_le_mul_of_nonneg_left (by linarith) hρ0
  -- the slot of the logarithmic correction, whose weight is `-1`
  have hcorr_slot : ‖y.1 * Complex.exp (((-1 : ℚ) : ℂ) *
      (if 0 < (-1 : ℚ) then Complex.log (R : ℂ) else Complex.log (R : ℂ) - Complex.log q))‖ ≤
      7 / 4 * (c' * m) * (2 * K) := by
    rw [if_neg (by norm_num), norm_mul, tail_norm_exp_mul_log_sub (Complex.ofReal_ne_zero.2 hR.ne') hqne,
      Complex.norm_real, Real.norm_of_nonneg hR.le]
    have h1 : ((-1 : ℚ) : ℝ) = -1 := by norm_num
    have h2 : -((-1 : ℚ) : ℝ) = 1 := by norm_num
    have hcorr : R ^ ((-1 : ℚ) : ℝ) * ‖q‖ ^ (-((-1 : ℚ) : ℝ)) ≤ 2 := by
      rw [h2, h1, Real.rpow_neg_one, Real.rpow_one, ← div_eq_inv_mul, div_le_iff₀ hR]
      linarith
    have hX0 : 0 ≤ R ^ ((-1 : ℚ) : ℝ) * ‖q‖ ^ (-((-1 : ℚ) : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg (norm_nonneg q) _)
    calc ‖y.1‖ * (R ^ ((-1 : ℚ) : ℝ) * ‖q‖ ^ (-((-1 : ℚ) : ℝ)))
        ≤ 7 / 4 * (c' * m) * 2 := mul_le_mul hδ.le hcorr hX0 hρ0
      _ ≤ 7 / 4 * (c' * m) * (2 * K) := mul_le_mul_of_nonneg_left (by linarith) hρ0
  -- all slots of the principal arguments
  have hslot : ∀ i : Fin (S.slow.count + 1),
      ‖innerUnitAmplitudes S q z y (Fin.castAdd S.ordinaryDimension i) *
        Complex.exp ((additiveSlowWeight S.slow i : ℂ) *
          (if 0 < additiveSlowWeight S.slow i then Complex.log (R : ℂ)
            else Complex.log (R : ℂ) - Complex.log q))‖ ≤ 7 / 4 * (c' * m) * (2 * K) := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      have hwj : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
        simp [additiveSlowWeight]
      have hamp : innerUnitAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) =
          y.2.1 j * (if S.slow.exponent j < 0 then 1 else
            z ^ innerPositivePower S j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)) := by
        simp [innerUnitAmplitudes]
      rw [hamp, hwj]
      rcases lt_or_ge (S.slow.exponent j) 0 with he | he
      · rw [if_pos he]
        exact hneg_slot j he
      · rw [if_neg (not_lt.2 he)]
        exact hpos_slot j he
    | right k =>
      obtain rfl : k = 0 := Subsingleton.elim _ _
      have hw_last : additiveSlowWeight S.slow (Fin.natAdd S.slow.count 0) = -1 := by
        simp [additiveSlowWeight]
      have hamp : innerUnitAmplitudes S q z y
          (Fin.castAdd S.ordinaryDimension (Fin.natAdd S.slow.count 0)) = y.1 := by
        simp [innerUnitAmplitudes]
      rw [hamp, hw_last]
      exact hcorr_slot
  -- the profile slots and the parameters of the principal arguments
  have hfun1 : (fun i : Fin (S.slow.count + 1) => principalFormalArguments S q (R : ℂ)
      (innerUnitAmplitudes S q z y) (Fin.castAdd S.ordinaryDimension i)) =
      fun i => innerUnitAmplitudes S q z y (Fin.castAdd S.ordinaryDimension i) *
        Complex.exp ((additiveSlowWeight S.slow i : ℂ) *
          (if 0 < additiveSlowWeight S.slow i then Complex.log (R : ℂ)
            else Complex.log (R : ℂ) - Complex.log q)) := by
    funext i
    simp only [principalFormalArguments, Fin.append_left]
  have hpar_eq : (fun i : Fin S.ordinaryDimension => principalFormalArguments S q (R : ℂ)
      (innerUnitAmplitudes S q z y) (Fin.natAdd (S.slow.count + 1) i)) = y.2.2.2 := by
    funext i
    simp only [principalFormalArguments, innerUnitAmplitudes, Fin.append_right]
  refine ⟨?_, ?_⟩
  · rw [hfun1]
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hB0).2 hslot) hsmall
  · rw [hpar_eq]
    have hc'small : c' ≤ 1 / 2000 := by
      have := mul_le_mul_of_nonneg_left hK1 hc'.le
      linarith
    have hc1 : c' * P.parameterRadius ≤ P.parameterRadius :=
      mul_le_of_le_one_left P.parameterRadius_positive.le (by linarith)
    linarith [P.parameterRadius_positive]

/-- Two truncations of the formal slope primitive at the anchor, both of order below a fixed proportion of the anchor, differ by
a geometric tail beyond the smaller order.
Proof sketch: the difference is `∑_{m ≤ j < M} R^{-j} (B_j X).eval (log R - log q)` (`FormalSlowPrimitives.truncation`, word degree `0`),
`X = principalFormalArguments S q R a'` in the room of `P.formal` (positive `‖χ‖ ‖z‖^{d e} (R/‖q‖)^e < ‖χ‖ 128^e`, negative `‖χ‖ (‖q‖/R)^{|e|} ≤ ‖χ‖ 2^{|e|}`,
correction `‖δ‖ ‖q‖ / R ≤ 2 ‖δ‖`; core fraction), `∑_l ‖coeff l‖ ≤ G^{j+1} j!` (`FormalSlowPrimitives.gevrey`, log degree `≤ 1`) and
`|log R - log q| ≤ |log (R/‖q‖)| + π`. For `j ≥ 1`: `R^{-j} (1 + |log (R/‖q‖)| + π) ≤ 5 R^{-(j-1)} max(1, ‖q‖^{-1})·…` — use
`R^{-1} log (R/‖q‖) ≤ ‖q‖^{-1} ≤ 1` and `R > ‖q‖/2 ≥ 1/2`; then `j! R^{-(j-1)} G^{j+1} ≤ G^2 j (G M/R)^{j-1} ≤ G^2 j 2^{-(j-1)}` for
`M ≤ R/(2G)`, summed from `m`. Source: `06-additive.tex:813–826,889–896`. -/
theorem slopeTruncAt_tail {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    ∃ G₀ : ℝ, 1 ≤ G₀ ∧ ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a) (J₁ J₂ : ℕ),
      InnerValid θ₀ α₀ upper d r R q z → w ∈ room → 1 ≤ J₁ → 1 ≤ J₂ →
      (J₁ : ℝ) ≤ R / (2 * G₀) → (J₂ : ℝ) ≤ R / (2 * G₀) →
        ‖slopeTruncAt P J₁ R q (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w)) -
            slopeTruncAt P J₂ R q (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w))‖ ≤
          G₀ * ((min J₁ J₂ : ℕ) + 1 : ℝ) * (1 / 2 : ℝ) ^ (min J₁ J₂) := by
  intro d r room
  set F := P.formal 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => 0) with hFdef
  have hF8p : 8 * P.profileRadius ≤ F.profileRadius :=
    P.formal_profile 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => 0)
  have hF8r : 8 * P.parameterRadius ≤ F.parameterRadius :=
    P.formal_parameter 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => 0)
  have hc0 : 0 < F.constant := F.constant_positive
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : ℝ, G₀ = 1 + F.constant + 20 * F.constant ^ 2 := ⟨_, rfl⟩
  have hG1 : 1 ≤ G₀ := by rw [hG₀]; nlinarith [sq_nonneg F.constant]
  have hcG : F.constant ≤ G₀ := by rw [hG₀]; nlinarith [sq_nonneg F.constant]
  have h20 : 20 * F.constant ^ 2 ≤ G₀ := by rw [hG₀]; linarith
  have hG0pos : 0 < G₀ := by linarith
  refine ⟨G₀, hG1, ?_⟩
  intro R q z w J₁ J₂ hz hw hJ₁ hJ₂ hJ₁R hJ₂R
  -- the principal arguments lie in the formal domain
  obtain ⟨hdprof, hdpar⟩ := tail_domain P hc' hcc hθ₀ C upper rfl rfl hz hw
  have hprof := lt_of_lt_of_le hdprof hF8p
  have hpar := lt_of_lt_of_le hdpar hF8r
  -- the room facts for the logarithm
  have hzq := hz
  unfold InnerValid at hzq
  obtain ⟨hqin, hq2R, -, -⟩ := hzq
  obtain ⟨hθq, -⟩ : θ₀ < q.re ∧ -(α₀ * q.re) < (if upper then q.im else -q.im) := hqin
  have hθ3 : (3 : ℝ) ≤ θ₀ := by linarith [le_max_left 1 L.geometry.threshold]
  have hq3 : 3 ≤ ‖q‖ := by linarith [Complex.re_le_norm q]
  have hqpos : 0 < ‖q‖ := by linarith
  have hR : 0 < R := by linarith
  have hv := tail_v_bound hR hq3 hq2R
  -- the sum of the truncations at the anchor
  set X := principalFormalArguments S q (R : ℂ)
    (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w)) with hXdef
  set term : ℕ → ℂ := fun j => Complex.exp (-(Real.log R : ℂ)) ^ j *
    (F.polynomial 0 1 j X).eval ((Real.log R : ℂ) - Complex.log q) with hterm
  have hT : ∀ J : ℕ, slopeTruncAt P J R q (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w))
      = ∑ j ∈ Finset.range J, term j := fun J =>
    tail_truncation_eq F (fun _ => rfl) J R q X
  -- the sum over a block `[a, b)` of terms
  have key : ∀ a b : ℕ, 1 ≤ a → a ≤ b → (b : ℝ) ≤ R / (2 * G₀) →
      ‖∑ j ∈ Finset.Ico a b, term j‖ ≤ G₀ * ((a : ℝ) + 1) * (1 / 2 : ℝ) ^ a := by
    intro a b ha hab hb
    have hb' : (b : ℝ) * (2 * G₀) ≤ R := by
      rw [le_div_iff₀ (by linarith)] at hb
      linarith
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hcM : F.constant * (b : ℝ) ≤ R / 2 := by
      have h1 : F.constant * (b : ℝ) ≤ G₀ * (b : ℝ) := mul_le_mul_of_nonneg_right hcG hb0
      linarith
    calc ‖∑ j ∈ Finset.Ico a b, term j‖ ≤ ∑ j ∈ Finset.Ico a b, ‖term j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Ico a b, 10 * F.constant ^ 2 * ((j : ℝ) * (1 / 2 : ℝ) ^ j) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_Ico] at hj
          exact tail_term_le F hR (by omega) (by exact_mod_cast hj.2.le) hcM hprof hpar hv
      _ = 10 * F.constant ^ 2 * ∑ j ∈ Finset.Ico a b, (j : ℝ) * (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]
      _ ≤ 10 * F.constant ^ 2 * (2 * ((a : ℝ) + 1) * (1 / 2 : ℝ) ^ a) :=
          mul_le_mul_of_nonneg_left (tail_sum_Ico_le a b) (by positivity)
      _ = (20 * F.constant ^ 2) * (((a : ℝ) + 1) * (1 / 2 : ℝ) ^ a) := by ring
      _ ≤ G₀ * (((a : ℝ) + 1) * (1 / 2 : ℝ) ^ a) :=
          mul_le_mul_of_nonneg_right h20 (by positivity)
      _ = G₀ * ((a : ℝ) + 1) * (1 / 2 : ℝ) ^ a := by ring
  rcases le_total J₁ J₂ with hJ | hJ
  · rw [hT J₁, hT J₂]
    have hsplit : (∑ j ∈ Finset.range J₁, term j) - (∑ j ∈ Finset.range J₂, term j) =
        -(∑ j ∈ Finset.Ico J₁ J₂, term j) := by
      rw [← Finset.sum_range_add_sum_Ico _ hJ]; ring
    rw [hsplit, norm_neg, min_eq_left hJ]
    exact key J₁ J₂ hJ₁ hJ hJ₂R
  · rw [hT J₁, hT J₂, norm_sub_rev]
    have hsplit : (∑ j ∈ Finset.range J₂, term j) - (∑ j ∈ Finset.range J₁, term j) =
        -(∑ j ∈ Finset.Ico J₂ J₁, term j) := by
      rw [← Finset.sum_range_add_sum_Ico _ hJ]; ring
    rw [hsplit, norm_neg, min_eq_right hJ]
    exact key J₂ J₁ hJ₂ hJ hJ₁R

end Hilbert16.AdditiveA
