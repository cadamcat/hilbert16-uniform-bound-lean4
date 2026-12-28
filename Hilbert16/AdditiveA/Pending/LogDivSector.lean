import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-! # The logarithm of a quotient in a half-plane sector -/

noncomputable section

namespace Hilbert16.AdditiveA

open scoped Real ComplexConjugate

/- Proof sketch. `q ≠ 0`, `w ≠ 0`. Argument bounds (upper case; the lower one is reflected):
`0 < q.re` gives `|arg q| < π/2` (`Complex.abs_arg_lt_pi_div_two_iff`) and `arg q ≠ π`;
`-q.re < q.im` gives `arg q > -π/4`. If `0 < w.re`, `|arg w| < π/2`. Otherwise `0 < w.im` and
`-w.re ≤ w.im` give `0 < arg w ≤ 3π/4` (`Complex.arg_pos_iff`/`arg_nonneg_iff`, and via
`Complex.arg_of_im_pos` or comparison with `arg (-1 + I)`). Hence
`arg w + arg q⁻¹ = arg w - arg q ∈ Ioc (-π) π` (`Complex.arg_inv`). Then
`log (w / q) = log (w * q⁻¹) = log w + log q⁻¹` (`Complex.log_mul`) `= log w - log q`
(`Complex.log_inv`). Lower case: `w.im < 0`, `w.re ≥ w.im` give `-3π/4 ≤ arg w < 0`, and
`q.im < q.re` gives `arg q < π/4`. -/
/-- When the inner clock lies in the right half-plane above the diagonal of its
determination and the endpoint value lies in the right half-plane or in the
open half-plane of the determination above the other diagonal, the logarithm
of the ratio is the difference of logarithms. -/

private def quarterTurn : ℂ :=
  (Real.cos (π / 4) : ℂ) + Real.sin (π / 4) * Complex.I

private def minusQuarterTurn : ℂ :=
  (Real.cos (-(π / 4)) : ℂ) + Real.sin (-(π / 4)) * Complex.I

private lemma quarterTurn_arg : quarterTurn.arg = π / 4 := by
  have hθ : π / 4 ∈ Set.Ioc (-π) π := by
    constructor <;> linarith [Real.pi_pos]
  simpa only [quarterTurn, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using
    Complex.arg_cos_add_sin_mul_I hθ

private lemma minusQuarterTurn_arg : minusQuarterTurn.arg = -(π / 4) := by
  have hθ : -(π / 4) ∈ Set.Ioc (-π) π := by
    constructor <;> linarith [Real.pi_pos]
  simpa only [minusQuarterTurn, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using
    Complex.arg_cos_add_sin_mul_I hθ

private lemma quarterTurn_ne_zero : quarterTurn ≠ 0 := by
  intro h
  have hz : quarterTurn.arg = 0 := by simp [h]
  rw [quarterTurn_arg] at hz
  exact (ne_of_gt (by positivity : (0 : ℝ) < π / 4)) hz

private lemma minusQuarterTurn_ne_zero : minusQuarterTurn ≠ 0 := by
  intro h
  have hz : minusQuarterTurn.arg = 0 := by simp [h]
  rw [minusQuarterTurn_arg] at hz
  exact (ne_of_lt (by linarith [Real.pi_pos] : (-(π / 4) : ℝ) < 0)) hz

private lemma quarterTurn_re : quarterTurn.re = Real.sin (π / 4) := by
  simp [quarterTurn, Real.cos_pi_div_four]

private lemma quarterTurn_im : quarterTurn.im = Real.sin (π / 4) := by
  simp [quarterTurn]

private lemma minusQuarterTurn_re : minusQuarterTurn.re = Real.sin (π / 4) := by
  simp [minusQuarterTurn, Real.cos_neg, Real.cos_pi_div_four]

private lemma minusQuarterTurn_im : minusQuarterTurn.im = -Real.sin (π / 4) := by
  simp [minusQuarterTurn, Real.sin_neg]

private lemma arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < z.arg := by
  have hnonneg : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hz.le
  by_contra hnot
  have hzero : z.arg = 0 := le_antisymm (not_lt.mp hnot) hnonneg
  have himzero := (Complex.arg_eq_zero_iff.mp hzero).2
  linarith

private lemma neg_pi_div_four_lt_arg_of_re_pos_of_neg_re_lt_im {z : ℂ}
    (hz : 0 < z.re) (hdiag : -z.re < z.im) : -(π / 4) < z.arg := by
  have harg : |z.arg| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hz0 : z ≠ 0 := by
    intro h
    have : z.re = 0 := congrArg Complex.re h
    linarith
  have hsum : z.arg + quarterTurn.arg ∈ Set.Ioc (-π) π := by
    rw [quarterTurn_arg]
    constructor <;> have := abs_lt.mp harg <;> linarith [Real.pi_pos]
  have hargmul : (z * quarterTurn).arg = z.arg + π / 4 := by
    have h := Complex.arg_mul hz0 quarterTurn_ne_zero hsum
    rw [quarterTurn_arg] at h
    exact h
  have hprod : 0 < (z * quarterTurn).im := by
    calc
      0 < Real.sin (π / 4) * (z.re + z.im) :=
        mul_pos (by rw [Real.sin_pi_div_four]; positivity) (by linarith)
      _ = (z * quarterTurn).im := by
        rw [Complex.mul_im, quarterTurn_im, quarterTurn_re]
        ring
  have hprodarg : 0 < (z * quarterTurn).arg := arg_pos_of_im_pos hprod
  rw [hargmul] at hprodarg
  linarith

private lemma arg_lt_pi_div_four_of_re_pos_of_im_lt_re {z : ℂ}
    (hz : 0 < z.re) (hdiag : z.im < z.re) : z.arg < π / 4 := by
  have harg : |z.arg| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hz0 : z ≠ 0 := by
    intro h
    have : z.re = 0 := congrArg Complex.re h
    linarith
  have hsum : z.arg + minusQuarterTurn.arg ∈ Set.Ioc (-π) π := by
    rw [minusQuarterTurn_arg]
    constructor <;> have := abs_lt.mp harg <;> linarith [Real.pi_pos]
  have hargmul : (z * minusQuarterTurn).arg = z.arg - π / 4 := by
    have h := Complex.arg_mul hz0 minusQuarterTurn_ne_zero hsum
    rw [minusQuarterTurn_arg] at h
    simpa [sub_eq_add_neg] using h
  have hprod : (z * minusQuarterTurn).im < 0 := by
    rw [Complex.mul_im, minusQuarterTurn_im, minusQuarterTurn_re]
    have hs : 0 < Real.sin (π / 4) := by rw [Real.sin_pi_div_four]; positivity
    nlinarith
  have hprodarg : (z * minusQuarterTurn).arg < 0 :=
    Complex.arg_neg_iff.mpr hprod
  rw [hargmul] at hprodarg
  linarith

private lemma arg_le_three_pi_div_four_of_im_pos_of_neg_re_le_im {z : ℂ}
    (him : 0 < z.im) (hdiag : -z.re ≤ z.im) : z.arg ≤ 3 * π / 4 := by
  have hz0 : z ≠ 0 := by
    intro h
    have : z.im = 0 := congrArg Complex.im h
    linarith
  have hargpos : 0 < z.arg := arg_pos_of_im_pos him
  have harglt : z.arg < π := Complex.arg_lt_pi_iff.mpr (Or.inr (ne_of_gt him))
  have hsum : z.arg + minusQuarterTurn.arg ∈ Set.Ioc (-π) π := by
    rw [minusQuarterTurn_arg]
    constructor <;> linarith [Real.pi_pos]
  have hargmul : (z * minusQuarterTurn).arg = z.arg - π / 4 := by
    have h := Complex.arg_mul hz0 minusQuarterTurn_ne_zero hsum
    rw [minusQuarterTurn_arg] at h
    simpa [sub_eq_add_neg] using h
  have hprod : 0 ≤ (z * minusQuarterTurn).re := by
    rw [Complex.mul_re, minusQuarterTurn_re, minusQuarterTurn_im]
    have hs : 0 < Real.sin (π / 4) := by rw [Real.sin_pi_div_four]; positivity
    nlinarith
  have hprodarg : (z * minusQuarterTurn).arg ≤ π / 2 :=
    Complex.arg_le_pi_div_two_iff.mpr (Or.inl hprod)
  rw [hargmul] at hprodarg
  linarith

private lemma neg_three_pi_div_four_le_arg_of_im_neg_of_im_le_re {z : ℂ}
    (him : z.im < 0) (hdiag : z.im ≤ z.re) : -(3 * π / 4) ≤ z.arg := by
  have hz0 : z ≠ 0 := by
    intro h
    have : z.im = 0 := congrArg Complex.im h
    linarith
  have harggt : -π < z.arg := Complex.neg_pi_lt_arg z
  have hargneg : z.arg < 0 := Complex.arg_neg_iff.mpr him
  have hsum : z.arg + quarterTurn.arg ∈ Set.Ioc (-π) π := by
    rw [quarterTurn_arg]
    constructor <;> linarith [Real.pi_pos]
  have hargmul : (z * quarterTurn).arg = z.arg + π / 4 := by
    have h := Complex.arg_mul hz0 quarterTurn_ne_zero hsum
    rw [quarterTurn_arg] at h
    exact h
  have hprod : 0 ≤ (z * quarterTurn).re := by
    rw [Complex.mul_re, quarterTurn_re, quarterTurn_im]
    have hs : 0 < Real.sin (π / 4) := by rw [Real.sin_pi_div_four]; positivity
    nlinarith
  have hprodarg : -(π / 2) ≤ (z * quarterTurn).arg :=
    Complex.neg_pi_div_two_le_arg_iff.mpr (Or.inl hprod)
  rw [hargmul] at hprodarg
  linarith

theorem log_div_eq_sub_of_sector {upper : Bool} {q w : ℂ} (hq : 0 < q.re)
    (hqσ : -q.re < (if upper then q.im else -q.im))
    (hw : 0 < w.re ∨ (0 < (if upper then w.im else -w.im) ∧
      -w.re ≤ (if upper then w.im else -w.im))) :
    Complex.log (w / q) = Complex.log w - Complex.log q := by
  have hq0 : q ≠ 0 := by
    intro h
    have : q.re = 0 := congrArg Complex.re h
    linarith
  have hqarg_abs : |q.arg| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hq)
  have hqarg_lo : -(π / 2) < q.arg := (abs_lt.mp hqarg_abs).1
  have hqarg_hi : q.arg < π / 2 := (abs_lt.mp hqarg_abs).2
  have hqarg_ne_pi : q.arg ≠ π := by
    intro h
    rw [h] at hqarg_hi
    linarith [Real.pi_pos]
  have hinvarg : (q⁻¹).arg = -q.arg := by
    rw [Complex.arg_inv, ite_eq_right hqarg_ne_pi]
  have hw0 : w ≠ 0 := by
    intro h
    rcases hw with hwr | ⟨hwi, _⟩
    · have : w.re = 0 := congrArg Complex.re h
      linarith
    · have : w.im = 0 := congrArg Complex.im h
      cases upper <;> simp_all
  have hangle : w.arg + (q⁻¹).arg ∈ Set.Ioc (-π) π := by
    cases upper with
    | false =>
        have hqσ' : q.im < q.re := by simpa using hqσ
        rcases hw with hwr | ⟨hwi, hwdiag⟩
        · have hwarg : |w.arg| < π / 2 :=
            Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hwr)
          rw [hinvarg]
          constructor <;> linarith [abs_lt.mp hwarg, hqarg_lo, hqarg_hi, Real.pi_pos,
            arg_lt_pi_div_four_of_re_pos_of_im_lt_re hq hqσ']
        · have hwi' : w.im < 0 := by simpa using hwi
          have hwdiag' : w.im ≤ w.re := by simpa using hwdiag
          have hwarglo : -(3 * π / 4) ≤ w.arg :=
            neg_three_pi_div_four_le_arg_of_im_neg_of_im_le_re hwi' hwdiag'
          have hwarghi : w.arg < 0 := Complex.arg_neg_iff.mpr hwi'
          rw [hinvarg]
          constructor <;> linarith [hwarglo, hwarghi, hqarg_lo, hqarg_hi, Real.pi_pos,
            arg_lt_pi_div_four_of_re_pos_of_im_lt_re hq hqσ']
    | true =>
        have hqσ' : -q.re < q.im := by simpa using hqσ
        rcases hw with hwr | ⟨hwi, hwdiag⟩
        · have hwarg : |w.arg| < π / 2 :=
            Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hwr)
          rw [hinvarg]
          constructor <;> linarith [abs_lt.mp hwarg, hqarg_lo, hqarg_hi, Real.pi_pos,
            neg_pi_div_four_lt_arg_of_re_pos_of_neg_re_lt_im hq hqσ']
        · have hwi' : 0 < w.im := by simpa using hwi
          have hwdiag' : -w.re ≤ w.im := by simpa using hwdiag
          have harglo : 0 < w.arg := arg_pos_of_im_pos hwi'
          have harghi : w.arg ≤ 3 * π / 4 :=
            arg_le_three_pi_div_four_of_im_pos_of_neg_re_le_im hwi' hwdiag'
          rw [hinvarg]
          constructor <;> linarith [harglo, harghi, hqarg_lo, hqarg_hi, Real.pi_pos,
            neg_pi_div_four_lt_arg_of_re_pos_of_neg_re_lt_im hq hqσ']
  rw [div_eq_mul_inv, Complex.log_mul hw0 (inv_ne_zero hq0) hangle,
    Complex.log_inv q hqarg_ne_pi]
  ring

end Hilbert16.AdditiveA
