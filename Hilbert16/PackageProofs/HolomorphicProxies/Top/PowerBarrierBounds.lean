import Hilbert16.PackageProofs.HolomorphicProxies.Top.SubtractiveBarrier
/-!
# Bounds for the full power barrier

Source: 03-separation.tex:379–433; 02-flags.tex:581–597,636–697.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter Asymptotics
open scoped Topology BigOperators

/-- Every real power at least two has the same quadratic inverse bound
on the positive half-plane, without an upper bound on the power. -/
theorem norm_inverseLogPower_le_inverse_re_sq {K : ℝ} {L : ℂ}
    (hK : 2 ≤ K) (hL : 1 ≤ L.re) :
    ‖inverseLogPower K L‖ ≤ 1 / L.re ^ 2 := by
  have hLpos : 0 < L.re := zero_lt_one.trans_le hL
  have hnorm : L.re ≤ ‖L‖ := Complex.re_le_norm L
  have hlog : 0 ≤ Real.log ‖L‖ := Real.log_nonneg (hL.trans hnorm)
  have hlogRe : Real.log L.re ≤ Real.log ‖L‖ := Real.log_le_log hLpos hnorm
  have hpower : 2 * Real.log L.re ≤ K * Real.log ‖L‖ := by nlinarith
  rw [inverseLogPower, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Complex.log_re]
  calc
    _ ≤ Real.exp (-(2 * Real.log L.re)) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / L.re ^ 2 := by
      have hlogpow : Real.log (L.re ^ 2) = 2 * Real.log L.re := by
        rw [Real.log_pow]
        norm_num
      rw [← hlogpow, Real.exp_neg, Real.exp_log (pow_pos hLpos _), one_div]

/-- Small later real parts suffice for positivity of the full barrier;
no bound on their imaginary parts is needed in this step. -/
theorem barrier_re_ge_half_of_small_real_later_scales {m : ℕ} (p : Fin m)
    (raw scale : Fin m → ℂ) (L : ℂ) {W K B : ℝ}
    (hW : 0 ≤ W) (hWB : 1 + W * m ≤ B) (hcurrent : 8 * B ≤ (raw p).re)
    (hlater : ∀ r, p < r → (raw r).re ≤ (raw p).re / (8 * B))
    (hscale : ∀ r, p ≤ r → ‖scale r - raw r‖ ≤ 1)
    (hquotient : ‖scale p / Complex.exp ((K : ℂ) * Complex.log L)‖ ≤ (raw p).re / 8) :
    (raw p).re / 2 ≤
      (scale p - (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r -
        scale p / Complex.exp ((K : ℂ) * Complex.log L)).re := by
  let P := (raw p).re
  have hWm : 0 ≤ W * (m : ℝ) := mul_nonneg hW (Nat.cast_nonneg _)
  have hB : 0 < B := by linarith
  have hP : 0 ≤ P := by dsimp only [P]; linarith
  have hcurrentReal := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hscale p le_rfl))).1
  simp only [Complex.sub_re] at hcurrentReal
  have hsum : (∑ r ∈ Finset.univ.filter (p < ·), scale r).re ≤
      (m : ℝ) * (P / (8 * B) + 1) := by
    change Complex.reCLM (∑ r ∈ Finset.univ.filter (p < ·), scale r) ≤ _
    rw [map_sum]
    calc
      _ ≤ ∑ _r ∈ Finset.univ.filter (p < ·), (P / (8 * B) + 1) := by
        apply Finset.sum_le_sum
        intro r hr
        have hpr := (Finset.mem_filter.mp hr).2
        have hreal := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hscale r hpr.le))).2
        simp only [Complex.sub_re] at hreal
        change (scale r).re ≤ _
        linarith [hlater r hpr]
      _ ≤ ∑ _r : Fin m, (P / (8 * B) + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := by simp; ring
  have hweighted : ((W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r).re ≤ P / 8 + W * m := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    calc
      _ ≤ W * ((m : ℝ) * (P / (8 * B) + 1)) := mul_le_mul_of_nonneg_left hsum hW
      _ = (W * m) * (P / (8 * B)) + W * m := by ring
      _ ≤ B * (P / (8 * B)) + W * m := add_le_add
        (mul_le_mul_of_nonneg_right (by linarith : W * (m : ℝ) ≤ B) (by positivity)) le_rfl
      _ = P / 8 + W * m := by field_simp [ne_of_gt hB]
  have hquotientReal := (Complex.re_le_norm _).trans hquotient
  simp only [Complex.sub_re]
  dsimp only [P] at hcurrentReal hweighted
  linarith

/-- A retained cosine floor and quadratic speed control make the full
power quotient small relative to the unperturbed current real scale. -/
theorem norm_power_quotient_le_eighth_of_cosine {rawLog scale L : ℂ} {f c rate K : ℝ}
    (hf : 4 ≤ f) (_hc : 0 < c) (hrate : 0 ≤ rate) (hK : 2 ≤ K)
    (hraw : f - 1 ≤ rawLog.re)
    (hcos : c / (1 + rate) ≤ Real.cos rawLog.im)
    (hquadratic : 16 * (1 + rate) ≤ c * (f - 2) ^ 2)
    (hscale : ‖scale - Complex.exp rawLog‖ ≤ 1) (hlog : ‖L - rawLog‖ ≤ 1) :
    ‖scale / Complex.exp ((K : ℂ) * Complex.log L)‖ ≤ (Complex.exp rawLog).re / 8 := by
  have hf2 : 0 < f - 2 := by linarith
  have hlogReal := (abs_le.mp ((Complex.abs_re_le_norm _).trans hlog)).1
  simp only [Complex.sub_re] at hlogReal
  have hL : f - 2 ≤ L.re := by linarith
  have hLone : 1 ≤ L.re := by linarith
  have hrawNorm : 1 ≤ ‖Complex.exp rawLog‖ := by
    rw [Complex.norm_exp]
    exact Real.one_le_exp (by linarith)
  have hscaleNorm : ‖scale‖ ≤ 2 * ‖Complex.exp rawLog‖ := by
    have htriangle := norm_add_le (scale - Complex.exp rawLog) (Complex.exp rawLog)
    rw [sub_add_cancel] at htriangle
    linarith
  have hinverse : (Complex.exp ((K : ℂ) * Complex.log L))⁻¹ = inverseLogPower K L := by
    simp only [inverseLogPower, neg_mul, Complex.exp_neg]
  have hden : ‖inverseLogPower K L‖ ≤ 1 / (f - 2) ^ 2 := by
    apply (norm_inverseLogPower_le_inverse_re_sq hK hLone).trans
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hf2)
      (sq_le_sq₀ hf2.le (by linarith) |>.mpr hL)
  have hcurrent : ‖Complex.exp rawLog‖ * (c / (1 + rate)) ≤ (Complex.exp rawLog).re := by
    rw [Complex.norm_exp, Complex.exp_re]
    exact mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
  calc
    _ = ‖scale‖ * ‖inverseLogPower K L‖ := by rw [div_eq_mul_inv, hinverse, norm_mul]
    _ ≤ (2 * ‖Complex.exp rawLog‖) * (1 / (f - 2) ^ 2) :=
      mul_le_mul hscaleNorm hden (norm_nonneg _) (by positivity)
    _ = ‖Complex.exp rawLog‖ * (2 / (f - 2) ^ 2) := by ring
    _ ≤ ‖Complex.exp rawLog‖ * ((c / (1 + rate)) / 8) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [div_div]
      exact (div_le_div_iff₀ (sq_pos_of_pos hf2)
        (mul_pos (show 0 < 1 + rate by linarith) (by norm_num))).mpr (by nlinarith)
    _ = (‖Complex.exp rawLog‖ * (c / (1 + rate))) / 8 := by ring
    _ ≤ (Complex.exp rawLog).re / 8 := div_le_div_of_nonneg_right hcurrent (by norm_num)



end Hilbert16.PackageProofs.HolomorphicProxies
