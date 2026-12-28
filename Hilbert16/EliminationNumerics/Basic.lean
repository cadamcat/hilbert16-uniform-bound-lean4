import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-!
# Powers beat logarithmic losses

A positive power of a width tending to zero absorbs every fixed power of the
logarithmic loss `1 + |log r|`.
-/

noncomputable section

namespace Hilbert16.EliminationNumerics

open Set Filter Real
open scoped Topology

/-- `(1 + |log x|)^N * x^P` tends to zero as `x` tends to zero from the right,
for every positive integer power `P`. -/
theorem tendsto_logLoss_mul_pow_nhdsGT (N P : ℕ) (hP : 1 ≤ P) :
    Tendsto (fun x : ℝ => (1 + |Real.log x|) ^ N * x ^ P) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => |Real.log x| ^ (N : ℝ) / x ^ (-1 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (N : ℝ) (by norm_num)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => |Real.log x| ^ N * x) (𝓝[>] 0) (𝓝 0) := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    rw [Real.rpow_natCast, Real.rpow_neg_one, div_inv_eq_mul]
  have h3 : Tendsto (fun x : ℝ => 2 ^ N * (|Real.log x| ^ N * x)) (𝓝[>] 0) (𝓝 0) := by
    simpa using h2.const_mul (2 ^ N)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    positivity
  · have hsmall : Ioo (0 : ℝ) (Real.exp (-1)) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (Real.exp_pos _)
    filter_upwards [hsmall] with x hx
    obtain ⟨hx0, hx1⟩ := hx
    have hxle1 : x ≤ 1 := le_trans hx1.le (by
      rw [Real.exp_le_one_iff]; norm_num)
    have hlog : Real.log x < -1 := by
      rw [Real.log_lt_iff_lt_exp hx0]; exact hx1
    have habs : 1 ≤ |Real.log x| := by
      rw [abs_of_neg (by linarith)]; linarith
    have hbase : 1 + |Real.log x| ≤ 2 * |Real.log x| := by linarith
    have hpow : x ^ P ≤ x := by
      calc x ^ P ≤ x ^ 1 := pow_le_pow_of_le_one hx0.le hxle1 hP
        _ = x := pow_one x
    calc (1 + |Real.log x|) ^ N * x ^ P ≤ (2 * |Real.log x|) ^ N * x := by
          gcongr
      _ = 2 ^ N * (|Real.log x| ^ N * x) := by rw [mul_pow]; ring

/-- Sequence form: a positive width tending to zero absorbs a fixed
logarithmic loss after multiplication by a positive power. -/
theorem tendsto_logLoss_mul_pow {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hpos : ∀ q, 0 < r q) (N P : ℕ) (hP : 1 ≤ P) :
    Tendsto (fun q => (1 + |Real.log (r q)|) ^ N * r q ^ P) atTop (𝓝 0) := by
  have hr' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hr, Eventually.of_forall hpos⟩
  exact (tendsto_logLoss_mul_pow_nhdsGT N P hP).comp hr'

/-- Eventual smallness of a constant multiple of a logarithmic loss times a
positive power. -/
theorem eventually_logLoss_mul_pow_le {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hpos : ∀ q, 0 < r q) (N P : ℕ) (hP : 1 ≤ P) (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ q in atTop, C * ((1 + |Real.log (r q)|) ^ N * r q ^ P) ≤ ε := by
  have h := (tendsto_logLoss_mul_pow hr hpos N P hP).const_mul C
  rw [mul_zero] at h
  exact (h.eventually (gt_mem_nhds hε)).mono fun q hq => hq.le

end Hilbert16.EliminationNumerics
