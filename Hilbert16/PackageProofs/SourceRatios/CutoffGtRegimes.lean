import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffEnvelope
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
/-!
# Scalar cutoff regimes and Taylor guards

Source: 03-separation.tex:640–700.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

/-- If `e^f (1+f)^{2P+2} ≥ c t²`, an exponential with a polynomial loss in
`f` beats every fixed multiple of `t (1 + log t)^M` plus an affine function
of `f`, once `t` is large. -/
theorem exists_large_regime_scalar (a d c K1 K2 K3 : ℝ) (N M P : ℕ)
    (ha : 0 < a) (hd : 0 < d) (hc : 0 < c) (hK1 : 0 ≤ K1) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t f : ℝ, T ≤ t → 0 ≤ f →
      c * t ^ 2 ≤ Real.exp f * (1 + f) ^ (2 * P + 2) →
      K1 * t * (1 + Real.log t) ^ M + K2 * f + K3 ≤ a * Real.exp f / (d * (1 + f) ^ N) := by
  set Lc := |Real.log c| with hLc
  set Kt : ℝ := (P + 3 + Lc) ^ M / Real.sqrt c with hKt
  have hsqrt : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hKt0 : 0 ≤ Kt := by positivity
  -- the polynomial-exponential comparison in `f`
  obtain ⟨T1, hT11, hT1⟩ := exists_exp_div_pow_ge_affine (a / 2) (d * 2 * (K1 * Kt + 1) * 2 ^ (N + P + 1 + M))
    0 1 (N + P + 1 + M) (by linarith) (by positivity)
  obtain ⟨T2, hT21, hT2⟩ := exists_exp_div_pow_ge_affine (a / 2) d K2 K3 N (by linarith) hd
  set Tf : ℝ := max (2 * T1) T2 with hTf
  have hTf1 : 1 ≤ Tf := hT21.trans (le_max_right _ _)
  set Θ : ℝ := Real.exp (Tf / 2) * (1 + Tf) ^ (P + 1) / Real.sqrt c with hΘ
  have hΘ0' : 0 ≤ Θ := by positivity
  refine ⟨Θ + 1, by linarith, ?_⟩
  intro t f ht hf hcond
  have hΘ0 : 0 ≤ Θ := by positivity
  have ht1 : 1 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  -- `t ≤ e^{f/2} (1+f)^{P+1} / √c`
  have hbound : t ≤ Real.exp (f / 2) * (1 + f) ^ (P + 1) / Real.sqrt c := by
    have hsq : t ^ 2 ≤ (Real.exp (f / 2) * (1 + f) ^ (P + 1) / Real.sqrt c) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hc.le, ← Real.exp_nat_mul, ← pow_mul]
      rw [le_div_iff₀ hc]
      have : (2 : ℕ) * (f / 2) = f := by push_cast; ring
      rw [this]
      have : (P + 1) * 2 = 2 * P + 2 := by ring
      rw [this]
      linarith
    have hpos : 0 ≤ Real.exp (f / 2) * (1 + f) ^ (P + 1) / Real.sqrt c := by positivity
    exact (pow_le_pow_iff_left₀ htpos.le hpos (by norm_num)).mp hsq
  -- hence `f` is large
  have hfT : Tf ≤ f := by
    by_contra hlt
    push_neg at hlt
    have hmono : Real.exp (f / 2) * (1 + f) ^ (P + 1) / Real.sqrt c ≤ Θ := by
      apply div_le_div_of_nonneg_right _ hsqrt.le
      apply mul_le_mul (Real.exp_le_exp.mpr (by linarith))
        (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity) (by positivity)
    linarith
  -- the logarithm of `t`
  have hlogt : 1 + Real.log t ≤ (P + 3 + Lc) * (1 + f) := by
    have h1 : Real.log t ≤ Real.log (Real.exp (f / 2) * (1 + f) ^ (P + 1) / Real.sqrt c) :=
      Real.log_le_log htpos hbound
    rw [Real.log_div (by positivity) hsqrt.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow, Real.log_sqrt hc.le] at h1
    have h2 : Real.log (1 + f) ≤ f := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + f by linarith); linarith
    have h3 : -(Real.log c / 2) ≤ Lc := by
      rw [hLc]; have := neg_abs_le (Real.log c); linarith [abs_nonneg (Real.log c)]
    have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg P
    push_cast at h1
    nlinarith [abs_nonneg (Real.log c)]
  have hlog0 : 0 ≤ 1 + Real.log t := by have := Real.log_nonneg ht1; linarith
  have hpowlog : (1 + Real.log t) ^ M ≤ ((P + 3 + Lc) * (1 + f)) ^ M :=
    pow_le_pow_left₀ hlog0 hlogt M
  have htlog : t * (1 + Real.log t) ^ M ≤
      Kt * Real.exp (f / 2) * (1 + f) ^ (P + 1 + M) := by
    calc t * (1 + Real.log t) ^ M ≤ Real.exp (f / 2) * (1 + f) ^ (P + 1) / Real.sqrt c *
          ((P + 3 + Lc) * (1 + f)) ^ M :=
          mul_le_mul hbound hpowlog (by positivity) (by positivity)
      _ = Kt * Real.exp (f / 2) * (1 + f) ^ (P + 1 + M) := by
          rw [hKt, mul_pow, pow_add]; field_simp; ring
  -- compare `K1 Kt e^{f/2} (1+f)^{P+1+M}` with half of the target
  have hhalf1 : K1 * (Kt * Real.exp (f / 2) * (1 + f) ^ (P + 1 + M)) ≤
      a / 2 * Real.exp f / (d * (1 + f) ^ N) := by
    have h := hT1 (f / 2) (by
      have : 2 * T1 ≤ Tf := le_max_left _ _
      linarith)
    simp only [zero_mul, zero_add] at h
    rw [le_div_iff₀ (by positivity), one_mul] at h
    have hf2 : 1 + f ≤ 2 * (1 + f / 2) := by linarith
    have hpow : (1 + f) ^ (N + P + 1 + M) ≤ 2 ^ (N + P + 1 + M) * (1 + f / 2) ^ (N + P + 1 + M) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hf2 _
    rw [le_div_iff₀ (by positivity)]
    have hexp : Real.exp f = Real.exp (f / 2) * Real.exp (f / 2) := by
      rw [← Real.exp_add]; ring_nf
    have heq : K1 * (Kt * Real.exp (f / 2) * (1 + f) ^ (P + 1 + M)) * (d * (1 + f) ^ N) =
        Real.exp (f / 2) * (K1 * Kt * d * (1 + f) ^ (N + P + 1 + M)) := by
      rw [show N + P + 1 + M = (P + 1 + M) + N by ring, pow_add]; ring
    rw [heq, hexp]
    have hE := Real.exp_pos (f / 2)
    have h3 : K1 * Kt * d * (1 + f) ^ (N + P + 1 + M) ≤ a / 2 * Real.exp (f / 2) := by
      have h4 : K1 * Kt * d * (1 + f) ^ (N + P + 1 + M) ≤
          d * 2 * (K1 * Kt + 1) * 2 ^ (N + P + 1 + M) * (1 + f / 2) ^ (N + P + 1 + M) := by
        have hKK : K1 * Kt ≤ 2 * (K1 * Kt + 1) := by nlinarith [mul_nonneg hK1 hKt0]
        calc K1 * Kt * d * (1 + f) ^ (N + P + 1 + M) ≤
            2 * (K1 * Kt + 1) * d * (2 ^ (N + P + 1 + M) * (1 + f / 2) ^ (N + P + 1 + M)) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right hKK hd.le) hpow (by positivity)
                (by positivity)
          _ = _ := by ring
      linarith
    nlinarith
  have hhalf2 := hT2 f (hfT.trans' (le_max_right _ _))
  have hsplit : a / 2 * Real.exp f / (d * (1 + f) ^ N) + a / 2 * Real.exp f / (d * (1 + f) ^ N) =
      a * Real.exp f / (d * (1 + f) ^ N) := by ring
  have hK1t := mul_le_mul_of_nonneg_left htlog hK1
  nlinarith

/-- In the small regime the height guard of the leading child holds. -/
theorem small_regime_height_guard {t f C0 Λσ v cS : ℝ} {N : ℕ} (hC0 : 0 < C0) (ht : 0 < t)
    (hf : 0 ≤ f) (hΛσ : 0 < Λσ) (hΛσle : Λσ ≤ C0 * (1 + f) ^ N) (hv : |v| ≤ C0 ^ 2 / t)
    (hY : Real.exp f * (1 + f) ^ (2 * N) ≤ cS * t ^ 2) (hcS : cS ≤ 1 / (32 * C0 ^ 3) ^ 2) :
    |v| ≤ 1 / (32 * Λσ) := by
  have hexp1 : 1 ≤ Real.exp f := Real.one_le_exp hf
  have hpow0 : 0 ≤ (1 + f) ^ N := by positivity
  have hsqN : (1 + f) ^ (2 * N) = ((1 + f) ^ N) ^ 2 := by rw [← pow_mul]; try ring_nf
  have h1 : ((1 + f) ^ N) ^ 2 ≤ cS * t ^ 2 := by
    have : ((1 + f) ^ N) ^ 2 ≤ Real.exp f * (1 + f) ^ (2 * N) := by
      rw [hsqN]; nlinarith [sq_nonneg ((1 + f) ^ N)]
    linarith
  have h2 : cS * t ^ 2 ≤ (t / (32 * C0 ^ 3)) ^ 2 := by
    rw [div_pow]
    have := mul_le_mul_of_nonneg_right hcS (sq_nonneg t)
    calc cS * t ^ 2 ≤ 1 / (32 * C0 ^ 3) ^ 2 * t ^ 2 := this
      _ = t ^ 2 / (32 * C0 ^ 3) ^ 2 := by ring
  have hpoly : (1 + f) ^ N ≤ t / (32 * C0 ^ 3) :=
    (pow_le_pow_iff_left₀ hpow0 (by positivity) (by norm_num)).mp (h1.trans h2)
  have hΛσle' : Λσ ≤ t / (32 * C0 ^ 2) := by
    calc Λσ ≤ C0 * (1 + f) ^ N := hΛσle
      _ ≤ C0 * (t / (32 * C0 ^ 3)) := mul_le_mul_of_nonneg_left hpoly hC0.le
      _ = t / (32 * C0 ^ 2) := by field_simp; try ring
  calc |v| ≤ C0 ^ 2 / t := hv
    _ = 1 / (32 * (t / (32 * C0 ^ 2))) := by field_simp
    _ ≤ 1 / (32 * Λσ) := one_div_le_one_div_of_le (by positivity) (by linarith)

/-- In the small regime the second-order Taylor error is at most one. -/
theorem small_regime_taylor_error {t C0 KT S Y cS v Λr Λσ D : ℝ} (hC0 : 0 < C0) (ht : 0 < t)
    (hKT : 0 ≤ KT) (hS : 0 ≤ S) (hD : 0 ≤ D) (hΛr : 0 ≤ Λr) (hΛσ : 0 ≤ Λσ)
    (hprod : Λr * Λσ ≤ 2 * S * C0 ^ 2 * Y) (hv2 : v ^ 2 ≤ C0 ^ 4 / t ^ 2)
    (hY : Y ≤ cS * t ^ 2) (hcS : cS ≤ 1 / (24 * KT * S * C0 ^ 6 + 1)) (hcS0 : 0 ≤ cS)
    (hbig : 2 * D * C0 ^ 4 ≤ t ^ 2) :
    6 * KT * v ^ 2 * Λr * Λσ + D * v ^ 2 ≤ 1 := by
  have hv0 : 0 ≤ v ^ 2 := sq_nonneg v
  have h1 : 6 * KT * v ^ 2 * Λr * Λσ ≤ 6 * KT * (C0 ^ 4 / t ^ 2) * (2 * S * C0 ^ 2 * (cS * t ^ 2)) := by
    have : 6 * KT * v ^ 2 * Λr * Λσ = 6 * KT * v ^ 2 * (Λr * Λσ) := by ring
    rw [this]
    apply mul_le_mul (mul_le_mul_of_nonneg_left hv2 (by positivity))
      (hprod.trans (mul_le_mul_of_nonneg_left hY (by positivity))) (mul_nonneg hΛr hΛσ)
      (by positivity)
  have h2 : 6 * KT * (C0 ^ 4 / t ^ 2) * (2 * S * C0 ^ 2 * (cS * t ^ 2)) =
      12 * KT * S * C0 ^ 6 * cS := by field_simp; ring
  have h3 : 12 * KT * S * C0 ^ 6 * cS ≤ 1 / 2 := by
    have h5 := mul_le_mul_of_nonneg_left hcS (show 0 ≤ 12 * KT * S * C0 ^ 6 by positivity)
    have h6 : 12 * KT * S * C0 ^ 6 * (1 / (24 * KT * S * C0 ^ 6 + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [show 0 ≤ KT * S * C0 ^ 6 by positivity]
    linarith
  have h4 : D * v ^ 2 ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hv2 hD
    have h7 : D * (C0 ^ 4 / t ^ 2) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  linarith

end Hilbert16.PackageProofs.SourceRatios
