import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!
# Inward integrals of logarithmically weighted powers

For `ℓ(s) = 1 + log (s / q)` and a power decaying fast enough, the integral of
`s^(-a-1) ℓ(s)^S` from `t` to `R` is bounded by a multiple of its integrand
times `s` at the inner endpoint, independently of `R`, `t` and `q`. The same
holds for the boundary value at `R`. This uses `ℓ(s) ≤ ℓ(t) (1 + log (s/t))`
and `1 + log y ≤ 2 √y` for `y ≥ 1`.
-/

noncomputable section

namespace Hilbert16.AdditivePrimitives

open Real

private theorem one_add_log_mul_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    1 + Real.log (x * y) ≤ (1 + Real.log x) * (1 + Real.log y) := by
  have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hx)
  have hy0 : y ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hy)
  rw [Real.log_mul hx0 hy0]
  have hxl : 0 ≤ Real.log x := Real.log_nonneg hx
  have hyl : 0 ≤ Real.log y := Real.log_nonneg hy
  nlinarith [mul_nonneg hxl hyl]

private theorem one_add_log_le_two_sqrt {y : ℝ} (hy : 1 ≤ y) :
    1 + Real.log y ≤ 2 * Real.sqrt y := by
  have hy0 : 0 ≤ y := le_trans (by norm_num) hy
  have hs : 1 ≤ Real.sqrt y := Real.one_le_sqrt.mpr hy
  have hspos : 0 < Real.sqrt y := lt_of_lt_of_le zero_lt_one hs
  have hlog := Real.log_le_sub_one_of_pos hspos
  have hlog' : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [Real.log_sqrt hy0]
    ring
  rw [hlog']
  nlinarith

private theorem one_add_log_ratio_pow_le {q t s : ℝ} {S : ℕ}
    (hq : 0 < q) (hqt : q ≤ t) (hts : t ≤ s) :
    (1 + Real.log (s / q)) ^ S ≤
      (1 + Real.log (t / q)) ^ S * (2 ^ S * (s / t) ^ ((S : ℝ) / 2)) := by
  have ht : 0 < t := lt_of_lt_of_le hq hqt
  have hs : 0 < s := lt_of_lt_of_le ht hts
  have hsq : 1 ≤ s / q := (one_le_div hq).2 (hqt.trans hts)
  have htq : 1 ≤ t / q := (one_le_div hq).2 hqt
  have hst : 1 ≤ s / t := (one_le_div ht).2 hts
  have hmul : s / q = (t / q) * (s / t) := by
    field_simp
  have hlog : 1 + Real.log (s / q) ≤
      (1 + Real.log (t / q)) * (1 + Real.log (s / t)) := by
    rw [hmul]
    exact one_add_log_mul_le htq hst
  have hlog' : 1 + Real.log (s / t) ≤ 2 * Real.sqrt (s / t) :=
    one_add_log_le_two_sqrt hst
  have hbase : 0 ≤ 1 + Real.log (s / q) := by
    have := Real.log_nonneg hsq
    linarith
  have hpow : (1 + Real.log (s / q)) ^ S ≤
      ((1 + Real.log (t / q)) * (1 + Real.log (s / t))) ^ S :=
    pow_le_pow_left₀ hbase hlog S
  have hsqrtpow : (Real.sqrt (s / t)) ^ S = (s / t) ^ ((S : ℝ) / 2) := by
    calc
      (Real.sqrt (s / t)) ^ S = (Real.sqrt (s / t)) ^ (S : ℝ) := by
        rw [Real.rpow_natCast]
      _ = ((s / t) ^ ((1 : ℝ) / 2)) ^ (S : ℝ) := by rw [Real.sqrt_eq_rpow]
      _ = (s / t) ^ (((1 : ℝ) / 2) * (S : ℝ)) := by
        rw [← Real.rpow_mul (le_of_lt (div_pos hs ht))]
      _ = (s / t) ^ ((S : ℝ) / 2) := by congr 1 <;> ring
  calc
    (1 + Real.log (s / q)) ^ S ≤
        ((1 + Real.log (t / q)) * (1 + Real.log (s / t))) ^ S := hpow
    _ = (1 + Real.log (t / q)) ^ S * (1 + Real.log (s / t)) ^ S := mul_pow _ _ _
    _ ≤ (1 + Real.log (t / q)) ^ S * (2 * Real.sqrt (s / t)) ^ S := by
      apply mul_le_mul_of_nonneg_left
      · apply pow_le_pow_left₀
        · have := Real.log_nonneg hst
          linarith
        · exact hlog'
      · have htlog : 0 ≤ 1 + Real.log (t / q) := by
          have := Real.log_nonneg htq
          linarith
        exact pow_nonneg htlog S
    _ = (1 + Real.log (t / q)) ^ S * (2 ^ S * (s / t) ^ ((S : ℝ) / 2)) := by
      rw [mul_pow, hsqrtpow]

/-- Inward integral of a logarithmically weighted decaying power. -/
theorem integral_weighted_tail_le {q t R a : ℝ} {S : ℕ} (hq : 0 < q) (hqt : q ≤ t) (htR : t ≤ R)
    (ha : (S : ℝ) / 2 + 1 ≤ a) :
    ∫ s in t..R, s ^ (-a - 1) * (1 + Real.log (s / q)) ^ S ≤
      2 ^ S * (t ^ (-a) * (1 + Real.log (t / q)) ^ S) := by
  let p : ℝ := (S : ℝ) / 2
  let γ : ℝ := -a + p
  let K : ℝ := 2 ^ S * (1 + Real.log (t / q)) ^ S * t ^ (-p)
  have ht : 0 < t := lt_of_lt_of_le hq hqt
  have hγ : γ ≤ -1 := by
    dsimp [γ, p]
    nlinarith [ha]
  have hγ0 : γ < 0 := lt_of_le_of_lt hγ (by norm_num)
  have hγne : γ ≠ 0 := ne_of_lt hγ0
  have hK : 0 ≤ K := by
    dsimp [K]
    apply mul_nonneg
    · apply mul_nonneg
      · exact pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) S
      · apply pow_nonneg
        have hlogt : 0 ≤ Real.log (t / q) := Real.log_nonneg ((one_le_div hq).2 hqt)
        linarith
    · exact (Real.rpow_pos_of_pos ht (-p)).le
  have hpowcombine {s : ℝ} (hs : 0 < s) :
      s ^ (-a - 1) * (s / t) ^ p = t ^ (-p) * s ^ (γ - 1) := by
    have ht0 : 0 ≤ t := le_of_lt ht
    have hs0 : 0 ≤ s := le_of_lt hs
    have hpdiv : (s / t) ^ p = s ^ p / t ^ p := Real.div_rpow hs0 ht0 p
    have hsexp : (-a - 1) + p = γ - 1 := by dsimp [γ, p]; ring
    calc
      s ^ (-a - 1) * (s / t) ^ p = (s ^ (-a - 1) * s ^ p) / t ^ p := by
        rw [hpdiv]
        ring
      _ = s ^ ((-a - 1) + p) / t ^ p := by rw [← Real.rpow_add hs]
      _ = s ^ (γ - 1) * (t ^ p)⁻¹ := by rw [hsexp]; ring
      _ = s ^ (γ - 1) * t ^ (-p) := by
        rw [← Real.rpow_neg ht0 p]
      _ = t ^ (-p) * s ^ (γ - 1) := by ring
  have hpoint : ∀ s ∈ Set.Icc t R,
      s ^ (-a - 1) * (1 + Real.log (s / q)) ^ S ≤ K * s ^ (γ - 1) := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le ht hs.1
    have hlog := one_add_log_ratio_pow_le (S := S) hq hqt hs.1
    calc
      s ^ (-a - 1) * (1 + Real.log (s / q)) ^ S ≤
          s ^ (-a - 1) * ((1 + Real.log (t / q)) ^ S *
            (2 ^ S * (s / t) ^ p)) := by
        apply mul_le_mul_of_nonneg_left hlog
        exact Real.rpow_nonneg (le_of_lt hspos) _
      _ = K * s ^ (γ - 1) := by
        calc
          s ^ (-a - 1) * ((1 + Real.log (t / q)) ^ S *
              (2 ^ S * (s / t) ^ p)) =
            2 ^ S * (1 + Real.log (t / q)) ^ S *
              (s ^ (-a - 1) * (s / t) ^ p) := by ring
          _ = 2 ^ S * (1 + Real.log (t / q)) ^ S *
              (t ^ (-p) * s ^ (γ - 1)) := by rw [hpowcombine hspos]
          _ = K * s ^ (γ - 1) := by dsimp [K]; ring
  have hpow_cont : ContinuousOn (fun s : ℝ => s ^ (γ - 1)) (Set.uIcc t R) := by
    apply continuousOn_id.rpow_const
    intro s hs
    left
    have hs' : s ∈ Set.Icc t R := by simpa [Set.uIcc_of_le htR] using hs
    exact ne_of_gt (lt_of_lt_of_le ht hs'.1)
  have hpow_int : IntervalIntegrable
      (fun s : ℝ => s ^ (γ - 1)) MeasureTheory.volume t R :=
    hpow_cont.intervalIntegrable
  have hf_cont : ContinuousOn
      (fun s : ℝ => s ^ (-a - 1) * (1 + Real.log (s / q)) ^ S) (Set.uIcc t R) := by
    apply ContinuousOn.mul
    · apply continuousOn_id.rpow_const
      intro s hs
      left
      have hs' : s ∈ Set.Icc t R := by simpa [Set.uIcc_of_le htR] using hs
      exact ne_of_gt (lt_of_lt_of_le ht hs'.1)
    · have hdiv : ContinuousOn (fun s : ℝ => s / q) (Set.uIcc t R) := by
        exact continuousOn_id.div_const q
      have hlog_cont : ContinuousOn (fun s : ℝ => Real.log (s / q)) (Set.uIcc t R) := by
        apply Real.continuousOn_log.comp hdiv
        intro s hs
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        have hs' : s ∈ Set.Icc t R := by simpa [Set.uIcc_of_le htR] using hs
        exact ne_of_gt (div_pos (lt_of_lt_of_le ht hs'.1) hq)
      exact (continuousOn_const.add hlog_cont).pow S
  have hf_int : IntervalIntegrable
      (fun s : ℝ => s ^ (-a - 1) * (1 + Real.log (s / q)) ^ S) MeasureTheory.volume t R :=
    hf_cont.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on htR hf_int
      ((hpow_cont.const_mul K).intervalIntegrable) hpoint
  have hderiv : ∀ x ∈ Set.uIcc t R,
      HasDerivAt (fun x : ℝ => x ^ γ / γ) (x ^ (γ - 1)) x := by
    intro x hx
    have hx' : x ∈ Set.Icc t R := by simpa [Set.uIcc_of_le htR] using hx
    have hxpos : 0 < x := lt_of_lt_of_le ht hx'.1
    convert (Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')).div_const γ using 1 <;>
      field_simp [hγne] <;> ring
  have hexact := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hpow_int
  have hRpow : R ^ γ ≤ t ^ γ := by
    have hinv : R⁻¹ ≤ t⁻¹ := (inv_le_inv₀ (lt_of_lt_of_le ht htR) ht).2 htR
    have hbeta : 0 ≤ -γ := by linarith
    have h := Real.rpow_le_rpow (inv_nonneg.mpr (le_of_lt (lt_of_lt_of_le ht htR)))
      hinv hbeta
    rw [← Real.rpow_neg_eq_inv_rpow R (-γ), ← Real.rpow_neg_eq_inv_rpow t (-γ)] at h
    simpa only [neg_neg] using h
  have hintegral : (∫ s in t..R, s ^ (γ - 1)) ≤ t ^ γ := by
    rw [hexact]
    have hdiff : 0 ≤ t ^ γ - R ^ γ := sub_nonneg.mpr hRpow
    have htγ : 0 ≤ t ^ γ := Real.rpow_nonneg (le_of_lt ht) γ
    have hRγ : 0 ≤ R ^ γ := Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le ht htR)) γ
    have hden : 1 ≤ -γ := by linarith
    have hprod : t ^ γ ≤ t ^ γ * (-γ) := by
      calc
        t ^ γ = t ^ γ * 1 := by ring
        _ ≤ t ^ γ * (-γ) := mul_le_mul_of_nonneg_left hden htγ
    have hfrac : (t ^ γ - R ^ γ) / (-γ) ≤ t ^ γ := by
      rw [div_le_iff₀ (neg_pos.mpr hγ0)]
      linarith
    convert hfrac using 1 <;> field_simp [hγne] <;> ring
  calc
    ∫ s in t..R, s ^ (-a - 1) * (1 + Real.log (s / q)) ^ S ≤
        ∫ s in t..R, K * s ^ (γ - 1) := hmono
    _ = K * ∫ s in t..R, s ^ (γ - 1) := intervalIntegral.integral_const_mul K _
    _ ≤ K * t ^ γ := mul_le_mul_of_nonneg_left hintegral hK
    _ = 2 ^ S * (t ^ (-a) * (1 + Real.log (t / q)) ^ S) := by
      dsimp [K, γ, p]
      have htmerge : t ^ (-((S : ℝ) / 2)) * t ^ (-a + (S : ℝ) / 2) = t ^ (-a) := by
        rw [← Real.rpow_add ht]
        congr 1 <;> ring
      calc
        2 ^ S * (1 + Real.log (t / q)) ^ S * t ^ (-((S : ℝ) / 2)) *
            t ^ (-a + (S : ℝ) / 2) =
          2 ^ S * (1 + Real.log (t / q)) ^ S *
            (t ^ (-((S : ℝ) / 2)) * t ^ (-a + (S : ℝ) / 2)) := by ring
        _ = 2 ^ S * (1 + Real.log (t / q)) ^ S * t ^ (-a) := by rw [htmerge]
        _ = 2 ^ S * (t ^ (-a) * (1 + Real.log (t / q)) ^ S) := by ring

/-- Boundary value of a logarithmically weighted decaying power. -/
theorem weighted_tail_point_le {q t R a : ℝ} {S : ℕ} (hq : 0 < q) (hqt : q ≤ t) (htR : t ≤ R)
    (ha : (S : ℝ) / 2 ≤ a) :
    R ^ (-a) * (1 + Real.log (R / q)) ^ S ≤ 2 ^ S * (t ^ (-a) * (1 + Real.log (t / q)) ^ S) := by
  let p : ℝ := (S : ℝ) / 2
  have ht : 0 < t := lt_of_lt_of_le hq hqt
  have hR : 0 < R := lt_of_lt_of_le ht htR
  have hlog := one_add_log_ratio_pow_le (S := S) hq hqt htR
  have hratio : 1 ≤ R / t := (one_le_div ht).2 htR
  have hpa : p - a ≤ 0 := by dsimp [p]; linarith [ha]
  have hscale : R ^ (-a) * (R / t) ^ p = t ^ (-a) * (R / t) ^ (p - a) := by
    have hRt : R = t * (R / t) := by field_simp [ht.ne']
    calc
      R ^ (-a) * (R / t) ^ p = (t * (R / t)) ^ (-a) * (R / t) ^ p := by
        exact congrArg (fun x : ℝ => x ^ (-a) * (R / t) ^ p) hRt
      _ = t ^ (-a) * (R / t) ^ (-a) * (R / t) ^ p := by
        rw [Real.mul_rpow (le_of_lt ht) (le_of_lt (div_pos hR ht))]
      _ = t ^ (-a) * ((R / t) ^ (-a) * (R / t) ^ p) := by ring
      _ = t ^ (-a) * (R / t) ^ ((-a) + p) := by
        rw [← Real.rpow_add (div_pos hR ht)]
      _ = t ^ (-a) * (R / t) ^ (p - a) := by congr 2 <;> ring
  have htail : (R / t) ^ (p - a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hratio hpa
  calc
    R ^ (-a) * (1 + Real.log (R / q)) ^ S ≤
        R ^ (-a) * ((1 + Real.log (t / q)) ^ S * (2 ^ S * (R / t) ^ p)) := by
      apply mul_le_mul_of_nonneg_left hlog
      exact Real.rpow_nonneg (le_of_lt hR) _
    _ = 2 ^ S * (t ^ (-a) * (1 + Real.log (t / q)) ^ S) * (R / t) ^ (p - a) := by
      calc
        R ^ (-a) * ((1 + Real.log (t / q)) ^ S * (2 ^ S * (R / t) ^ p)) =
            2 ^ S * (1 + Real.log (t / q)) ^ S *
              (R ^ (-a) * (R / t) ^ p) := by ring
        _ = 2 ^ S * (1 + Real.log (t / q)) ^ S *
              (t ^ (-a) * (R / t) ^ (p - a)) := by rw [hscale]
        _ = 2 ^ S * (t ^ (-a) * (1 + Real.log (t / q)) ^ S) *
              (R / t) ^ (p - a) := by ring
    _ ≤ 2 ^ S * (t ^ (-a) * (1 + Real.log (t / q)) ^ S) := by
      have hcoeff : 0 ≤ 2 ^ S * (t ^ (-a) * (1 + Real.log (t / q)) ^ S) := by
        apply mul_nonneg
        · exact pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) S
        · apply mul_nonneg
          · exact Real.rpow_nonneg (le_of_lt ht) _
          · have htq : 1 ≤ t / q := (one_le_div hq).2 hqt
            have hlogt : 0 ≤ Real.log (t / q) := Real.log_nonneg htq
            exact pow_nonneg (by linarith) _
      nlinarith [mul_le_mul_of_nonneg_left htail hcoeff]

end Hilbert16.AdditivePrimitives
