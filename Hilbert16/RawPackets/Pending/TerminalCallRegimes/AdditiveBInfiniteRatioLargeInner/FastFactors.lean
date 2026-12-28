import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.PhysicalCuts
/-! # Exponential envelopes for signed additive fast factors

Fixed signed powers are absorbed into half of the action exponential once
the initial physical clock is sufficiently large. No upper bound on the
total clock ratio is used.
Source: 10-terminal.tex:517–555,973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The original signed left power is dominated by its action layer.
Source: 10-terminal.tex:543–555,1001–1004. -/
theorem left_fast_factor_bound (q w β n M t : ℝ)
    (hq : 0 < q) (hqw : q ≤ w) (hβ : |β| ≤ M) (hn : 1 ≤ n)
    (hqM : 4 * (1 + M) < q) (ht : 0 ≤ t) (hgap : w - q ≤ 2 * t) :
    (w / q) ^ β * Real.exp (-n * t) ≤ Real.exp (-t / 2) := by
  have hw : 0 < w := hq.trans_le hqw
  have hbase : 0 < w / q := div_pos hw hq
  have hratio : 1 ≤ w / q := (le_div_iff₀ hq).mpr (by simpa using hqw)
  have hlog0 : 0 ≤ Real.log (w / q) := Real.log_nonneg hratio
  have hlogle : Real.log (w / q) ≤ (w - q) / q := by
    have h := Real.log_le_sub_one_of_pos hbase
    have heq : w / q - 1 = (w - q) / q := by field_simp
    rwa [heq] at h
  have hβq : |β| / q ≤ 1 / 4 := by
    apply (div_le_iff₀ hq).mpr
    linarith only [hβ, hqM]
  have hpower : β * Real.log (w / q) ≤ t / 2 := by
    calc
      _ ≤ |β| * Real.log (w / q) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hlog0
      _ ≤ |β| * ((w - q) / q) :=
        mul_le_mul_of_nonneg_left hlogle (abs_nonneg _)
      _ = (|β| / q) * (w - q) := by ring
      _ ≤ 1 / 4 * (w - q) :=
        mul_le_mul_of_nonneg_right hβq (sub_nonneg.mpr hqw)
      _ ≤ t / 2 := by linarith only [hgap]
  have hnt : t ≤ n * t := by nlinarith only [hn, ht]
  calc
    _ = Real.exp (β * Real.log (w / q) - n * t) := by
      rw [Real.rpow_def_of_pos hbase, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-t / 2) := Real.exp_le_exp.mpr (by linarith only [hpower, hnt])

/-- The signed right power has a uniform endpoint constant and action tail.
Source: 10-terminal.tex:543–555,1001–1004. -/
theorem right_fast_factor_bound (q Q p w ν n M t : ℝ)
    (hq : 0 < q) (hQ : 0 < Q) (hp : 0 < p) (hqw : q ≤ w) (hwp : w ≤ p)
    (h3p : 3 * p ≤ 4 * Q) (h4Q : 4 * Q ≤ 5 * p)
    (hν : |ν| ≤ M) (hn : 1 ≤ n) (hqM : 4 * (1 + M) < q)
    (ht : 0 ≤ t) (hgap : p - w ≤ 2 * t) :
    (w / Q) ^ ν * Real.exp (-n * t) ≤ Real.exp M * Real.exp (-t / 2) := by
  have hw : 0 < w := hq.trans_le hqw
  have hbase : 0 < w / Q := div_pos hw hQ
  have hM : 0 ≤ M := (abs_nonneg _).trans hν
  have hlog_wQ : Real.log (w / Q) ≤ 1 := by
    have hratio : w / Q ≤ 4 / 3 := (div_le_iff₀ hQ).mpr (by linarith only [hwp, h3p])
    have hlog := Real.log_le_sub_one_of_pos hbase
    linarith only [hratio, hlog]
  have hpower : ν * Real.log (w / Q) ≤ M + t / 2 := by
    by_cases hν0 : 0 ≤ ν
    · have hνM : ν ≤ M := (le_abs_self _).trans hν
      have hh := mul_le_mul_of_nonneg_left hlog_wQ hν0
      nlinarith only [hh, hνM, ht]
    · have hνneg : ν < 0 := lt_of_not_ge hν0
      have hQp_le : Q / p ≤ 5 / 4 := (div_le_iff₀ hp).mpr (by linarith only [h4Q])
      have hlogQp : Real.log (Q / p) ≤ 1 := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hQ hp)
        linarith only [hlog, hQp_le]
      have hlogPW : Real.log (p / w) ≤ (p - w) / w := by
        have h := Real.log_le_sub_one_of_pos (div_pos hp hw)
        have heq : p / w - 1 = (p - w) / w := by field_simp
        rwa [heq] at h
      have hlogsplit : Real.log (Q / w) = Real.log (Q / p) + Real.log (p / w) := by
        rw [Real.log_div hQ.ne' hw.ne', Real.log_div hQ.ne' hp.ne',
          Real.log_div hp.ne' hw.ne']
        ring
      have hlogQw : Real.log (Q / w) ≤ 1 + (p - w) / w := by
        rw [hlogsplit]
        linarith only [hlogQp, hlogPW]
      have hνw : |ν| / w ≤ 1 / 4 := by
        apply (div_le_iff₀ hw).mpr
        linarith only [hν, hqM, hqw]
      have hgrowth : |ν| * ((p - w) / w) ≤ t / 2 := by
        calc
          _ = (|ν| / w) * (p - w) := by ring
          _ ≤ 1 / 4 * (p - w) :=
            mul_le_mul_of_nonneg_right hνw (sub_nonneg.mpr hwp)
          _ ≤ t / 2 := by linarith only [hgap]
      have heq : ν * Real.log (w / Q) = |ν| * Real.log (Q / w) := by
        rw [abs_of_neg hνneg, Real.log_div hw.ne' hQ.ne', Real.log_div hQ.ne' hw.ne']
        ring
      rw [heq]
      have hh := mul_le_mul_of_nonneg_left hlogQw (abs_nonneg ν)
      nlinarith only [hh, hgrowth, hν]
  have hnt : t ≤ n * t := by nlinarith only [hn, ht]
  calc
    _ = Real.exp (ν * Real.log (w / Q) - n * t) := by
      rw [Real.rpow_def_of_pos hbase, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (M + (-t / 2)) :=
      Real.exp_le_exp.mpr (by linarith only [hpower, hnt])
    _ = _ := Real.exp_add _ _

end Hilbert16.RawPackets.AdditiveBActionNormalization
