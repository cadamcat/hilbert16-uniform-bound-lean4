import Mathlib.Analysis.Complex.ExponentialBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.GapDynamics
/-!
The angular backshift for a later leading child. Decreasing the outer
logarithm by `L` moves the real position by about `L / Λ_p`; over such a
short window the outer rate and the gap speed `Λ_p - Λ_σ` stay comparable,
so the gap `f_p - f_σ` grows by at most a fixed multiple of `L d`, where
`d = (Λ_p - Λ_σ)/Λ_p` is the relative rate gap.
Source: §3, lines 718–747.
-/

open Set Filter Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h : (1 : ℝ) / 2 ≤ Real.log 2 := le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
  calc Real.exp (1 / 2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h
    _ = 2 := Real.exp_log (by norm_num)

/-- A fixed fraction of a short real window is paid by the outer rate. -/
theorem referenceLog_sub_ge_of_window (geometry : AngularGeometry P) (i : Fin m)
    (horder : 2 ≤ geometry.jetOrder) {s u : ℝ} (hs : geometry.commonStart < s) (hsu : s ≤ u)
    (hsmall : geometry.constant ^ 2 * (1 + Real.log (P.referenceLog i u)) ^ geometry.polylogPower *
      (u - s) ≤ 1 / 2) :
    P.rate i u * (u - s) / 2 ≤ P.referenceLog i u - P.referenceLog i s := by
  rcases eq_or_lt_of_le hsu with rfl | hlt
  · simp
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (P.referenceLog i) (P.rate i) hlt
    ((P.referenceLog_smooth i).continuous.continuousOn)
    (fun x _ => hasDerivAt_referenceLog P i x)
  have hξs : geometry.commonStart < ξ := hs.trans hξ.1
  have hstab := abs_log_rate_sub_le geometry i horder hξs hξ.2.le
  have hwin : geometry.constant ^ 2 * (1 + Real.log (P.referenceLog i u)) ^ geometry.polylogPower *
      (u - ξ) ≤ 1 / 2 := by
    set K := geometry.constant ^ 2 * (1 + Real.log (P.referenceLog i u)) ^ geometry.polylogPower
    by_cases hK : 0 ≤ K
    · exact le_trans (mul_le_mul_of_nonneg_left (by linarith [hξ.1]) hK) hsmall
    · have : K * (u - ξ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hK) (by linarith [hξ.2])
      linarith
  have hΛu := rate_pos_of_commonStart_lt geometry i (hs.trans_le hsu)
  have hΛξ := rate_pos_of_commonStart_lt geometry i hξs
  have hlog : Real.log (P.rate i u) - Real.log (P.rate i ξ) ≤ 1 / 2 :=
    (le_abs_self _).trans (hstab.trans hwin)
  have hratio : P.rate i u ≤ 2 * P.rate i ξ := by
    have h1 : Real.log (P.rate i u / P.rate i ξ) ≤ 1 / 2 := by
      rw [Real.log_div hΛu.ne' hΛξ.ne']; exact hlog
    have h2 : P.rate i u / P.rate i ξ ≤ Real.exp (1 / 2) :=
      (Real.log_le_iff_le_exp (div_pos hΛu hΛξ)).mp h1
    rw [div_le_iff₀ hΛξ] at h2
    linarith [mul_le_mul_of_nonneg_right exp_half_le_two hΛξ.le]
  have hlen : 0 < u - s := by linarith
  rw [eq_div_iff hlen.ne'] at hslope
  nlinarith

/-- The backshift: after lowering the outer logarithm by `L` within a short
window, the gap to a later index grows by at most `1 + 4 L d`, with
`d = (Λ_p - Λ_σ)/Λ_p` at the starting point. -/
theorem exists_backshift_point (geometry : AngularGeometry P) (horder : 2 ≤ geometry.jetOrder)
    {p σ : Fin m} (hpσ : p < σ) {u L : ℝ} (hL0 : 0 ≤ L) (hcu : geometry.commonStart < u)
    (hwin : geometry.commonStart < u - 2 * L / P.rate p u)
    (hJ1 : 1 ≤ P.referenceLog p u - P.referenceLog σ u)
    (hsmallp : geometry.constant ^ 2 * (1 + Real.log (P.referenceLog p u)) ^ geometry.polylogPower *
      (2 * L / P.rate p u) ≤ 1 / 2)
    (hsmallJ : geometry.constant ^ 2 *
      (1 + Real.log (P.referenceLog p u - P.referenceLog σ u)) ^ geometry.polylogPower *
        (2 * L / P.rate p u) ≤ 1 / 2) :
    ∃ u', u - 2 * L / P.rate p u ≤ u' ∧ u' ≤ u ∧
      P.referenceLog p u' = P.referenceLog p u - L ∧
      (0 ≤ P.referenceLog p u' - P.referenceLog σ u' →
        (P.referenceLog p u - P.referenceLog σ u) - (P.referenceLog p u' - P.referenceLog σ u') ≤
          1 + 4 * L * ((P.rate p u - P.rate σ u) / P.rate p u)) := by
  have hC := geometry.constant_positive
  have hΛ := rate_pos_of_commonStart_lt geometry p hcu
  set w := u - 2 * L / P.rate p u with hw
  have hwu : w ≤ u := by
    have : 0 ≤ 2 * L / P.rate p u := by positivity
    linarith
  -- the outer logarithm drops by at least `L` across the window
  have hdrop := referenceLog_sub_ge_of_window geometry p horder hwin hwu (by
    have : u - w = 2 * L / P.rate p u := by rw [hw]; ring
    rw [this]; exact hsmallp)
  have hpaid : L ≤ P.referenceLog p u - P.referenceLog p w := by
    have : P.rate p u * (u - w) / 2 = L := by rw [hw]; field_simp; ring
    linarith
  -- the exact point
  obtain ⟨u', hu', hval⟩ := intermediate_value_Icc hwu
    ((P.referenceLog_smooth p).continuous.continuousOn)
    (show P.referenceLog p u - L ∈ Icc (P.referenceLog p w) (P.referenceLog p u) by
      constructor <;> linarith)
  refine ⟨u', hu'.1, hu'.2, hval, ?_⟩
  have hcu' : geometry.commonStart < u' := hwin.trans_le hu'.1
  set J := fun v => P.referenceLog p v - P.referenceLog σ v with hJdef
  have hJmono := gap_strictMonoOn geometry hpσ
  have hJderiv (v : ℝ) : HasDerivAt J (P.rate p v - P.rate σ v) v :=
    (hasDerivAt_referenceLog P p v).sub (hasDerivAt_referenceLog P σ v)
  have hd0 : 0 ≤ (P.rate p u - P.rate σ u) / P.rate p u := by
    have := geometry.real_rate_order true p p σ u (by rw [geometry.common_start]; exact hcu) hpσ
    exact div_nonneg (by linarith) hΛ.le
  -- the gap increase on the part of the window where the gap is at least one
  have hpart (s : ℝ) (hs : s ∈ Icc u' u) (hJs : 1 ≤ J s) :
      J u - J s ≤ 4 * L * ((P.rate p u - P.rate σ u) / P.rate p u) := by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · simp only [sub_self]; positivity
    have hcs : geometry.commonStart < s := hcu'.trans_le hs.1
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope J (fun v => P.rate p v - P.rate σ v) hlt
      (fun v _ => (hJderiv v).continuousAt.continuousWithinAt) (fun v _ => hJderiv v)
    have hcξ : geometry.commonStart < ξ := hcs.trans hξ.1
    have hJξ : 1 ≤ J ξ := hJs.trans (hJmono hcs hcξ hξ.1).le
    have hstab := abs_log_gapSpeed_sub_le geometry hpσ horder hcξ hξ.2.le hJξ
    have hspeedξ : 0 < P.rate p ξ - P.rate σ ξ := by
      have := geometry.real_rate_order true p p σ ξ (by rw [geometry.common_start]; exact hcξ) hpσ
      linarith
    have hspeedu : 0 < P.rate p u - P.rate σ u := by
      have := geometry.real_rate_order true p p σ u (by rw [geometry.common_start]; exact hcu) hpσ
      linarith
    have hlenξ : u - ξ ≤ 2 * L / P.rate p u := by linarith [hu'.1, hs.1, hξ.1]
    have hwinξ : geometry.constant ^ 2 *
        (1 + Real.log (P.referenceLog p u - P.referenceLog σ u)) ^ geometry.polylogPower *
          (u - ξ) ≤ 1 / 2 := by
      refine le_trans ?_ hsmallJ
      have hlogJ : 0 ≤ Real.log (P.referenceLog p u - P.referenceLog σ u) := Real.log_nonneg hJ1
      exact mul_le_mul_of_nonneg_left hlenξ (by positivity)
    have hlog : Real.log (P.rate p ξ - P.rate σ ξ) - Real.log (P.rate p u - P.rate σ u) ≤ 1 / 2 := by
      have h := (abs_le.mp (hstab.trans hwinξ)).1
      linarith
    have hratio : P.rate p ξ - P.rate σ ξ ≤ 2 * (P.rate p u - P.rate σ u) := by
      have h1 : Real.log ((P.rate p ξ - P.rate σ ξ) / (P.rate p u - P.rate σ u)) ≤ 1 / 2 := by
        rw [Real.log_div hspeedξ.ne' hspeedu.ne']; exact hlog
      have h2 := (Real.log_le_iff_le_exp (div_pos hspeedξ hspeedu)).mp h1
      rw [div_le_iff₀ hspeedu] at h2
      linarith [mul_le_mul_of_nonneg_right exp_half_le_two hspeedu.le]
    have hlen : 0 < u - s := by linarith
    have hJdiff : J u - J s = (P.rate p ξ - P.rate σ ξ) * (u - s) := by
      rw [hslope]; field_simp
    have hlens : u - s ≤ 2 * L / P.rate p u := by linarith [hu'.1, hs.1]
    rw [hJdiff]
    calc (P.rate p ξ - P.rate σ ξ) * (u - s) ≤ 2 * (P.rate p u - P.rate σ u) * (2 * L / P.rate p u) :=
          mul_le_mul hratio hlens hlen.le (by linarith)
      _ = 4 * L * ((P.rate p u - P.rate σ u) / P.rate p u) := by field_simp; ring
  intro hJu'0
  by_cases hJu' : 1 ≤ J u'
  · have := hpart u' ⟨le_rfl, hu'.2⟩ hJu'
    change J u - J u' ≤ _
    linarith
  · -- the gap first reaches one inside the window
    push_neg at hJu'
    obtain ⟨s, hs, hJs⟩ := intermediate_value_Icc hu'.2
      (fun v _ => (hJderiv v).continuousAt.continuousWithinAt)
      (show (1 : ℝ) ∈ Icc (J u') (J u) from ⟨hJu'.le, hJ1⟩)
    have := hpart s hs hJs.ge
    change J u - J u' ≤ _
    change 0 ≤ J u' at hJu'0
    linarith

end Hilbert16.Separation

#print axioms Hilbert16.Separation.referenceLog_sub_ge_of_window
#print axioms Hilbert16.Separation.exists_backshift_point
