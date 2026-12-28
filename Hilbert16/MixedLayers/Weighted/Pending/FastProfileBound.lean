import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCentralPassage.Defs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- With zero slopes and intercepts at least `fastLower`, a complex layer profile decays at that rate. -/
private lemma mixedComplexProfiles_damped_norm_le (R : MixedRateList) {c fastLower : ℝ}
    (hR : ∀ j, R.slope j = 0 ∧ j ∈ R.fast)
    (hfast : ∀ j ∈ R.fast, fastLower ≤ R.rate c j) (L W t : ℂ)
    (ht : 0 ≤ (L * t).re) (e : ComplexSpace R.count) :
    ‖mixedComplexProfiles R L W t e‖ ≤ ‖e‖ * Real.exp (-(fastLower * (L * t).re)) := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))).2 fun j => ?_
  obtain ⟨hslope, hmem⟩ := hR j
  have hintercept : fastLower ≤ (R.intercept j : ℝ) := by
    have hrate : R.rate c j = (R.intercept j : ℝ) := by
      simp [MixedRateList.rate, hslope]
    simpa [hrate] using hfast j hmem
  have hcoord :
      ‖mixedComplexProfiles R L W t e j‖ =
        ‖e j‖ * Real.exp (-((R.intercept j : ℝ) * (L * t).re)) := by
    rw [mixedComplexProfiles, hslope]
    simp only [Rat.cast_zero, zero_mul, add_zero]
    rw [norm_mul, Complex.norm_exp]
    apply congrArg (fun s : ℝ => ‖e j‖ * Real.exp s)
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_neg, mul_assoc, Complex.re_ofReal_mul, neg_mul]
  calc
    ‖mixedComplexProfiles R L W t e j‖
        = ‖e j‖ * Real.exp (-((R.intercept j : ℝ) * (L * t).re)) := hcoord
    _ ≤ ‖e‖ * Real.exp (-((R.intercept j : ℝ) * (L * t).re)) :=
      mul_le_mul_of_nonneg_right (norm_le_pi_norm e j) (Real.exp_nonneg _)
    _ ≤ ‖e‖ * Real.exp (-(fastLower * (L * t).re)) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hintercept ht)))
        (norm_nonneg _)

/- Proof sketch. Damped rates have slope `0` and intercept `≥ S.fastLower` (`S.damped_rates h`; `S.fast_rates` at slope `0` since
every layer is fast and `MixedRateList.rate` is the intercept). Coordinatewise
`‖e j * exp (-(α_j + 0 · W/L) L t)‖ = ‖e j‖ * exp (-α_j Re (L t)) ≤ ‖e‖ * exp (-fastLower · Re (L t))` when `0 ≤ Re (L t)`
(`Complex.norm_exp`, `Real.exp_le_exp`), and the sup norm of the vector is bounded by `norm_le_pi_norm` /
`pi_norm_le_iff_of_nonneg`. -/
/-- Damped layer profiles decay with the fast lower rate along any complex time of nonnegative real fast time.
Source: `08-mixed.tex:13–17,261–297`. -/
theorem mixedComplexProfiles_norm_le {S : MixedSpec} (h : S.damped = true) (L W t : ℂ) (ht : 0 ≤ (L * t).re) :
    (∀ e : ComplexSpace S.left.count,
      ‖mixedComplexProfiles S.left L W t e‖ ≤ ‖e‖ * Real.exp (-(S.fastLower * (L * t).re))) ∧
    (∀ d : ComplexSpace S.right.count,
      ‖mixedComplexProfiles S.right L W t d‖ ≤ ‖d‖ * Real.exp (-(S.fastLower * (L * t).re))) := by
  obtain ⟨hleft, hright⟩ := S.damped_rates h
  exact ⟨fun e => mixedComplexProfiles_damped_norm_le S.left (fun j => ⟨(hleft j).1, (hleft j).2.2⟩)
      S.fast_rates.1 L W t ht e,
    fun d => mixedComplexProfiles_damped_norm_le S.right (fun j => ⟨(hright j).1, (hright j).2.2⟩)
      S.fast_rates.2 L W t ht d⟩

end Hilbert16.MixedLayers
