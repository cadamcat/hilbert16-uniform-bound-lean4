import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
/-! # Separation of large-length layers from bounded-clock profiles -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

def mixedBoundedWFastProfiles (R : MixedRateList) (L t : ℝ) (e : Space R.count) : Space R.count :=
  fun j => if 0 < R.intercept j then e j * Real.exp (-(R.intercept j : ℝ) * L * t) else 0

def mixedBoundedWProfiles {𝕜 : Type*} [RCLike 𝕜] (exp : 𝕜 → 𝕜)
    (R : MixedRateList) (W t : 𝕜) (E e : Fin R.count → 𝕜) : Fin R.count → 𝕜 :=
  fun j => (if 0 < R.intercept j then E j else e j) * exp (-(R.slope j : 𝕜) * W * t)

/-- The finite clock and original amplitudes remain independent. Only
positive length exponents enter the new fast layer tuple.
Source: 08-mixed.tex:3–39; 10-terminal.tex:890–945,1085–1105. -/
theorem mixedBoundedWProfiles_actual (R : MixedRateList) (L W t : ℝ) (e : Space R.count)
    (hL : L ≠ 0) (ha : ∀ j, 0 ≤ R.intercept j) :
    mixedBoundedWProfiles Real.exp R W t (mixedBoundedWFastProfiles R L t e) e =
      mixedProfiles R L W t e := by
  rw [mixedProfiles_eq_finite R L W t e hL]
  funext j
  by_cases hp : 0 < R.intercept j
  · simp only [mixedBoundedWProfiles, mixedBoundedWFastProfiles, hp, ite_true, mixedFiniteProfiles]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · have hz : R.intercept j = 0 := le_antisymm (le_of_not_gt hp) (ha j)
    simp [mixedBoundedWProfiles, mixedFiniteProfiles, hz, neg_mul]

theorem mixedBoundedWProfiles_pure_norm (R : MixedRateList) (W t : ℝ) (e : Space R.count)
    (hW : 0 ≤ W) (ht : 0 ≤ t) (ha : ∀ j, 0 ≤ R.intercept j)
    (hb : ∀ j, R.intercept j = 0 → 0 < R.slope j) :
    ‖mixedBoundedWProfiles Real.exp R W t 0 e‖ ≤ ‖e‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  by_cases hp : 0 < R.intercept j
  · simp only [mixedBoundedWProfiles, hp, ite_true, Pi.zero_apply, zero_mul, norm_zero]
    exact norm_nonneg _
  · have hz : R.intercept j = 0 := le_antisymm (le_of_not_gt hp) (ha j)
    have hs : (0 : ℝ) ≤ (R.slope j : ℝ) := by exact_mod_cast (hb j hz).le
    have he : Real.exp (-(R.slope j : ℝ) * W * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hW) ht)
    calc ‖mixedBoundedWProfiles Real.exp R W t 0 e j‖ =
        ‖e j‖ * Real.exp (-(R.slope j : ℝ) * W * t) := by
          simp only [mixedBoundedWProfiles, hp, ite_false, norm_mul,
            Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      _ ≤ ‖e j‖ * 1 := mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _ = ‖e j‖ := mul_one _
      _ ≤ ‖e‖ := norm_le_pi_norm _ _

theorem mixedBoundedWProfiles_pure_fast (R : MixedRateList) (W t : ℝ) (e : Space R.count)
    (ha : ∀ j ∈ R.fast, 0 < R.intercept j) (j : Fin R.count) (hj : j ∈ R.fast) :
    mixedBoundedWProfiles Real.exp R W t 0 e j = 0 := by
  simp only [mixedBoundedWProfiles, ha j hj, ite_true, Pi.zero_apply, zero_mul]

end Hilbert16.RawPackets
