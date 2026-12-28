import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
/-! # The principal slow profiles are bounded by a sum of modulus powers -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint

variable {S : AdditiveASpec}

/- Proof sketch. Slot `j`, `e = ((S.slow.exponent j : ℚ) : ℝ)`, `r = if exponent j < 0 then q
else Q`: `‖χ j * exp (e (log w - log r))‖ = ‖χ j‖ * exp (e (log ‖w‖ - log ‖r‖))`
(`Complex.norm_exp`, `Complex.log_re`, `e` real: `re ((e : ℂ) * u) = e * re u`)
`= ‖χ j‖ (‖w‖ / ‖r‖)^e` (`Real.rpow_def_of_pos`, `Real.log_div`); for `e < 0` this is
`(‖q‖ / ‖w‖)^(-e)` (`Real.rpow_neg`, `inv_div`; `exponent j < 0 ↔ e < 0` by `Rat.cast_lt_zero`).
`‖χ j‖ ≤ ‖χ‖` (`norm_le_pi_norm`), every summand is nonnegative (`Real.rpow_nonneg`), so the
slot is at most `‖χ‖ * Σ`; conclude with `pi_norm_le_iff_of_nonneg`. -/
/-- Each principal slow profile is the amplitude times a power of the ratio of
moduli, so the profile vector is at most the amplitude times the sum of these
powers. Source: `06-additive.tex:28–61,146–158`. -/
theorem principalSlowProfiles_norm_le {q Q w : ℂ} (hq : q ≠ 0) (hQ : Q ≠ 0) (hw : w ≠ 0)
    (χ : ComplexSpace S.slow.count) :
    ‖principalSlowProfiles S q Q w χ‖ ≤ ‖χ‖ * ∑ j,
      (if ((S.slow.exponent j : ℚ) : ℝ) < 0 then (‖q‖ / ‖w‖) ^ (-((S.slow.exponent j : ℚ) : ℝ))
        else (‖w‖ / ‖Q‖) ^ ((S.slow.exponent j : ℚ) : ℝ)) := by
  let term : Fin S.slow.count → ℝ := fun j =>
    if ((S.slow.exponent j : ℚ) : ℝ) < 0 then
      (‖q‖ / ‖w‖) ^ (-((S.slow.exponent j : ℚ) : ℝ))
    else (‖w‖ / ‖Q‖) ^ ((S.slow.exponent j : ℚ) : ℝ)
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hQpos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ
  have hterm_nonneg (j : Fin S.slow.count) : 0 ≤ term j := by
    dsimp [term]
    split_ifs <;> exact Real.rpow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) _
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ => hterm_nonneg j))).2 ?_
  intro j
  let e : ℝ := ((S.slow.exponent j : ℚ) : ℝ)
  let r : ℂ := if S.slow.exponent j < 0 then q else Q
  have hrpos : 0 < ‖r‖ := by
    dsimp [r]
    split_ifs <;> assumption
  have hcast : ((S.slow.exponent j : ℚ) : ℂ) = (e : ℂ) := by
    simp [e]
  have hmag : ‖principalSlowProfiles S q Q w χ j‖ = ‖χ j‖ * (‖w‖ / ‖r‖) ^ e := by
    change ‖χ j * Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
      (Complex.log w - Complex.log r))‖ = _
    rw [Complex.norm_mul, Complex.norm_exp]
    calc
      ‖χ j‖ * Real.exp (((S.slow.exponent j : ℚ) : ℂ) *
          (Complex.log w - Complex.log r)).re =
          ‖χ j‖ * Real.exp (e * (Real.log ‖w‖ - Real.log ‖r‖)) := by
            congr 1
            rw [hcast, Complex.mul_re]
            simp [Complex.sub_re, Complex.log_re]
      _ = ‖χ j‖ * Real.exp (Real.log (‖w‖ / ‖r‖) * e) := by
            rw [Real.log_div hwpos.ne' hrpos.ne']
            congr 1
            ring_nf
      _ = ‖χ j‖ * (‖w‖ / ‖r‖) ^ e := by
            rw [Real.rpow_def_of_pos (div_pos hwpos hrpos)]
  by_cases hneg : S.slow.exponent j < 0
  · have hrq : r = q := by simp [r, hneg]
    have hflip : (‖w‖ / ‖q‖) ^ e = (‖q‖ / ‖w‖) ^ (-e) := by
      calc
        (‖w‖ / ‖q‖) ^ e = (‖w‖ / ‖q‖) ^ (-(-e)) := by
          congr 1
          ring_nf
        _ = (‖w‖ / ‖q‖)⁻¹ ^ (-e) := Real.rpow_neg_eq_inv_rpow _ _
        _ = (‖q‖ / ‖w‖) ^ (-e) := by
          congr 1
          field_simp [ne_of_gt hwpos, ne_of_gt hqpos]
    calc
      ‖principalSlowProfiles S q Q w χ j‖ = ‖χ j‖ * term j := by
        rw [hmag, hrq, hflip]
        simp [term, hneg, e]
      _ ≤ ‖χ‖ * term j :=
        mul_le_mul_of_nonneg_right (norm_le_pi_norm χ j) (hterm_nonneg j)
      _ ≤ ‖χ‖ * ∑ k, term k :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := term) (fun k _ => hterm_nonneg k)
            (Finset.mem_univ j)) (norm_nonneg _)
      _ = ‖χ‖ * ∑ k,
          (if ((S.slow.exponent k : ℚ) : ℝ) < 0 then
            (‖q‖ / ‖w‖) ^ (-((S.slow.exponent k : ℚ) : ℝ))
          else (‖w‖ / ‖Q‖) ^ ((S.slow.exponent k : ℚ) : ℝ)) := by
            rfl
  · have hrQ : r = Q := by simp [r, hneg]
    calc
      ‖principalSlowProfiles S q Q w χ j‖ = ‖χ j‖ * term j := by
        rw [hmag, hrQ]
        simp [term, hneg, e]
      _ ≤ ‖χ‖ * term j :=
        mul_le_mul_of_nonneg_right (norm_le_pi_norm χ j) (hterm_nonneg j)
      _ ≤ ‖χ‖ * ∑ k, term k :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := term) (fun k _ => hterm_nonneg k)
            (Finset.mem_univ j)) (norm_nonneg _)
      _ = ‖χ‖ * ∑ k,
          (if ((S.slow.exponent k : ℚ) : ℝ) < 0 then
            (‖q‖ / ‖w‖) ^ (-((S.slow.exponent k : ℚ) : ℝ))
          else (‖w‖ / ‖Q‖) ^ ((S.slow.exponent k : ℚ) : ℝ)) := by
            rfl

end Hilbert16.AdditiveA
