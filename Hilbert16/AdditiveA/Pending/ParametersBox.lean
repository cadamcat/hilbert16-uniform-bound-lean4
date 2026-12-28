import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # The passage parameters lie in the lateral profile box -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : AdditiveASpec}

private lemma passagePositiveScale_norm (r : ℚ) {Q : ℂ} {R : ℝ}
    (hQ : 0 < ‖Q‖) (hR : 0 < R) :
    ‖Complex.exp (-((r : ℚ) : ℂ) * Complex.log Q) *
        (Real.rpow R (r : ℝ) : ℂ)‖ = Real.rpow (R / ‖Q‖) (r : ℝ) := by
  have hre : (-((r : ℚ) : ℂ) * Complex.log Q).re = -(r : ℝ) * Real.log ‖Q‖ := by
    simp [Complex.mul_re, Complex.log_re]
  have hscale : ‖(Real.rpow R (r : ℝ) : ℂ)‖ = Real.rpow R (r : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (Real.rpow_nonneg hR.le _)
  have hRexp : Real.exp (Real.log R * (r : ℝ)) = Real.rpow R (r : ℝ) :=
    (Real.rpow_def_of_pos hR (r : ℝ)).symm
  have hratioExp : Real.exp (Real.log (R / ‖Q‖) * (r : ℝ)) =
      Real.rpow (R / ‖Q‖) (r : ℝ) :=
    (Real.rpow_def_of_pos (div_pos hR hQ) (r : ℝ)).symm
  calc
    ‖Complex.exp (-((r : ℚ) : ℂ) * Complex.log Q) *
        (Real.rpow R (r : ℝ) : ℂ)‖ =
      Real.exp (-(r : ℝ) * Real.log ‖Q‖) * Real.rpow R (r : ℝ) := by
        rw [norm_mul, Complex.norm_exp, hre, hscale]
    _ = Real.exp (-(r : ℝ) * Real.log ‖Q‖) *
        Real.exp (Real.log R * (r : ℝ)) := by rw [← hRexp]
    _ = Real.exp ((Real.log R - Real.log ‖Q‖) * (r : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ = Real.exp (Real.log (R / ‖Q‖) * (r : ℝ)) := by
        rw [Real.log_div hR.ne' hQ.ne']
    _ = Real.rpow (R / ‖Q‖) (r : ℝ) := hratioExp

/- Proof sketch. Unfold `radialProfileBox` and `passageParameters` (`Fin.append_left`,
`Fin.append_right`, `additiveSlowWeight`). Slow slot `j` with `e = exponent j`: if `e > 0`,
`‖χ j * exp (-e log Q)‖ * R^e = ‖χ j‖ (R / ‖Q‖)^e ≤ ‖χ j‖ (5/2)^e ≤ ‖χ‖ 5^|e|`
(`Complex.norm_exp`, `Complex.log_re`, `Real.rpow_def_of_pos`; `2R < 5‖Q‖` from `hgood`);
if `e < 0` the slot is `‖χ j‖ ≤ ‖χ‖`; both are `≤ ‖χ‖ passageProfileFactor S.slow`
(single nonnegative term of the sum, each term `≥ 1`) `< L.profileRadius / 2` by
`h.amplitudes`. The correction slot (weight `-1`) is `‖δ‖ < L.profileRadius / 2`
(`h.correction`). The parameter block is `η`, within `L.parameterRadius` by `h.parameters`.
Conclude with `pi_norm_lt_iff`. -/
/-- The passage parameters of a point of a passage room lie in the lateral
profile box of fitting frozen moduli. Source: `06-additive.tex:28–61,206–213`. -/
theorem passageParameters_mem_box (L : AdditiveALateralLinearization S) {θ s ε κ : ℝ}
    {upper : Bool} {p : ℂ × ℂ × AdditiveABoundedPoint S} (h : PassageRoom L θ s ε κ upper p)
    {q' R : ℝ} (hgood : GoodModuli L p.1 p.2.1 q' R) :
    passageParameters S p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2 ∈
      radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R := by
  have hQpos : 0 < ‖p.2.1‖ := by
    nlinarith [hgood.2.2.2.1, hgood.2.2.2.2]
  have hRpos : 0 < R := by
    nlinarith [hgood.2.2.2.1, norm_nonneg p.2.1]
  have hratio : R / ‖p.2.1‖ < 5 := by
    rw [div_lt_iff₀ hQpos]
    nlinarith [hgood.2.2.2.2]
  have hprofile_pos : 0 < L.profileRadius := L.profileRadius_positive
  have hterm_le (j : Fin S.slow.count) :
      5 ^ |((S.slow.exponent j : ℚ) : ℝ)| ≤ passageProfileFactor S.slow := by
    unfold passageProfileFactor
    exact Finset.single_le_sum (f := fun k : Fin S.slow.count =>
      (5 : ℝ) ^ |((S.slow.exponent k : ℚ) : ℝ)|)
      (fun _ _ => by positivity) (Finset.mem_univ j)
  have hslowSlot (j : Fin S.slow.count) :
      passageParameters S p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2
          (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) =
        p.2.2.2.1 j * if S.slow.exponent j < 0 then 1 else
          Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log p.2.1) := by
    simp [passageParameters, Fin.append_left, Fin.append_left']
  have hslowWeight (j : Fin S.slow.count) :
      additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
    simp [additiveSlowWeight, Fin.append_left]
  have hcorrectionSlot :
      passageParameters S p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2
          (Fin.castAdd S.ordinaryDimension (Fin.natAdd S.slow.count (0 : Fin 1))) =
        p.2.2.1 := by
    simp [passageParameters, Fin.append_left', Fin.append_right]
  have hcorrectionWeight :
      additiveSlowWeight S.slow (Fin.natAdd S.slow.count (0 : Fin 1)) = -1 := by
    simp [additiveSlowWeight, Fin.append_right]
  have hslow :
      ‖fun i : Fin (S.slow.count + 1) =>
        passageParameters S p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2
            (Fin.castAdd S.ordinaryDimension i) *
          (if 0 < additiveSlowWeight S.slow i then
            (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ <
        L.profileRadius := by
    rw [pi_norm_lt_iff hprofile_pos]
    intro i
    induction i using Fin.addCases with
    | left j =>
        let r : ℚ := S.slow.exponent j
        have hrne : r ≠ 0 := S.slow.nonzero j
        have hχj : ‖p.2.2.2.1 j‖ ≤ ‖p.2.2.2.1‖ := norm_le_pi_norm _ _
        have hroom :
            ‖p.2.2.2.1‖ * (5 : ℝ) ^ |(r : ℝ)| < L.profileRadius := by
          have hterm := hterm_le j
          have hamp := h.amplitudes
          have hmin : min L.profileRadius S.profileRadius / 2 < L.profileRadius := by
            have := min_le_left L.profileRadius S.profileRadius
            linarith
          calc
            ‖p.2.2.2.1‖ * (5 : ℝ) ^ |(r : ℝ)|
                ≤ ‖p.2.2.2.1‖ * passageProfileFactor S.slow :=
                  mul_le_mul_of_nonneg_left hterm (norm_nonneg _)
            _ < min L.profileRadius S.profileRadius / 2 := by
                  simpa [passageProfileFactor] using hamp
            _ < L.profileRadius := hmin
        by_cases hrneg : r < 0
        · have hsmall :
              ‖passageParameters S p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2
                  (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) *
                (if 0 < additiveSlowWeight S.slow (Fin.castAdd 1 j) then
                  (Real.rpow R (additiveSlowWeight S.slow (Fin.castAdd 1 j) : ℝ) : ℂ) else 1)‖ =
              ‖p.2.2.2.1 j‖ := by
            have hrnegQ : S.slow.exponent j < 0 := by simpa [r] using hrneg
            have hnotpos : ¬ 0 < S.slow.exponent j := by linarith
            rw [hslowSlot, hslowWeight, if_pos hrnegQ, if_neg hnotpos]
            simp
          rw [hsmall]
          have hpow : 1 ≤ (5 : ℝ) ^ |(r : ℝ)| :=
            Real.one_le_rpow (by norm_num) (abs_nonneg _)
          calc
            ‖p.2.2.2.1 j‖ ≤ ‖p.2.2.2.1‖ * 1 := by simpa using hχj
            _ ≤ ‖p.2.2.2.1‖ * (5 : ℝ) ^ |(r : ℝ)| :=
                  mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
            _ < L.profileRadius := hroom
        · have hrposQ : 0 < S.slow.exponent j := by
            dsimp [r] at *
            rcases lt_or_gt_of_ne hrne with h | h
            · exact False.elim (hrneg h)
            · exact h
          have hrpos : 0 < (S.slow.exponent j : ℝ) := by exact_mod_cast hrposQ
          have hpow : Real.rpow (R / ‖p.2.1‖) (S.slow.exponent j : ℝ) ≤
              (5 : ℝ) ^ |(S.slow.exponent j : ℝ)| := by
            rw [abs_of_pos hrpos]
            exact Real.rpow_le_rpow (by positivity) (le_of_lt hratio) hrpos.le
          have hnorm :
              ‖passageParameters S p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2
                  (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) *
                (if 0 < additiveSlowWeight S.slow (Fin.castAdd 1 j) then
                  (Real.rpow R (additiveSlowWeight S.slow (Fin.castAdd 1 j) : ℝ) : ℂ) else 1)‖ =
              ‖p.2.2.2.1 j‖ * Real.rpow (R / ‖p.2.1‖) (S.slow.exponent j : ℝ) := by
            rw [hslowSlot, hslowWeight]
            simp only [if_neg (not_lt.mpr (le_of_lt hrposQ)), if_pos hrposQ]
            rw [mul_assoc, norm_mul, passagePositiveScale_norm
              (S.slow.exponent j) hQpos hRpos]
          rw [hnorm]
          calc
            ‖p.2.2.2.1 j‖ * Real.rpow (R / ‖p.2.1‖) (S.slow.exponent j : ℝ)
                ≤ ‖p.2.2.2.1‖ * Real.rpow (R / ‖p.2.1‖) (S.slow.exponent j : ℝ) :=
                  mul_le_mul_of_nonneg_right hχj (Real.rpow_nonneg (by positivity) _)
            _ ≤ ‖p.2.2.2.1‖ * (5 : ℝ) ^ |(S.slow.exponent j : ℝ)| :=
                  mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
            _ < L.profileRadius := by simpa only [r] using hroom
    | right k =>
        have hk : k = (0 : Fin 1) := Subsingleton.elim _ _
        subst k
        rw [hcorrectionSlot, hcorrectionWeight]
        simp only [if_neg (by norm_num : ¬ (0 : ℚ) < -1), mul_one, norm_mul,
          norm_one]
        have hcorrection : ‖p.2.2.1‖ < L.profileRadius := by
          have hδhalf : ‖p.2.2.1‖ < L.profileRadius / 2 :=
            lt_of_lt_of_le h.correction (min_le_right _ _)
          linarith [hδhalf, L.profileRadius_positive]
        exact hcorrection
  have hparameters :
      ‖fun i : Fin S.ordinaryDimension =>
        passageParameters S p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2
            (Fin.natAdd (S.slow.count + 1) i) - complexify S.parameterCenter i‖ <
        L.parameterRadius := by
    have hparametersEq :
        (fun i : Fin S.ordinaryDimension =>
          passageParameters S p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2
              (Fin.natAdd (S.slow.count + 1) i) - complexify S.parameterCenter i) =
          p.2.2.2.2.2 - complexify S.parameterCenter := by
      funext i
      simp [passageParameters, Fin.append_right]
    rw [hparametersEq]
    exact h.parameters
  change
    (‖fun i : Fin (S.slow.count + 1) =>
      passageParameters S p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2
          (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ <
      L.profileRadius) ∧
    (‖fun i : Fin S.ordinaryDimension =>
      passageParameters S p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2
          (Fin.natAdd (S.slow.count + 1) i) - complexify S.parameterCenter i‖ <
      L.parameterRadius)
  exact ⟨hslow, hparameters⟩

end Hilbert16.AdditiveA
