import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.PrimitiveModels
/-! # Slow profiles along the passage path -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : AdditiveASpec}

/- Proof sketch. Put `w = passagePath …`, `a = ‖q‖`, `B = ‖Q‖`, `N = a + τ' ‖Q - q‖`
(`τ' = actionParameter S τ ∈ [0,1]`). By `passagePath_geometry`, `N/5 ≤ ‖w‖ ≤ 2N` and
`N ≤ a + ‖Q - q‖ ≤ 2a + B ≤ 5B/3` (room: `3a < B`). For an exponent `e` (real, from `ℚ`)
`‖exp (e (log w - log r))‖ = exp (e (log ‖w‖ - log ‖r‖)) = (‖w‖/‖r‖)^e`
(`Complex.norm_exp`, `re` of `Complex.log` is `Real.log ‖·‖`, `Real.rpow_def_of_pos`):
for `e > 0`, `r = Q`: `≤ 4^e ≤ 5^|e|`; for `e < 0`, `r = q`: `(a/‖w‖)^|e| ≤ 5^|e|` since
`‖w‖ ≥ a/5`. Each slot is at most `‖χ‖ 5^|e_j| ≤ ‖χ‖ passageProfileFactor S.slow`
(`pi_norm_le_iff_of_nonneg`, single term of a nonnegative sum). The geometry lemma applies
with the passage room's constants (`h.one_le`, `h.slope_nonneg`, `h.angle_pos`,
`h.angle_le`, `h.deviation_le`, `h.clocks`, `h.correction`, `h.correction_im`). -/
/-- Along the passage path the principal slow profiles are at most the amplitude
times the profile factor. Source: `06-additive.tex:146–158`. -/
theorem passage_profiles_le (L : AdditiveALateralLinearization S) {θ s ε κ : ℝ} {upper : Bool}
    {p : ℂ × ℂ × AdditiveABoundedPoint S} (h : PassageRoom L θ s ε κ upper p) {q' R : ℝ}
    (hgood : GoodModuli L p.1 p.2.1 q' R) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖principalSlowProfiles S p.1 p.2.1 (passagePath S p.1 p.2.2.1 p.2.1 τ) p.2.2.2.1‖ ≤
      ‖p.2.2.2.1‖ * passageProfileFactor S.slow := by
  let w : ℂ := passagePath S p.1 p.2.2.1 p.2.1 τ
  let a : ℝ := ‖p.1‖
  let b : ℝ := ‖p.2.1‖
  have hclock : 3 * a < b := by simpa [a, b] using h.clocks.2.1
  have ha : 0 < a := by
    dsimp [a]
    have hq : 1 < p.1.re := lt_of_le_of_lt h.one_le h.clocks.1
    exact lt_of_lt_of_le (lt_trans zero_lt_one hq) (Complex.re_le_norm p.1)
  have hb : 0 < b := by
    dsimp [b]
    have := hclock
    linarith
  have ht0 : 0 ≤ actionParameter S τ := by
    unfold actionParameter
    split_ifs <;> linarith [hτ.1, hτ.2]
  have ht1 : actionParameter S τ ≤ 1 := by
    unfold actionParameter
    split_ifs <;> linarith [hτ.1, hτ.2]
  obtain ⟨_, _, _, hlow, hhigh, _⟩ :=
    passagePath_geometry (S := S) L h.one_le h.slope_nonneg h.angle_pos h.angle_le
      h.deviation_le h.clocks (lt_of_lt_of_le h.correction (min_le_left _ _))
      h.correction_im h.correction_tilt hgood hτ
  have hwlow : a / 5 ≤ ‖w‖ := by
    have hnonneg : 0 ≤ actionParameter S τ * ‖p.2.1 - p.1‖ :=
      mul_nonneg ht0 (norm_nonneg _)
    have hsum : ‖p.1‖ ≤ ‖p.1‖ + actionParameter S τ * ‖p.2.1 - p.1‖ :=
      le_add_of_nonneg_right hnonneg
    have hsum' := div_le_div_of_nonneg_right hsum (by norm_num : 0 ≤ (5 : ℝ))
    have hsum'' : a / 5 ≤
        (a + actionParameter S τ * ‖p.2.1 - p.1‖) / 5 := by
      simpa [a] using hsum'
    have hlow' : (a + actionParameter S τ * ‖p.2.1 - p.1‖) / 5 ≤ ‖w‖ := by
      simpa [w, a] using hlow
    exact hsum''.trans hlow'
  have hwpos : 0 < ‖w‖ := by
    have : 0 < a / 5 := by positivity
    linarith
  have htri : ‖p.2.1 - p.1‖ ≤ b + a := by
    simpa [a, b] using norm_sub_le p.2.1 p.1
  have hsum_upper : a + actionParameter S τ * ‖p.2.1 - p.1‖ ≤ (5 / 3) * b := by
    calc
      a + actionParameter S τ * ‖p.2.1 - p.1‖ ≤ a + ‖p.2.1 - p.1‖ := by
        calc
          a + actionParameter S τ * ‖p.2.1 - p.1‖ ≤
              a + 1 * ‖p.2.1 - p.1‖ :=
                add_le_add_right
                  (mul_le_mul_of_nonneg_right ht1 (norm_nonneg (p.2.1 - p.1))) a
          _ = a + ‖p.2.1 - p.1‖ := by ring
      _ ≤ a + (b + a) := by nlinarith [htri]
      _ = 2 * a + b := by ring
      _ ≤ (5 / 3) * b := by nlinarith
  have hwhigh : ‖w‖ ≤ 4 * b := by
    calc
      ‖w‖ ≤ 2 * (a + actionParameter S τ * ‖p.2.1 - p.1‖) := by
        simpa [a, w] using hhigh
      _ ≤ 4 * b := by nlinarith [hsum_upper]
  have hfactor_nonneg : 0 ≤ passageProfileFactor S.slow := by
    unfold passageProfileFactor
    positivity
  have hfactor_slot (j : Fin S.slow.count) :
      (5 : ℝ) ^ |((S.slow.exponent j : ℚ) : ℝ)| ≤ passageProfileFactor S.slow := by
    unfold passageProfileFactor
    exact Finset.single_le_sum
      (f := fun i : Fin S.slow.count =>
        (5 : ℝ) ^ |((S.slow.exponent i : ℚ) : ℝ)|)
      (fun i _ => by positivity) (Finset.mem_univ j)
  have hprofileNorm (j : Fin S.slow.count) (r : ℂ) (hr : 0 < ‖r‖) :
      ‖p.2.2.2.1 j * Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
          (Complex.log w - Complex.log r))‖ =
        ‖p.2.2.2.1 j‖ * (‖w‖ / ‖r‖) ^ ((S.slow.exponent j : ℚ) : ℝ) := by
    have hlog :
        ((((S.slow.exponent j : ℚ) : ℂ) * (Complex.log w - Complex.log r)).re) =
          ((S.slow.exponent j : ℚ) : ℝ) * (Real.log ‖w‖ - Real.log ‖r‖) := by
      simp [Complex.log_re]
    rw [norm_mul, Complex.norm_exp, hlog,
      Real.rpow_def_of_pos (div_pos hwpos hr),
      Real.log_div (ne_of_gt hwpos) hr.ne']
    congr 1
    congr 1
    ring
  have hslot (j : Fin S.slow.count) :
      ‖principalSlowProfiles S p.1 p.2.1 w p.2.2.2.1 j‖ ≤
        ‖p.2.2.2.1‖ * (5 : ℝ) ^ |((S.slow.exponent j : ℚ) : ℝ)| := by
    by_cases hneg : S.slow.exponent j < 0
    · let e : ℝ := ((S.slow.exponent j : ℚ) : ℝ)
      have he : e < 0 := by
        dsimp [e]
        exact_mod_cast hneg
      have hratio_pos : 0 < ‖w‖ / a := div_pos hwpos ha
      have hratio_lower : (1 / 5 : ℝ) ≤ ‖w‖ / a := by
        rw [le_div_iff₀ ha]
        nlinarith [hwlow]
      have hpow : (‖w‖ / a) ^ e ≤ (5 : ℝ) ^ |e| := by
        calc
          (‖w‖ / a) ^ e ≤ (1 / 5 : ℝ) ^ e :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hratio_lower he.le
          _ = (5 : ℝ) ^ |e| := by
            rw [abs_of_neg he,
              Real.rpow_def_of_pos (by norm_num : 0 < (1 / 5 : ℝ)),
              Real.rpow_def_of_pos (by norm_num : 0 < (5 : ℝ)),
              Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0),
              Real.log_one]
            congr 1
            ring
      have hnorm := hprofileNorm j p.1 (by simpa [a] using ha)
      have hnorm' :
          ‖p.2.2.2.1 j * Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
              (Complex.log w - Complex.log p.1))‖ =
            ‖p.2.2.2.1 j‖ * (‖w‖ / a) ^ e := by
        simpa [a, e] using hnorm
      calc
        ‖principalSlowProfiles S p.1 p.2.1 w p.2.2.2.1 j‖ =
            ‖p.2.2.2.1 j‖ * (‖w‖ / a) ^ e := by
              simpa [principalSlowProfiles, hneg] using hnorm'
        _ ≤ ‖p.2.2.2.1 j‖ * (5 : ℝ) ^ |e| :=
              mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ ≤ ‖p.2.2.2.1‖ * (5 : ℝ) ^ |e| :=
              mul_le_mul_of_nonneg_right (norm_le_pi_norm p.2.2.2.1 j)
                (Real.rpow_nonneg (by norm_num : 0 ≤ (5 : ℝ)) _)
        _ = ‖p.2.2.2.1‖ * (5 : ℝ) ^ |((S.slow.exponent j : ℚ) : ℝ)| := by
              rfl
    · let e : ℝ := ((S.slow.exponent j : ℚ) : ℝ)
      have he : 0 ≤ e := by
        dsimp [e]
        exact_mod_cast (not_lt.mp hneg)
      have hratio_pos : 0 < ‖w‖ / b := div_pos hwpos hb
      have hratio_upper : ‖w‖ / b ≤ 4 := by
        rw [div_le_iff₀ hb]
        nlinarith [hwhigh]
      have hpow : (‖w‖ / b) ^ e ≤ (5 : ℝ) ^ |e| := by
        calc
          (‖w‖ / b) ^ e ≤ (4 : ℝ) ^ e := Real.rpow_le_rpow hratio_pos.le hratio_upper he
          _ ≤ (5 : ℝ) ^ e := Real.rpow_le_rpow (by norm_num) (by norm_num) he
          _ = (5 : ℝ) ^ |e| := by rw [abs_of_nonneg he]
      have hnorm := hprofileNorm j p.2.1 (by simpa [b] using hb)
      have hnorm' :
          ‖p.2.2.2.1 j * Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
              (Complex.log w - Complex.log p.2.1))‖ =
            ‖p.2.2.2.1 j‖ * (‖w‖ / b) ^ e := by
        simpa [b, e] using hnorm
      calc
        ‖principalSlowProfiles S p.1 p.2.1 w p.2.2.2.1 j‖ =
            ‖p.2.2.2.1 j‖ * (‖w‖ / b) ^ e := by
              simpa [principalSlowProfiles, hneg] using hnorm'
        _ ≤ ‖p.2.2.2.1 j‖ * (5 : ℝ) ^ |e| :=
              mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ ≤ ‖p.2.2.2.1‖ * (5 : ℝ) ^ |e| :=
              mul_le_mul_of_nonneg_right (norm_le_pi_norm p.2.2.2.1 j)
                (Real.rpow_nonneg (by norm_num : 0 ≤ (5 : ℝ)) _)
        _ = ‖p.2.2.2.1‖ * (5 : ℝ) ^ |((S.slow.exponent j : ℚ) : ℝ)| := by
              rfl
  change ‖principalSlowProfiles S p.1 p.2.1 w p.2.2.2.1‖ ≤
    ‖p.2.2.2.1‖ * passageProfileFactor S.slow
  unfold principalSlowProfiles
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (norm_nonneg p.2.2.2.1) hfactor_nonneg)).2
  intro j
  calc
    ‖p.2.2.2.1 j * Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
        (Complex.log w - Complex.log (if S.slow.exponent j < 0 then p.1 else p.2.1)))‖ ≤
      ‖p.2.2.2.1‖ * (5 : ℝ) ^ |((S.slow.exponent j : ℚ) : ℝ)| := by
        simpa [principalSlowProfiles] using hslot j
    _ ≤ ‖p.2.2.2.1‖ * passageProfileFactor S.slow :=
      mul_le_mul_of_nonneg_left (hfactor_slot j) (norm_nonneg _)

end Hilbert16.AdditiveA
