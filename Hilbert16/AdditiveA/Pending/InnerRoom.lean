import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.PrimitiveModels
/-! # The inner clock in the inner room of fitting frozen moduli -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : AdditiveASpec}

/- Proof sketch. Let `σ = if upper then 1 else -1`, `t = tilt`, `o = obstacle < t/4`,
`f = factor > 8`. `re q > θ ≥ 1`. Moduli: `4‖q‖ < 5q'` and `4q' < 5‖q‖` give
`q'/2 < ‖q‖ < 2q'`. Polygon: `‖q‖ < ‖Q‖/4 < R/6 < f R`, so `|re q| < fR` and
`|im q| ≤ ‖q‖ < slope (fR - |re q|)` (`slope > 2`). Obstacle `o q' - t |re q| < σ im q`:
if `σ im q ≥ 0`, `σ im q + t re q ≥ t (re q + σ im q) ≥ t ‖q‖ > (4t/5) q' > o q'`; if
`-ε re q < σ im q < 0`, `σ im q + t re q > (t - ε) re q ≥ (63t/64) ‖q‖ / (1 + ε) > o q'`
(`‖q‖ ≤ re q + |im q| ≤ (1 + ε) re q`). -/
/-- The inner clock of a clock room lies in the inner room of fitting frozen
moduli. Source: `06-additive.tex:193–213`. -/
theorem inner_mem_innerRoom (L : AdditiveALateralLinearization S) {θ s ε : ℝ} (hθ : 1 ≤ θ)
    (hε0 : 0 < ε) (hε : ε ≤ L.geometry.tilt / 64) {upper : Bool} {q Q : ℂ}
    (hroom : (q, Q) ∈ additiveWideClockRoom θ s ε upper) {q' R : ℝ} (hgood : GoodModuli L q Q q' R) :
    q ∈ L.geometry.innerRoom upper q' R ∧ 0 < q.re := by
  let G := L.geometry
  simp only [additiveWideClockRoom, Set.mem_ofPred_eq] at hroom
  simp only [GoodModuli] at hgood
  rcases hroom with ⟨hθq, hqQ, _, hsector, _⟩
  rcases hgood with ⟨hq'large, hmod₁, hmod₂, hmod₃, _⟩
  let u : ℝ := if upper then q.im else -q.im
  have hu_sector : -(ε * q.re) < u := by simpa [u] using hsector
  have hqpos : 0 < q.re := by linarith [hθ, hθq]
  have hqre_norm : q.re ≤ ‖q‖ := by
    have h := Complex.abs_re_le_norm q
    rwa [abs_of_pos hqpos] at h
  have hqnormpos : 0 < ‖q‖ := lt_of_lt_of_le hqpos hqre_norm
  have hq'pos : 0 < q' := by
    have h := (le_max_left (1 : ℝ) G.threshold).trans_lt hq'large
    linarith
  have hq_half : q' / 2 < ‖q‖ := by nlinarith [hmod₂]
  have hq_twice : ‖q‖ < 2 * q' := by nlinarith [hmod₁]
  have hnormQpos : 0 < ‖Q‖ := by linarith [hqQ, hqnormpos]
  have hRpos : 0 < R := by linarith [hmod₃, hnormQpos]
  have hq_Rsix : ‖q‖ < R / 5 := by nlinarith [hqQ, hmod₃]
  have hfactorR8 : 8 * R < G.factor * R :=
    mul_lt_mul_of_pos_right G.factor_large hRpos
  have hfactorR : 2 * ‖q‖ < G.factor * R := by
    nlinarith [hq_Rsix, hfactorR8, hRpos]
  have hfactorRpos : 0 < G.factor * R := by
    exact mul_pos (lt_trans (by norm_num) G.factor_large) hRpos
  have hqre_lt_factorR : q.re < G.factor * R := by
    nlinarith [hqre_norm, hfactorR]
  have hgap : ‖q‖ < G.factor * R - |q.re| := by
    rw [abs_of_pos hqpos]
    nlinarith [hqre_norm, hfactorR]
  have hgap_pos : 0 < G.factor * R - |q.re| := lt_trans hqnormpos hgap
  have habsim_eq : |q.im| = |u| := by
    cases upper <;> simp [u]
  have htiltpos : 0 < G.tilt := G.tilt_positive
  have hobstacle : G.obstacle < G.tilt / 4 := G.obstacle_small
  have hq'lt : q' < (5 / 4 : ℝ) * ‖q‖ := by nlinarith [hmod₂]
  have hobstacle_tilt_q' : G.obstacle * q' < (G.tilt / 4) * q' :=
    mul_lt_mul_of_pos_right hobstacle hq'pos
  have htiltquarter_pos : 0 < G.tilt / 4 := by positivity
  have htiltquarter_q' : (G.tilt / 4) * q' < G.tilt * ‖q‖ := by
    calc
      (G.tilt / 4) * q' < (G.tilt / 4) * ((5 / 4 : ℝ) * ‖q‖) :=
        mul_lt_mul_of_pos_left hq'lt htiltquarter_pos
      _ = (5 / 16 : ℝ) * (G.tilt * ‖q‖) := by ring
      _ < G.tilt * ‖q‖ := by
        have hpos := mul_pos htiltpos hqnormpos
        nlinarith
  have hobstacle_norm : G.obstacle * q' < G.tilt * ‖q‖ :=
    lt_trans hobstacle_tilt_q' htiltquarter_q'
  change (q ∈ G.innerRoom upper q' R) ∧ 0 < q.re
  constructor
  · change q ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q' R upper ∧
      q' / 2 < ‖q‖ ∧ ‖q‖ < 2 * q'
    refine ⟨?_, hq_half, hq_twice⟩
    change -G.factor * R < q.re ∧ q.re < G.factor * R ∧
      |q.im| < G.slope * (G.factor * R - |q.re|) ∧
      G.obstacle * q' - G.tilt * |q.re| < (if upper then q.im else -q.im)
    refine ⟨?_, hqre_lt_factorR, ?_, ?_⟩
    · nlinarith [hfactorRpos, hqpos]
    · have him_le : |q.im| ≤ ‖q‖ := Complex.abs_im_le_norm q
      have htwo_gap : 2 * (G.factor * R - |q.re|) <
          G.slope * (G.factor * R - |q.re|) :=
        mul_lt_mul_of_pos_right G.slope_large hgap_pos
      calc
        |q.im| ≤ ‖q‖ := him_le
        _ < 2 * (G.factor * R - |q.re|) := by nlinarith [hgap]
        _ < G.slope * (G.factor * R - |q.re|) := htwo_gap
    · by_cases hu_nonneg : 0 ≤ u
      · have habsim : |q.im| = u := by
          rw [habsim_eq, abs_of_nonneg hu_nonneg]
        have hnorm_sum : ‖q‖ ≤ q.re + u := by
          calc
            ‖q‖ ≤ |q.re| + |q.im| := Complex.norm_le_abs_re_add_abs_im q
            _ = q.re + u := by rw [abs_of_pos hqpos, habsim]
        have htilt_le_one : G.tilt ≤ 1 := by linarith [G.tilt_small]
        have htiltu : G.tilt * u ≤ u := by
          calc
            G.tilt * u ≤ 1 * u := mul_le_mul_of_nonneg_right htilt_le_one hu_nonneg
            _ = u := by ring
        have htarget : G.obstacle * q' < G.tilt * q.re + u := by
          calc
            G.obstacle * q' < G.tilt * ‖q‖ := hobstacle_norm
            _ ≤ G.tilt * (q.re + u) := mul_le_mul_of_nonneg_left hnorm_sum htiltpos.le
            _ = G.tilt * q.re + G.tilt * u := by ring
            _ ≤ G.tilt * q.re + u := add_le_add_right htiltu _
        rw [abs_of_pos hqpos]
        linarith
      · have hu_neg : u < 0 := lt_of_not_ge hu_nonneg
        have habsim : |q.im| < ε * q.re := by
          rw [habsim_eq, abs_of_nonpos hu_neg.le]
          linarith [hu_sector]
        have hnorm_sum : ‖q‖ ≤ q.re + |q.im| := by
          calc
            ‖q‖ ≤ |q.re| + |q.im| := Complex.norm_le_abs_re_add_abs_im q
            _ = q.re + |q.im| := by rw [abs_of_pos hqpos]
        have hnorm_bound : ‖q‖ < (1 + ε) * q.re := by
          calc
            ‖q‖ ≤ q.re + |q.im| := hnorm_sum
            _ < q.re + ε * q.re := by linarith [habsim]
            _ = (1 + ε) * q.re := by ring
        have hεsmall : ε < 1 / 512 := by
          calc
            ε ≤ G.tilt / 64 := hε
            _ < (1 / 8 : ℝ) / 64 :=
              div_lt_div_of_pos_right G.tilt_small (by norm_num)
            _ = 1 / 512 := by norm_num
        have hcoefficient : (5 / 16 : ℝ) * (1 + ε) < 63 / 64 := by
          calc
            (5 / 16 : ℝ) * (1 + ε) < (5 / 16 : ℝ) * (1 + 1 / 512) :=
              mul_lt_mul_of_pos_left (by linarith [hεsmall]) (by norm_num)
            _ < 63 / 64 := by norm_num
        have htiltminus : (63 / 64 : ℝ) * G.tilt ≤ G.tilt - ε := by
          calc
            (63 / 64 : ℝ) * G.tilt = G.tilt - G.tilt / 64 := by ring
            _ ≤ G.tilt - ε := sub_le_sub_left hε G.tilt
        have hscaled : (5 / 16 : ℝ) * G.tilt * ((1 + ε) * q.re) <
            (G.tilt - ε) * q.re := by
          have hmul := mul_lt_mul_of_pos_right hcoefficient (mul_pos htiltpos hqpos)
          calc
            (5 / 16 : ℝ) * G.tilt * ((1 + ε) * q.re) =
                ((5 / 16 : ℝ) * (1 + ε)) * (G.tilt * q.re) := by ring
            _ < (63 / 64 : ℝ) * (G.tilt * q.re) := hmul
            _ = ((63 / 64 : ℝ) * G.tilt) * q.re := by ring
            _ ≤ (G.tilt - ε) * q.re :=
              mul_le_mul_of_nonneg_right htiltminus hqpos.le
        have hobs_small : G.obstacle * q' < (G.tilt - ε) * q.re := by
          calc
            G.obstacle * q' < (G.tilt / 4) * q' := hobstacle_tilt_q'
            _ < (G.tilt / 4) * ((5 / 4 : ℝ) * ‖q‖) :=
              mul_lt_mul_of_pos_left hq'lt htiltquarter_pos
            _ = (5 / 16 : ℝ) * G.tilt * ‖q‖ := by ring
            _ < (5 / 16 : ℝ) * G.tilt * ((1 + ε) * q.re) :=
              mul_lt_mul_of_pos_left hnorm_bound (by positivity)
            _ < (G.tilt - ε) * q.re := hscaled
        have htarget : G.obstacle * q' < G.tilt * q.re + u := by
          calc
            G.obstacle * q' < (G.tilt - ε) * q.re := hobs_small
            _ < G.tilt * q.re + u := by linarith [hu_sector]
        rw [abs_of_pos hqpos]
        linarith
  · exact hqpos

end Hilbert16.AdditiveA
