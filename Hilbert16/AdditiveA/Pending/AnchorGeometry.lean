import Hilbert16.AdditiveA.FormalLateral
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
/-! # Working points of an outer anchor seen from a smaller anchor -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem additivePolygon_closedBall_subset (G : AdditiveLateralGeometry)
    {upper : Bool} {q R Rt : ℝ} (hRt : 0 < Rt) :
    additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∩
      Metric.closedBall (0 : ℂ) Rt ⊆
        additivePolygon G.factor G.slope G.obstacle G.tilt q Rt upper := by
  intro ζ hζ
  rcases hζ with ⟨hpoly, hball⟩
  change -G.factor * R < ζ.re ∧ ζ.re < G.factor * R ∧
    |ζ.im| < G.slope * (G.factor * R - |ζ.re|) ∧
    G.obstacle * q - G.tilt * |ζ.re| < (if upper then ζ.im else -ζ.im) at hpoly
  have hnorm : ‖ζ‖ ≤ Rt := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hball
  have hre : |ζ.re| ≤ Rt := (Complex.abs_re_le_norm ζ).trans hnorm
  have him : |ζ.im| ≤ Rt := (Complex.abs_im_le_norm ζ).trans hnorm
  have hfactor : 8 * Rt < G.factor * Rt :=
    mul_lt_mul_of_pos_right G.factor_large hRt
  have hdiamond : 7 * Rt < G.factor * Rt - |ζ.re| := by
    have := abs_nonneg ζ.re
    nlinarith
  have hdiamond_pos : 0 < G.factor * Rt - |ζ.re| := by
    nlinarith [hdiamond]
  have hslope := mul_lt_mul_of_pos_right G.slope_large hdiamond_pos
  have himbound : Rt < G.slope * (G.factor * Rt - |ζ.re|) := by
    nlinarith [hdiamond, hslope]
  have hfactorRt : Rt < G.factor * Rt := by nlinarith [hfactor]
  change -G.factor * Rt < ζ.re ∧ ζ.re < G.factor * Rt ∧
    |ζ.im| < G.slope * (G.factor * Rt - |ζ.re|) ∧
    G.obstacle * q - G.tilt * |ζ.re| < (if upper then ζ.im else -ζ.im)
  refine ⟨?_, ?_, ?_, hpoly.2.2.2⟩
  · have hre_lower := (abs_le.mp hre).1
    nlinarith [hfactorRt]
  · have hre_upper := (abs_le.mp hre).2
    nlinarith [hfactorRt]
  · exact lt_of_le_of_lt him himbound

/- Proof sketch. First `polygon q R ∩ closedBall 0 Rt ⊆ polygon q Rt` for `0 < Rt ≤ R`:
for `‖ζ‖ ≤ Rt`, `|re ζ| ≤ Rt < factor Rt` (`factor > 8`), and
`|im ζ| ≤ Rt < slope (factor Rt - |re ζ|)` since `slope > 2`, `factor Rt - |re ζ| ≥ 7 Rt`; the
obstacle condition does not involve the anchor. The inner clock has `‖z‖ < 2 q < Rt`. In the case
`Rt = R` everything is given (the smaller ball is inside the padding ball). Otherwise
`‖w‖ ≤ Rt / 2`, and points of the ball of radius `min (padding / 2) (1 / 2) ‖w‖` about `w` lie
in the padding ball (so in `polygon q R`) and have modulus at most `3 ‖w‖ / 2 ≤ Rt`. -/
/-- A working point of anchor `R` whose lateral variable is small against
`Rt ≤ R` (or `Rt = R`) is a padded point of anchor `Rt`. -/
theorem anchor_change_geometry (G : AdditiveLateralGeometry) {upper : Bool} {q R Rt : ℝ}
    (hq : 1 < q) (hRt : 4 * q < Rt) (hRtR : Rt ≤ R) {z w : ℂ} (hz : z ∈ G.innerRoom upper q R)
    (hw : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper)
    (hball : ball w (G.padding / 2 * ‖w‖) ⊆
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper)
    (hsmall : Rt = R ∨ 2 * ‖w‖ ≤ Rt) :
    z ∈ G.innerRoom upper q Rt ∧
      w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q Rt upper ∧
      ball w (min (G.padding / 2) (1 / 2) * ‖w‖) ⊆
        additivePolygon G.factor G.slope G.obstacle G.tilt q Rt upper := by
  have hRtpos : 0 < Rt := by nlinarith
  have hsmallClock : ‖z‖ ≤ Rt := by
    have hzlt : ‖z‖ < 2 * q := hz.2.2
    nlinarith
  have hzpoly : z ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q Rt upper :=
    additivePolygon_closedBall_subset G hRtpos ⟨hz.1, by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hsmallClock⟩
  have hpadding :
      ball w (min (G.padding / 2) (1 / 2) * ‖w‖) ⊆
        additivePolygon G.factor G.slope G.obstacle G.tilt q Rt upper := by
    intro x hx
    have hdistSmall : dist x w < min (G.padding / 2) (1 / 2) * ‖w‖ := by
      simpa [Metric.mem_ball] using hx
    have hdistPadding : dist x w < G.padding / 2 * ‖w‖ := by
      apply lt_of_lt_of_le hdistSmall
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
    have hxPadding : x ∈ ball w (G.padding / 2 * ‖w‖) :=
      Metric.mem_ball.mpr hdistPadding
    have hxR : x ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper :=
      hball hxPadding
    rcases hsmall with hRtR | hnormw
    · subst Rt
      simpa using hxR
    · have hdistHalf : dist x w < (1 / 2 : ℝ) * ‖w‖ := by
        apply lt_of_lt_of_le hdistSmall
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      have hxnorm : ‖x‖ ≤ Rt := by
        have htriangle : ‖x‖ ≤ dist x w + ‖w‖ := by
          simpa [dist_eq_norm, norm_sub_rev] using norm_add_le (x - w) w
        nlinarith [norm_nonneg w]
      exact additivePolygon_closedBall_subset G hRtpos ⟨hxR, by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hxnorm⟩
  have hwRt : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q Rt upper := by
    rcases hsmall with hRtR | hnormw
    · subst Rt
      exact hw
    · have hwNorm : ‖w‖ ≤ Rt := by linarith
      exact additivePolygon_closedBall_subset G hRtpos ⟨hw, by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hwNorm⟩
  exact ⟨⟨hzpoly, hz.2.1, hz.2.2⟩,
    hwRt, hpadding⟩

end Hilbert16.AdditiveA
