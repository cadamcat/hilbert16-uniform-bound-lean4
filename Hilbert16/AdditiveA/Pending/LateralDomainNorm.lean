import Hilbert16.AdditiveA.LateralParts
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
/-! # The standard extended polygons avoid a disk of radius comparable to the inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Unfold `AdditiveLateralGeometry.domain`, `additiveExtendedPolygon`,
`additivePolygon` and rewrite the standard constants from `hG` (factor 9, tilt
1/16, obstacle 1/128, vertex radius 1/16). Note `1 < q` (from `G.threshold_large`)
and `R > 4 q`. Polygon case: if `q / 256 ≤ |w.re|` then
`q / 256 < ‖w‖` unless equality, so split instead on `q / 128 ≤ |w.re|`
(then `‖w‖ ≥ |w.re| ≥ q / 128 > q / 256`, `Complex.abs_re_le_norm`); otherwise
`± w.im > q / 128 - |w.re| / 16 > q / 128 - q / 2048 > q / 256` and
`‖w‖ ≥ |w.im|` (`Complex.abs_im_le_norm`). Ball cases: `‖w‖ ≥ 9 R - 1 / 16 > q`
by `norm_sub_norm_le` with the center of norm `9 R`. -/
/-- Every point of a standard extended polygon has modulus above `q / 256`.
Source: `06-additive.tex:193–213`. -/
theorem lateral_domain_norm (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) (w : ℂ)
    (hw : w ∈ G.domain upper q R) : q / 256 < ‖w‖ := by
  rcases hG with ⟨hfactor, _, htilt, hobstacle, hvertex, _⟩
  have hq1 : 1 < q := G.threshold_large.trans hq
  have hqpos : 0 < q := by linarith
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon at hw
  rcases hw with hw | hright
  · rcases hw with hpoly | hleft
    · simp only [additivePolygon, Set.mem_setOf_eq] at hpoly
      rcases hpoly with ⟨_, _, _, him⟩
      rw [htilt, hobstacle] at him
      have himNorm : q / 128 - |w.re| / 16 < (if upper then w.im else -w.im) := by
        convert him using 1 <;> ring
      by_cases hRe : q / 128 ≤ |w.re|
      · calc
          q / 256 < q / 128 := by linarith
          _ ≤ |w.re| := hRe
          _ ≤ ‖w‖ := Complex.abs_re_le_norm w
      · have hRe' : |w.re| < q / 128 := lt_of_not_ge hRe
        have him' : q / 128 - |w.re| / 16 < |w.im| := by
          cases upper with
          | false =>
              have hle : -w.im ≤ |w.im| := by
                calc
                  -w.im ≤ |-w.im| := le_abs_self _
                  _ = |w.im| := abs_neg _
              exact lt_of_lt_of_le himNorm hle
          | true =>
              exact lt_of_lt_of_le himNorm (le_abs_self _)
        have himLower : q / 128 - q / 2048 < |w.im| := by
          calc
            q / 128 - q / 2048 < q / 128 - |w.re| / 16 := by nlinarith
            _ < |w.im| := him'
        have hconstant : q / 256 < q / 128 - q / 2048 := by nlinarith
        exact lt_trans hconstant (lt_of_lt_of_le himLower (Complex.abs_im_le_norm w))
    · rw [hfactor, hvertex] at hleft
      have hball : dist w (-((9 * R : ℝ) : ℂ)) < 1 / 16 :=
        Metric.mem_ball.mp hleft
      have hdist : ‖(-((9 * R : ℝ) : ℂ)) - w‖ < 1 / 16 := by
        have hsymm : dist (-((9 * R : ℝ) : ℂ)) w < 1 / 16 := by
          simpa [dist_comm] using hball
        simpa [dist_eq_norm] using hsymm
      have hcenter : ‖-((9 * R : ℝ) : ℂ)‖ = 9 * R := by
        have hRpos : 0 < R := (mul_pos (by norm_num : (0 : ℝ) < 4) hqpos).trans hR
        simp [abs_of_nonneg hRpos.le]
      have hnear : 9 * R - 1 / 16 < ‖w‖ := by
        have htriangle := norm_sub_norm_le (-((9 * R : ℝ) : ℂ)) w
        rw [hcenter] at htriangle
        linarith
      have hlarge : q / 256 < 9 * R - 1 / 16 := by nlinarith
      exact hlarge.trans hnear
  · rw [hfactor, hvertex] at hright
    have hball : dist w ((9 * R : ℝ) : ℂ) < 1 / 16 :=
      Metric.mem_ball.mp hright
    have hdist : ‖((9 * R : ℝ) : ℂ) - w‖ < 1 / 16 := by
      have hsymm : dist ((9 * R : ℝ) : ℂ) w < 1 / 16 := by
        simpa [dist_comm] using hball
      simpa [dist_eq_norm] using hsymm
    have hcenter : ‖((9 * R : ℝ) : ℂ)‖ = 9 * R := by
      have hRpos : 0 < R := (mul_pos (by norm_num : (0 : ℝ) < 4) hqpos).trans hR
      simp [abs_of_nonneg hRpos.le]
    have hnear : 9 * R - 1 / 16 < ‖w‖ := by
      have htriangle := norm_sub_norm_le ((9 * R : ℝ) : ℂ) w
      rw [hcenter] at htriangle
      linarith
    have hlarge : q / 256 < 9 * R - 1 / 16 := by nlinarith
    exact hlarge.trans hnear

end Hilbert16.AdditiveA
