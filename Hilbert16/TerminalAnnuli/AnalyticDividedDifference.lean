import Mathlib.Analysis.Analytic.Basic
import Hilbert16.TerminalAnnuli.DividedDifferenceSeries
/-!
# Jointly analytic divided differences

An analytic function admits a linear factor for its two-point difference,
with analytic dependence on both points. The factor is obtained by summing
homogeneous divided differences of its convergent series.
-/

namespace Hilbert16.TerminalAnnuli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Filter
open scoped Topology

/-- The two-point difference of an analytic function has a jointly analytic linear factor. -/
theorem exists_analyticDividedDifference {f : E → ℝ}
    (hf : AnalyticAt ℝ f 0) :
    ∃ G : E × E → (E →L[ℝ] ℝ),
      AnalyticAt ℝ G 0 ∧
      ∀ᶠ z in 𝓝 (0 : E × E),
        f z.2 - f z.1 = G z (z.2 - z.1) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hr, hq⟩ := exists_dividedDifferenceSeries p
  have hG := q.hasFPowerSeriesOnBall (hp.radius_pos.trans_le hr)
  have hfst : Tendsto (fun z : E × E => z.1) (𝓝 0) (𝓝 0) :=
    continuous_fst.tendsto 0
  have hsnd : Tendsto (fun z : E × E => z.2) (𝓝 0) (𝓝 0) :=
    continuous_snd.tendsto 0
  have hp_sum : ∀ᶠ x in 𝓝 (0 : E),
      HasSum (fun d : ℕ => p d (fun _ => x)) (f x) := by
    simpa only [sub_zero] using hp.eventually_hasSum_sub
  refine ⟨q.sum, hG.analyticAt, ?_⟩
  filter_upwards [hfst.eventually hp_sum,
    hsnd.eventually hp_sum, hG.eventually_hasSum_sub] with z hx hy hz
  have hdiff : HasSum
      (fun d : ℕ => p (d + 1) (fun _ => z.2) - p (d + 1) (fun _ => z.1))
      (f z.2 - f z.1) := by
    simpa only [sub_zero, Finset.sum_range_one, hp.coeff_zero, sub_self] using
      (hasSum_nat_add_iff' 1).2 (hy.sub hx)
  have hfactor : HasSum
      (fun d : ℕ => q d (fun _ => z) (z.2 - z.1)) (q.sum z (z.2 - z.1)) := by
    simpa only [sub_zero, ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ ℝ (z.2 - z.1)).hasSum hz
  have hdiff' : HasSum
      (fun d : ℕ => q d (fun _ => z) (z.2 - z.1)) (f z.2 - f z.1) := by
    convert hdiff using 1
    funext d
    exact ((hq d).2 z.1 z.2).symm
  exact hdiff'.unique hfactor

#print axioms exists_analyticDividedDifference

end Hilbert16.TerminalAnnuli
