import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.HighNormalDomain
import Hilbert16.MixedLayers.Rooms
/-! # Fixed coefficient margins inside the doubled box -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem exists_coefficient_ball_radius {S : MixedSpec} (G : MixedTreeCoefficients S) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ q : (ℂ × ℂ) × MixedCoefficientPoint S,
      q.2 ∈ mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude)
        (5 / 4 * (mixedTreeSize G).inputRadius) (5 / 4 * (mixedTreeSize G).parameterRadius) →
      ∀ q' ∈ Metric.ball q r,
        q'.1 ∈ Metric.ball q.1 1 ∧
        q'.2 ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
          (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius) := by
  let r := min 1 (min ((mixedTreeSize G).amplitude / 4)
    (min ((mixedTreeSize G).inputRadius / 4) ((mixedTreeSize G).parameterRadius / 4)))
  have hA := (mixedTreeSize G).amplitude_positive
  have hI := (mixedTreeSize G).input_positive
  have hP := (mixedTreeSize G).parameter_positive
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min one_pos (lt_min (by positivity)
      (lt_min (by positivity) (by positivity)))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrA : r ≤ (mixedTreeSize G).amplitude / 4 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hrI : r ≤ (mixedTreeSize G).inputRadius / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrP : r ≤ (mixedTreeSize G).parameterRadius / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r, hr, hr1, ?_⟩
  intro q hq q' hq'
  have hd : ‖q' - q‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hq'
  have hclock : ‖q'.1 - q.1‖ < 1 := ((norm_fst_le (q' - q)).trans_lt hd).trans_le hr1
  refine ⟨by simpa only [Metric.mem_ball, dist_eq_norm] using hclock, ?_⟩
  have hcoeff : ‖q'.2 - q.2‖ < r := (norm_snd_le (q' - q)).trans_lt hd
  have h1 : ‖q'.2.1 - q.2.1‖ < r := (norm_fst_le (q'.2 - q.2)).trans_lt hcoeff
  have h2 : ‖q'.2.2.1 - q.2.2.1‖ < r :=
    ((norm_fst_le (q'.2 - q.2).2).trans (norm_snd_le (q'.2 - q.2))).trans_lt hcoeff
  have h3 : ‖q'.2.2.2.1 - q.2.2.2.1‖ < r :=
    ((norm_fst_le (q'.2 - q.2).2.2).trans
      ((norm_snd_le (q'.2 - q.2).2).trans (norm_snd_le (q'.2 - q.2)))).trans_lt hcoeff
  have h4 : ‖q'.2.2.2.2 - q.2.2.2.2‖ < r :=
    ((norm_snd_le (q'.2 - q.2).2.2).trans
      ((norm_snd_le (q'.2 - q.2).2).trans (norm_snd_le (q'.2 - q.2)))).trans_lt hcoeff
  have hnorm1 := norm_le_insert' q'.2.1 q.2.1
  have hnorm2 := norm_le_insert' q'.2.2.1 q.2.2.1
  have hnorm3 : ‖q'.2.2.2.1 - (S.stateCenter : ℂ)‖ ≤
      ‖q.2.2.2.1 - (S.stateCenter : ℂ)‖ + ‖q'.2.2.2.1 - q.2.2.2.1‖ := by
    have heq : (q'.2.2.2.1 - (S.stateCenter : ℂ)) - (q.2.2.2.1 - (S.stateCenter : ℂ)) =
        q'.2.2.2.1 - q.2.2.2.1 := by abel
    simpa only [heq] using norm_le_insert'
      (q'.2.2.2.1 - (S.stateCenter : ℂ)) (q.2.2.2.1 - (S.stateCenter : ℂ))
  have hnorm4 : ‖q'.2.2.2.2 - complexify S.parameterCenter‖ ≤
      ‖q.2.2.2.2 - complexify S.parameterCenter‖ + ‖q'.2.2.2.2 - q.2.2.2.2‖ := by
    have heq : (q'.2.2.2.2 - complexify S.parameterCenter) -
        (q.2.2.2.2 - complexify S.parameterCenter) = q'.2.2.2.2 - q.2.2.2.2 := by abel
    simpa only [heq] using norm_le_insert'
      (q'.2.2.2.2 - complexify S.parameterCenter) (q.2.2.2.2 - complexify S.parameterCenter)
  exact ⟨by linarith [hq.1], by linarith [hq.2.1], by linarith [hq.2.2.1], by linarith [hq.2.2.2]⟩

end Hilbert16.MixedLayers.MixedSepExpansion
