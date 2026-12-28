import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.SmallWeightRoomNorm
import Hilbert16.MixedLayers.Pending.TreeWeightScaleMixedTreeEventCountLeFastDegree
import Hilbert16.MixedLayers.Pending.TreeWeightScaleMixedTreeWeightScale
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.TreeTermBound
/-! # A summable contour majorant on the comparable coefficient box -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem weight_mul_contour_le {S : MixedSpec} (G : MixedTreeCoefficients S)
    (T : OrderedMixedTree S) (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
      (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius)) :
    ‖T.weight x‖ * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
      (T.eventCount.factorial : ℝ)) ≤
        mixedContourBase (mixedRoomData S) * (G.majorant T / (T.eventCount.factorial : ℝ)) := by
  let Kc := mixedContourBase (mixedRoomData S)
  have hKc : 1 ≤ Kc := one_le_mixedContourBase _
  have hKpos : 0 < Kc := by linarith
  have hM := G.majorant_nonnegative T
  let lam : ℝ := 64 * Kc
  have hlam : 64 ≤ lam := by dsimp [lam]; linarith
  have hlampos : 0 < lam := by linarith
  have hroom : x ∈ mixedSmallCoefficientRoom G lam := by
    have hA : 2 * G.amplitude / lam = 2 * (mixedTreeSize G).amplitude := by
      change 2 * G.amplitude / (64 * Kc) = 2 * (1 / (64 * Kc) * G.amplitude)
      ring
    have hI : 2 * G.inputRadius / lam = 2 * (mixedTreeSize G).inputRadius := by
      change 2 * G.inputRadius / (64 * Kc) = 2 * (1 / (64 * Kc) * G.inputRadius)
      ring
    have hP : 2 * G.parameterRadius / lam = 2 * (mixedTreeSize G).parameterRadius := by
      change 2 * G.parameterRadius / (64 * Kc) = 2 * (1 / (64 * Kc) * G.parameterRadius)
      ring
    simpa only [mixedSmallCoefficientRoom, hA, hI, hP] using hx
  have hw := mixedTree_weight_small_room_bound G lam hlam mixedTree_weight_scale
    mixedTree_eventCount_le_fastDegree T x hroom
  have hfactor : 1 ≤ 1 + 4 / S.fastLower := by
    have := S.fastLower_positive
    exact le_add_of_nonneg_right (by positivity)
  have hden : lam ^ T.eventCount ≤ (lam * (1 + 4 / S.fastLower)) ^ T.eventCount := by
    apply pow_le_pow_left₀ hlampos.le
    nlinarith
  have hw' : ‖T.weight x‖ ≤ G.majorant T / lam ^ T.eventCount :=
    hw.trans (div_le_div_of_nonneg_left (G.majorant_nonnegative T) (by positivity) hden)
  have hfac : (0 : ℝ) < T.eventCount.factorial := by positivity
  change ‖T.weight x‖ * (Kc ^ (T.eventCount + 1) / _) ≤ Kc * (G.majorant T / _)
  calc _ ≤ G.majorant T / lam ^ T.eventCount * (Kc ^ (T.eventCount + 1) / _) :=
      mul_le_mul_of_nonneg_right hw' (by positivity)
    _ = Kc * (G.majorant T / (T.eventCount.factorial : ℝ)) * (Kc / lam) ^ T.eventCount := by
      rw [div_pow, pow_succ]
      field_simp
    _ ≤ Kc * (G.majorant T / (T.eventCount.factorial : ℝ)) * 1 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_one₀ (by positivity)
      rw [div_le_one hlampos]
      dsimp [lam]
      linarith
    _ = _ := mul_one _

theorem weight_mul_contour_summable {S : MixedSpec} (G : MixedTreeCoefficients S)
    (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
      (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius)) :
    Summable (fun T : OrderedMixedTree S => ‖T.weight x‖ *
      (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ))) := by
  have hKpos : 0 < mixedContourBase (mixedRoomData S) :=
    lt_of_lt_of_le zero_lt_one (one_le_mixedContourBase _)
  exact (G.summable.mul_left _).of_nonneg_of_le (fun T => by positivity)
    (fun T => weight_mul_contour_le G T x hx)

end Hilbert16.MixedLayers.MixedSepExpansion
