import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.TreeWeightScaleMixedTreeEventCountLeFastDegree
import Hilbert16.MixedLayers.Pending.TreeWeightScaleMixedTreeWeightScale
import Hilbert16.MixedLayers.Rooms
/-! # Absorbing contour growth in tree weights -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem weight_bound {S : MixedSpec} (G : MixedTreeCoefficients S)
    (T : OrderedMixedTree S) (x : MixedCoefficientPoint S) (hx : x ∈ mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude)
      (4 * (mixedTreeSize G).inputRadius) (4 * (mixedTreeSize G).parameterRadius)) :
    ‖T.weight x‖ ≤ G.majorant T / (64 * mixedContourBase (mixedRoomData S)) ^ T.eventCount := by
  have hK1 : 1 ≤ mixedContourBase (mixedRoomData S) := one_le_mixedContourBase _
  have hfr : mixedRoomFraction (mixedRoomData S) * (64 * mixedContourBase (mixedRoomData S)) = 1 := by
    unfold mixedRoomFraction
    have : (0 : ℝ) < mixedContourBase (mixedRoomData S) := by linarith
    field_simp
  set lam : ℝ := 64 * mixedContourBase (mixedRoomData S) with hlam
  have hlampos : 0 < lam := by rw [hlam]; linarith
  set y : MixedCoefficientPoint S := ((lam : ℂ) • x.1, (lam : ℂ) • x.2.1, x.2.2.1, x.2.2.2) with hy
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hybox : y ∈ mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius)
      (4 * G.parameterRadius) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ‖(lam : ℂ) • x.1‖ < 4 * G.amplitude
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlampos]
      have hA : lam * (4 * (mixedTreeSize G).amplitude) = 4 * G.amplitude := by
        show lam * (4 * (mixedRoomFraction (mixedRoomData S) * G.amplitude)) = 4 * G.amplitude
        linear_combination (4 * G.amplitude) * hfr
      have := mul_lt_mul_of_pos_left h1 hlampos
      linarith
    · show ‖(lam : ℂ) • x.2.1‖ < 4 * G.amplitude
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlampos]
      have hA : lam * (4 * (mixedTreeSize G).amplitude) = 4 * G.amplitude := by
        show lam * (4 * (mixedRoomFraction (mixedRoomData S) * G.amplitude)) = 4 * G.amplitude
        linear_combination (4 * G.amplitude) * hfr
      have := mul_lt_mul_of_pos_left h2 hlampos
      linarith
    · show ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < 4 * G.inputRadius
      have : (mixedTreeSize G).inputRadius = mixedRoomFraction (mixedRoomData S) * G.inputRadius := rfl
      have := G.input_positive
      nlinarith
    · show ‖x.2.2.2 - complexify S.parameterCenter‖ < 4 * G.parameterRadius
      have : (mixedTreeSize G).parameterRadius =
          mixedRoomFraction (mixedRoomData S) * G.parameterRadius := rfl
      have := G.parameter_positive
      nlinarith
  have hws : T.weight y = (lam : ℂ) ^ (∑ p, additiveFastDegree (T.index p)) * T.weight x :=
    mixedTree_weight_scale T (lam : ℂ) x
  have hrd : T.eventCount ≤ ∑ p, additiveFastDegree (T.index p) :=
    mixedTree_eventCount_le_fastDegree T
  have hmaj := G.majorizes T y hybox
  have hfac1 : 1 ≤ (1 + 4 / S.fastLower) ^ T.eventCount := one_le_pow₀ (by
    have := S.fastLower_positive
    have : 0 ≤ 4 / S.fastLower := by positivity
    linarith)
  have hwy : ‖T.weight y‖ ≤ G.majorant T := by
    have := mul_le_mul_of_nonneg_left hfac1 (norm_nonneg (T.weight y))
    linarith
  have hpow : lam ^ T.eventCount ≤ lam ^ (∑ p, additiveFastDegree (T.index p)) :=
    pow_le_pow_right₀ (by linarith) hrd
  have hxy : ‖T.weight y‖ = lam ^ (∑ p, additiveFastDegree (T.index p)) * ‖T.weight x‖ := by
    rw [hws, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlampos]
  rw [le_div_iff₀ (by positivity)]
  have := norm_nonneg (T.weight x)
  calc ‖T.weight x‖ * lam ^ T.eventCount
      ≤ ‖T.weight x‖ * lam ^ (∑ p, additiveFastDegree (T.index p)) :=
        mul_le_mul_of_nonneg_left hpow this
    _ = ‖T.weight y‖ := by rw [hxy]; ring
    _ ≤ G.majorant T := hwy


/-- A contour base no greater than the room scaling is absorbed once per event. -/
theorem weight_contour_bound {S : MixedSpec} (G : MixedTreeCoefficients S)
    (T : OrderedMixedTree S) (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude)
      (4 * (mixedTreeSize G).inputRadius) (4 * (mixedTreeSize G).parameterRadius))
    {R : ℝ} (hR : 0 ≤ R) (hRle : R ≤ 64 * mixedContourBase (mixedRoomData S)) :
    ‖T.weight x‖ * (R ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) ≤
      R * (G.majorant T / (T.eventCount.factorial : ℝ)) := by
  have hw := weight_bound G T x hx
  have hK : 1 ≤ mixedContourBase (mixedRoomData S) := one_le_mixedContourBase _
  have hmaj := G.majorant_nonnegative T
  have hpow : (R / (64 * mixedContourBase (mixedRoomData S))) ^ T.eventCount ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr hRle)
  calc ‖T.weight x‖ * (R ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) ≤
      (G.majorant T / (64 * mixedContourBase (mixedRoomData S)) ^ T.eventCount) *
        (R ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    _ = R * (G.majorant T / (T.eventCount.factorial : ℝ)) *
        (R / (64 * mixedContourBase (mixedRoomData S))) ^ T.eventCount := by
      rw [div_pow, pow_succ]
      ring
    _ ≤ R * (G.majorant T / (T.eventCount.factorial : ℝ)) :=
      mul_le_of_le_one_right (by positivity) hpow

/-- The tree majorant also controls a weighted Taylor coefficient. -/
theorem weight_coefficient_bound {S : MixedSpec} (G : MixedTreeCoefficients S)
    (T : OrderedMixedTree S) (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude)
      (4 * (mixedTreeSize G).inputRadius) (4 * (mixedTreeSize G).parameterRadius))
    {R M ρ : ℝ} (hR : 0 ≤ R) (hRle : R ≤ 64 * mixedContourBase (mixedRoomData S))
    (hM : 0 ≤ M) (hρ : 0 < ρ) (q : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ M * (R ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) / ρ ^ q) :
    ‖T.weight x * z‖ ≤ (M * R / ρ ^ q) * (G.majorant T / (T.eventCount.factorial : ℝ)) := by
  rw [norm_mul]
  calc ‖T.weight x‖ * ‖z‖ ≤ ‖T.weight x‖ *
      (M * (R ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) / ρ ^ q) :=
      mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    _ = (M / ρ ^ q) * (‖T.weight x‖ *
      (R ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ))) := by ring
    _ ≤ (M / ρ ^ q) * (R * (G.majorant T / (T.eventCount.factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left (weight_contour_bound G T x hx hR hRle) (by positivity)
    _ = _ := by ring

end Hilbert16.MixedLayers.MixedChargeExpansion
