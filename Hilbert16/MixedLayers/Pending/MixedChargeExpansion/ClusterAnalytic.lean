import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedExactCosts
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ClusterEstimate
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.CountableAnalytic
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.WeightBound
import Hilbert16.MixedLayers.Pending.MixedCoefficientBoxOpen
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedRecipe
/-! # Joint analyticity of the weighted cluster coefficients -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def coefficientBox4 {S : MixedSpec} (G : MixedTreeCoefficients S) : Set (MixedCoefficientPoint S) :=
  mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude) (4 * (mixedTreeSize G).inputRadius)
    (4 * (mixedTreeSize G).parameterRadius)

/-- The four-fraction box lies in the majorant box of four tree radii. -/
theorem coefficientBox4_subset {S : MixedSpec} (G : MixedTreeCoefficients S) :
    coefficientBox4 G ⊆ mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius)
      (4 * G.parameterRadius) := by
  intro x hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hfr := mixedRoomFraction_le (mixedRoomData S)
  have ha := G.amplitude_positive
  have hi := G.input_positive
  have hp := G.parameter_positive
  have ea : (mixedTreeSize G).amplitude = mixedRoomFraction (mixedRoomData S) * G.amplitude := rfl
  have ei : (mixedTreeSize G).inputRadius = mixedRoomFraction (mixedRoomData S) * G.inputRadius := rfl
  have ep : (mixedTreeSize G).parameterRadius =
      mixedRoomFraction (mixedRoomData S) * G.parameterRadius := rfl
  have h4a : 4 * (mixedRoomFraction (mixedRoomData S) * G.amplitude) ≤ 4 * G.amplitude := by
    have h : mixedRoomFraction (mixedRoomData S) * G.amplitude ≤ (1 / 32) * G.amplitude :=
      mul_le_mul_of_nonneg_right hfr ha.le
    linarith
  have h4i : 4 * (mixedRoomFraction (mixedRoomData S) * G.inputRadius) ≤ 4 * G.inputRadius := by
    have h : mixedRoomFraction (mixedRoomData S) * G.inputRadius ≤ (1 / 32) * G.inputRadius :=
      mul_le_mul_of_nonneg_right hfr hi.le
    linarith
  have h4p : 4 * (mixedRoomFraction (mixedRoomData S) * G.parameterRadius) ≤
      4 * G.parameterRadius := by
    have h : mixedRoomFraction (mixedRoomData S) * G.parameterRadius ≤ (1 / 32) * G.parameterRadius :=
      mul_le_mul_of_nonneg_right hfr hp.le
    linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩


theorem cluster_sum_analytic {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (G : MixedTreeCoefficients S) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν : ℝ) (hν : 0 ≤ ν) (a q : ℕ) :
    AnalyticOnNhd ℂ (fun z : MixedCoefficientPoint S × ℂ =>
      mixedTreeClusterSum c₀ ν a q z.1 z.2) (coefficientBox4 G ×ˢ univ) := by
  classical
  intro z₀ hz₀
  obtain ⟨hz₀box, -⟩ := hz₀
  set Hb : ℝ := ‖z₀.2‖ + 1 with hHb
  have hHbpos : 0 < Hb := by rw [hHb]; positivity
  have hz₀ball : z₀.2 ∈ Metric.ball (0 : ℂ) Hb := by
    rw [mem_ball_zero_iff, hHb]; linarith
  obtain ⟨-, hcl, -⟩ := mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast
  obtain ⟨ρ, K₁, hρ, hK₁, hT⟩ := hcl ν hν Hb hHbpos
  set K := mixedContourBase (mixedRoomData S) with hK
  have hK0 : (0 : ℝ) ≤ K := by rw [hK]; linarith [one_le_mixedContourBase (mixedRoomData S)]
  set U : Set (MixedCoefficientPoint S × ℂ) := coefficientBox4 G ×ˢ Metric.ball (0 : ℂ) Hb with hUdef
  have hU : IsOpen U := (isOpen_mixedCoefficientBox S _ _ _).prod Metric.isOpen_ball
  have hz₀U : z₀ ∈ U := ⟨hz₀box, hz₀ball⟩
  have hmain : AnalyticOnNhd ℂ (fun z : MixedCoefficientPoint S × ℂ =>
      ∑' T : OrderedMixedTree S,
        (if ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1 then
          T.weight z.1 * mixedClusterCoefficient T.cost c₀ ν q z.2 else 0)) U := by
    refine countable_tsum_analytic (b := fun T : OrderedMixedTree S =>
      K₁ * K / ρ ^ q * (G.majorant T / (T.eventCount.factorial : ℝ))) hU ?_ ?_ ?_
    · intro T
      by_cases hc : ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1
      · simp only [if_pos hc]
        have hw : AnalyticOnNhd ℂ (fun z : MixedCoefficientPoint S × ℂ => T.weight z.1) U :=
          (G.analytic T).comp analyticOnNhd_fst (fun z hz => coefficientBox4_subset G hz.1)
        have hcf : AnalyticOnNhd ℂ
            (fun z : MixedCoefficientPoint S × ℂ => mixedClusterCoefficient T.cost c₀ ν q z.2) U :=
          (hT T hc.1 q).1.comp analyticOnNhd_snd (fun z hz => hz.2)
        exact hw.mul hcf
      · simp only [if_neg hc]
        exact analyticOnNhd_const
    · exact G.summable.mul_left _
    · intro T z hz
      by_cases hc : ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1
      · simp only [if_pos hc]
        exact weight_coefficient_bound G T z.1 hz.1 hK0 (by linarith [one_le_mixedContourBase (mixedRoomData S)]) hK₁ hρ q _ ((hT T hc.1 q).2 z.2 hz.2)
      · simp only [if_neg hc, norm_zero]
        exact mul_nonneg (div_nonneg (mul_nonneg hK₁ hK0) (pow_nonneg hρ.le q))
          (div_nonneg (G.majorant_nonnegative T) (by exact_mod_cast (Nat.factorial_pos _).le))
  have hfun : (fun z : MixedCoefficientPoint S × ℂ =>
      ∑' T : OrderedMixedTree S,
        (if ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1 then
          T.weight z.1 * mixedClusterCoefficient T.cost c₀ ν q z.2 else 0)) =
      fun z : MixedCoefficientPoint S × ℂ => mixedTreeClusterSum c₀ ν a q z.1 z.2 := by
    funext z
    simp only [mixedTreeClusterSum]
  rw [hfun] at hmain
  exact hmain z₀ hz₀U

end Hilbert16.MixedLayers.MixedChargeExpansion
