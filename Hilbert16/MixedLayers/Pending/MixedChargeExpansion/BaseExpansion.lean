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
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClockCone
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.FreeTail
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.LowCharges
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.Reconstruction
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.TreeTail
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedRecipe
/-! # Charge expansion of the passage value -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

set_option maxHeartbeats 400000 in
/-- The undifferentiated passage is its finite low-charge sum up to an exponential tail. -/
theorem exists_base_expansion {S : MixedSpec} (G : MixedTreeCoefficients S)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (P : MixedComparablePassage G c₀) (N ε : ℝ) (σ : ℕ) (hN : 0 < N) (hε : 0 < ε) :
    ∃ K₁ L₀ δ : ℝ, 0 < δ ∧ ∀ q ∈
      mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ×ˢ
        mixedCoefficientBox S (3 / 2 * (mixedTreeSize G).amplitude)
          (3 / 2 * (mixedTreeSize G).inputRadius) (3 / 2 * (mixedTreeSize G).parameterRadius),
      L₀ ≤ q.1.1.re → ‖q.1.1‖ ≤ q.1.1.re ^ σ →
      ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ ≤ δ * q.1.1.re →
        ‖P.output q.1 q.2 - ∑ᶠ ν ∈ {ν | ν ∈ mixedMainChargeSet S c₀ ∧ ν < N},
          mixedChargeFunction (mixedComparableComplexRecipe S c₀) c₀ ν q‖ ≤
          K₁ * Real.exp (-((N - ε) * q.1.1.re)) := by
  classical
  let s := (low_charge_finite hc₀ hrates N).toFinset
  have hs : ∀ ν, ν ∈ s ↔ ν ∈ mixedMainChargeSet S c₀ ∧ ν < N := by
    intro ν
    exact Set.Finite.mem_toFinset _
  obtain ⟨Lrec, δrec, hδrec, hrec⟩ := exists_low_charge_reconstruction G hc₀ hrates hfast N
  obtain ⟨T₀, κ₀, d₀, hT₀, hκ₀, hd₀, hdc, hconv, hhigh⟩ :=
    (mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast).1
  obtain ⟨Lc, δc, hLc, hδc, hcone⟩ := polynomial_cone_in_domain c₀ T₀ κ₀ d₀ hκ₀ hd₀ σ
  obtain ⟨Lhi, KN, δhi, hδhi, hhigh⟩ := hhigh N ε σ hε
  let δ := min δrec (min δc (min δhi ε))
  have hδ : 0 < δ := lt_min hδrec (lt_min hδc (lt_min hδhi hε))
  have hδrec' : δ ≤ δrec := min_le_left _ _
  have hδc' : δ ≤ δc := (min_le_right _ _).trans (min_le_left _ _)
  have hδhi' : δ ≤ δhi := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hδε : δ ≤ ε := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  let C := ‖(S.stateCenter : ℂ)‖ + 2 * (mixedTreeSize G).inputRadius
  let KT := max KN 0 * mixedContourBase (mixedRoomData S) *
    (∑' T : OrderedMixedTree S, G.majorant T / (T.eventCount.factorial : ℝ))
  refine ⟨C + KT, max 1 (max Lrec (max Lc Lhi)), δ, hδ, fun q hq hL hpoly hH => ?_⟩
  have hre : 0 < q.1.1.re := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hL)
  have hLrec : Lrec ≤ q.1.1.re := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLrest : max Lc Lhi ≤ q.1.1.re := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hx2 : q.2 ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
      (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius) := by
    have ha := (mixedTreeSize G).amplitude_positive
    have hi := (mixedTreeSize G).input_positive
    have hp := (mixedTreeSize G).parameter_positive
    exact ⟨by linarith [hq.2.1], by linarith [hq.2.2.1],
      by linarith [hq.2.2.2.1], by linarith [hq.2.2.2.2]⟩
  have hx4 : q.2 ∈ mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude)
      (4 * (mixedTreeSize G).inputRadius) (4 * (mixedTreeSize G).parameterRadius) := by
    have ha := (mixedTreeSize G).amplitude_positive
    have hi := (mixedTreeSize G).input_positive
    have hp := (mixedTreeSize G).parameter_positive
    exact ⟨by linarith [hq.2.1], by linarith [hq.2.2.1],
      by linarith [hq.2.2.2.1], by linarith [hq.2.2.2.2]⟩
  have hHrec : ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ ≤ δrec * q.1.1.re :=
    hH.trans (mul_le_mul_of_nonneg_right hδrec' hre.le)
  have hrecs := fun ν hν => hrec q.2 hx4 q.1.1 q.1.2 hLrec hHrec ν ((hs ν).mp hν)
  have hid := passage_tree_remainder G P N s hs q.1 hq.1 q.2 hx2 hrecs
  have hpcontour := hcone q.1.1 q.1.2 ((le_max_left _ _).trans hLrest) hpoly
    (hH.trans (mul_le_mul_of_nonneg_right hδc' hre.le))
  have hHhi : ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ ≤ δhi * q.1.1.re :=
    hH.trans (mul_le_mul_of_nonneg_right hδhi' hre.le)
  have hHnorm : ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ ≤ δhi * ‖q.1.1‖ :=
    hHhi.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hδhi.le)
  have hHre : |(q.1.2 - (c₀ : ℂ) * q.1.1).re| ≤ δhi * q.1.1.re :=
    (Complex.abs_re_le_norm _).trans hHhi
  have hK : 1 ≤ mixedContourBase (mixedRoomData S) := one_le_mixedContourBase _
  let R : OrderedMixedTree S → ℂ := fun T =>
    exponentialConvolution (List.ofFn (mixedExactCosts T.cost q.1.1 q.1.2)) q.1.1 -
      lowClusterValue c₀ N q.1 T
  have hR : ∀ T : OrderedMixedTree S, ‖R T‖ ≤ max KN 0 *
      (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
        (T.eventCount.factorial : ℝ)) * Real.exp (-((N - ε) * q.1.1.re)) := by
    intro T
    have hb := hhigh T q.1 hpcontour ((le_max_right _ _).trans hLrest) hpoly hHnorm hHre
    change ‖R T‖ ≤ KN * _ * _ at hb
    apply hb.trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (le_max_left KN 0) (by positivity)
  have htail := (weighted_remainder_bound G q.2 hx4 R (le_max_right KN 0)
    (Real.exp_pos _).le hR).2
  have hfree := free_tail_bound G c₀ N ε hN hε q.1.1 q.1.2 hre.le
    (hH.trans (mul_le_mul_of_nonneg_right hδε hre.le)) q.2 hx2
  rw [finsum_mem_eq_finite_toFinset_sum _ (low_charge_finite hc₀ hrates N)]
  rw [hid]
  exact (norm_add_le _ _).trans ((add_le_add hfree htail).trans_eq (by dsimp [C, KT]; ring))

end Hilbert16.MixedLayers.MixedChargeExpansion
