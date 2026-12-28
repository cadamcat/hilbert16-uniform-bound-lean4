import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.PrefactorBound
import Hilbert16.MixedLayers.Weighted.SmallPresentation
/-!
# A uniform bound of the stage-false base value

At a point whose small arguments have modulus at most one, whose clock corrections are at most `1/2`, whose shift
argument and coefficient point lie in the damping room and whose inverse ratio lies in the transverse cone, the
stage-false base value of a charge (the retained cutoff sum) is bounded independently of the cutoff and of the bin.
Source: `08-mixed.tex:691–705,724–753`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The retained cutoff sum is bounded by the total majorant at every point of the actual room.
Source: `08-mixed.tex:737–753`. -/
private theorem smallFalseBase_retained_norm_le {lamRoom : ℝ} {G : MixedTreeCoefficients S}
    (AData : MixedSmallNormalActual G lamRoom) (ν : ℝ) (hν : 0 ≤ ν) (l M : ℕ)
    (w : ℂ × (ℂ × MixedCoefficientPoint S)) (hw : w ∈ mixedSmallActualRoom G lamRoom) :
    ‖smallRetainedSum S ν l M w‖ ≤ ∑' i : MixedSmallActualIndex S, mixedSmallActualMajorant G ν i := by
  unfold smallRetainedSum
  refine tsum_of_norm_bounded (AData.majorant_summable ν).hasSum (fun i => ?_)
  split_ifs with hi
  · exact AData.term_cone ν hν l i w hw
  · rw [norm_zero]
    exact AData.majorant_nonnegative ν i

/-- A finite sum of products with a uniformly bounded second factor, multiplied by a fixed factor. -/
private theorem smallFalseBase_weighted_le (cf : ℂ) (c R : ℕ → ℂ) (N : ℕ) (K T : ℝ) (hT : 0 ≤ T)
    (hcf : ‖cf‖ * ∑ l ∈ Finset.range N, ‖c l‖ ≤ K) (hR : ∀ l, ‖R l‖ ≤ T) :
    ‖cf * ∑ l ∈ Finset.range N, c l * R l‖ ≤ K * T := by
  have hs : ‖∑ l ∈ Finset.range N, c l * R l‖ ≤ (∑ l ∈ Finset.range N, ‖c l‖) * T := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hR l) (norm_nonneg _)
  rw [norm_mul]
  calc ‖cf‖ * ‖∑ l ∈ Finset.range N, c l * R l‖ ≤ ‖cf‖ * ((∑ l ∈ Finset.range N, ‖c l‖) * T) :=
        mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    _ = (‖cf‖ * ∑ l ∈ Finset.range N, ‖c l‖) * T := by ring
    _ ≤ K * T := mul_le_mul_of_nonneg_right hcf hT

/-- The stage-false base value is bounded on the transverse cone, uniformly in the cutoff and the bin.

Proof sketch. Unfold `smallBaseValueAt` (`Weighted/SmallPresentation.lean:101`); off `smallChargeSet S` it is `0`.
Otherwise it is `smallFreeTerm S ν D pt + smallChargeFactor g ν y.1 * ∑ l, smallClockPrefactor g ν l y.1 *
smallRetainedSum S ν l M (h, (D, pt))` with `D` the shift slot, `h = smallInverseRatio g E y`, `M = fastCutoff ε p`.
(i) Free term: `‖D‖ < 1/2`, so `‖D ^ q‖ ≤ 1`, and `‖pt.2.2.1‖ ≤ ‖S.stateCenter‖ + 2 G.inputRadius / (64 β)` from the
coefficient box (`mixedCoefficientBox`, `Blueprint/Elimination/MixedTrees.lean:24`; `β = mixedContourBase (mixedRoomData S)`).
(ii) Retained sum: `(h, (D, pt)) ∈ mixedSmallActualRoom G (64 β)` (transverse cone and damping room), so each term is at
most `mixedSmallActualMajorant G ν i` (`AData.term_cone`), and the cut sum is at most
`T₀ := ∑' i, mixedSmallActualMajorant G ν i` (`tsum_of_norm_bounded` with `AData.majorant_summable`, as in the private
`smallStage_retained_tail_bound`, `Weighted/Pending/SmallStageClose.lean:983`). (iii) `smallClockPrefactor_sum_le`
(`SmallStageClose/PrefactorBound.lean`) bounds the charge argument times the prefactor sum by `Kp`. Take
`MF := ‖(S.stateCenter : ℂ)‖ + 2 G.inputRadius / (64 β) + Kp * T₀`. Source: `08-mixed.tex:691–705,724–753`. -/
theorem smallStage_falseBase_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D) (G : MixedTreeCoefficients S)
    (AData : MixedSmallNormalActual G (64 * mixedContourBase (mixedRoomData S))) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ MF : ℝ, 0 ≤ MF ∧ ∀ (ε ε' : ℝ) (p : ℤ)
      (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (pt : MixedCoefficientPoint S),
      (∀ t, ‖y.1 t‖ ≤ 1) → ‖smallTheta g 0 y.1‖ ≤ 1 / 2 → ‖smallTheta g 1 y.1‖ ≤ 1 / 2 →
      ‖fastSlotAt g y.1 .shift trivial‖ < 1 / 2 →
      pt ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) →
      smallInverseRatio g E y ∈ mixedSmallTransverse →
        ‖smallBaseValueAt g E ε ε' ν false p y pt‖ ≤ MF := by
  obtain ⟨Kp, hKp0, hKp⟩ := smallClockPrefactor_sum_le g ν
  have hβ : (1 : ℝ) ≤ mixedContourBase (mixedRoomData S) := one_le_mixedContourBase _
  have hT₀ : 0 ≤ ∑' i : MixedSmallActualIndex S, mixedSmallActualMajorant G ν i :=
    tsum_nonneg (AData.majorant_nonnegative ν)
  have hr : 0 ≤ 2 * G.inputRadius / (64 * mixedContourBase (mixedRoomData S)) :=
    div_nonneg (by linarith [G.input_positive]) (by linarith)
  have hsc : 0 ≤ ‖(S.stateCenter : ℂ)‖ := norm_nonneg _
  have hMF : 0 ≤ ‖(S.stateCenter : ℂ)‖ + 2 * G.inputRadius / (64 * mixedContourBase (mixedRoomData S)) +
      Kp * ∑' i : MixedSmallActualIndex S, mixedSmallActualMajorant G ν i := by
    have h1 := mul_nonneg hKp0 hT₀
    linarith
  refine ⟨_, hMF, ?_⟩
  intro ε ε' p y pt hy hθ0 hθ1 hD hpt hh
  have hstate : ‖pt.2.2.1‖ ≤ ‖(S.stateCenter : ℂ)‖ +
      2 * G.inputRadius / (64 * mixedContourBase (mixedRoomData S)) := by
    have h3 : ‖pt.2.2.1 - (S.stateCenter : ℂ)‖ <
        2 * G.inputRadius / (64 * mixedContourBase (mixedRoomData S)) := hpt.2.2.1
    have h := norm_add_le (pt.2.2.1 - (S.stateCenter : ℂ)) (S.stateCenter : ℂ)
    rw [sub_add_cancel] at h
    linarith
  have hfree : ‖smallFreeTerm S ν (fastSlotAt g y.1 .shift trivial) pt‖ ≤
      ‖(S.stateCenter : ℂ)‖ + 2 * G.inputRadius / (64 * mixedContourBase (mixedRoomData S)) := by
    unfold smallFreeTerm
    split_ifs
    · rw [norm_mul, norm_pow]
      have hp : ‖fastSlotAt g y.1 .shift trivial‖ ^ mixedRateDenominator S ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (by linarith)
      have hx := mul_le_mul_of_nonneg_right hp (norm_nonneg pt.2.2.1)
      linarith
    · rw [one_mul]
      exact hstate
    · rw [norm_zero]
      linarith
  unfold smallBaseValueAt
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with hν'
  · set w := (smallInverseRatio g E y, (fastSlotAt g y.1 .shift trivial, pt))
    have hw : w ∈ mixedSmallActualRoom G (64 * mixedContourBase (mixedRoomData S)) :=
      ⟨hh, hD, hpt⟩
    have hR : ∀ l, ‖smallRetainedSum S ν l (fastCutoff ε p) w‖ ≤
        ∑' i : MixedSmallActualIndex S, mixedSmallActualMajorant G ν i :=
      fun l => smallFalseBase_retained_norm_le AData ν hν l (fastCutoff ε p) w hw
    have hcharge : ‖smallChargeFactor g ν y.1 * ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        smallClockPrefactor g ν l y.1 * smallRetainedSum S ν l (fastCutoff ε p) w‖ ≤
        Kp * ∑' i : MixedSmallActualIndex S, mixedSmallActualMajorant G ν i :=
      smallFalseBase_weighted_le (smallChargeFactor g ν y.1)
        (fun l => smallClockPrefactor g ν l y.1) (fun l => smallRetainedSum S ν l (fastCutoff ε p) w)
        (mixedSmallClusterBound S ν) Kp (∑' i : MixedSmallActualIndex S, mixedSmallActualMajorant G ν i)
        hT₀ (hKp y.1 hy hθ0 hθ1) hR
    refine (norm_add_le _ _).trans ?_
    linarith [hfree, hcharge]
  · rw [norm_zero]
    exact hMF

end Hilbert16.MixedLayers
