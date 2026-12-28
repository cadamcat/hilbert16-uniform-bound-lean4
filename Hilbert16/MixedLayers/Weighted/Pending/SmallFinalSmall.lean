import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastTrueAnalyticWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem smallFinal_poleUnit_ne_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (w : ComplexSpace n) :
    g.ratioUnit (fastExtension D) w ≠ 0 := by
  unfold MixedUnbalancedGeometry.ratioUnit
  apply mul_ne_zero
  · exact_mod_cast div_ne_zero (ne_of_gt (g.leading_pos 0)) (ne_of_gt (g.leading_pos 1))
  · exact Complex.exp_ne_zero _

private theorem smallFinal_ratioUnit_lower {A : PrimitiveFlagMap (.mixed S C) D}
    {G : MixedTreeCoefficients S} (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G)
    (w : ComplexSpace n) (hw : w ∈ κ.box) :
    g.leadingCoeff 0 / g.leadingCoeff 1 * Real.exp (-3 * κ.backgroundBound) ≤
      ‖g.ratioUnit (fastExtension D) w‖ := by
  have hc : 0 < g.leadingCoeff 0 / g.leadingCoeff 1 :=
    div_pos (g.leading_pos 0) (g.leading_pos 1)
  have hc0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hc1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hb0 := κ.box_background w hw (g.leadingNode 0)
  have hb1 := κ.box_background w hw (g.leadingNode 1)
  have hbk := κ.box_background w hw g.ratioNode
  have hb0' : -κ.backgroundBound ≤ ((fastExtension D).background w (g.leadingNode 0)).re ∧
      ((fastExtension D).background w (g.leadingNode 0)).re ≤ κ.backgroundBound :=
    abs_le.mp ((Complex.abs_re_le_norm _).trans hb0)
  have hb1' : -κ.backgroundBound ≤ ((fastExtension D).background w (g.leadingNode 1)).re ∧
      ((fastExtension D).background w (g.leadingNode 1)).re ≤ κ.backgroundBound :=
    abs_le.mp ((Complex.abs_re_le_norm _).trans hb1)
  have hbk' : ((fastExtension D).background w g.ratioNode).re ≤ κ.backgroundBound :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans hbk)).2
  have hre : -3 * κ.backgroundBound ≤
      ((fastExtension D).background w (g.leadingNode 0) -
        (fastExtension D).background w (g.leadingNode 1) -
        (fastExtension D).background w g.ratioNode).re := by
    simp only [Complex.sub_re]
    linarith
  have hnorm : ‖g.ratioUnit (fastExtension D) w‖ =
      (g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp
        ((fastExtension D).background w (g.leadingNode 0) -
          (fastExtension D).background w (g.leadingNode 1) -
          (fastExtension D).background w g.ratioNode).re := by
    rw [MixedUnbalancedGeometry.ratioUnit]
    rw [norm_mul, Complex.norm_real, Complex.norm_exp]
    simp [otherMixedClock]
    rw [abs_of_pos hc0, abs_of_pos hc1]
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) hc.le

private theorem smallFinal_corrections_small {A : PrimitiveFlagMap (.mixed S C) D}
    {G : MixedTreeCoefficients S} (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G)
    (y : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (hy : ∀ t, ‖y t‖ ≤ 2 * κ.slot) (w : ComplexSpace n) :
    ‖∑ t, (fastPoleRatio g (fastExtension D)).numerator t w * y t‖ ≤ 1 / 4 ∧
      ‖∑ t, (fastPoleRatio g (fastExtension D)).denominator t w * y t‖ ≤ 1 / 4 := by
  classical
  let e := fastSlotEquiv g
  let T : ℝ := ∑ s : FastSlotIndex g,
    (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)
  have hT : 0 ≤ T := by
    dsimp [T]
    positivity
  have hsmall : κ.slot * T ≤ 1 / 8 := by
    dsimp [T]
    have hsum : 0 ≤ ∑ s : FastSlotIndex g,
        (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by positivity
    nlinarith [κ.slot_small, κ.slot_pos.le, hsum]
  have hcoeff (c : Fin 2) (s : FastSlotIndex g) :
      ‖fastThetaCoeff g c s.1‖ ≤
        ‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖ := by
    by_cases hc : c = 0
    · subst c
      exact le_add_of_nonneg_right (norm_nonneg _)
    · have hc' : c = 1 := by fin_cases c <;> simp_all
      subst c
      simpa [add_comm] using
        (le_add_of_nonneg_right (norm_nonneg (fastThetaCoeff g 0 s.1)))
  have hcoeff_sum (c : Fin 2) :
      (∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖) ≤ T := by
    dsimp [T]
    exact Finset.sum_le_sum (fun s _ => hcoeff c s)
  have hsum_reindex (c : Fin 2) :
      (∑ t : Fin (Fintype.card (FastSlotIndex g)),
          fastThetaCoeff g c (e.symm t).1 * y t) =
        ∑ s : FastSlotIndex g, fastThetaCoeff g c s.1 * y (e s) := by
    simpa [e] using (e.symm.sum_comp
      (fun s : FastSlotIndex g => fastThetaCoeff g c s.1 * y (e s)))
  have hcor (c : Fin 2) :
      ‖∑ t : Fin (Fintype.card (FastSlotIndex g)),
          fastThetaCoeff g c (e.symm t).1 * y t‖ ≤ 1 / 4 := by
    rw [hsum_reindex c]
    calc
      ‖∑ s : FastSlotIndex g, fastThetaCoeff g c s.1 * y (e s)‖ ≤
          ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1 * y (e s)‖ := norm_sum_le _ _
      _ ≤ ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ * (2 * κ.slot) := by
        apply Finset.sum_le_sum
        intro s hs
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hy (e s)) (norm_nonneg _)
      _ = (2 * κ.slot) * ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ := by
        calc
          _ = ∑ s : FastSlotIndex g, (2 * κ.slot) * ‖fastThetaCoeff g c s.1‖ := by
            apply Finset.sum_congr rfl
            intro s hs
            ring
          _ = (2 * κ.slot) * ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ := by
            rw [Finset.mul_sum]
      _ ≤ (2 * κ.slot) * T :=
        mul_le_mul_of_nonneg_left (hcoeff_sum c) (mul_nonneg (by norm_num) κ.slot_pos.le)
      _ ≤ 1 / 4 := by nlinarith [hsmall]
  constructor
  · change ‖∑ t : Fin (Fintype.card (FastSlotIndex g)),
        fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * y t‖ ≤ 1 / 4
    exact hcor 0
  · change ‖∑ t : Fin (Fintype.card (FastSlotIndex g)),
        fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y t‖ ≤ 1 / 4
    exact hcor 1

/-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
theorem smallPreChart_final_small {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ),
      ∃ (δ : ℝ),
        0 < δ ∧
          ∀ (j : ℕ) (x : ComplexSpace (n + k)),
            g.retirementNode.val + 1 ≤ j →
              complexOrdinaryPart x ∈ κ.box →
                (∀ (t : Fin (smallBasePres g (fastChartData A) ν hν).count),
                    ¬(smallBasePres g (fastChartData A) ν hν).Early j t →
                      ‖(smallBasePres g (fastChartData A) ν hν).argument t x‖ ≤ δ) →
                  x ∈
                    (((smallBasePres g (fastChartData A) ν hν).withRoomValue
                              (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
                              (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true
                                p)
                              (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p)
                              (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν true p)
                                (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν
                                  true p))).restrictBall
                          κ.radius κ.radius_pos).extractDomain
                      j := by
  classical
  intro ν hν p
  refine ⟨κ.slot / 2, half_pos κ.slot_pos, ?_⟩
  intro j x _ hx harg
  set Y := fastChartData A with hY
  set B := smallBasePres g Y ν hν with hB
  have hslot : ∀ t, ‖(B.pointAt j x).1 t‖ ≤ κ.slot / 2 := by
    intro t
    by_cases he : B.Early j t
    · have h0 : (B.pointAt j x).1 t = 0 := by simp [FlagPresentation.pointAt, he]
      rw [h0, norm_zero]
      exact div_nonneg κ.slot_pos.le (by norm_num)
    · have h1 : (B.pointAt j x).1 t = B.argument t x := by
        simp [FlagPresentation.pointAt, he]
      rw [h1]
      exact harg t he
  obtain ⟨hxr, hxb⟩ := κ.box_sub hx
  have hxo : complexOrdinaryPart x ∈ Y.ordinaryDomain :=
    ((Y.mem_restrict_ordinaryDomain _ _).1 hxr).1
  have hy : ∀ t, ‖(B.pointAt j x).1 t‖ ≤ 2 * κ.slot := by
    intro t
    linarith [hslot t, κ.slot_pos]
  have hcor := smallFinal_corrections_small (G := G) g κ (B.pointAt j x).1
    hy (complexOrdinaryPart x)
  have hunit := smallFinal_poleUnit_ne_zero g (complexOrdinaryPart x)
  have hnum :
      1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t (complexOrdinaryPart x) *
        (B.pointAt j x).1 t ≠ 0 := by
    intro hz
    have hz' : ∑ t, (fastPoleRatio g (fastExtension D)).numerator t (complexOrdinaryPart x) *
        (B.pointAt j x).1 t = -1 := by linear_combination hz
    have hn : ‖∑ t, (fastPoleRatio g (fastExtension D)).numerator t (complexOrdinaryPart x) *
        (B.pointAt j x).1 t‖ = 1 := by rw [hz', norm_neg, norm_one]
    linarith [hcor.1]
  have hden :
      1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t (complexOrdinaryPart x) *
        (B.pointAt j x).1 t ≠ 0 := by
    intro hz
    have hz' : ∑ t, (fastPoleRatio g (fastExtension D)).denominator t (complexOrdinaryPart x) *
        (B.pointAt j x).1 t = -1 := by linear_combination hz
    have hn : ‖∑ t, (fastPoleRatio g (fastExtension D)).denominator t (complexOrdinaryPart x) *
        (B.pointAt j x).1 t‖ = 1 := by rw [hz', norm_neg, norm_one]
    linarith [hcor.2]
  have hfloor : 2048 * κ.cutoff <
      ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ := by
    have hlower := smallFinal_ratioUnit_lower (G := G) g κ (complexOrdinaryPart x) hx
    linarith [κ.cutoff_small, κ.cutoff_pos]
  have hroom : B.pointAt j x ∈
      smallPresRoom G g Y κ.cutoff κ.slot ν true p := by
    refine ⟨hxo, κ.coefficient_cover _ (Metric.ball_subset_ball (by linarith [κ.radius_pos]) hxb),
      ?_, ?_, hden, (fun h => by cases h), hfloor⟩
    · intro t
      exact lt_of_le_of_lt (hslot t) (by linarith [κ.slot_pos])
    · exact mul_ne_zero hunit hnum
  exact ⟨⟨hxo, hxb⟩, ⟨hroom, hxb⟩⟩

end Hilbert16.MixedLayers
