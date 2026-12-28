import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastJetParamAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotShiftZero
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
set_option maxHeartbeats 1000000

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem smallFinal_theta_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S)
    (κ : MixedSmallConstants g G) (c : Fin 2) (R : ℝ) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (hR : 0 ≤ R) (hz : ∀ t, ‖z t‖ ≤ R * κ.slot) :
    ‖smallTheta g c z‖ ≤ R / 8 := by
  classical
  have hsum :
      (∑ t : Fin (Fintype.card (FastSlotIndex g)),
          ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) ≤
        ∑ s : FastSlotIndex g,
          (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by
    calc
      _ = ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ := by
        simpa using (fastSlotEquiv g).symm.sum_comp
          (fun s : FastSlotIndex g => ‖fastThetaCoeff g c s.1‖)
      _ ≤ _ := Finset.sum_le_sum fun s _ => by
        fin_cases c <;> simp [fastThetaCoeff] <;> positivity
  have hθ : κ.slot *
      (∑ s : FastSlotIndex g,
        (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) ≤ 1 / 8 := by
    have h := κ.slot_small
    nlinarith [κ.slot_pos]
  have hsum' : κ.slot *
      (∑ t : Fin (Fintype.card (FastSlotIndex g)),
        ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) ≤ 1 / 8 := by
    calc
      _ ≤ κ.slot * (∑ s : FastSlotIndex g,
          (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) :=
        mul_le_mul_of_nonneg_left hsum κ.slot_pos.le
      _ ≤ 1 / 8 := hθ
  unfold smallTheta
  calc
    ‖∑ t : Fin (Fintype.card (FastSlotIndex g)),
        fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖ ≤
      ∑ t : Fin (Fintype.card (FastSlotIndex g)),
        ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖ := norm_sum_le _ _
    _ ≤ ∑ t : Fin (Fintype.card (FastSlotIndex g)),
        ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ * (R * κ.slot) :=
      Finset.sum_le_sum fun t _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hz t) (norm_nonneg _)
    _ = R * (κ.slot *
        ∑ t : Fin (Fintype.card (FastSlotIndex g)),
          ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) := by
      calc
        _ = ∑ t, (R * κ.slot) *
            ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ := by
              apply Finset.sum_congr rfl
              intro t ht
              ring
        _ = (R * κ.slot) * ∑ t,
            ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ := by rw [Finset.mul_sum]
        _ = _ := by ring
    _ ≤ R / 8 := by nlinarith [mul_le_mul_of_nonneg_left hsum' hR]

private theorem smallFinal_point_wide {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (p : ℤ)
    (word : List (Fin a)) (hj : g.retirementNode.val + 1 ≤ j)
    (x : ComplexSpace (n + k))
    (hx : x ∈ ((smallBasePres g (fastChartData A) ν hν).withRoomValue
      (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
      (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
      (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p)
      (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν true p)
        (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true p))).extractDomain j)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hy2 : y.2 = ((smallBasePres g (fastChartData A) ν hν).pointAt (j + 1) x).2)
    (hyd : ∀ t, ‖y.1 t -
      ((smallBasePres g (fastChartData A) ν hν).pointAt (j + 1) x).1 t‖ ≤ κ.slot / 4) :
    y ∈ smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p ∧
      fastCoefficientPoint (fastChartData A) y.2 ∈
        mixedSmallCoefficientRoom G (128 * mixedContourBase (mixedRoomData S)) ∧
      ∀ t, ‖y.1 t‖ ≤ 5 / 4 * κ.slot := by
  classical
  let B := smallBasePres g (fastChartData A) ν hν
  change complexOrdinaryPart x ∈ B.ordinaryDomain ∧
      B.pointAt j x ∈ smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p at hx
  rcases hx with ⟨hxOrd, hxroom⟩
  rcases hxroom with ⟨hxroomOrd, hxcoeff, hxslots, hxunit, hxden, hxstage, hxfloor⟩
  have hy2j : y.2 = (B.pointAt j x).2 := by rw [hy2]; rfl
  have hyOrd : y.2 ∈ (fastChartData A).ordinaryDomain := by
    rw [hy2j]
    exact hxroomOrd
  have hslot : ∀ t, ‖y.1 t‖ ≤ 5 / 4 * κ.slot := by
    intro t
    by_cases he : B.Early (j + 1) t
    · have heP : (smallBasePres g (fastChartData A) ν hν).Early (j + 1) t := by
        simpa [B] using he
      have hpoint : ((smallBasePres g (fastChartData A) ν hν).pointAt (j + 1) x).1 t = 0 := by
        simp [FlagPresentation.pointAt, heP]
      have hdist := hyd t
      rw [hpoint, sub_zero] at hdist
      have hs := κ.slot_pos
      nlinarith
    · have he' : ¬ B.Early j t := by
        intro h
        apply he
        unfold FlagPresentation.Early at h he ⊢
        omega
      have heP : ¬ (smallBasePres g (fastChartData A) ν hν).Early j t := by
        simpa [B] using he'
      have hnextP : ¬ (smallBasePres g (fastChartData A) ν hν).Early (j + 1) t := by
        simpa [B] using he
      have hpoint : ((smallBasePres g (fastChartData A) ν hν).pointAt (j + 1) x).1 t =
          ((smallBasePres g (fastChartData A) ν hν).pointAt j x).1 t := by
        simp [FlagPresentation.pointAt, hnextP, heP]
      have hdist := hyd t
      rw [hpoint] at hdist
      have hnorm := norm_sub_norm_le (y.1 t) ((B.pointAt j x).1 t)
      have hroomt := hxslots t
      have hs := κ.slot_pos
      nlinarith
  have hslot2 : ∀ t, ‖y.1 t‖ ≤ 2 * κ.slot := by
    intro t
    have hs := κ.slot_pos
    have := hslot t
    nlinarith
  have hcoeff128 : fastCoefficientPoint (fastChartData A) y.2 ∈
      mixedSmallCoefficientRoom G (128 * mixedContourBase (mixedRoomData S)) := by
    have hcoeffx := hxcoeff
    rw [← hy2j] at hcoeffx
    simpa [smallCoefficientRoom] using hcoeffx
  have hcoeff : fastCoefficientPoint (fastChartData A) y.2 ∈
      mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) := by
    have hmem := hcoeff128
    simp only [mixedSmallCoefficientRoom, mixedCoefficientBox, Set.mem_setOf_eq] at hmem ⊢
    rcases hmem with ⟨ha, hb, hs, hp⟩
    have hβ : 0 < mixedContourBase (mixedRoomData S) :=
      lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
    have hramp : 2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S)) <
        2 * G.amplitude / (64 * mixedContourBase (mixedRoomData S)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hd : 64 * mixedContourBase (mixedRoomData S) <
          128 * mixedContourBase (mixedRoomData S) := by nlinarith [hβ]
      have hfactor : 0 < 2 * G.amplitude :=
        mul_pos (by norm_num : (0 : ℝ) < 2) G.amplitude_positive
      exact mul_lt_mul_of_pos_left hd hfactor
    have hrinput : 2 * G.inputRadius / (128 * mixedContourBase (mixedRoomData S)) <
        2 * G.inputRadius / (64 * mixedContourBase (mixedRoomData S)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hd : 64 * mixedContourBase (mixedRoomData S) <
          128 * mixedContourBase (mixedRoomData S) := by nlinarith [hβ]
      have hfactor : 0 < 2 * G.inputRadius :=
        mul_pos (by norm_num : (0 : ℝ) < 2) G.input_positive
      exact mul_lt_mul_of_pos_left hd hfactor
    have hrparam : 2 * G.parameterRadius / (128 * mixedContourBase (mixedRoomData S)) <
        2 * G.parameterRadius / (64 * mixedContourBase (mixedRoomData S)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hd : 64 * mixedContourBase (mixedRoomData S) <
          128 * mixedContourBase (mixedRoomData S) := by nlinarith [hβ]
      have hfactor : 0 < 2 * G.parameterRadius :=
        mul_pos (by norm_num : (0 : ℝ) < 2) G.parameter_positive
      exact mul_lt_mul_of_pos_left hd hfactor
    exact ⟨ha.trans hramp, hb.trans hramp, hs.trans hrinput, hp.trans hrparam⟩
  have hθ0 : ‖smallTheta g 0 y.1‖ ≤ 1 / 4 := by
    have h := smallFinal_theta_bound g G κ 0 2 y.1 (by norm_num)
      (fun t => by have hs := κ.slot_pos; nlinarith [hslot t])
    norm_num at h
    exact h
  have hθ1 : ‖smallTheta g 1 y.1‖ ≤ 1 / 4 := by
    have h := smallFinal_theta_bound g G κ 1 2 y.1 (by norm_num)
      (fun t => by have hs := κ.slot_pos; nlinarith [hslot t])
    norm_num at h
    exact h
  have hnumEq :
      (∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t) =
        smallTheta g 0 y.1 := by
    simp [fastPoleRatio, smallTheta]
  have hdenEq :
      (∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t) =
        smallTheta g 1 y.1 := by
    simp [fastPoleRatio, smallTheta, otherMixedClock]
  have hnum : 1 +
      ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t ≠ 0 := by
    intro h
    have hs : smallTheta g 0 y.1 = -1 := by rw [← hnumEq]; linear_combination h
    rw [hs, norm_neg, norm_one] at hθ0
    norm_num at hθ0
  have hden : 1 +
      ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t ≠ 0 := by
    intro h
    have hs : smallTheta g 1 y.1 = -1 := by rw [← hdenEq]; linear_combination h
    rw [hs, norm_neg, norm_one] at hθ1
    norm_num at hθ1
  have hfloor' : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ := by
    rw [hy2j]
    exact hxfloor
  have hunitne : g.ratioUnit (fastExtension D) y.2 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hfloor'
    have hc := κ.cutoff_pos
    linarith
  have hwide : y ∈ smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p := by
    refine ⟨hyOrd, hcoeff, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      have hs := κ.slot_pos
      have := hslot t
      nlinarith
    · exact mul_ne_zero hunitne hnum
    · exact hden
    · intro hfalse
      cases hfalse
    · exact hfloor'
  exact ⟨hwide, hcoeff128, hslot⟩

private def smallFinal_inverseRatioUnit {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (u : ℂ) : ℂ :=
  z (fastPoleRatio g (fastExtension D)).inverseSlot * (1 + smallTheta g 1 z) * u /
    (1 + smallTheta g 0 z)

private def smallFinal_baseValueUnit {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ε' ν : ℝ) (p : ℤ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (u : ℂ) (pt : MixedCoefficientPoint S) : ℂ := by
  classical
  exact if ν ∈ smallChargeSet S then
    smallFreeTerm S ν (fastSlotAt g z .shift trivial) pt +
      smallChargeFactor g ν z * ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        smallClockPrefactor g ν l z *
          mixedSmallFullPolynomial S ν l (fastGevreyDegree ε' p)
            (smallFinal_inverseRatioUnit g z u, (fastSlotAt g z .shift trivial, pt))
  else 0

private def smallFinal_coefficientCompactSet (G : MixedTreeCoefficients S) :
    Set (MixedCoefficientPoint S) :=
  Metric.closedBall (0 : ComplexSpace S.left.count)
      (3 / 4 * (2 * G.amplitude / (64 * mixedContourBase (mixedRoomData S)))) ×ˢ
    (Metric.closedBall (0 : ComplexSpace S.right.count)
        (3 / 4 * (2 * G.amplitude / (64 * mixedContourBase (mixedRoomData S)))) ×ˢ
      (Metric.closedBall (S.stateCenter : ℂ)
          (3 / 4 * (2 * G.inputRadius / (64 * mixedContourBase (mixedRoomData S)))) ×ˢ
        Metric.closedBall (complexify S.parameterCenter)
          (3 / 4 * (2 * G.parameterRadius / (64 * mixedContourBase (mixedRoomData S))))))

private theorem smallFinal_coefficientCompactSet_isCompact (G : MixedTreeCoefficients S) :
    IsCompact (smallFinal_coefficientCompactSet G) := by
  unfold smallFinal_coefficientCompactSet
  exact (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))

private def smallFinal_shiftCompactSet {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S)
    (κ : MixedSmallConstants g G) :
    Set ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × (ℂ × ℂ)) :=
  Metric.closedBall (0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
      (5 / 4 * κ.slot) ×ˢ Metric.closedBall (0 : ℂ × ℂ) 1

private theorem smallFinal_smallSlotShift_continuous {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) :
    Continuous (fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × (ℂ × ℂ) =>
      smallSlotShift g ν q.2 q.1) := by
  apply continuous_pi
  intro t
  generalize hslot : ((fastSlotEquiv g).symm t).1 = s
  cases s with
  | charge => simp [smallSlotShift, fastSlotShift, fastClockShift, fastSlotAt, otherMixedClock, hslot] <;> fun_prop [continuous_apply]
  | shift => simp [smallSlotShift, fastSlotShift, fastClockShift, fastSlotAt, otherMixedClock, hslot] <;> fun_prop [continuous_apply]
  | shiftNode l => simp [smallSlotShift, fastSlotShift, fastClockShift, fastSlotAt, otherMixedClock, hslot] <;> fun_prop [continuous_apply]
  | shiftOrdinary => simp [smallSlotShift, fastSlotShift, fastClockShift, fastSlotAt, otherMixedClock, hslot] <;> fun_prop [continuous_apply]
  | inverse => simp [smallSlotShift, fastSlotShift, fastClockShift, fastSlotAt, otherMixedClock, hslot] <;> fun_prop [continuous_apply]
  | thetaNode c l => simp [smallSlotShift, fastSlotShift, fastClockShift, fastSlotAt, otherMixedClock, hslot] <;> fun_prop [continuous_apply]
  | thetaOrdinary c =>
      fin_cases c <;>
        simp [smallSlotShift, fastSlotShift, fastClockShift, fastSlotAt, otherMixedClock, hslot] <;>
          fun_prop [continuous_apply]
  | leadInverse c => simp [smallSlotShift, fastSlotShift, fastClockShift, fastSlotAt, otherMixedClock, hslot] <;> fun_prop [continuous_apply]

private theorem smallFinal_smallSlotShift_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallSlotShift g ν 0 z = z := by
  funext t
  generalize hslot : ((fastSlotEquiv g).symm t).1 = s
  cases s <;> simp [smallSlotShift, fastClockShift, fastSlotShift_zero, hslot]

@[fun_prop] private theorem smallFinal_analytic_fst (v : ℂ × ℂ) :
    AnalyticAt ℂ (fun w : ℂ × ℂ => w.1) v := analyticAt_fst

@[fun_prop] private theorem smallFinal_analytic_snd (v : ℂ × ℂ) :
    AnalyticAt ℂ (fun w : ℂ × ℂ => w.2) v := analyticAt_snd

@[fun_prop] private theorem smallFinal_analytic_pi_apply {N : ℕ}
    (t : Fin N) (z : Fin N → ℂ) :
    AnalyticAt ℂ (fun w : Fin N → ℂ => w t) z := by
  exact (ContinuousLinearMap.proj (R := ℂ) t).analyticAt z

private theorem smallFinal_smallSlotShift_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (v : ℂ × ℂ) :
    AnalyticAt ℂ (fun w : ℂ × ℂ => smallSlotShift g ν w z) v := by
  classical
  apply analyticAt_pi_iff.mpr
  intro t
  generalize hslot : ((fastSlotEquiv g).symm t).1 = s
  cases s with
  | charge =>
      simp [smallSlotShift, fastSlotShift, fastClockShift, fastSlotAt, otherMixedClock, hslot]
      fun_prop
  | shift =>
      simp [smallSlotShift, fastSlotShift, fastClockShift, fastSlotAt, otherMixedClock, hslot]
      fun_prop
  | shiftNode l =>
      simp [smallSlotShift, fastSlotShift, fastClockShift, fastSlotAt, otherMixedClock, hslot]
      fun_prop
  | shiftOrdinary =>
      simp [smallSlotShift, fastSlotShift, fastClockShift, fastSlotAt, otherMixedClock, hslot]
      fun_prop
  | inverse =>
      simp [smallSlotShift, fastSlotShift, fastClockShift, fastSlotAt, otherMixedClock, hslot]
      fun_prop
  | thetaNode c l =>
      simp [smallSlotShift, fastSlotShift, fastClockShift, fastSlotAt, otherMixedClock, hslot]
      fun_prop
  | thetaOrdinary c =>
      fin_cases c
      · simp [smallSlotShift, fastSlotShift, fastClockShift, fastSlotAt, otherMixedClock, hslot]
        fun_prop
      · simp [smallSlotShift, fastSlotShift, fastClockShift, fastSlotAt, otherMixedClock, hslot]
        fun_prop
  | leadInverse c =>
      simp [smallSlotShift, fastSlotShift, fastClockShift, fastSlotAt, otherMixedClock, hslot]
      fun_prop

private theorem smallFinal_shiftCompactSet_isCompact {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S)
    (κ : MixedSmallConstants g G) :
    IsCompact (smallFinal_shiftCompactSet g G κ) := by
  unfold smallFinal_shiftCompactSet
  exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

private theorem smallFinal_coefficient_shift_mem {G : MixedTreeCoefficients S}
    (pt v : MixedCoefficientPoint S) (ρ : ℝ)
    (hpt : pt ∈ mixedSmallCoefficientRoom G (128 * mixedContourBase (mixedRoomData S)))
    (hv : ‖v‖ ≤ ρ)
    (hA : ρ ≤ (2 * G.amplitude / (64 * mixedContourBase (mixedRoomData S))) / 8)
    (hI : ρ ≤ (2 * G.inputRadius / (64 * mixedContourBase (mixedRoomData S))) / 8)
    (hP : ρ ≤ (2 * G.parameterRadius / (64 * mixedContourBase (mixedRoomData S))) / 8) :
    pt + v ∈ smallFinal_coefficientCompactSet G := by
  let β := mixedContourBase (mixedRoomData S)
  let rA := 2 * G.amplitude / (64 * β)
  let rI := 2 * G.inputRadius / (64 * β)
  let rP := 2 * G.parameterRadius / (64 * β)
  have hβ : 0 < β := lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
  have hrA : 0 < rA := by
    dsimp [rA]
    exact div_pos (mul_pos (by norm_num) G.amplitude_positive) (mul_pos (by norm_num) hβ)
  have hrI : 0 < rI := by
    dsimp [rI]
    exact div_pos (mul_pos (by norm_num) G.input_positive) (mul_pos (by norm_num) hβ)
  have hrP : 0 < rP := by
    dsimp [rP]
    exact div_pos (mul_pos (by norm_num) G.parameter_positive) (mul_pos (by norm_num) hβ)
  have hpt' : pt ∈ mixedCoefficientBox S
      (2 * G.amplitude / (128 * β)) (2 * G.inputRadius / (128 * β))
      (2 * G.parameterRadius / (128 * β)) := by
    simpa [mixedSmallCoefficientRoom, β] using hpt
  simp only [mixedCoefficientBox, Set.mem_setOf_eq] at hpt'
  rcases hpt' with ⟨hpa, hpb, hpi, hpp⟩
  have hAeq : 2 * G.amplitude / (128 * β) = rA / 2 := by
    dsimp [rA]
    field_simp [ne_of_gt hβ]
    ring
  have hIeq : 2 * G.inputRadius / (128 * β) = rI / 2 := by
    dsimp [rI]
    field_simp [ne_of_gt hβ]
    ring
  have hPeq : 2 * G.parameterRadius / (128 * β) = rP / 2 := by
    dsimp [rP]
    field_simp [ne_of_gt hβ]
    ring
  have hpa' : ‖pt.1‖ < rA / 2 := by rw [← hAeq]; exact hpa
  have hpb' : ‖pt.2.1‖ < rA / 2 := by rw [← hAeq]; exact hpb
  have hpi' : ‖pt.2.2.1 - S.stateCenter‖ < rI / 2 := by rw [← hIeq]; exact hpi
  have hpp' : ‖pt.2.2.2 - complexify S.parameterCenter‖ < rP / 2 := by rw [← hPeq]; exact hpp
  have hA' : ρ ≤ rA / 8 := by simpa [rA, β] using hA
  have hI' : ρ ≤ rI / 8 := by simpa [rI, β] using hI
  have hP' : ρ ≤ rP / 8 := by simpa [rP, β] using hP
  have hvA : ‖v.1‖ ≤ ρ := (norm_fst_le v).trans hv
  have hvB : ‖v.2.1‖ ≤ ρ :=
    ((norm_fst_le v.2).trans (norm_snd_le v)).trans hv
  have hvI : ‖v.2.2.1‖ ≤ ρ :=
    ((norm_fst_le v.2.2).trans (norm_snd_le v.2)).trans ((norm_snd_le v).trans hv)
  have hvP : ‖v.2.2.2‖ ≤ ρ :=
    ((norm_snd_le v.2.2).trans (norm_snd_le v.2)).trans ((norm_snd_le v).trans hv)
  have hAout : ‖(pt + v).1‖ ≤ 3 / 4 * rA := by
    have hsum := norm_add_le pt.1 v.1
    have hsum' : ‖pt.1‖ + ‖v.1‖ ≤ rA / 2 + rA / 8 := by
      nlinarith [hpa', hvA, hA']
    have hnorm : ‖(pt + v).1‖ ≤ ‖pt.1‖ + ‖v.1‖ := by simpa using hsum
    nlinarith
  have hBout : ‖(pt + v).2.1‖ ≤ 3 / 4 * rA := by
    have hsum := norm_add_le pt.2.1 v.2.1
    have hnorm : ‖(pt + v).2.1‖ ≤ ‖pt.2.1‖ + ‖v.2.1‖ := by simpa using hsum
    nlinarith [hpb', hvB, hA']
  have hIout : ‖(pt + v).2.2.1 - S.stateCenter‖ ≤ 3 / 4 * rI := by
    have hsum := norm_add_le (pt.2.2.1 - S.stateCenter) v.2.2.1
    have heq : (pt + v).2.2.1 - S.stateCenter =
        (pt.2.2.1 - S.stateCenter) + v.2.2.1 := by
      change (pt.2.2.1 + v.2.2.1) - S.stateCenter = _
      ring
    rw [heq]
    nlinarith [hpi', hvI, hI']
  have hPout : ‖(pt + v).2.2.2 - complexify S.parameterCenter‖ ≤ 3 / 4 * rP := by
    have hsum := norm_add_le (pt.2.2.2 - complexify S.parameterCenter) v.2.2.2
    have heq : (pt + v).2.2.2 - complexify S.parameterCenter =
        (pt.2.2.2 - complexify S.parameterCenter) + v.2.2.2 := by
      change (pt.2.2.2 + v.2.2.2) - complexify S.parameterCenter = _
      ring
    rw [heq]
    nlinarith [hpp', hvP, hP']
  change (pt + v).1 ∈ Metric.closedBall 0 (3 / 4 * rA) ∧
    (pt + v).2.1 ∈ Metric.closedBall 0 (3 / 4 * rA) ∧
      (pt + v).2.2.1 ∈ Metric.closedBall (S.stateCenter : ℂ) (3 / 4 * rI) ∧
        (pt + v).2.2.2 ∈ Metric.closedBall (complexify S.parameterCenter) (3 / 4 * rP)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact hAout
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact hBout
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact hIout
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact hPout

private theorem smallFinal_coefficientCompactSet_sub_room (G : MixedTreeCoefficients S) :
    smallFinal_coefficientCompactSet G ⊆
      mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) := by
  intro pt hpt
  let β := mixedContourBase (mixedRoomData S)
  let rA := 2 * G.amplitude / (64 * β)
  let rI := 2 * G.inputRadius / (64 * β)
  let rP := 2 * G.parameterRadius / (64 * β)
  have hβ : 0 < β := lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
  have hrA : 0 < rA := by
    dsimp [rA]
    exact div_pos (mul_pos (by norm_num) G.amplitude_positive) (mul_pos (by norm_num) hβ)
  have hrI : 0 < rI := by
    dsimp [rI]
    exact div_pos (mul_pos (by norm_num) G.input_positive) (mul_pos (by norm_num) hβ)
  have hrP : 0 < rP := by
    dsimp [rP]
    exact div_pos (mul_pos (by norm_num) G.parameter_positive) (mul_pos (by norm_num) hβ)
  simp only [smallFinal_coefficientCompactSet, Set.mem_prod] at hpt
  rcases hpt with ⟨ha, hb, hi, hp⟩
  have ha' : ‖pt.1‖ ≤ 3 / 4 * rA := by
    simpa [Metric.mem_closedBall, dist_zero_right, rA, β] using ha
  have hb' : ‖pt.2.1‖ ≤ 3 / 4 * rA := by
    simpa [Metric.mem_closedBall, dist_zero_right, rA, β] using hb
  have hi' : ‖pt.2.2.1 - S.stateCenter‖ ≤ 3 / 4 * rI := by
    simpa [Metric.mem_closedBall, dist_eq_norm, rI, β] using hi
  have hp' : ‖pt.2.2.2 - complexify S.parameterCenter‖ ≤ 3 / 4 * rP := by
    simpa [Metric.mem_closedBall, dist_eq_norm, rP, β] using hp
  simp only [mixedSmallCoefficientRoom, mixedCoefficientBox, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [rA, rI, rP, β] at * <;> nlinarith

private theorem smallFinal_inverseRatio_rewrite {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w : ComplexSpace n) (u : ℂ)
    (hunit : g.ratioUnit (fastExtension D) w ≠ 0) (hθ : 1 + smallTheta g 0 z ≠ 0)
    (hu : u = (g.ratioUnit (fastExtension D) w)⁻¹) :
    smallInverseRatio g (fastExtension D) (z, w) = smallFinal_inverseRatioUnit g z u := by
  have hnum :
      (∑ t, (fastPoleRatio g (fastExtension D)).numerator t w * z t) = smallTheta g 0 z := by
    simp [fastPoleRatio, smallTheta]
  have hden :
      (∑ t, (fastPoleRatio g (fastExtension D)).denominator t w * z t) = smallTheta g 1 z := by
    simp [fastPoleRatio, smallTheta, otherMixedClock]
  unfold smallInverseRatio smallFinal_inverseRatioUnit
  rw [hden, hnum, hu]
  simp only [fastPoleRatio]
  field_simp [hunit, hθ, fastPoleRatio] <;> ring_nf

private theorem smallFinal_shift_value_eq {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (Y : MixedChartData A (fastExtension D))
    (G : MixedTreeCoefficients S)
    (κ : MixedSmallConstants g G) (ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (u : ℂ) (v : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hunit : g.ratioUnit (fastExtension D) y.2 ≠ 0)
    (hθ : 1 + smallTheta g 0 (smallSlotShift g ν v.1 y.1) ≠ 0)
    (hu : u = (g.ratioUnit (fastExtension D) y.2)⁻¹) :
    smallValueShift g Y κ.cutoff κ.gevrey ν true p y v =
      smallFinal_baseValueUnit g κ.gevrey ν p
        (smallSlotShift g ν v.1 y.1) u (fastCoefficientPoint Y y.2 + v.2) := by
  have hr := smallFinal_inverseRatio_rewrite g
    (smallSlotShift g ν v.1 y.1) y.2 u hunit hθ hu
  change smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν true p
      (smallSlotShift g ν v.1 y.1, y.2) (fastCoefficientPoint Y y.2 + v.2) = _
  simp [smallBaseValueAt, smallFinal_baseValueUnit, fastSlotAt, hr]

private theorem smallFinal_baseValueUnit_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (u : ℂ) (pt : MixedCoefficientPoint S)
    (hz : ∀ t, ‖z t‖ ≤ 3 * κ.slot)
    (hpt : pt ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S))) :
    AnalyticAt ℂ (fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        (ℂ × MixedCoefficientPoint S) =>
      smallFinal_baseValueUnit g κ.gevrey ν p q.1 q.2.1 q.2.2) (z, (u, pt)) := by
  classical
  have hθ0 := smallFinal_theta_bound g G κ 0 3 z (by norm_num) hz
  have hθ1 := smallFinal_theta_bound g G κ 1 3 z (by norm_num) hz
  have hθ0ne : 1 + smallTheta g 0 z ≠ 0 := by
    intro h
    have hs : smallTheta g 0 z = -1 := by linear_combination h
    rw [hs, norm_neg, norm_one] at hθ0
    norm_num at hθ0
  have hθ1ne : 1 + smallTheta g 1 z ≠ 0 := by
    intro h
    have hs : smallTheta g 1 z = -1 := by linear_combination h
    rw [hs, norm_neg, norm_one] at hθ1
    norm_num at hθ1
  have hlead : (g.leadingCoeff 1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (g.leading_pos 1).ne'
  have hclockden : (g.leadingCoeff 1 : ℂ) * (1 + smallTheta g 1 z) ≠ 0 :=
    mul_ne_zero hlead hθ1ne
  have hqfst : AnalyticAt ℂ
      (fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        (ℂ × MixedCoefficientPoint S) => q.1) (z, (u, pt)) := analyticAt_fst
  have hqfu : AnalyticAt ℂ
      (fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        (ℂ × MixedCoefficientPoint S) => q.2.1) (z, (u, pt)) :=
    analyticAt_fst.comp analyticAt_snd
  have hqpt : AnalyticAt ℂ
      (fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        (ℂ × MixedCoefficientPoint S) => q.2.2) (z, (u, pt)) :=
    analyticAt_snd.comp analyticAt_snd
  have htheta0z : AnalyticAt ℂ
      (fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ => smallTheta g 0 zz) z := by
    unfold smallTheta
    have hsum : AnalyticAt ℂ
        (∑ t ∈ (Finset.univ : Finset (Fin (Fintype.card (FastSlotIndex g)))),
          fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
            fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * zz t) z := by
      refine Finset.analyticAt_sum Finset.univ ?_
      intro t ht
      have hcoord : AnalyticAt ℂ
          (fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ => zz t) z := by
        exact (ContinuousLinearMap.proj (R := ℂ) t).analyticAt z
      exact analyticAt_const.mul hcoord
    convert hsum using 1
    funext zz
    simp
  have htheta1z : AnalyticAt ℂ
      (fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ => smallTheta g 1 zz) z := by
    unfold smallTheta
    have hsum : AnalyticAt ℂ
        (∑ t ∈ (Finset.univ : Finset (Fin (Fintype.card (FastSlotIndex g)))),
          fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
            fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * zz t) z := by
      refine Finset.analyticAt_sum Finset.univ ?_
      intro t ht
      have hcoord : AnalyticAt ℂ
          (fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ => zz t) z := by
        exact (ContinuousLinearMap.proj (R := ℂ) t).analyticAt z
      exact analyticAt_const.mul hcoord
    convert hsum using 1
    funext zz
    simp
  have htheta0w : AnalyticAt ℂ
      (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ℂ => smallTheta g 0 w.1) (z, u) :=
    AnalyticAt.comp (g := fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ => smallTheta g 0 zz)
      (f := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ℂ => w.1)
      htheta0z analyticAt_fst
  have htheta1w : AnalyticAt ℂ
      (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ℂ => smallTheta g 1 w.1) (z, u) :=
    AnalyticAt.comp (g := fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ => smallTheta g 1 zz)
      (f := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ℂ => w.1)
      htheta1z analyticAt_fst
  have hslotInvZ : AnalyticAt ℂ
      (fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
        fastSlotAt g zz (FastSlot.inverse) trivial) z := by
    change AnalyticAt ℂ (fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
      zz (fastSlotEquiv g ⟨FastSlot.inverse, trivial⟩)) z
    exact (ContinuousLinearMap.proj (R := ℂ)
      (fastSlotEquiv g ⟨FastSlot.inverse, trivial⟩)).analyticAt z
  have hslotShiftZ : AnalyticAt ℂ
      (fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
        fastSlotAt g zz FastSlot.shift trivial) z := by
    change AnalyticAt ℂ (fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
      zz (fastSlotEquiv g ⟨FastSlot.shift, trivial⟩)) z
    exact (ContinuousLinearMap.proj (R := ℂ)
      (fastSlotEquiv g ⟨FastSlot.shift, trivial⟩)).analyticAt z
  have hslotInvW : AnalyticAt ℂ
      (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ℂ =>
        fastSlotAt g w.1 FastSlot.inverse trivial) (z, u) :=
    AnalyticAt.comp (g := fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
        fastSlotAt g zz FastSlot.inverse trivial)
      (f := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ℂ => w.1)
      hslotInvZ analyticAt_fst
  have htheta0W : AnalyticAt ℂ
      (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ℂ => smallTheta g 0 w.1) (z, u) :=
    AnalyticAt.comp (g := fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ => smallTheta g 0 zz)
      (f := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ℂ => w.1)
      htheta0z analyticAt_fst
  have htheta1W : AnalyticAt ℂ
      (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ℂ => smallTheta g 1 w.1) (z, u) :=
    AnalyticAt.comp (g := fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ => smallTheta g 1 zz)
      (f := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ℂ => w.1)
      htheta1z analyticAt_fst
  have hratioW : AnalyticAt ℂ
      (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ℂ =>
        smallFinal_inverseRatioUnit g w.1 w.2) (z, u) := by
    have hdenW : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ℂ => 1 + smallTheta g 0 w.1)
        (z, u) :=
      analyticAt_const.add htheta0W
    have hdenInvW : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ℂ =>
          (1 + smallTheta g 0 w.1)⁻¹) (z, u) :=
      hdenW.inv hθ0ne
    unfold smallFinal_inverseRatioUnit
    have honeW : AnalyticAt ℂ
        (fun _ : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ℂ => (1 : ℂ)) (z, u) :=
      analyticAt_const
    have hplusW : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ℂ =>
          1 + smallTheta g 1 w.1) (z, u) := honeW.add htheta1W
    have hraw : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ℂ =>
          fastSlotAt g w.1 FastSlot.inverse trivial *
            (1 + smallTheta g 1 w.1) * w.2 * (1 + smallTheta g 0 w.1)⁻¹) (z, u) :=
      (((hslotInvW.mul hplusW).mul analyticAt_snd).mul hdenInvW)
    simpa [div_eq_mul_inv, fastPoleRatio, fastSlotAt, Function.comp_def] using hraw
  have hslotShiftQ : AnalyticAt ℂ
      (fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        (ℂ × MixedCoefficientPoint S) => fastSlotAt g q.1 FastSlot.shift trivial)
      (z, (u, pt)) :=
    AnalyticAt.comp (g := fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
        fastSlotAt g zz FastSlot.shift trivial)
      (f := fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        (ℂ × MixedCoefficientPoint S) => q.1) hslotShiftZ hqfst
  have hratioQ : AnalyticAt ℂ
      (fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        (ℂ × MixedCoefficientPoint S) => smallFinal_inverseRatioUnit g q.1 q.2.1)
      (z, (u, pt)) := by
    exact AnalyticAt.comp
      (g := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ℂ =>
        smallFinal_inverseRatioUnit g w.1 w.2)
      (f := fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        (ℂ × MixedCoefficientPoint S) => (q.1, q.2.1))
      hratioW (hqfst.prod hqfu)
  have hmap : AnalyticAt ℂ (fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
      (ℂ × MixedCoefficientPoint S) =>
      (smallFinal_inverseRatioUnit g q.1 q.2.1, (fastSlotAt g q.1 FastSlot.shift trivial, q.2.2)))
      (z, (u, pt)) := hratioQ.prod (hslotShiftQ.prod hqpt)
  have hD : ‖fastSlotAt g z .shift trivial‖ < 1 / 2 := by
    have hs : κ.slot ≤ 1 / 16 := κ.slot_le
    have ht : ‖fastSlotAt g z .shift trivial‖ ≤ 3 * κ.slot := by
      simpa [fastSlotAt] using hz (fastSlotEquiv g ⟨.shift, trivial⟩)
    nlinarith
  have hroom : (fastSlotAt g z .shift trivial, pt) ∈ mixedSmallDampingRoom G
      (64 * mixedContourBase (mixedRoomData S)) := ⟨hD, hpt⟩
  have hpoly : ∀ l : ℕ, AnalyticAt ℂ
      (fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
          (ℂ × MixedCoefficientPoint S) =>
        mixedSmallFullPolynomial S ν l (fastGevreyDegree κ.gevrey p)
          (smallFinal_inverseRatioUnit g q.1 q.2.1,
            (fastSlotAt g q.1 .shift trivial, q.2.2))) (z, (u, pt)) := by
    intro l
    have hpolyAt := I.charges.polynomial_analytic ν hν l (fastGevreyDegree κ.gevrey p)
      (smallFinal_inverseRatioUnit g z u, (fastSlotAt g z .shift trivial, pt)) hroom
    exact AnalyticAt.comp
      (g := fun w : ℂ × (ℂ × MixedCoefficientPoint S) =>
        mixedSmallFullPolynomial S ν l (fastGevreyDegree κ.gevrey p) w)
      (f := fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        (ℂ × MixedCoefficientPoint S) =>
        (smallFinal_inverseRatioUnit g q.1 q.2.1,
          (fastSlotAt g q.1 FastSlot.shift trivial, q.2.2))) hpolyAt hmap
  have hclockZ : ∀ l : ℕ, AnalyticAt ℂ
      (fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ => smallClockPrefactor g ν l zz) z := by
    intro l
    have hlead0Z : AnalyticAt ℂ
        (fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
          fastSlotAt g zz (.leadInverse 0) trivial) z := by
      change AnalyticAt ℂ (fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
        zz (fastSlotEquiv g ⟨.leadInverse 0, trivial⟩)) z
      exact (ContinuousLinearMap.proj (R := ℂ)
        (fastSlotEquiv g ⟨.leadInverse 0, trivial⟩)).analyticAt z
    have hlead1Z : AnalyticAt ℂ
        (fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
          fastSlotAt g zz (.leadInverse 1) trivial) z := by
      change AnalyticAt ℂ (fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
        zz (fastSlotEquiv g ⟨.leadInverse 1, trivial⟩)) z
      exact (ContinuousLinearMap.proj (R := ℂ)
        (fastSlotEquiv g ⟨.leadInverse 1, trivial⟩)).analyticAt z
    have hmain : AnalyticAt ℂ
        (fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
          (g.leadingCoeff 0 : ℂ) * (1 + smallTheta g 0 zz)) z :=
      analyticAt_const.mul (analyticAt_const.add htheta0z)
    have hother : AnalyticAt ℂ
        (fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
          (g.leadingCoeff 1 : ℂ) * (1 + smallTheta g 1 zz)) z :=
      analyticAt_const.mul (analyticAt_const.add htheta1z)
    have hotherInv : AnalyticAt ℂ
        (fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
          ((g.leadingCoeff 1 : ℂ) * (1 + smallTheta g 1 zz))⁻¹) z :=
      hother.inv hclockden
    have hfirst : AnalyticAt ℂ
        (fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
          ((g.leadingCoeff 0 : ℂ) * (1 + smallTheta g 0 zz)) ^
            (l + mixedSmallInverseShift S ν)) z := hmain.pow _
    have hsecond : AnalyticAt ℂ
        (fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
          fastSlotAt g zz (.leadInverse 0) trivial ^
            (smallLeadPower S ν - (l + mixedSmallInverseShift S ν))) z := hlead0Z.pow _
    have hthird : AnalyticAt ℂ
        (fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
          (((g.leadingCoeff 1 : ℂ) * (1 + smallTheta g 1 zz))⁻¹ *
            fastSlotAt g zz (.leadInverse 1) trivial) ^ mixedSmallInverseShift S ν) z :=
      (hotherInv.mul hlead1Z).pow _
    have hraw : AnalyticAt ℂ
        (fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
          (((g.leadingCoeff 0 : ℂ) * (1 + smallTheta g 0 zz)) ^
              (l + mixedSmallInverseShift S ν) *
            fastSlotAt g zz (.leadInverse 0) trivial ^
              (smallLeadPower S ν - (l + mixedSmallInverseShift S ν))) *
            (((g.leadingCoeff 1 : ℂ) * (1 + smallTheta g 1 zz))⁻¹ *
              fastSlotAt g zz (.leadInverse 1) trivial) ^ mixedSmallInverseShift S ν) z :=
      ((hfirst.mul hsecond).mul hthird)
    simpa [smallClockPrefactor, fastSlotAt, otherMixedClock, Function.comp_def] using hraw
  have hclock : ∀ l : ℕ, AnalyticAt ℂ
      (fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        (ℂ × MixedCoefficientPoint S) => smallClockPrefactor g ν l q.1) (z, (u, pt)) := by
    intro l
    exact AnalyticAt.comp
      (g := fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ => smallClockPrefactor g ν l zz)
      (f := fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        (ℂ × MixedCoefficientPoint S) => q.1) (hclockZ l) hqfst
  have hstatePt : AnalyticAt ℂ (fun w : MixedCoefficientPoint S => w.2.2.1) pt :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  have hstateAt : AnalyticAt ℂ
      (fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        (ℂ × MixedCoefficientPoint S) => q.2.2.2.2.1) (z, (u, pt)) :=
    AnalyticAt.comp (g := fun w : MixedCoefficientPoint S => w.2.2.1)
      (f := fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        (ℂ × MixedCoefficientPoint S) => q.2.2) hstatePt
      (analyticAt_snd.comp analyticAt_snd)
  have hshiftAt : AnalyticAt ℂ
      (fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        (ℂ × MixedCoefficientPoint S) => fastSlotAt g q.1 FastSlot.shift trivial)
      (z, (u, pt)) :=
    AnalyticAt.comp (g := fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
        fastSlotAt g zz FastSlot.shift trivial)
      (f := fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        (ℂ × MixedCoefficientPoint S) => q.1) hslotShiftZ hqfst
  have hfree : AnalyticAt ℂ
      (fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        (ℂ × MixedCoefficientPoint S) =>
        smallFreeTerm S ν (fastSlotAt g q.1 FastSlot.shift trivial) q.2.2)
      (z, (u, pt)) := by
    by_cases hν0 : ν = 0
    · simp [smallFreeTerm, hν0]
      by_cases hd : S.damped
      · simp [hd]
        exact (hshiftAt.pow (mixedRateDenominator S)).mul hstateAt
      · simp [hd]
        exact hstateAt
    · simp [smallFreeTerm, hν0]
      exact analyticAt_const
  have hchargeZ : AnalyticAt ℂ
      (fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ => smallChargeFactor g ν zz) z := by
    unfold smallChargeFactor
    split_ifs with hν0
    · exact analyticAt_const
    · simpa [fastSlotAt] using
        (smallFinal_analytic_pi_apply (fastSlotEquiv g ⟨FastSlot.charge, trivial⟩) z)
  have hcharge : AnalyticAt ℂ
      (fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        (ℂ × MixedCoefficientPoint S) => smallChargeFactor g ν q.1) (z, (u, pt)) :=
    AnalyticAt.comp (g := fun zz : Fin (Fintype.card (FastSlotIndex g)) → ℂ => smallChargeFactor g ν zz)
      (f := fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        (ℂ × MixedCoefficientPoint S) => q.1) hchargeZ hqfst
  have hsum : AnalyticAt ℂ
      (fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        (ℂ × MixedCoefficientPoint S) => ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        smallClockPrefactor g ν l q.1 *
          mixedSmallFullPolynomial S ν l (fastGevreyDegree κ.gevrey p)
            (smallFinal_inverseRatioUnit g q.1 q.2.1,
              (fastSlotAt g q.1 FastSlot.shift trivial, q.2.2))) (z, (u, pt)) := by
    have hsumFun : AnalyticAt ℂ
        (∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
          fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
              (ℂ × MixedCoefficientPoint S) =>
            smallClockPrefactor g ν l q.1 *
              mixedSmallFullPolynomial S ν l (fastGevreyDegree κ.gevrey p)
                (smallFinal_inverseRatioUnit g q.1 q.2.1,
                  (fastSlotAt g q.1 FastSlot.shift trivial, q.2.2))) (z, (u, pt)) := by
      refine Finset.analyticAt_sum (Finset.range (mixedSmallClusterBound S ν)) ?_
      intro l hl
      exact (hclock l).mul (hpoly l)
    convert hsumFun using 1
    funext q
    simp
  have hvalueAt : AnalyticAt ℂ
      (fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        (ℂ × MixedCoefficientPoint S) =>
        smallFreeTerm S ν (fastSlotAt g q.1 FastSlot.shift trivial) q.2.2 +
        smallChargeFactor g ν q.1 *
          ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
            smallClockPrefactor g ν l q.1 *
              mixedSmallFullPolynomial S ν l (fastGevreyDegree κ.gevrey p)
                (smallFinal_inverseRatioUnit g q.1 q.2.1,
                  (fastSlotAt g q.1 FastSlot.shift trivial, q.2.2))) (z, (u, pt)) :=
    hfree.add (hcharge.mul hsum)
  by_cases hcharge : ν ∈ smallChargeSet S
  · simpa [smallFinal_baseValueUnit, hcharge] using hvalueAt
  · simp [smallFinal_baseValueUnit, hcharge]
    exact analyticAt_const

private theorem smallFinal_jet_analytic
    (f : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ) (word : List (Fin a))
    {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (mixedOutputJet C f word) U := by
  induction word generalizing f with
  | nil => exact hf
  | cons j rest ih =>
      have hrest := ih f hf
      have hderiv := hrest.fderiv_of_isOpen hU
      have happly : AnalyticOnNhd ℂ
          ((ContinuousLinearMap.apply ℂ ℂ (mixedDirection (C.layout (Pi.single j 1)))) ∘
            (fderiv ℂ (mixedOutputJet C f rest))) U :=
        (ContinuousLinearMap.apply ℂ ℂ (mixedDirection (C.layout (Pi.single j 1)))).comp_analyticOnNhd hderiv
      simpa [mixedOutputJet, Function.comp_def] using happly

private theorem smallFinal_norm_fderiv_le_of_analytic_bound
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : V → ℂ} {R M : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R))
    (hb : ∀ x ∈ Metric.ball (0 : V) R, ‖f x‖ ≤ M) :
    ∀ x ∈ Metric.ball (0 : V) (R / 3), ‖fderiv ℂ f x‖ ≤ 3 * M / R := by
  have hM : 0 ≤ M := by
    have h0 : (0 : V) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
    exact (norm_nonneg (f 0)).trans (hb 0 h0)
  have hball : Metric.closedBall (0 : V) (2 * (R / 3)) ⊆ Metric.ball 0 R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [hR]
  intro x hx
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  let r : ℝ := (R / 3) / ‖v‖
  have hr : 0 < r := div_pos (by positivity) (norm_pos_iff.mpr hv)
  have hcurve (t : ℂ) (ht : t ∈ closure (Metric.ball (0 : ℂ) r)) :
      x + t • v ∈ Metric.ball (0 : V) R := by
    have ht' : ‖t‖ ≤ r := by
      rw [closure_ball _ hr.ne', Metric.mem_closedBall, dist_zero_right] at ht
      exact ht
    have htv : ‖t • v‖ ≤ R / 3 := by
      rw [norm_smul]
      calc
        ‖t‖ * ‖v‖ ≤ r * ‖v‖ := mul_le_mul_of_nonneg_right ht' (norm_nonneg _)
        _ = R / 3 := by dsimp [r]; field_simp [ne_of_gt (norm_pos_iff.mpr hv)]
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx' : ‖x‖ < R / 3 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    calc
      ‖x + t • v‖ ≤ ‖x‖ + ‖t • v‖ := norm_add_le _ _
      _ ≤ R / 3 + R / 3 := add_le_add hx'.le htv
      _ = 2 * (R / 3) := by ring
  let g : ℂ → ℂ := fun t => f (x + t • v)
  have hinner : Differentiable ℂ (fun t : ℂ => x + t • v) := by fun_prop
  have hgdiffcl : DifferentiableOn ℂ g (closure (Metric.ball (0 : ℂ) r)) := by
    intro t ht
    exact ((hf _ (hcurve t ht)).differentiableAt.comp t hinner.differentiableAt).differentiableWithinAt
  have hgC : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) r) := hgdiffcl.diffContOnCl
  have hsphere : ∀ t ∈ Metric.sphere (0 : ℂ) r, ‖g t‖ ≤ M := by
    intro t ht
    have ht' : t ∈ closure (Metric.ball (0 : ℂ) r) := by
      rw [closure_ball _ hr.ne']
      exact Metric.sphere_subset_closedBall ht
    exact hb _ (hcurve t ht')
  have hderiv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hgC hsphere
  have houter : DifferentiableAt ℂ f x := by
    apply (hf x ?_).differentiableAt
    rw [Metric.mem_ball, dist_zero_right]
    have hx' : ‖x‖ < R / 3 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    linarith [hR]
  have houter' : DifferentiableAt ℂ f (x + (0 : ℂ) • v) := by simpa using houter
  have hchain := fderiv_comp_deriv (l := f) (f := fun t : ℂ => x + t • v) (x := (0 : ℂ))
    houter' hinner.differentiableAt
  have hinnerderiv : deriv (fun t : ℂ => x + t • v) 0 = v := by
    rw [deriv_const_add, deriv_smul_const differentiableAt_id]
    simp
  have hchain' : deriv (fun t : ℂ => f (x + t • v)) 0 = fderiv ℂ f x v := by
    simpa [Function.comp_def, hinnerderiv] using hchain
  have hderiv' : ‖fderiv ℂ f x v‖ ≤ M / r := by
    calc
      ‖fderiv ℂ f x v‖ = ‖deriv (fun t : ℂ => f (x + t • v)) 0‖ := by rw [← hchain']
      _ = ‖deriv g 0‖ := by simp [g]
      _ ≤ M / r := hderiv
  have hrw : M / r = (3 * M / R) * ‖v‖ := by
    dsimp [r]
    field_simp [ne_of_gt hR, ne_of_gt (norm_pos_iff.mpr hv)]
  calc
    ‖fderiv ℂ f x v‖ ≤ M / r := hderiv'
    _ = (3 * M / R) * ‖v‖ := hrw

private def smallFinal_jetBoundConstant (C : MixedCertificate K S) :
    List (Fin a) → ℝ → ℝ → ℝ
  | [], ρ, M => max M 0
  | j :: rest, ρ, M =>
      3 * smallFinal_jetBoundConstant C rest ρ M /
        (ρ / (3 : ℝ) ^ rest.length) *
          ‖mixedDirection (C.layout (Pi.single j 1))‖

private theorem smallFinal_jet_bound
    (word : List (Fin a)) (f : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    (ρ M : ℝ) (hρ : 0 < ρ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ))
    (hb : ∀ x ∈ Metric.ball (0 : ((ℂ × ℂ) × MixedCoefficientPoint S)) ρ, ‖f x‖ ≤ M) :
    ∀ x ∈ Metric.ball (0 : ((ℂ × ℂ) × MixedCoefficientPoint S))
        (ρ / (3 : ℝ) ^ word.length),
      ‖mixedOutputJet C f word x‖ ≤ smallFinal_jetBoundConstant C word ρ M := by
  induction word generalizing f ρ M with
  | nil =>
      intro x hx
      have hx' : x ∈ Metric.ball (0 : ((ℂ × ℂ) × MixedCoefficientPoint S)) ρ := by simpa using hx
      exact (hb x hx').trans (le_max_left M 0)
  | cons j rest ih =>
      have hM₁ := ih (f := f) (ρ := ρ) (M := M) (hρ := hρ) (hf := hf) (hb := hb)
      let M₁ := smallFinal_jetBoundConstant C rest ρ M
      let r : ℝ := ρ / (3 : ℝ) ^ rest.length
      have hr : 0 < r := div_pos hρ (by positivity)
      have hG : AnalyticOnNhd ℂ (mixedOutputJet C f rest) (Metric.ball 0 r) := by
        exact (smallFinal_jet_analytic f rest (U := Metric.ball 0 ρ) Metric.isOpen_ball hf).mono (by
          intro x hx
          rw [Metric.mem_ball, dist_zero_right] at hx ⊢
          have hden : (1 : ℝ) ≤ (3 : ℝ) ^ rest.length := one_le_pow₀ (by norm_num)
          have hr' : r ≤ ρ := by dsimp [r]; exact div_le_self hρ.le hden
          exact lt_of_lt_of_le hx hr')
      have hGbound : ∀ x ∈ Metric.ball
          (0 : ((ℂ × ℂ) × MixedCoefficientPoint S)) r,
          ‖mixedOutputJet C f rest x‖ ≤ M₁ := by
        intro x hx
        have hx' : x ∈ Metric.ball (0 : ((ℂ × ℂ) × MixedCoefficientPoint S))
            (ρ / (3 : ℝ) ^ rest.length) := by
          simpa [r] using hx
        exact hM₁ x hx'
      have hderiv := smallFinal_norm_fderiv_le_of_analytic_bound hr hG hGbound
      let e := mixedDirection (C.layout (Pi.single j 1))
      let M₂ := 3 * M₁ / r * ‖e‖
      have hradius : ρ / (3 : ℝ) ^ (rest.length + 1) = r / 3 := by
        dsimp [r]
        rw [pow_succ]
        ring
      intro x hx
      have hx' : x ∈ Metric.ball (0 : ((ℂ × ℂ) × MixedCoefficientPoint S)) (r / 3) := by
        simpa [hradius] using hx
      rw [mixedOutputJet]
      change ‖fderiv ℂ (mixedOutputJet C f rest) x e‖ ≤ M₂
      calc
        ‖fderiv ℂ (mixedOutputJet C f rest) x e‖ ≤
            ‖fderiv ℂ (mixedOutputJet C f rest) x‖ * ‖e‖ :=
              (fderiv ℂ (mixedOutputJet C f rest) x).le_opNorm e
        _ ≤ (3 * M₁ / r) * ‖e‖ :=
              mul_le_mul_of_nonneg_right (hderiv x hx') (norm_nonneg _)
        _ = M₂ := rfl

/-- Final cutoff-free extractions use ordinary fixed polydiscs. Source: `08-mixed.tex:1175–1183`. -/
theorem smallPreChart_final_later_bound {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (p : ℤ),
      g.retirementNode.val + 1 ≤ j →
        ∃ (ρ : ℝ) (M : ℝ),
          0 < ρ ∧
            ρ ≤ 1 ∧
              ∀
                x ∈
                  ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                        (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
                        (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
                        (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p)
                        (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν true p)
                          (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true
                            p))).extractDomain
                    j,
                (∀ (t : Fin (smallBasePres g (fastChartData A) ν hν).count),
                    (smallBasePres g (fastChartData A) ν hν).Early (j + 1) t →
                      ¬(smallBasePres g (fastChartData A) ν hν).Early j t →
                        ‖(smallBasePres g (fastChartData A) ν hν).argument t x‖ ≤ ρ / 4) →
                  ∀ (y : (Fin (smallBasePres g (fastChartData A) ν hν).count → ℂ) × ComplexSpace n),
                    y.2 = ((smallBasePres g (fastChartData A) ν hν).pointAt (j + 1) x).2 →
                      (∀ (t : Fin (smallBasePres g (fastChartData A) ν hν).count),
                          ‖y.1 t -
                                ((smallBasePres g (fastChartData A) ν hν).pointAt (j + 1) x).1
                                  t‖ ≤
                            ρ) →
                        y ∈ smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p ∧
                          ‖smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p y‖ ≤ M := by
  classical
  intro ν hν j p hj
  let β := mixedContourBase (mixedRoomData S)
  let rA := 2 * G.amplitude / (64 * β)
  let rI := 2 * G.inputRadius / (64 * β)
  let rP := 2 * G.parameterRadius / (64 * β)
  let rmin := min rA (min rI rP)
  have hβ : 0 < β := lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
  have hrA : 0 < rA := by
    dsimp [rA]
    exact div_pos (mul_pos (by norm_num) G.amplitude_positive) (mul_pos (by norm_num) hβ)
  have hrI : 0 < rI := by
    dsimp [rI]
    exact div_pos (mul_pos (by norm_num) G.input_positive) (mul_pos (by norm_num) hβ)
  have hrP : 0 < rP := by
    dsimp [rP]
    exact div_pos (mul_pos (by norm_num) G.parameter_positive) (mul_pos (by norm_num) hβ)
  have hrmin : 0 < rmin := by dsimp [rmin]; positivity

  let shiftSet := smallFinal_shiftCompactSet g G κ
  have hshiftSet : IsCompact shiftSet := smallFinal_shiftCompactSet_isCompact g G κ
  have hshiftContinuous : ContinuousOn
      (fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × (ℂ × ℂ) =>
        smallSlotShift g ν q.2 q.1) shiftSet :=
    (smallFinal_smallSlotShift_continuous g ν).continuousOn
  have hshiftUniform := hshiftSet.uniformContinuousOn_of_continuous hshiftContinuous
  obtain ⟨δ, hδ, hδmod⟩ := Metric.uniformContinuousOn_iff.mp hshiftUniform κ.slot κ.slot_pos

  let Kset : Set ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
      (ℂ × MixedCoefficientPoint S)) :=
    Metric.closedBall (0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (3 * κ.slot) ×ˢ
      (Metric.closedBall (0 : ℂ) (1 / (2048 * κ.cutoff)) ×ˢ
        smallFinal_coefficientCompactSet G)
  have hKset : IsCompact Kset := by
    dsimp [Kset]
    exact (isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (smallFinal_coefficientCompactSet_isCompact G))
  have hKcont : ContinuousOn
      (fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
          (ℂ × MixedCoefficientPoint S) =>
        smallFinal_baseValueUnit g κ.gevrey ν p q.1 q.2.1 q.2.2) Kset := by
    intro q hq
    have hqslotNorm : ‖q.1‖ ≤ 3 * κ.slot := by
      simpa [Kset, Metric.mem_closedBall, dist_zero_right] using hq.1
    have hqslot : ∀ t, ‖q.1 t‖ ≤ 3 * κ.slot := by
      intro t
      exact (norm_le_pi_norm q.1 t).trans hqslotNorm
    have hqpt : q.2.2 ∈ mixedSmallCoefficientRoom G (64 * β) :=
      smallFinal_coefficientCompactSet_sub_room G hq.2.2
    have hAt := smallFinal_baseValueUnit_analyticAt g G I κ ν hν p q.1 q.2.1 q.2.2
      hqslot hqpt
    exact hAt.continuousAt.continuousWithinAt
  obtain ⟨Mbase, hMbase⟩ := hKset.exists_bound_of_continuousOn hKcont

  let ρ := min δ (min (κ.slot / 8) (min (rmin / 8) 1))
  have hslot8 : 0 < κ.slot / 8 := div_pos κ.slot_pos (by norm_num)
  have hrmin8 : 0 < rmin / 8 := div_pos hrmin (by norm_num)
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact lt_min hδ (lt_min hslot8 (lt_min hrmin8 (by norm_num)))
  have hρδ : ρ ≤ δ := by dsimp [ρ]; exact min_le_left _ _
  have hρinner : ρ ≤ min (κ.slot / 8) (min (rmin / 8) 1) := by
    dsimp [ρ]
    exact min_le_right _ _
  have hρslot8 : ρ ≤ κ.slot / 8 := hρinner.trans (min_le_left _ _)
  have hρslot : ρ ≤ κ.slot / 4 := by nlinarith
  have hρrmin : ρ ≤ rmin / 8 := by
    calc
      ρ ≤ min (κ.slot / 8) (min (rmin / 8) 1) := hρinner
      _ ≤ min (rmin / 8) 1 := min_le_right _ _
      _ ≤ rmin / 8 := min_le_left _ _
  have hρone : ρ ≤ 1 := by
    calc
      ρ ≤ min (κ.slot / 8) (min (rmin / 8) 1) := hρinner
      _ ≤ min (rmin / 8) 1 := min_le_right _ _
      _ ≤ 1 := min_le_right _ _
  have hρA : ρ ≤ rA / 8 := by
    exact hρrmin.trans (mul_le_mul_of_nonneg_right (min_le_left rA (min rI rP)) (by norm_num))
  have hρI : ρ ≤ rI / 8 := by
    exact hρrmin.trans (mul_le_mul_of_nonneg_right
      (le_trans (min_le_right rA (min rI rP)) (min_le_left rI rP)) (by norm_num))
  have hρP : ρ ≤ rP / 8 := by
    exact hρrmin.trans (mul_le_mul_of_nonneg_right
      (le_trans (min_le_right rA (min rI rP)) (min_le_right rI rP)) (by norm_num))
  let M := smallFinal_jetBoundConstant C word ρ Mbase
  refine ⟨ρ, M, hρ, hρone, ?_⟩
  intro x hx _hband y hy2 hyd
  have hyd' : ∀ t, ‖y.1 t -
      ((smallBasePres g (fastChartData A) ν hν).pointAt (j + 1) x).1 t‖ ≤ κ.slot / 4 := by
    intro t
    have ht := hyd t
    have hs := κ.slot_pos
    nlinarith [hρslot]
  obtain ⟨hwide, hpt128, hslot⟩ :=
    smallFinal_point_wide g G I κ ν hν j p word hj x hx y hy2 hyd'
  have hyWide := hwide
  rcases hyWide with ⟨hyOrd, hyCoeff, hySlots, hyUnit, hyDen, hyStage, hfloor⟩
  let unit := g.ratioUnit (fastExtension D) y.2
  let u := unit⁻¹
  let pt := fastCoefficientPoint (fastChartData A) y.2
  have hfloorUnit : 2048 * κ.cutoff < ‖unit‖ := by simpa [unit] using hfloor
  have hunit : unit ≠ 0 := by
    intro h
    rw [h, norm_zero] at hfloorUnit
    linarith [κ.cutoff_pos]
  have huNorm : ‖u‖ ≤ 1 / (2048 * κ.cutoff) := by
    dsimp [u]
    rw [norm_inv]
    simpa [one_div] using
      (one_div_le_one_div_of_le (by positivity [κ.cutoff_pos]) hfloorUnit.le)
  have huClosed : u ∈ Metric.closedBall (0 : ℂ) (1 / (2048 * κ.cutoff)) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact huNorm
  have hpt128' : pt ∈ mixedSmallCoefficientRoom G (128 * β) := by
    simpa [pt] using hpt128
  let z : Fin (Fintype.card (FastSlotIndex g)) → ℂ := by
    simpa [smallBasePres] using y.1
  have hzEq : z = y.1 := by
    funext t
    rfl
  have hzBase : ∀ t, ‖z t‖ ≤ 5 / 4 * κ.slot := by
    intro t
    simpa [z, smallBasePres] using hslot t

  have hshiftSlots : ∀ v ∈ Metric.ball
      (0 : ((ℂ × ℂ) × MixedCoefficientPoint S)) ρ, ∀ t,
        ‖smallSlotShift g ν v.1 z t‖ ≤ 3 * κ.slot := by
    intro v hv t
    have hnormv : ‖v‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have hyclosed : z ∈ Metric.closedBall (0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
        (5 / 4 * κ.slot) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg (by linarith [κ.slot_pos])).2 hzBase
    have hvclock : v.1 ∈ Metric.closedBall (0 : ℂ × ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_fst_le v).trans (hnormv.le.trans hρone)
    have hleft : (z, v.1) ∈ smallFinal_shiftCompactSet g G κ := by
      change z ∈ Metric.closedBall (0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
          (5 / 4 * κ.slot) ∧ v.1 ∈ Metric.closedBall (0 : ℂ × ℂ) 1
      exact ⟨hyclosed, hvclock⟩
    have hright : (z, (0 : ℂ × ℂ)) ∈ smallFinal_shiftCompactSet g G κ := by
      change z ∈ Metric.closedBall (0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
          (5 / 4 * κ.slot) ∧ (0 : ℂ × ℂ) ∈ Metric.closedBall (0 : ℂ × ℂ) 1
      exact ⟨hyclosed, by simp [Metric.mem_closedBall]⟩
    have hdist : dist (z, v.1) (z, (0 : ℂ × ℂ)) < δ := by
      rw [dist_eq_norm]
      have hp : ‖(z, v.1) - (z, (0 : ℂ × ℂ))‖ = ‖v.1‖ := by simp
      rw [hp]
      calc
        ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
        _ < ρ := hnormv
        _ ≤ δ := hρδ
    have hclose := hδmod _ hleft _ hright hdist
    have hzero := smallFinal_smallSlotShift_zero g ν z
    have hdiff : ‖smallSlotShift g ν v.1 z - z‖ < κ.slot := by
      simpa [dist_eq_norm, hzero] using hclose
    have hcoord := norm_le_pi_norm (smallSlotShift g ν v.1 z - z) t
    have hcoord' : ‖smallSlotShift g ν v.1 z t - z t‖ ≤
        ‖smallSlotShift g ν v.1 z - z‖ := by simpa using hcoord
    have htri : ‖smallSlotShift g ν v.1 z t‖ ≤
        ‖smallSlotShift g ν v.1 z t - z t‖ + ‖z t‖ := by
      calc
        _ = ‖(smallSlotShift g ν v.1 z t - z t) + z t‖ := by congr 1 <;> ring
        _ ≤ _ := norm_add_le _ _
    have hs := κ.slot_pos
    nlinarith [hzBase t, hcoord']

  let f : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ := fun v =>
    smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν true p y v
  let fAux : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ := fun v =>
    smallFinal_baseValueUnit g κ.gevrey ν p (smallSlotShift g ν v.1 z) u (pt + v.2)
  have hptShift : ∀ v ∈ Metric.ball (0 : ((ℂ × ℂ) × MixedCoefficientPoint S)) ρ,
      pt + v.2 ∈ smallFinal_coefficientCompactSet G := by
    intro v hv
    have hvn : ‖v.2‖ ≤ ρ := by
      have hv' : ‖v‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hv
      exact (norm_snd_le v).trans hv'.le
    exact smallFinal_coefficient_shift_mem pt v.2 ρ hpt128' hvn hρA hρI hρP
  have hqMem : ∀ v ∈ Metric.ball (0 : ((ℂ × ℂ) × MixedCoefficientPoint S)) ρ,
      (smallSlotShift g ν v.1 z, (u, pt + v.2)) ∈ Kset := by
    intro v hv
    have hzv : ∀ t, ‖smallSlotShift g ν v.1 z t‖ ≤ 3 * κ.slot := hshiftSlots v hv
    have hslotv : smallSlotShift g ν v.1 z ∈
        Metric.closedBall (0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (3 * κ.slot) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg (by linarith [κ.slot_pos])).2 hzv
    change smallSlotShift g ν v.1 z ∈
        Metric.closedBall (0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (3 * κ.slot) ∧
      (u, pt + v.2) ∈ Metric.closedBall (0 : ℂ) (1 / (2048 * κ.cutoff)) ×ˢ
        smallFinal_coefficientCompactSet G
    exact ⟨hslotv, huClosed, hptShift v hv⟩
  have hformulaEq : ∀ v ∈ Metric.ball (0 : ((ℂ × ℂ) × MixedCoefficientPoint S)) ρ,
      f v = fAux v := by
    intro v hv
    let zv := smallSlotShift g ν v.1 z
    have hzv : ∀ t, ‖zv t‖ ≤ 3 * κ.slot := hshiftSlots v hv
    have htheta0 := smallFinal_theta_bound g G κ 0 3 zv (by norm_num) hzv
    have htheta0ne : 1 + smallTheta g 0 zv ≠ 0 := by
      intro h
      have hs : smallTheta g 0 zv = -1 := by linear_combination h
      rw [hs, norm_neg, norm_one] at htheta0
      norm_num at htheta0
    have htheta0ne' : 1 + smallTheta g 0 (smallSlotShift g ν v.1 y.1) ≠ 0 := by
      simpa [hzEq] using htheta0ne
    have heq := smallFinal_shift_value_eq g (fastChartData A) G κ ν p y u v
      hunit htheta0ne' (by rfl)
    simpa [f, fAux, zv, hzEq] using heq
  have hFana : AnalyticOnNhd ℂ f (Metric.ball 0 ρ) := by
    intro v hv
    let zv := smallSlotShift g ν v.1 z
    let ptv := pt + v.2
    have hzv : ∀ t, ‖zv t‖ ≤ 3 * κ.slot := hshiftSlots v hv
    have hptvRoom := smallFinal_coefficientCompactSet_sub_room G (hptShift v hv)
    have hBaseAt := smallFinal_baseValueUnit_analyticAt g G I κ ν hν p zv u ptv hzv hptvRoom
    have hshiftAt := smallFinal_smallSlotShift_analyticAt g ν z v.1
    have hshiftMap := hshiftAt.comp analyticAt_fst
    have hptMap : AnalyticAt ℂ
        (fun w : (ℂ × ℂ) × MixedCoefficientPoint S => pt + w.2) v :=
      analyticAt_const.add analyticAt_snd
    have hmap : AnalyticAt ℂ
        (fun w : (ℂ × ℂ) × MixedCoefficientPoint S =>
          (smallSlotShift g ν w.1 z, (u, pt + w.2))) v :=
      hshiftMap.prod (analyticAt_const.prod hptMap)
    have hAuxAt : AnalyticAt ℂ fAux v := by
      simpa [fAux, zv, ptv, Function.comp_def] using
        (AnalyticAt.comp
          (g := fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
              (ℂ × MixedCoefficientPoint S) =>
            smallFinal_baseValueUnit g κ.gevrey ν p q.1 q.2.1 q.2.2)
          (f := fun w : (ℂ × ℂ) × MixedCoefficientPoint S =>
            (smallSlotShift g ν w.1 z, (u, pt + w.2))) hBaseAt hmap)
    have hEq : fAux =ᶠ[nhds v] f := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hv] with w hw
      exact (hformulaEq w hw).symm
    exact AnalyticAt.congr hAuxAt hEq
  have hFbound : ∀ v ∈ Metric.ball (0 : ((ℂ × ℂ) × MixedCoefficientPoint S)) ρ,
      ‖f v‖ ≤ Mbase := by
    intro v hv
    rw [hformulaEq v hv]
    change ‖smallFinal_baseValueUnit g κ.gevrey ν p
      (smallSlotShift g ν v.1 z) u (pt + v.2)‖ ≤ Mbase
    exact hMbase (smallSlotShift g ν v.1 z, (u, pt + v.2)) (hqMem v hv)
  have hjet := smallFinal_jet_bound (C := C) word f ρ Mbase hρ (by simpa [f] using hFana)
    (by simpa [f] using hFbound)
  have hvalue : ‖smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p y‖ ≤ M := by
    change ‖mixedOutputJet C f word 0‖ ≤ smallFinal_jetBoundConstant C word ρ Mbase
    exact hjet 0 (Metric.mem_ball_self
      (div_pos hρ (by positivity : (0 : ℝ) < (3 : ℝ) ^ word.length)))
  exact ⟨hwide, hvalue⟩

end Hilbert16.MixedLayers
