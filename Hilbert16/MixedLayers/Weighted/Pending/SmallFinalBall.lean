import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallNormalDefs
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
import Hilbert16.MixedLayers.Weighted.Pending.SmallWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
import Hilbert16.OneRateLayers.Pending.InverseClockArgument
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.ShiftBound
import Hilbert16.Retest.PrefixSupport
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

private theorem smallBall_ratioUnit_lower {A : PrimitiveFlagMap (.mixed S C) D}
    {G : MixedTreeCoefficients S} (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G)
    (w : ComplexSpace n) (hw : w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius)) :
    g.leadingCoeff 0 / g.leadingCoeff 1 * Real.exp (-3 * κ.backgroundBound) ≤
      ‖g.ratioUnit (fastExtension D) w‖ := by
  have hc : 0 < g.leadingCoeff 0 / g.leadingCoeff 1 :=
    div_pos (g.leading_pos 0) (g.leading_pos 1)
  have hc0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hc1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hb0 := κ.ball_background w hw (g.leadingNode 0)
  have hb1 := κ.ball_background w hw (g.leadingNode 1)
  have hbk := κ.ball_background w hw g.ratioNode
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

private theorem smallBall_wide_mem_true {A : PrimitiveFlagMap (.mixed S C) D} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G) (ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hy : y.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius))
    (hcoeff : fastCoefficientPoint (fastChartData A) y.2 ∈
      mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)))
    (hslot : ∀ t, ‖y.1 t‖ ≤ 5 / 4 * κ.slot) :
    y ∈ smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p := by
  have hdom : y.2 ∈ (fastChartData A).ordinaryDomain :=
    κ.ball_inside (Metric.closedBall_subset_ball (by linarith [κ.radius_pos]) hy)
  obtain ⟨hcorrN, hcorrD⟩ :=
    smallFinal_corrections_small g κ y.1 (fun t => le_trans (hslot t) (by linarith [κ.slot_pos])) y.2
  have hlow := smallBall_ratioUnit_lower g κ y.2 hy
  have hcut := κ.cutoff_small
  have hcut0 := κ.cutoff_pos
  refine ⟨hdom, hcoeff, fun t => lt_of_le_of_lt (hslot t) (by linarith [κ.slot_pos]), ?_, ?_,
    (fun h => by cases h), by linarith⟩
  · refine mul_ne_zero (smallFinal_poleUnit_ne_zero g y.2) ?_
    intro h0
    have h1 : ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t = -1 := by
      linear_combination h0
    rw [h1, norm_neg, norm_one] at hcorrN
    norm_num at hcorrN
  · intro h0
    have h1 : ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t = -1 := by
      linear_combination h0
    rw [h1, norm_neg, norm_one] at hcorrD
    norm_num at hcorrD

private theorem smallBall_coeff_wide (G : MixedTreeCoefficients S) (pt : MixedCoefficientPoint S)
    (hpt : ‖pt.1‖ ≤ 3 / 2 * (2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S))) ∧
      ‖pt.2.1‖ ≤ 3 / 2 * (2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S))) ∧
      ‖pt.2.2.1 - (S.stateCenter : ℂ)‖ ≤ 3 / 2 * (2 * G.inputRadius / (128 * mixedContourBase (mixedRoomData S))) ∧
      ‖pt.2.2.2 - complexify S.parameterCenter‖ ≤ 3 / 2 * (2 * G.parameterRadius / (128 * mixedContourBase (mixedRoomData S)))) :
    pt ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) := by
  have hL : 0 < mixedContourBase (mixedRoomData S) := by linarith [one_le_mixedContourBase (mixedRoomData S)]
  have hA0 : 0 < 2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S)) :=
    div_pos (by linarith [G.amplitude_positive]) (by linarith)
  have hI0 : 0 < 2 * G.inputRadius / (128 * mixedContourBase (mixedRoomData S)) :=
    div_pos (by linarith [G.input_positive]) (by linarith)
  have hP0 : 0 < 2 * G.parameterRadius / (128 * mixedContourBase (mixedRoomData S)) :=
    div_pos (by linarith [G.parameter_positive]) (by linarith)
  have eA : 2 * G.amplitude / (64 * mixedContourBase (mixedRoomData S)) = 2 * (2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S))) := by ring
  have eI : 2 * G.inputRadius / (64 * mixedContourBase (mixedRoomData S)) = 2 * (2 * G.inputRadius / (128 * mixedContourBase (mixedRoomData S))) := by ring
  have eP : 2 * G.parameterRadius / (64 * mixedContourBase (mixedRoomData S)) = 2 * (2 * G.parameterRadius / (128 * mixedContourBase (mixedRoomData S))) := by ring
  obtain ⟨h1, h2, h3, h4⟩ := hpt
  unfold mixedSmallCoefficientRoom mixedCoefficientBox
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eA]; linarith
  · rw [eA]; linarith
  · rw [eI]; linarith
  · rw [eP]; linarith

private theorem smallTaylor_coefficientPoint_continuousOn {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (Y : MixedChartData A E) :
    ContinuousOn (fastCoefficientPoint Y) Y.ordinaryDomain := by
  rw [continuousOn_iff_continuous_domRestrict]
  let values : Y.ordinaryDomain → ComplexSpace a := fun w j => (Y.bounded j).value w.1
  have hvalues : Continuous values := by
    apply continuous_pi
    intro j
    have hdom : Y.ordinaryDomain ⊆ (Y.bounded j).domain := by
      intro w hw
      rcases hw with ⟨⟨⟨_, _⟩, _⟩, hbounded⟩
      exact Set.mem_iInter.mp hbounded j
    exact ((Y.bounded j).analytic.continuousOn.mono hdom).domRestrict
  have hlayout : Continuous (mixedComplexLayout C) := by
    fun_prop [mixedComplexLayout]
  have hcoeff : Continuous (fun w : Y.ordinaryDomain =>
      (mixedComplexLayout C (values w)).2) :=
    continuous_snd.comp (hlayout.comp hvalues)
  change Continuous (fun w : Y.ordinaryDomain => fastCoefficientPoint Y w.1)
  exact hcoeff

private def smallTaylor_sliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem smallTaylor_sliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    smallTaylor_sliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [smallTaylor_sliceDirs]

private theorem smallTaylor_sliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (smallTaylor_sliceDirs (n := n) (i :: w)) = smallTaylor_sliceDirs w := by
  funext r
  change smallTaylor_sliceDirs (n := n) (i :: w) r.succ = smallTaylor_sliceDirs (n := n) w r
  simp [smallTaylor_sliceDirs]

open scoped Topology ContDiff in
private theorem smallTaylor_profileJet_slice_eq_iterated {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    complexProfileJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (smallTaylor_sliceDirs word) := by
  induction word generalizing X with
  | nil =>
    simp [complexProfileJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
    have hopen : IsOpen {Z : ComplexSpace p | (Z, c) ∈ room} :=
      hroom.preimage (Continuous.prodMk continuous_id continuous_const)
    have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (X, c) :=
      (hv (X, c) hX).contDiffAt
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (X, c) :=
      hAt.differentiableAt_iteratedFDeriv
        (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
    have hev : complexProfileJet rest (fun Z => v (Z, c)) =ᶠ[𝓝 X]
        fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (smallTaylor_sliceDirs rest) := by
      filter_upwards [hopen.mem_nhds hX] with Z hZ
      exact ih hZ
    rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons,
      Hilbert16.AdditivePrimitives.coordDeriv, hev.fderiv_eq]
    let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
      fun y => iteratedFDeriv ℂ rest.length v y (smallTaylor_sliceDirs rest)
    have hg : DifferentiableAt ℂ g (X, c) :=
      hdiff.continuousMultilinear_apply_const (smallTaylor_sliceDirs rest)
    have hincl : DifferentiableAt ℂ (fun Z : ComplexSpace p => (Z, c)) X := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq]
      exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).differentiableAt).add
        (differentiableAt_const _)
    have hmap : fderiv ℂ (fun Z : ComplexSpace p => (Z, c)) X =
        ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq, fderiv_add_const]
      exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).hasFDerivAt.fderiv
    have hchain : fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
        fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
      have hcomp := fderiv_comp (x := X) hg hincl
      rw [show (fun Z => g (Z, c)) = g ∘ fun Z => (Z, c) by rfl, hcomp]
      simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
    have hsucc :=
      hdiff.iteratedFDeriv_succ_apply_left' (m := smallTaylor_sliceDirs (n := n) (i :: rest))
    rw [smallTaylor_sliceDirs_cons_zero, smallTaylor_sliceDirs_cons_tail] at hsucc
    dsimp only [g] at hchain
    rw [hchain]
    exact hsucc.symm

private theorem smallTaylor_coeff_eq_slice_jet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [smallTaylorCoeff, ← hyeta]
  have h := smallTaylor_profileJet_slice_eq_iterated hroom hv y.2 (multiIndexList β)
    (hyeta.symm ▸ hy)
  unfold smallTaylor_sliceDirs at h
  rw [← h]

private theorem smallTaylor_coeff_norm_le {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y0 : (Fin p → ℂ) × ComplexSpace n} {ρ M : ℝ} (hρ : 0 < ρ)
    (hpoly : ∀ y : (Fin p → ℂ) × ComplexSpace n, y.2 = y0.2 →
      (∀ t, ‖y.1 t - y0.1 t‖ ≤ ρ) → y ∈ room ∧ ‖v y‖ ≤ M)
    (β : Fin p → ℕ) :
    ‖smallTaylorCoeff v y0 β‖ ≤ M * ρ⁻¹ ^ (∑ t, β t) := by
  have hy0 : y0 ∈ room ∧ ‖v y0‖ ≤ M := by
    apply hpoly y0 rfl
    intro t
    simpa using hρ.le
  let g : ComplexSpace p → ℂ := fun X => v (X, y0.2)
  let U : Set (ComplexSpace p) := {X | (X, y0.2) ∈ room}
  have hUopen : IsOpen U := hroom.preimage (Continuous.prodMk continuous_id continuous_const)
  have hg : AnalyticOnNhd ℂ g U := by
    intro X hX
    exact (hv (X, y0.2) hX).comp₂ analyticAt_id analyticAt_const
  have hUp : ∀ Y : ComplexSpace p, (∀ i, ‖Y i - y0.1 i‖ ≤ ρ) → Y ∈ U := by
    intro Y hY
    exact (hpoly (Y, y0.2) rfl hY).1
  have hMp : ∀ Y : ComplexSpace p, (∀ i, ‖Y i - y0.1 i‖ ≤ ρ) → ‖g Y‖ ≤ M := by
    intro Y hY
    exact (hpoly (Y, y0.2) rfl hY).2
  have hjet := Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le
    (c := y0.1) (r := fun _ : Fin p => ρ) hg (fun _ => hρ) hUp hMp β
  have hpow : (∏ i, ρ ^ β i)⁻¹ = ρ⁻¹ ^ ∑ i, β i := by
    rw [Finset.prod_pow_eq_pow_sum, inv_pow]
  rw [smallTaylor_coeff_eq_slice_jet hroom hv hy0.1 β]
  simpa [g, hpow, multiIndexList] using hjet

/-- The closed-ball version of the wide-room membership for the small-damping value, with the slot bound `7/4`
(the slot polydisc of radius `1/4` about a point of the `3/2` ball). Source: `08-mixed.tex:646–651,1138–1183`. -/
private theorem smallTaylor_wide_mem {A : PrimitiveFlagMap (.mixed S C) D} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G) (ν : ℝ) (p : ℤ)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hy : z.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius))
    (hcoeff : fastCoefficientPoint (fastChartData A) z.2 ∈
      mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)))
    (hslot : ∀ t, ‖z.1 t‖ ≤ 7 / 4 * κ.slot) :
    z ∈ smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p := by
  have hdom : z.2 ∈ (fastChartData A).ordinaryDomain :=
    κ.ball_inside (Metric.closedBall_subset_ball (by linarith [κ.radius_pos]) hy)
  obtain ⟨hcorrN, hcorrD⟩ :=
    smallFinal_corrections_small g κ z.1 (fun t => le_trans (hslot t) (by linarith [κ.slot_pos])) z.2
  have hlow := smallBall_ratioUnit_lower g κ z.2 hy
  have hcut := κ.cutoff_small
  have hcut0 := κ.cutoff_pos
  refine ⟨hdom, hcoeff, fun t => lt_of_le_of_lt (hslot t) (by linarith [κ.slot_pos]), ?_, ?_,
    (fun h => by cases h), by linarith⟩
  · refine mul_ne_zero (smallFinal_poleUnit_ne_zero g z.2) ?_
    intro h0
    have h1 : ∑ t, (fastPoleRatio g (fastExtension D)).numerator t z.2 * z.1 t = -1 := by
      linear_combination h0
    rw [h1, norm_neg, norm_one] at hcorrN
    norm_num at hcorrN
  · intro h0
    have h1 : ∑ t, (fastPoleRatio g (fastExtension D)).denominator t z.2 * z.1 t = -1 := by
      linear_combination h0
    rw [h1, norm_neg, norm_one] at hcorrD
    norm_num at hcorrD

private theorem smallPoint_analytic_lipschitz_closedBall
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (f : ComplexSpace n → Y) (U : Set (ComplexSpace n))
    {c : ComplexSpace n} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball c (4 * ρ) ⊆ U) (hf : AnalyticOnNhd ℂ f U) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall c (2 * ρ), ∀ w' ∈ Metric.closedBall c (2 * ρ),
        ‖f w - f w'‖ ≤ L * ‖w - w'‖ := by
  let s := Metric.closedBall c (2 * ρ)
  have hs : IsCompact s := isCompact_closedBall _ _
  have hsub : s ⊆ U := by
    intro w hw
    apply hball
    exact Metric.closedBall_subset_ball (by nlinarith [hρ]) hw
  have hloc : LocallyLipschitzOn s f := by
    intro w hw
    obtain ⟨K, t, ht, hK⟩ := (hf w (hsub hw)).contDiffAt.exists_lipschitzOnWith
    refine ⟨K, s ∩ t, ?_, hK.mono Set.inter_subset_right⟩
    exact inter_mem_nhdsWithin _ ht
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hloc
  refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
  intro w hw w' hw'
  have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hK) w hw w' hw'
  have hnorm : ‖f w - f w'‖ ≤ (K : ℝ) * ‖w - w'‖ := by
    simpa only [dist_eq_norm] using hdist
  calc
    ‖f w - f w'‖ ≤ (K : ℝ) * ‖w - w'‖ := hnorm
    _ ≤ ((K : ℝ) + 1) * ‖w - w'‖ := by
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private theorem smallPoint_analytic_bound_closedBall
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (f : ComplexSpace n → Y) (U : Set (ComplexSpace n))
    {c : ComplexSpace n} {r : ℝ}
    (hsub : Metric.closedBall c r ⊆ U) (hf : AnalyticOnNhd ℂ f U) :
    ∃ M : ℝ, ∀ w ∈ Metric.closedBall c r, ‖f w‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn
    (fun w hw => (hf w (hsub hw)).continuousAt.continuousWithinAt)
  exact ⟨M, hM⟩

private theorem smallPoint_norm_exp_sub_one (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ * Real.exp ‖z‖ := by
  by_cases hz : ‖z‖ ≤ 1
  · calc
      ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := Complex.norm_exp_sub_one_le hz
      _ ≤ 2 * ‖z‖ * Real.exp ‖z‖ := by
        have he : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg _)
        nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * ‖z‖) (sub_nonneg.mpr he)]
  · have hz' : 1 < ‖z‖ := lt_of_not_ge hz
    have he : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg _)
    have hez : ‖Complex.exp z‖ ≤ Real.exp ‖z‖ := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr (Complex.re_le_norm z)
    calc
      ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ Real.exp ‖z‖ + 1 := add_le_add hez (by norm_num)
      _ ≤ 2 * ‖z‖ * Real.exp ‖z‖ := by
        calc
          Real.exp ‖z‖ + 1 ≤ 2 * Real.exp ‖z‖ := by linarith
          _ ≤ 2 * ‖z‖ * Real.exp ‖z‖ := by
            calc
              2 * Real.exp ‖z‖ ≤ (2 * ‖z‖) * Real.exp ‖z‖ :=
                mul_le_mul_of_nonneg_right (by nlinarith [hz']) (Real.exp_nonneg _)
              _ = 2 * ‖z‖ * Real.exp ‖z‖ := by ring

private theorem smallPoint_flagFirstIndex_zero_of_lt {ν : Space m} {l : Fin m}
    (h : l.val < flagFirstIndex ν) : ν l = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l.val, l.isLt, hne⟩
  have hfind : flagFirstIndex ν = Nat.find hex := by
    simp only [flagFirstIndex, dif_pos hex]
  rw [hfind] at h
  exact Nat.find_min hex h ⟨l.isLt, hne⟩

private theorem smallPoint_flagFirstIndex_lt_of_pos {ν : Space m}
    (hpos : 0 < exponentOfCoordinates m ν) : flagFirstIndex ν < m := by
  have hne : ν = 0 → False := by
    intro h0
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun l => h l.val l.isLt)
  have hfind : flagFirstIndex ν = Nat.find hex := by
    simp only [flagFirstIndex, dif_pos hex]
  rw [hfind]
  exact (Nat.find_spec hex).1

private theorem smallPoint_flagShift_norm_le {E : FlagChartExtension D} (j : ℕ)
    (μ : Space m) (x : ComplexSpace (n + k)) {s : ℝ} (hs : 0 ≤ s)
    (hreal : ∀ l : Fin m, j ≤ l.val → |(flagScales E x l).re| ≤ s) :
    ‖flagShiftFrom E j μ x‖ ≤ Real.exp ((∑ l : Fin m, |μ l|) * s) := by
  rw [flagShiftFrom, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hRe : (-(∑ l : Fin m, if j ≤ l.val then
      (μ l : ℂ) * flagScales E x l else 0)).re =
      ∑ l : Fin m, if j ≤ l.val then -(μ l) * (flagScales E x l).re else 0 := by
    simp only [Complex.neg_re, Complex.re_sum]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    by_cases hjl : j ≤ l.val
    · simp [hjl, Complex.mul_re]
    · simp [hjl]
  rw [hRe]
  calc
    (∑ l : Fin m, if j ≤ l.val then -(μ l) * (flagScales E x l).re else 0) ≤
        ∑ l : Fin m, |μ l| * s := by
      apply Finset.sum_le_sum
      intro l hl
      by_cases hjl : j ≤ l.val
      · simp only [if_pos hjl]
        have hr := hreal l hjl
        calc
          -(μ l) * (flagScales E x l).re =
              -((μ l) * (flagScales E x l).re) := by ring
          _ ≤ |(μ l) * (flagScales E x l).re| := neg_le_abs _
          _ = |μ l| * |(flagScales E x l).re| := abs_mul _ _
          _ ≤ |μ l| * s := mul_le_mul_of_nonneg_left hr (abs_nonneg _)
      · simp only [if_neg hjl]
        positivity
    _ = (∑ l : Fin m, |μ l|) * s := by rw [Finset.sum_mul]

private theorem smallPoint_coefficientPoint_lipschitz
    {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 0}
    {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖fastCoefficientPoint (fastChartData A) w - fastCoefficientPoint (fastChartData A) w'‖ ≤
            L * ‖w - w'‖ := by
  let Y := fastChartData A
  have hballj : ∀ j : Fin a,
      Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) ⊆ (Y.bounded j).domain := by
    intro j w hw
    have h := κ.ball_inside hw
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff] at h
    exact Set.mem_iInter.mp h.2 j
  choose Lj hLj using fun j : Fin a =>
    smallPoint_analytic_lipschitz_closedBall
      (fun w => (Y.bounded j).value w) (Y.bounded j).domain
      (c := fun i => (b i : ℂ)) (ρ := κ.radius) κ.radius_pos (hballj j)
      (Y.bounded j).analytic
  let dir : Fin a → ((ℂ × ℂ) × MixedCoefficientPoint S) :=
    fun j => mixedDirection (C.layout (Pi.single j 1))
  let L : ℝ := ∑ j : Fin a, Lj j * ‖dir j‖
  have hL : 0 ≤ L := by
    dsimp [L]
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (hLj j).1 (norm_nonneg _)
  refine ⟨L, hL, ?_⟩
  intro w hw w' hw'
  let v : Fin a → ℂ := fun j => (Y.bounded j).value w
  let v' : Fin a → ℂ := fun j => (Y.bounded j).value w'
  have hlayout : mixedComplexLayout C v - mixedComplexLayout C v' =
      ∑ j : Fin a, (v j - v' j) • dir j := by
    simp only [mixedComplexLayout]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [dir, v, v']
    rw [← sub_smul]
  have hcoeff : ∀ j : Fin a, ‖v j - v' j‖ ≤ Lj j * ‖w - w'‖ := by
    intro j
    exact (hLj j).2 w hw w' hw'
  change ‖(mixedComplexLayout C v).2 - (mixedComplexLayout C v').2‖ ≤ _
  calc
    ‖(mixedComplexLayout C v).2 - (mixedComplexLayout C v').2‖ =
        ‖(mixedComplexLayout C v - mixedComplexLayout C v').2‖ := by simp
    _ ≤ ‖mixedComplexLayout C v - mixedComplexLayout C v'‖ := norm_snd_le _
    _ = ‖∑ j : Fin a, (v j - v' j) • dir j‖ := by rw [hlayout]
    _ ≤ ∑ j : Fin a, ‖(v j - v' j) • dir j‖ := norm_sum_le _ _
    _ = ∑ j : Fin a, ‖v j - v' j‖ * ‖dir j‖ := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [norm_smul]
    _ ≤ ∑ j : Fin a, (Lj j * ‖w - w'‖) * ‖dir j‖ := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (hcoeff j) (norm_nonneg _)
    _ = L * ‖w - w'‖ := by
      change (∑ j : Fin a, (Lj j * ‖w - w'‖) * ‖dir j‖) =
        (∑ j : Fin a, Lj j * ‖dir j‖) * ‖w - w'‖
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring

set_option maxHeartbeats 10000000 in
private theorem smallPoint_motion {A : PrimitiveFlagMap (.mixed S C) D} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ C₀ K κ₁ c₁ : ℝ, 1 ≤ C₀ ∧ 1 ≤ K ∧ 0 < κ₁ ∧ 0 ≤ c₁ ∧
      ∀ (j : ℕ) (W s ε : ℝ), 1 ≤ W → 0 ≤ s → 0 < ε → ε ≤ 1 →
        ∀ x₀ x : ComplexSpace (n + k),
          complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius →
          (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
          (∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x₀ l).re| ≤ s) →
          ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) →
          complexOrdinaryPart x ∈ (fastChartData A).ordinaryDomain ∧
          complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) ∧
          (‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).1 - (fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x₀)).1‖ ≤ ε ∧ ‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).2.1 - (fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x₀)).2.1‖ ≤ ε ∧
            ‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).2.2.1 - (fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x₀)).2.2.1‖ ≤ ε ∧ ‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).2.2.2 - (fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x₀)).2.2.2‖ ≤ ε) ∧
          (∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x l).re| ≤ s + 1) ∧
          (∀ t, ‖(smallBasePres g (fastChartData A) ν hν).factor t (complexOrdinaryPart x)‖ ≤ K) ∧
          ∀ t, ¬ (smallBasePres g (fastChartData A) ν hν).Early j t →
            ‖(smallBasePres g (fastChartData A) ν hν).argument t x -
                (smallBasePres g (fastChartData A) ν hν).argument t x₀‖ ≤
              ε * κ₁ * Real.exp (c₁ * s) := by
  classical
  let Y := fastChartData A
  let E := fastExtension D
  let P := smallBasePres g Y ν hν
  let c : ComplexSpace n := fun i => (b i : ℂ)
  have hBallE : Metric.ball c (4 * κ.radius) ⊆ E.domain := by
    intro w hw
    have h := κ.ball_inside hw
    exact h.1.1.1
  have hBallClock : ∀ i : Fin 2,
      Metric.ball c (4 * κ.radius) ⊆ (Y.clock i).domain := by
    intro i w hw
    have h := κ.ball_inside hw
    fin_cases i
    · exact h.1.1.2
    · exact h.1.2
  choose Lb hLb using fun l : Fin m =>
    smallPoint_analytic_lipschitz_closedBall
      (fun w => E.background w l) E.domain (c := c) (ρ := κ.radius)
      κ.radius_pos hBallE (E.background_analytic l)
  choose Lc hLc using fun i : Fin 2 =>
    smallPoint_analytic_lipschitz_closedBall
      (fun w => (Y.clock i).value w) (Y.clock i).domain (c := c) (ρ := κ.radius)
      κ.radius_pos (hBallClock i) (Y.clock i).analytic
  choose Lf hLf using fun t : Fin P.count =>
    smallPoint_analytic_lipschitz_closedBall (P.factor t) Y.ordinaryDomain
      (c := c) (ρ := κ.radius) κ.radius_pos κ.ball_inside (P.factor_analytic t)
  obtain ⟨Lp, hLp0, hLp⟩ := smallPoint_coefficientPoint_lipschitz (A := A) (g := g) (G := G) κ
  have hLb0 : ∀ l : Fin m, 0 ≤ Lb l := fun l => (hLb l).1
  have hLc0 : ∀ i : Fin 2, 0 ≤ Lc i := fun i => (hLc i).1
  have hLf0 : ∀ t : Fin P.count, 0 ≤ Lf t := fun t => (hLf t).1
  let L : ℝ := 1 + (∑ l : Fin m, Lb l) + (∑ i : Fin 2, Lc i) +
    (∑ t : Fin P.count, Lf t) + Lp
  have hsumB0 : 0 ≤ ∑ l : Fin m, Lb l := Finset.sum_nonneg fun l _ => hLb0 l
  have hsumC0 : 0 ≤ ∑ i : Fin 2, Lc i := Finset.sum_nonneg fun i _ => hLc0 i
  have hsumF0 : 0 ≤ ∑ t : Fin P.count, Lf t := Finset.sum_nonneg fun t _ => hLf0 t
  have hL0 : 0 ≤ L := by dsimp [L]; linarith [hsumB0, hsumC0, hsumF0, hLp0]
  have hLone : 1 ≤ L := by dsimp [L]; linarith [hsumB0, hsumC0, hsumF0, hLp0]
  have hLbL : ∀ l : Fin m, Lb l ≤ L := by
    intro l
    have hs := Finset.single_le_sum (f := Lb) (fun q _ => hLb0 q) (Finset.mem_univ l)
    dsimp [L]
    linarith [hs, hsumC0, hsumF0, hLp0]
  have hLcL : ∀ i : Fin 2, Lc i ≤ L := by
    intro i
    have hs := Finset.single_le_sum (f := Lc) (fun q _ => hLc0 q) (Finset.mem_univ i)
    dsimp [L]
    linarith [hs, hsumB0, hsumF0, hLp0]
  have hLfL : ∀ t : Fin P.count, Lf t ≤ L := by
    intro t
    have hs := Finset.single_le_sum (f := Lf) (fun q _ => hLf0 q) (Finset.mem_univ t)
    dsimp [L]
    linarith [hs, hsumB0, hsumC0, hLp0]
  have hLpL : Lp ≤ L := by dsimp [L]; linarith [hsumB0, hsumC0, hsumF0]
  let Sc : ℝ := ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|
  have hSc : 0 ≤ Sc := by dsimp [Sc]; positivity
  let T : ℝ := 4 * (1 + Sc)
  have hT : 1 ≤ T := by dsimp [T]; nlinarith [hSc]
  let C₀ : ℝ := 1 + L + T + 2 / κ.radius
  have hC₀ : 1 ≤ C₀ := by
    dsimp [C₀]
    have hrad : 0 < 2 / κ.radius := div_pos (by norm_num) κ.radius_pos
    linarith [hLone, hT]
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) hC₀
  have hC₀L : L + 1 ≤ C₀ := by
    dsimp [C₀]
    have : 0 ≤ 2 / κ.radius := div_nonneg (by norm_num) κ.radius_pos.le
    linarith [hT]
  have hC₀T : T ≤ C₀ := by
    dsimp [C₀]
    have : 0 ≤ 1 + L := by linarith [hL0]
    have : 0 ≤ 2 / κ.radius := div_nonneg (by norm_num) κ.radius_pos.le
    linarith
  have hC₀ρ : 2 / κ.radius ≤ C₀ := by
    dsimp [C₀]
    have : 0 ≤ 1 + L + T := by linarith [hL0, hT]
    linarith
  let rowNorm : Fin P.count → ℝ := fun t => ∑ l : Fin m, |P.exponent t l|
  let c₁ : ℝ := ∑ t : Fin P.count, rowNorm t
  have hc₁ : 0 ≤ c₁ := by
    dsimp [c₁, rowNorm]
    positivity
  have hrow : ∀ t : Fin P.count, rowNorm t ≤ c₁ := by
    intro t
    dsimp [c₁]
    exact Finset.single_le_sum (f := rowNorm) (fun q _ => by
      dsimp [rowNorm]
      positivity) (Finset.mem_univ t)
  have hclosed : Metric.closedBall c (2 * κ.radius) ⊆ Y.ordinaryDomain := by
    intro w hw
    apply κ.ball_inside
    exact Metric.closedBall_subset_ball (by nlinarith [κ.radius_pos]) hw
  choose Bt hBt using fun t : Fin P.count =>
    smallPoint_analytic_bound_closedBall (P.factor t) Y.ordinaryDomain hclosed (P.factor_analytic t)
  let K₀ : ℝ := 1 + ∑ t : Fin P.count, |Bt t|
  have hK : 1 ≤ K₀ := by
    dsimp [K₀]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => abs_nonneg (Bt t))
  have hKfactor : ∀ w ∈ Metric.closedBall c (2 * κ.radius), ∀ t : Fin P.count,
      ‖P.factor t w‖ ≤ K₀ := by
    intro w hw t
    have hs := Finset.single_le_sum (f := fun q : Fin P.count => |Bt q|)
      (fun q _ => abs_nonneg _) (Finset.mem_univ t)
    calc
      ‖P.factor t w‖ ≤ Bt t := hBt t w hw
      _ ≤ |Bt t| := le_abs_self _
      _ ≤ ∑ q : Fin P.count, |Bt q| := hs
      _ ≤ K₀ := by dsimp [K₀]; linarith
  let κ₁ : ℝ := 4 * (1 + c₁) * Real.exp (2 * c₁) * (K₀ + 1)
  have hκ₁ : 0 < κ₁ := by dsimp [κ₁]; positivity
  have hκ₁arg : 2 * c₁ * Real.exp c₁ * K₀ + 1 ≤ κ₁ := by
    have hexp : Real.exp c₁ ≤ Real.exp (2 * c₁) :=
      Real.exp_le_exp.mpr (by nlinarith [hc₁])
    have hfirst : 2 * c₁ * Real.exp c₁ * K₀ ≤
        2 * (1 + c₁) * Real.exp (2 * c₁) * (K₀ + 1) := by
      calc
        2 * c₁ * Real.exp c₁ * K₀ ≤
            2 * (1 + c₁) * Real.exp (2 * c₁) * K₀ := by
          gcongr <;> linarith [hc₁, hexp]
        _ ≤ 2 * (1 + c₁) * Real.exp (2 * c₁) * (K₀ + 1) := by
          gcongr <;> linarith [hK]
    have hone : 1 ≤ 2 * (1 + c₁) * Real.exp (2 * c₁) * (K₀ + 1) := by
      have h₁ : 1 ≤ 1 + c₁ := by linarith [hc₁]
      have h₂ : 1 ≤ Real.exp (2 * c₁) := Real.one_le_exp (by nlinarith [hc₁])
      have h₃ : 1 ≤ K₀ + 1 := by linarith [hK]
      have ha : 1 ≤ 2 * (1 + c₁) := by nlinarith [h₁]
      have hb : 2 * (1 + c₁) ≤ 2 * (1 + c₁) * Real.exp (2 * c₁) := by
        nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * (1 + c₁))
          (sub_nonneg.mpr h₂)]
      have hc : 2 * (1 + c₁) * Real.exp (2 * c₁) ≤
          2 * (1 + c₁) * Real.exp (2 * c₁) * (K₀ + 1) := by
        nlinarith [mul_nonneg (by positivity :
          0 ≤ 2 * (1 + c₁) * Real.exp (2 * c₁)) (sub_nonneg.mpr h₃)]
      exact le_trans (le_trans ha hb) hc
    dsimp [κ₁]
    linarith
  refine ⟨C₀, K₀, κ₁, c₁, hC₀, hK, hκ₁, hc₁, ?_⟩
  intro j W s ε hW hs hε hεle x₀ x hx₀ hW0 hs0 hclose
  let w₀ := complexOrdinaryPart x₀
  let w := complexOrdinaryPart x
  let den : ℝ := (C₀ * W) ^ (m + 1)
  have hbase : 1 ≤ C₀ * W := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ C₀ * W := mul_le_mul hC₀ hW (by norm_num) (by linarith [hC₀])
  have hC₀W : C₀ ≤ C₀ * W := by
    calc
      C₀ = C₀ * 1 := by ring
      _ ≤ C₀ * W := mul_le_mul_of_nonneg_left hW (le_of_lt hC₀pos)
  have hpow : 1 ≤ (C₀ * W) ^ m := one_le_pow₀ hbase
  have hdenC₀ : C₀ ≤ den := by
    dsimp [den]
    rw [pow_succ]
    calc
      C₀ ≤ C₀ * W := hC₀W
      _ = (C₀ * W) * 1 := by ring
      _ ≤ (C₀ * W) * (C₀ * W) ^ m :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (C₀ * W) ^ m * (C₀ * W) := by ring
  have hdenpos : 0 < den := by
    dsimp [den]
    exact pow_pos (lt_of_lt_of_le (by norm_num) hbase) _
  have hrad : ε / den ≤ ε / C₀ :=
    div_le_div_of_nonneg_left hε.le hC₀pos hdenC₀
  have hdistx : ‖x - x₀‖ < ε / C₀ := lt_of_lt_of_le hclose hrad
  have hordnorm : ‖w - w₀‖ ≤ ‖x - x₀‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro q
    simpa [w, w₀, complexOrdinaryPart] using
      (norm_le_pi_norm (x - x₀) (Fin.castAdd k q))
  have hordsmall : ‖w - w₀‖ < ε / C₀ := lt_of_le_of_lt hordnorm hdistx
  have hInv : 1 / C₀ ≤ κ.radius / 2 := by
    rw [div_le_div_iff₀ hC₀pos (by norm_num)]
    have hmul : 2 ≤ C₀ * κ.radius := (div_le_iff₀ κ.radius_pos).mp hC₀ρ
    nlinarith [hmul]
  have hεC₀ : ε / C₀ ≤ κ.radius / 2 := by
    calc
      ε / C₀ ≤ 1 / C₀ := div_le_div_of_nonneg_right hεle hC₀pos.le
      _ ≤ κ.radius / 2 := hInv
  have hx₀center : dist c w₀ < κ.radius := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hx₀
  have hx₀center' : dist w₀ c < κ.radius := by
    rw [dist_comm]
    exact hx₀center
  have hwdist : dist w₀ w < ε / C₀ := by
    rw [dist_comm, dist_eq_norm]
    exact hordsmall
  have hwdist' : dist w w₀ < ε / C₀ := by rw [dist_comm]; exact hwdist
  have hx₀ball2 : w₀ ∈ Metric.closedBall c (2 * κ.radius) := by
    apply Metric.ball_subset_closedBall
    exact Metric.ball_subset_ball (by nlinarith [κ.radius_pos]) hx₀
  have hball15 : w ∈ Metric.ball c (3 / 2 * κ.radius) := by
    apply Metric.mem_ball.mpr
    calc
      dist w c ≤ dist w w₀ + dist w₀ c := dist_triangle _ _ _
      _ < ε / C₀ + κ.radius := add_lt_add hwdist' hx₀center'
      _ ≤ 3 / 2 * κ.radius := by nlinarith [hεC₀]
  have hwclosed2 : w ∈ Metric.closedBall c (2 * κ.radius) := by
    apply Metric.ball_subset_closedBall
    exact Metric.ball_subset_ball (by nlinarith [κ.radius_pos]) hball15
  have hw4 : w ∈ Metric.ball c (4 * κ.radius) :=
    Metric.ball_subset_ball (by nlinarith [κ.radius_pos]) hball15
  have hwDomain : w ∈ Y.ordinaryDomain := κ.ball_inside hw4
  have hpoint :
      ‖fastCoefficientPoint Y w - fastCoefficientPoint Y w₀‖ ≤ ε := by
    have hLpC₀ : Lp ≤ C₀ := le_trans hLpL (by linarith [hC₀L])
    have hfrac : Lp / C₀ ≤ 1 := (div_le_one₀ hC₀pos).2 hLpC₀
    calc
      ‖fastCoefficientPoint Y w - fastCoefficientPoint Y w₀‖ ≤ Lp * ‖w - w₀‖ :=
        hLp w hwclosed2 w₀ hx₀ball2
      _ ≤ Lp * (ε / C₀) := mul_le_mul_of_nonneg_left (le_of_lt hordsmall) hLp0
      _ = ε * (Lp / C₀) := by ring
      _ ≤ ε := by
        calc ε * (Lp / C₀) ≤ ε * 1 := mul_le_mul_of_nonneg_left hfrac hε.le
          _ = ε := by ring
  have hFst : ‖(fastCoefficientPoint Y w).1 - (fastCoefficientPoint Y w₀).1‖ ≤ ε := by
    let p := fastCoefficientPoint Y w
    let p₀ := fastCoefficientPoint Y w₀
    have hproj : ‖p.1 - p₀.1‖ ≤ ‖p - p₀‖ := by
      calc
        ‖p.1 - p₀.1‖ = ‖(p - p₀).1‖ := by simp
        _ ≤ ‖p - p₀‖ := norm_fst_le _
    exact hproj.trans (by simpa [p, p₀] using hpoint)
  have hSnd1 : ‖(fastCoefficientPoint Y w).2.1 - (fastCoefficientPoint Y w₀).2.1‖ ≤ ε := by
    let p := fastCoefficientPoint Y w
    let p₀ := fastCoefficientPoint Y w₀
    have hproj : ‖p.2.1 - p₀.2.1‖ ≤ ‖p - p₀‖ := by
      calc
        ‖p.2.1 - p₀.2.1‖ = ‖(p - p₀).2.1‖ := by simp
        _ ≤ ‖(p - p₀).2‖ := norm_fst_le _
        _ ≤ ‖p - p₀‖ := norm_snd_le _
    exact hproj.trans (by simpa [p, p₀] using hpoint)
  have hState :
      ‖(fastCoefficientPoint Y w).2.2.1 - (fastCoefficientPoint Y w₀).2.2.1‖ ≤ ε := by
    let p := fastCoefficientPoint Y w
    let p₀ := fastCoefficientPoint Y w₀
    have hproj : ‖p.2.2.1 - p₀.2.2.1‖ ≤ ‖p - p₀‖ := by
      calc
        ‖p.2.2.1 - p₀.2.2.1‖ = ‖(p - p₀).2.2.1‖ := by simp
        _ ≤ ‖(p - p₀).2.2‖ := norm_fst_le _
        _ ≤ ‖(p - p₀).2‖ := norm_snd_le _
        _ ≤ ‖p - p₀‖ := norm_snd_le _
    exact hproj.trans (by simpa [p, p₀] using hpoint)
  have hParameter :
      ‖(fastCoefficientPoint Y w).2.2.2 - (fastCoefficientPoint Y w₀).2.2.2‖ ≤ ε := by
    let p := fastCoefficientPoint Y w
    let p₀ := fastCoefficientPoint Y w₀
    have hproj : ‖p.2.2.2 - p₀.2.2.2‖ ≤ ‖p - p₀‖ := by
      calc
        ‖p.2.2.2 - p₀.2.2.2‖ = ‖(p - p₀).2.2.2‖ := by simp
        _ ≤ ‖(p - p₀).2.2‖ := norm_snd_le _
        _ ≤ ‖(p - p₀).2‖ := norm_snd_le _
        _ ≤ ‖p - p₀‖ := norm_snd_le _
    exact hproj.trans (by simpa [p, p₀] using hpoint)
  have hScaleMove : ∀ l : Fin m, j ≤ l.val →
      ‖flagScales E x l - flagScales E x₀ l‖ ≤ ε := by
    intro l hjl
    let jf : Fin m := ⟨j, by omega⟩
    have hZ : ∀ q : Fin m, jf ≤ q → ‖flagScales E x₀ q‖ ≤ W := by
      intro q hjq
      have hval : j ≤ q.val := by exact Fin.le_def.mp hjq
      simpa [flagScales, E] using hW0 q hval
    have hB : ∀ q : Fin m, ‖E.background w q - E.background w₀ q‖ ≤
        (L + 1) * ‖x - x₀‖ := by
      intro q
      calc
        ‖E.background w q - E.background w₀ q‖ ≤ Lb q * ‖w - w₀‖ :=
          (hLb q).2 w hwclosed2 w₀ hx₀ball2
        _ ≤ L * ‖x - x₀‖ := by
          exact mul_le_mul (hLbL q) hordnorm (norm_nonneg _) hL0
        _ ≤ (L + 1) * ‖x - x₀‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hX : ∀ q : Fin k, jf ≤ F.freeNode q →
        ‖complexFreePart x q - complexFreePart x₀ q‖ ≤ (L + 1) * ‖x - x₀‖ := by
      intro q _
      have hcoord : ‖complexFreePart x q - complexFreePart x₀ q‖ ≤ ‖x - x₀‖ := by
        simpa [complexFreePart] using (norm_le_pi_norm (x - x₀) (Fin.natAdd n q))
      have hOne : 1 ≤ L + 1 := by linarith [hL0]
      calc
        ‖complexFreePart x q - complexFreePart x₀ q‖ ≤ ‖x - x₀‖ := hcoord
        _ ≤ (L + 1) * ‖x - x₀‖ :=
          calc
            ‖x - x₀‖ = 1 * ‖x - x₀‖ := by ring
            _ ≤ (L + 1) * ‖x - x₀‖ :=
              mul_le_mul_of_nonneg_right hOne (norm_nonneg _)
    have hdelta : 0 ≤ (L + 1) * ‖x - x₀‖ := by positivity
    have hWnonneg : 0 ≤ W := by linarith [hW]
    have hTW : T * W ≤ C₀ * W := mul_le_mul_of_nonneg_right hC₀T hWnonneg
    have hpowTW : (T * W) ^ m ≤ (C₀ * W) ^ m :=
      pow_le_pow_left₀ (by positivity) hTW m
    have hbudget0 : (L + 1) * (T * W) ^ m ≤ den := by
      dsimp [den]
      rw [pow_succ]
      have hLplusC0 : L + 1 ≤ C₀ := hC₀L
      calc
        (L + 1) * (T * W) ^ m ≤ C₀ * (C₀ * W) ^ m :=
          mul_le_mul hLplusC0 hpowTW (pow_nonneg (by positivity) m) (by positivity)
        _ ≤ (C₀ * W) * (C₀ * W) ^ m :=
          mul_le_mul_of_nonneg_right hC₀W (by positivity)
        _ = (C₀ * W) ^ m * (C₀ * W) := by ring
    have hfrac : ((L + 1) * (T * W) ^ m) / den ≤ 1 :=
      (div_le_one₀ hdenpos).2 hbudget0
    have hscaleBudget : (L + 1) * ‖x - x₀‖ * (T * W) ^ m ≤ ε := by
      calc
        (L + 1) * ‖x - x₀‖ * (T * W) ^ m ≤
            ((L + 1) * (ε / den)) * (T * W) ^ m := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_of_lt hclose) (by linarith [hL0]))
                (pow_nonneg (by positivity) _)
        _ = ε * (((L + 1) * (T * W) ^ m) / den) := by ring
        _ ≤ ε := by
          calc
            ε * (((L + 1) * (T * W) ^ m) / den) ≤ ε * 1 :=
              mul_le_mul_of_nonneg_left hfrac hε.le
            _ = ε := by ring
    have hsmall : (L + 1) * ‖x - x₀‖ * (T * W) ^ m ≤ 1 :=
      hscaleBudget.trans hεle
    have hpert := flagScaleVector_perturb F jf hW hdelta hZ hB hX (by
      simpa [T, Sc] using hsmall)
    have hpertl := hpert l (Fin.le_def.mpr hjl)
    have hscale : ‖flagScales E x l - flagScales E x₀ l‖ ≤
        (L + 1) * ‖x - x₀‖ * (T * W) ^ m := by
      simpa [flagScales, E] using hpertl
    exact hscale.trans hscaleBudget
  have hScaleReal : ∀ l : Fin m, j ≤ l.val →
      |(flagScales E x l).re| ≤ s + 1 := by
    intro l hjl
    have hmove := hScaleMove l hjl
    calc
      |(flagScales E x l).re| =
          |((flagScales E x l - flagScales E x₀ l).re) + (flagScales E x₀ l).re| := by
            congr 1
            rw [Complex.sub_re]
            ring
      _ ≤ |(flagScales E x l - flagScales E x₀ l).re| +
            |(flagScales E x₀ l).re| := abs_add_le _ _
      _ ≤ ‖flagScales E x l - flagScales E x₀ l‖ + s :=
        add_le_add (Complex.abs_re_le_norm _) (hs0 l hjl)
      _ ≤ ε + s := add_le_add hmove (le_refl s)
      _ ≤ s + 1 := by linarith [hεle]
  have hFactorMove : ∀ t : Fin P.count,
      ‖P.factor t w - P.factor t w₀‖ ≤ ε := by
    intro t
    have hLfC₀ : Lf t ≤ C₀ := le_trans (hLfL t) (by linarith [hC₀L])
    have hfrac : Lf t / C₀ ≤ 1 := (div_le_one₀ hC₀pos).2 hLfC₀
    calc
      ‖P.factor t w - P.factor t w₀‖ ≤ Lf t * ‖w - w₀‖ :=
        (hLf t).2 w hwclosed2 w₀ hx₀ball2
      _ ≤ Lf t * (ε / C₀) := mul_le_mul_of_nonneg_left (le_of_lt hordsmall) (hLf0 t)
      _ = ε * (Lf t / C₀) := by ring
      _ ≤ ε := by
        calc ε * (Lf t / C₀) ≤ ε * 1 := mul_le_mul_of_nonneg_left hfrac hε.le
          _ = ε := by ring
  have hFactorBound : ∀ t : Fin P.count, ‖P.factor t w‖ ≤ K₀ :=
    fun t => hKfactor w hwclosed2 t
  refine ⟨hwDomain, Metric.ball_subset_closedBall hball15, ⟨hFst, hSnd1, hState, hParameter⟩,
    hScaleReal, hFactorBound, ?_⟩
  intro t hnotEarly
  change ¬ flagFirstIndex (P.exponent t) < j at hnotEarly
  have hfirst : j ≤ flagFirstIndex (P.exponent t) := Nat.le_of_not_gt hnotEarly
  have hfirstlt : flagFirstIndex (P.exponent t) < m :=
    smallPoint_flagFirstIndex_lt_of_pos (P.exponent_positive t)
  have hzero : ∀ l : Fin m, l.val < j → P.exponent t l = 0 := by
    intro l hl
    exact smallPoint_flagFirstIndex_zero_of_lt (lt_of_lt_of_le hl hfirst)
  have hshiftEq : ∀ y : ComplexSpace (n + k),
      flagShiftFrom E 0 (P.exponent t) y = flagShiftFrom E j (P.exponent t) y := by
    intro y
    unfold flagShiftFrom
    apply congrArg Complex.exp
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro l hl
    by_cases hjl : j ≤ l.val
    · simp [hjl]
    · have hz := hzero l (Nat.lt_of_not_ge hjl)
      simp [hjl, hz]
  let Δ : ℂ := ∑ l : Fin m, if j ≤ l.val then
    (P.exponent t l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0
  have hΔ : ‖Δ‖ ≤ c₁ * ε := by
    have hsum : ‖Δ‖ ≤ (∑ l : Fin m, |P.exponent t l|) * ε := by
      dsimp [Δ]
      calc
        ‖∑ l : Fin m, if j ≤ l.val then
            (P.exponent t l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0‖ ≤
            ∑ l : Fin m, ‖if j ≤ l.val then
              (P.exponent t l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0‖ :=
                norm_sum_le _ _
        _ ≤ ∑ l : Fin m, |P.exponent t l| * ε := by
          apply Finset.sum_le_sum
          intro l hl
          by_cases hjl : j ≤ l.val
          · simp only [if_pos hjl]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hScaleMove l hjl) (abs_nonneg _)
          · simp only [if_neg hjl]
            simp only [norm_zero]
            exact mul_nonneg (abs_nonneg _) hε.le
        _ = (∑ l : Fin m, |P.exponent t l|) * ε := by rw [Finset.sum_mul]
    calc
      ‖Δ‖ ≤ (∑ l : Fin m, |P.exponent t l|) * ε := hsum
      _ ≤ c₁ * ε := mul_le_mul_of_nonneg_right (hrow t) hε.le
  let V : ComplexSpace (n + k) → ℂ := fun y =>
    ∑ l : Fin m, if j ≤ l.val then
      (P.exponent t l : ℂ) * flagScales E y l else 0
  have hV : V x = V x₀ + Δ := by
    dsimp [V, Δ]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    by_cases hjl : j ≤ l.val
    · simp only [if_pos hjl]
      ring
    · simp only [if_neg hjl]
      ring
  have hshiftExp : flagShiftFrom E j (P.exponent t) x =
      flagShiftFrom E j (P.exponent t) x₀ * Complex.exp (-Δ) := by
    change Complex.exp (-V x) = Complex.exp (-V x₀) * Complex.exp (-Δ)
    rw [hV, show -(V x₀ + Δ) = -V x₀ + -Δ by ring, Complex.exp_add]
  have hshiftDiffEq :
      ‖flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀‖ =
        ‖flagShiftFrom E j (P.exponent t) x₀‖ * ‖Complex.exp (-Δ) - 1‖ := by
    have hdiff : flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀ =
        flagShiftFrom E j (P.exponent t) x₀ * (Complex.exp (-Δ) - 1) := by
      rw [hshiftExp]
      ring
    rw [hdiff, norm_mul]
  have hshift0 : ‖flagShiftFrom E j (P.exponent t) x₀‖ ≤ Real.exp (c₁ * s) := by
    calc
      ‖flagShiftFrom E j (P.exponent t) x₀‖ ≤
          Real.exp ((∑ l : Fin m, |P.exponent t l|) * s) :=
        smallPoint_flagShift_norm_le (E := E) j (P.exponent t) x₀ hs
          (fun l hl => hs0 l (by omega))
      _ ≤ Real.exp (c₁ * s) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (hrow t) hs)
  have hExpΔ : ‖Complex.exp (-Δ) - 1‖ ≤ 2 * c₁ * ε * Real.exp c₁ := by
    have hglob := smallPoint_norm_exp_sub_one (-Δ)
    have hεc₁ : c₁ * ε ≤ c₁ := by nlinarith [hc₁, hεle]
    calc
      ‖Complex.exp (-Δ) - 1‖ ≤ 2 * ‖Δ‖ * Real.exp ‖Δ‖ := by
        simpa only [norm_neg] using hglob
      _ ≤ 2 * (c₁ * ε) * Real.exp (c₁ * ε) := by
        have hfirst : 2 * ‖Δ‖ * Real.exp ‖Δ‖ ≤
            2 * (c₁ * ε) * Real.exp ‖Δ‖ := by gcongr
        have hsecond : 2 * (c₁ * ε) * Real.exp ‖Δ‖ ≤
            2 * (c₁ * ε) * Real.exp (c₁ * ε) := by
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr hΔ) (by positivity)
        exact le_trans hfirst hsecond
      _ ≤ 2 * c₁ * ε * Real.exp c₁ := by
        have hexp := Real.exp_le_exp.mpr hεc₁
        calc
          2 * (c₁ * ε) * Real.exp (c₁ * ε) ≤
              2 * (c₁ * ε) * Real.exp c₁ :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = 2 * c₁ * ε * Real.exp c₁ := by ring
  have hshiftDiff :
      ‖flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀‖ ≤
        ε * (2 * c₁ * Real.exp c₁) * Real.exp (c₁ * s) := by
    rw [hshiftDiffEq]
    calc
      ‖flagShiftFrom E j (P.exponent t) x₀‖ * ‖Complex.exp (-Δ) - 1‖ ≤
          Real.exp (c₁ * s) * (2 * c₁ * ε * Real.exp c₁) :=
        mul_le_mul hshift0 hExpΔ (norm_nonneg _) (by positivity)
      _ = ε * (2 * c₁ * Real.exp c₁) * Real.exp (c₁ * s) := by ring
  have hargIdentity : P.argument t x - P.argument t x₀ =
      (flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀) *
        P.factor t w + flagShiftFrom E j (P.exponent t) x₀ * (P.factor t w - P.factor t w₀) := by
    change flagShiftFrom E 0 (P.exponent t) x * P.factor t w -
      flagShiftFrom E 0 (P.exponent t) x₀ * P.factor t w₀ = _
    rw [hshiftEq x, hshiftEq x₀]
    ring
  have hargbound : ‖P.argument t x - P.argument t x₀‖ ≤
      ε * (2 * c₁ * Real.exp c₁) * Real.exp (c₁ * s) * K₀ +
        Real.exp (c₁ * s) * ε := by
    rw [hargIdentity]
    calc
      ‖(flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀) *
          P.factor t w + flagShiftFrom E j (P.exponent t) x₀ *
            (P.factor t w - P.factor t w₀)‖ ≤
          ‖(flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀) *
            P.factor t w‖ +
          ‖flagShiftFrom E j (P.exponent t) x₀ * (P.factor t w - P.factor t w₀)‖ :=
            norm_add_le _ _
      _ = ‖flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀‖ *
            ‖P.factor t w‖ + ‖flagShiftFrom E j (P.exponent t) x₀‖ *
              ‖P.factor t w - P.factor t w₀‖ := by simp [norm_mul]
      _ ≤ ε * (2 * c₁ * Real.exp c₁) * Real.exp (c₁ * s) * K₀ +
            Real.exp (c₁ * s) * ε := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (by
                simpa [mul_assoc, mul_left_comm, mul_comm] using hshiftDiff)
              (hFactorBound t) (norm_nonneg _) (by positivity)
          · exact mul_le_mul hshift0 (hFactorMove t) (norm_nonneg _) (by positivity)
  calc
    ‖P.argument t x - P.argument t x₀‖ ≤
        ε * (2 * c₁ * Real.exp c₁) * Real.exp (c₁ * s) * K₀ +
          Real.exp (c₁ * s) * ε := hargbound
    _ = ε * Real.exp (c₁ * s) * (2 * c₁ * Real.exp c₁ * K₀ + 1) := by ring
    _ ≤ ε * Real.exp (c₁ * s) * κ₁ := by
      exact mul_le_mul_of_nonneg_left hκ₁arg
        (mul_nonneg hε.le (Real.exp_nonneg _))
    _ = ε * κ₁ * Real.exp (c₁ * s) := by ring

private theorem smallValue_true_taylor_bound {A : PrimitiveFlagMap (.mixed S C) D} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (word : List (Fin a)) (ν : ℝ) (p : ℤ) (β : Fin (Fintype.card (FastSlotIndex g)) → ℕ) :
    ∃ M : ℝ, ∀ y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
      y.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) →
      ‖(fastCoefficientPoint (fastChartData A) y.2).1‖ ≤ 3 / 2 * (2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S))) ∧ ‖(fastCoefficientPoint (fastChartData A) y.2).2.1‖ ≤ 3 / 2 * (2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S))) ∧ ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.1 - (S.stateCenter : ℂ)‖ ≤ 3 / 2 * (2 * G.inputRadius / (128 * mixedContourBase (mixedRoomData S))) ∧ ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.2 - complexify S.parameterCenter‖ ≤ 3 / 2 * (2 * G.parameterRadius / (128 * mixedContourBase (mixedRoomData S))) →
      (∀ t, ‖y.1 t‖ ≤ 3 / 2 * κ.slot) →
      ‖smallTaylorCoeff (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p) y β‖ ≤ M := by
  classical
  let center : ComplexSpace n := fun i => (b i : ℂ)
  let coeffBall : Set (ComplexSpace n) := Metric.closedBall center (3 / 2 * κ.radius)
  have hcoeffBall : IsCompact coeffBall := isCompact_closedBall center _
  have hcoeffBall_domain : coeffBall ⊆ (fastChartData A).ordinaryDomain := by
    intro w hw
    have hw4 : w ∈ Metric.ball center (4 * κ.radius) :=
      Metric.closedBall_subset_ball (by nlinarith [κ.radius_pos]) hw
    exact κ.ball_inside hw4
  let coeffCondition : Set (MixedCoefficientPoint S) :=
    {pt | ‖pt.1‖ ≤ 3 / 2 * (2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S))) ∧
      ‖pt.2.1‖ ≤ 3 / 2 * (2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S))) ∧
      ‖pt.2.2.1 - (S.stateCenter : ℂ)‖ ≤
        3 / 2 * (2 * G.inputRadius / (128 * mixedContourBase (mixedRoomData S))) ∧
      ‖pt.2.2.2 - complexify S.parameterCenter‖ ≤
        3 / 2 * (2 * G.parameterRadius / (128 * mixedContourBase (mixedRoomData S)))}
  have hAmpCont : Continuous (fun pt : MixedCoefficientPoint S => ‖pt.1‖) := by
    fun_prop
  have hAmp2Cont : Continuous (fun pt : MixedCoefficientPoint S => ‖pt.2.1‖) := by
    fun_prop
  have hStateCont : Continuous
      (fun pt : MixedCoefficientPoint S => ‖pt.2.2.1 - (S.stateCenter : ℂ)‖) := by
    fun_prop
  have hParamCont : Continuous
      (fun pt : MixedCoefficientPoint S => ‖pt.2.2.2 - complexify S.parameterCenter‖) := by
    fun_prop
  have hcoeffCondition : IsClosed coeffCondition := by
    change IsClosed
      ({pt : MixedCoefficientPoint S | ‖pt.1‖ ≤ 3 / 2 * (2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S)))} ∩
        ({pt : MixedCoefficientPoint S | ‖pt.2.1‖ ≤ 3 / 2 * (2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S)))} ∩
          ({pt : MixedCoefficientPoint S | ‖pt.2.2.1 - (S.stateCenter : ℂ)‖ ≤
              3 / 2 * (2 * G.inputRadius / (128 * mixedContourBase (mixedRoomData S)))} ∩
            {pt : MixedCoefficientPoint S | ‖pt.2.2.2 - complexify S.parameterCenter‖ ≤
              3 / 2 * (2 * G.parameterRadius / (128 * mixedContourBase (mixedRoomData S)))})))
    exact (isClosed_Iic.preimage hAmpCont).inter
      ((isClosed_Iic.preimage hAmp2Cont).inter
        ((isClosed_Iic.preimage hStateCont).inter (isClosed_Iic.preimage hParamCont)))
  have hcoeffFnOn : ContinuousOn (fastCoefficientPoint (fastChartData A)) coeffBall :=
    (smallTaylor_coefficientPoint_continuousOn (fastChartData A)).mono hcoeffBall_domain
  have hcoeffFn : Continuous (fun w : coeffBall => fastCoefficientPoint (fastChartData A) w.1) :=
    continuousOn_iff_continuous_domRestrict.mp hcoeffFnOn
  let coeffAdmissible : Set coeffBall :=
    {w | fastCoefficientPoint (fastChartData A) w.1 ∈ coeffCondition}
  have hcoeffAdmissible : IsClosed coeffAdmissible :=
    hcoeffCondition.preimage hcoeffFn
  letI : CompactSpace coeffBall := isCompact_iff_compactSpace.mp hcoeffBall
  have hcoeffAdmissible_compact : IsCompact coeffAdmissible :=
    isCompact_univ.of_isClosed_subset hcoeffAdmissible (Set.subset_univ _)
  let ordinaryAdmissible : Set (ComplexSpace n) :=
    (Subtype.val : coeffBall → ComplexSpace n) '' coeffAdmissible
  have hordinaryAdmissible : IsCompact ordinaryAdmissible :=
    hcoeffAdmissible_compact.image continuous_subtype_val
  let slotBall : Set (Fin (Fintype.card (FastSlotIndex g)) → ℂ) :=
    Metric.closedBall 0 (7 / 4 * κ.slot)
  have hslotBall : IsCompact slotBall := isCompact_closedBall 0 _
  let Kset : Set ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :=
    slotBall ×ˢ ordinaryAdmissible
  have hKset : IsCompact Kset := hslotBall.prod hordinaryAdmissible
  have hKsubset : Kset ⊆ smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p := by
    intro z hz
    rcases Set.mem_prod.mp hz with ⟨hzslot, hzordinary⟩
    rcases hzordinary with ⟨w, hw, hEq⟩
    have hzordinaryBall : z.2 ∈ coeffBall := hEq ▸ w.2
    have hzCond : fastCoefficientPoint (fastChartData A) z.2 ∈ coeffCondition := by
      rw [← hEq]
      exact hw
    have hzslotNorm : ‖z.1‖ ≤ 7 / 4 * κ.slot := by
      change dist z.1 0 ≤ 7 / 4 * κ.slot at hzslot
      simpa [dist_zero_right] using hzslot
    have hzSlots : ∀ t, ‖z.1 t‖ ≤ 7 / 4 * κ.slot :=
      (pi_norm_le_iff_of_nonneg (by linarith [κ.slot_pos])).1 hzslotNorm
    obtain ⟨hAmp, hAmp', hState, hParam⟩ := hzCond
    exact smallTaylor_wide_mem G g κ ν p z
      (Metric.closedBall_subset_closedBall (by linarith [κ.radius_pos]) hzordinaryBall)
      (smallBall_coeff_wide G (fastCoefficientPoint (fastChartData A) z.2) ⟨hAmp, hAmp', hState, hParam⟩)
      hzSlots
  let v : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n → ℂ :=
    smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p
  have hv : AnalyticOnNhd ℂ v
      (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p) :=
    smallValue_analytic_wide G g I κ word ν true p
  have hroom : IsOpen
      (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p) :=
    smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p
  have hcont : ContinuousOn v Kset := hv.continuousOn.mono hKsubset
  obtain ⟨M₀, hM₀⟩ := hKset.exists_bound_of_continuousOn hcont
  refine ⟨M₀ * (κ.slot / 4)⁻¹ ^ (∑ t, β t), ?_⟩
  rintro y hyb ⟨ha, ha', hs, hp⟩ hsl
  have hyAdmissible : y.2 ∈ ordinaryAdmissible := by
    refine ⟨⟨y.2, hyb⟩, ?_, rfl⟩
    exact ⟨ha, ha', hs, hp⟩
  have hpoly : ∀ z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
      z.2 = y.2 → (∀ t, ‖z.1 t - y.1 t‖ ≤ κ.slot / 4) →
      z ∈ smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p ∧ ‖v z‖ ≤ M₀ := by
    intro z hz2 hzdisp
    have hzSlotNorm : ‖z.1‖ ≤ 7 / 4 * κ.slot := by
      apply (pi_norm_le_iff_of_nonneg (by linarith [κ.slot_pos])).2
      intro t
      calc
        ‖z.1 t‖ = ‖(z.1 t - y.1 t) + y.1 t‖ := by congr 1; ring
        _ ≤ ‖z.1 t - y.1 t‖ + ‖y.1 t‖ := norm_add_le _ _
        _ ≤ κ.slot / 4 + 3 / 2 * κ.slot := add_le_add (hzdisp t) (hsl t)
        _ = 7 / 4 * κ.slot := by ring
    have hzSlot : z.1 ∈ slotBall := by
      change dist z.1 0 ≤ 7 / 4 * κ.slot
      rw [dist_zero_right]
      exact hzSlotNorm
    have hzAdmissible : z.2 ∈ ordinaryAdmissible := by
      rw [hz2]
      exact hyAdmissible
    have hzK : z ∈ Kset := Set.mem_prod.mpr ⟨hzSlot, hzAdmissible⟩
    exact ⟨hKsubset hzK, hM₀ z hzK⟩
  exact smallTaylor_coeff_norm_le hroom hv (by linarith [κ.slot_pos]) hpoly β

/-- The extraction at band `j` and prefix `α` is holomorphic and bounded by `M exp (c s)` on every set inside its
domain where the matching Taylor coefficients of the value at the evaluation point are bounded by fixed constants,
the factors by `K` and the real parts of the scales from node `j` on by `s + 1`; `M` and `c` depend only on the
presentation, the band, the prefix, the coefficient bounds and `K`. Source: `08-mixed.tex:438–517,1138–1225`. -/
private theorem smallBall_extract_ball_of_bounds {E : FlagChartExtension D} (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (K : ℝ) (Mb : (Fin P.count → ℕ) → ℝ) :
    ∃ M c : ℝ, 0 ≤ M ∧ 0 ≤ c ∧ ∀ (U : Set (ComplexSpace (n + k))) (s : ℝ), 0 ≤ s →
      (∀ x ∈ U, x ∈ P.extractDomain j) →
      (∀ β, P.Matches j hj α β → ∀ x ∈ U, ‖smallTaylorCoeff P.value (P.pointAt j x) β‖ ≤ Mb β) →
      (∀ x ∈ U, ∀ t, ‖P.factor t (complexOrdinaryPart x)‖ ≤ K) →
      (∀ x ∈ U, ∀ l : Fin m, j ≤ l.val → |(flagScales E x l).re| ≤ s + 1) →
      AnalyticOnNhd ℂ (P.extract j hj α) U ∧ ∀ x ∈ U, ‖P.extract j hj α x‖ ≤ M * Real.exp (c * s) := by
  classical
  have hfin := P.matches_finite j hj α
  let K' : ℝ := max 1 K
  let nν : Fin P.count → ℝ := fun t => ∑ l, |P.exponent t l|
  let cβ : (Fin P.count → ℕ) → ℝ := fun β => ∑ t, (β t : ℝ) * nν t
  let c : ℝ := ∑ β ∈ hfin.toFinset, cβ β
  set M : ℝ := ∑ β ∈ hfin.toFinset,
    |Mb β| * K' ^ (∑ t, β t) * Real.exp c with hM
  have hK' : 1 ≤ K' := le_max_left _ _
  have hnν0 : ∀ t, 0 ≤ nν t := fun t =>
    Finset.sum_nonneg fun l _ => abs_nonneg _
  have hcβ0 : ∀ β, 0 ≤ cβ β := fun β =>
    Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) (hnν0 t)
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun β _ => hcβ0 β
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun β _ => by positivity
  refine ⟨M, c, hM0, hc0, ?_⟩
  intro U s hs hdom hcoeff hfactor hre
  constructor
  · exact (P.analyticOnNhd_extract j hj α).mono (fun x hx => hdom x hx)
  · intro x hx
    rw [P.extract_eq_sum j hj α hfin x, hM, Finset.sum_mul]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun β hβ => ?_
    have hmatch : P.Matches j hj α β := (Set.Finite.mem_toFinset hfin).mp hβ
    have hcoef : ‖smallTaylorCoeff P.value (P.pointAt j x) β‖ ≤ |Mb β| :=
      (hcoeff β hmatch x hx).trans (le_abs_self _)
    have hsh : ∀ t, ‖P.shifted j t x‖ ≤
        Real.exp (nν t * (s + 1)) * K' := by
      intro t
      simp only [FlagPresentation.shifted, norm_mul]
      exact mul_le_mul
        (norm_flagShiftFrom_le E j (P.exponent t) x (by linarith)
          (fun l hl => hre x hx l hl))
        ((hfactor x hx t).trans (le_max_right _ _))
        (norm_nonneg _) (Real.exp_pos _).le
    have hprod : ‖∏ t, P.shifted j t x ^ β t‖ ≤
        Real.exp (cβ β * (s + 1)) * K' ^ (∑ t, β t) := by
      rw [norm_prod]
      have hprodEq : ∏ t, (Real.exp (nν t * (s + 1)) * K') ^ β t =
          Real.exp (cβ β * (s + 1)) * K' ^ (∑ t, β t) := by
        rw [Finset.prod_congr rfl (fun t _ => mul_pow (Real.exp (nν t * (s + 1))) K' (β t)),
          Finset.prod_mul_distrib]
        congr 1
        · rw [Finset.prod_congr rfl (fun t _ => (Real.exp_nat_mul (nν t * (s + 1)) (β t)).symm),
            ← Real.exp_sum]
          congr 1
          show ∑ t, (β t : ℝ) * (nν t * (s + 1)) =
            (∑ t, (β t : ℝ) * nν t) * (s + 1)
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
        · exact Finset.prod_pow_eq_pow_sum _ _ _
      calc ∏ t, ‖P.shifted j t x ^ β t‖
          ≤ ∏ t, (Real.exp (nν t * (s + 1)) * K') ^ β t := by
            refine Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) (fun t _ => ?_)
            rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hsh t) _
        _ = Real.exp (cβ β * (s + 1)) * K' ^ (∑ t, β t) := hprodEq
    have hcβc : cβ β ≤ c :=
      Finset.single_le_sum (fun β _ => hcβ0 β) hβ
    have hexpc : Real.exp (cβ β * (s + 1)) ≤ Real.exp c * Real.exp (c * s) := by
      calc Real.exp (cβ β * (s + 1)) ≤ Real.exp (c * (s + 1)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcβc (by linarith))
        _ = Real.exp c * Real.exp (c * s) := by
            rw [← Real.exp_add]
            congr 1
            ring
    rw [norm_mul]
    calc ‖smallTaylorCoeff P.value (P.pointAt j x) β‖ *
          ‖∏ t, P.shifted j t x ^ β t‖
        ≤ |Mb β| * (Real.exp (cβ β * (s + 1)) * K' ^ (∑ t, β t)) :=
          mul_le_mul hcoef hprod (norm_nonneg _) (abs_nonneg _)
      _ ≤ |Mb β| * (Real.exp c * Real.exp (c * s) * K' ^ (∑ t, β t)) := by
          gcongr
      _ = |Mb β| * K' ^ (∑ t, β t) * Real.exp c * Real.exp (c * s) := by ring

private theorem smallBall_true {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j ≤ m) (α : Space j) (p : ℤ) :
    ∃ C₀ ε₀ M c : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
      ∀ x₀ ∈ (((smallBasePres g (fastChartData A) ν hν).withRoomValue
        (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
        (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
        (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p)
        (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν true p)
          (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true p))).restrictBall κ.radius κ.radius_pos).extractDomain j,
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
        (∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x₀ l).re| ≤ s) →
        AnalyticOnNhd ℂ (((smallBasePres g (fastChartData A) ν hν).withRoomValue
        (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
        (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
        (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p)
        (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν true p)
          (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true p))).extract j hj α)
            (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
          ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
            ‖((smallBasePres g (fastChartData A) ν hν).withRoomValue
        (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
        (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
        (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p)
        (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν true p)
          (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true p))).extract j hj α x‖ ≤ M * Real.exp (c * s) := by
  classical
  set Y := fastChartData A with hY
  set B := smallBasePres g Y ν hν with hB
  set Pw := B.withRoomValue (smallPresWideRoom G g Y κ.cutoff κ.slot ν true p)
    (smallPresWideRoom_isOpen G g Y κ.cutoff κ.slot ν true p)
    (smallValue g Y word κ.cutoff κ.gevrey ν true p)
    (smallValue_analytic_wide G g I κ word ν true p) with hPw
  obtain ⟨C₀, K₁, κ₁, c₁, hC₀, hK₁, hκ₁, hc₁, hmot⟩ := smallPoint_motion G g κ ν hν
  choose Mb hMb using fun β => smallValue_true_taylor_bound G g I κ word ν p β
  obtain ⟨M, c₂, hM, hc₂, hball⟩ := smallBall_extract_ball_of_bounds Pw j hj α K₁ Mb
  have hLpos : 0 < mixedContourBase (mixedRoomData S) := by linarith [one_le_mixedContourBase (mixedRoomData S)]
  have hρA : 0 < 2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S)) := div_pos (by linarith [G.amplitude_positive]) (by linarith)
  have hρS : 0 < 2 * G.inputRadius / (128 * mixedContourBase (mixedRoomData S)) := div_pos (by linarith [G.input_positive]) (by linarith)
  have hρP : 0 < 2 * G.parameterRadius / (128 * mixedContourBase (mixedRoomData S)) := div_pos (by linarith [G.parameter_positive]) (by linarith)
  set c := c₁ + c₂ with hc
  have hc0 : 0 ≤ c := add_nonneg hc₁ hc₂
  set ε₀ := min 1 (min ((2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S))) / 2) (min ((2 * G.inputRadius / (128 * mixedContourBase (mixedRoomData S))) / 2) (min ((2 * G.parameterRadius / (128 * mixedContourBase (mixedRoomData S))) / 2) (κ.slot / (4 * κ₁))))) with hε₀
  have hε₀0 : 0 < ε₀ := by
    simp only [hε₀]
    exact lt_min one_pos (lt_min (half_pos hρA) (lt_min (half_pos hρS) (lt_min (half_pos hρP)
      (div_pos κ.slot_pos (by linarith)))))
  have hε₀1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀a : ε₀ ≤ (2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S))) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀s : ε₀ ≤ (2 * G.inputRadius / (128 * mixedContourBase (mixedRoomData S))) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀p : ε₀ ≤ (2 * G.parameterRadius / (128 * mixedContourBase (mixedRoomData S))) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε₀r : ε₀ * κ₁ ≤ κ.slot / 4 := by
    have h : ε₀ ≤ κ.slot / (4 * κ₁) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  refine ⟨C₀, ε₀, M, c, hC₀, hε₀0, hM, hc0, ?_⟩
  intro W s hW hs x₀ hx₀ hWx hsx
  set ε := ε₀ * Real.exp (-(c * s)) with hε
  have hεpos : 0 < ε := mul_pos hε₀0 (Real.exp_pos _)
  have hexp1 : Real.exp (-(c * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hεε₀ : ε ≤ ε₀ := by
    calc ε = ε₀ * Real.exp (-(c * s)) := rfl
      _ ≤ ε₀ * 1 := mul_le_mul_of_nonneg_left hexp1 hε₀0.le
      _ = ε₀ := mul_one _
  have hε1 : ε ≤ 1 := hεε₀.trans hε₀1
  have hεκ : ε * κ₁ * Real.exp (c₁ * s) ≤ κ.slot / 4 := by
    have h1 : Real.exp (-(c * s)) * Real.exp (c₁ * s) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    calc ε * κ₁ * Real.exp (c₁ * s) = ε₀ * κ₁ * (Real.exp (-(c * s)) * Real.exp (c₁ * s)) := by
          rw [hε]; ring
      _ ≤ ε₀ * κ₁ * 1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hε₀0.le hκ₁.le)
      _ ≤ κ.slot / 4 := by linarith
  -- facts at the centre
  have hx₀o : complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius := hx₀.1.2
  have hx₀room : B.pointAt j x₀ ∈ smallPresRoom G g Y κ.cutoff κ.slot ν true p := hx₀.2.1
  obtain ⟨-, hx₀c, hx₀r, -, -, -, -⟩ := hx₀room
  obtain ⟨hx₀A, hx₀A', hx₀S, hx₀P⟩ := hx₀c
  have hx₀A1 : ‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x₀)).1‖ <
      2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S)) := hx₀A
  have hx₀A2 : ‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x₀)).2.1‖ <
      2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S)) := hx₀A'
  have hx₀S1 : ‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x₀)).2.2.1 -
      (S.stateCenter : ℂ)‖ < 2 * G.inputRadius / (128 * mixedContourBase (mixedRoomData S)) := hx₀S
  have hx₀P1 : ‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x₀)).2.2.2 -
      complexify S.parameterCenter‖ < 2 * G.parameterRadius / (128 * mixedContourBase (mixedRoomData S)) := hx₀P
  -- facts on the ball
  have hfacts : ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
      x ∈ Pw.extractDomain j ∧
      complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) ∧
      (‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).1‖ ≤ 3 / 2 * (2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S))) ∧ ‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).2.1‖ ≤ 3 / 2 * (2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S))) ∧ ‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).2.2.1 - (S.stateCenter : ℂ)‖ ≤ 3 / 2 * (2 * G.inputRadius / (128 * mixedContourBase (mixedRoomData S))) ∧ ‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).2.2.2 - complexify S.parameterCenter‖ ≤ 3 / 2 * (2 * G.parameterRadius / (128 * mixedContourBase (mixedRoomData S)))) ∧
      (∀ t, ‖(B.pointAt j x).1 t‖ ≤ 3 / 2 * κ.slot) ∧
      (∀ t, ‖B.factor t (complexOrdinaryPart x)‖ ≤ K₁) ∧
      (∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x l).re| ≤ s + 1) := by
    intro x hx
    have hd : ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) := by
      rw [Metric.mem_ball, dist_eq_norm] at hx; exact hx
    obtain ⟨hxo, hxb, ⟨hm1, hm2, hm3, hm4⟩, hre, hfac, harg⟩ :=
      hmot j W s ε hW hs hεpos hε1 x₀ x hx₀o hWx hsx hd
    have hslot5 : ∀ t, ‖(B.pointAt j x).1 t‖ ≤ 5 / 4 * κ.slot := by
      intro t
      by_cases he : B.Early j t
      · have h0 : (B.pointAt j x).1 t = 0 := by simp [FlagPresentation.pointAt, he]
        rw [h0, norm_zero]; linarith [κ.slot_pos]
      · have h1 : (B.pointAt j x).1 t = B.argument t x := by simp [FlagPresentation.pointAt, he]
        have h2 : (B.pointAt j x₀).1 t = B.argument t x₀ := by simp [FlagPresentation.pointAt, he]
        have h3 := hx₀r t
        rw [h2] at h3
        rw [h1]
        have := norm_sub_norm_le (B.argument t x) (B.argument t x₀)
        linarith [harg t he]
    have hslot : ∀ t, ‖(B.pointAt j x).1 t‖ ≤ 3 / 2 * κ.slot :=
      fun t => by linarith [hslot5 t, κ.slot_pos]
    have hconj : ‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).1‖ ≤ 3 / 2 * (2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S))) ∧ ‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).2.1‖ ≤ 3 / 2 * (2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S))) ∧ ‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).2.2.1 - (S.stateCenter : ℂ)‖ ≤ 3 / 2 * (2 * G.inputRadius / (128 * mixedContourBase (mixedRoomData S))) ∧ ‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).2.2.2 - complexify S.parameterCenter‖ ≤ 3 / 2 * (2 * G.parameterRadius / (128 * mixedContourBase (mixedRoomData S))) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := norm_sub_norm_le (fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).1 (fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x₀)).1
        linarith [hm1, hx₀A1, hεε₀, hε₀a]
      · have := norm_sub_norm_le (fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).2.1 (fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x₀)).2.1
        linarith [hm2, hx₀A2, hεε₀, hε₀a]
      · have := norm_sub_le_norm_sub_add_norm_sub ((fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).2.2.1) ((fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x₀)).2.2.1) (S.stateCenter : ℂ)
        linarith [hm3, hx₀S1, hεε₀, hε₀s]
      · have := norm_sub_le_norm_sub_add_norm_sub ((fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).2.2.2) ((fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x₀)).2.2.2) (complexify S.parameterCenter)
        linarith [hm4, hx₀P1, hεε₀, hε₀p]
    have hwide : B.pointAt j x ∈ smallPresWideRoom G g Y κ.cutoff κ.slot ν true p :=
      smallBall_wide_mem_true G g κ ν p (B.pointAt j x)
        (Metric.closedBall_subset_closedBall (by linarith [κ.radius_pos]) hxb)
        (smallBall_coeff_wide G (fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)) hconj) hslot5
    exact ⟨⟨hxo, hwide⟩, hxb, hconj, hslot, hfac, hre⟩
  obtain ⟨han, hbd⟩ := hball (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) s hs
    (fun x hx => (hfacts x hx).1)
    (fun β _ x hx => by
      obtain ⟨-, hxb, hconj, hslot, -, -⟩ := hfacts x hx
      exact hMb β (B.pointAt j x) hxb hconj hslot)
    (fun x hx => (hfacts x hx).2.2.2.2.1)
    (fun x hx => (hfacts x hx).2.2.2.2.2)
  refine ⟨han, fun x hx => (hbd x hx).trans ?_⟩
  have hexp : Real.exp (c₂ * s) ≤ Real.exp (c * s) := Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul_of_nonneg_left hexp hM

/-- At the bands without bins: the extraction of the label's bin is holomorphic and bounded on small balls. Source: `08-mixed.tex:664–675,1138–1183`. -/
theorem smallPreChart_final_ball {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) :
    ∀ (j : Fin m) (α : Space j.val),
      g.retirementNode.val + 1 ≤ j.val →
        ∀ (hν : 0 ≤ weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) α),
          ∃ (C₀ : ℝ) (ε₀ : ℝ) (M : ℝ) (c : ℝ),
            1 ≤ C₀ ∧
              0 < ε₀ ∧
                0 ≤ M ∧
                  0 ≤ c ∧
                    ∀ (W s : ℝ),
                      1 ≤ W →
                        0 ≤ s →
                          ∀
                            x₀ ∈
                              (((smallBasePres g (fastChartData A)
                                            (weightedCharge (g.leadingNode 0)
                                              (g.leadingCoeff 0) α)
                                            hν).withRoomValue
                                        (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot
                                          (weightedCharge (g.leadingNode 0)
                                            (g.leadingCoeff 0) α)
                                          true
                                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                                        (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot
                                          (weightedCharge (g.leadingNode 0)
                                            (g.leadingCoeff 0) α)
                                          true
                                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                                        (smallValue g (fastChartData A) word κ.cutoff κ.gevrey
                                          (weightedCharge (g.leadingNode 0)
                                            (g.leadingCoeff 0) α)
                                          true
                                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                                        (AnalyticOnNhd.mono
                                          (smallValue_analytic_wide G g I κ word
                                            (weightedCharge (g.leadingNode 0)
                                              (g.leadingCoeff 0) α)
                                            true
                                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1)
                                              α))
                                          (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot
                                            (weightedCharge (g.leadingNode 0)
                                              (g.leadingCoeff 0) α)
                                            true
                                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1)
                                              α)))).restrictBall
                                    κ.radius κ.radius_pos).extractDomain
                                j.val,
                            (∀ (l : Fin m), j ≤ l → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
                              (∀ (l : Fin m), j ≤ l → |(flagScales (fastExtension D) x₀ l).re| ≤ s) →
                                AnalyticOnNhd ℂ
                                    (((smallBasePres g (fastChartData A)
                                              (weightedCharge (g.leadingNode 0)
                                                (g.leadingCoeff 0) α)
                                              hν).withRoomValue
                                          (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot
                                            (weightedCharge (g.leadingNode 0)
                                              (g.leadingCoeff 0) α)
                                            true
                                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1)
                                              α))
                                          (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot
                                            (weightedCharge (g.leadingNode 0)
                                              (g.leadingCoeff 0) α)
                                            true
                                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1)
                                              α))
                                          (smallValue g (fastChartData A) word κ.cutoff κ.gevrey
                                            (weightedCharge (g.leadingNode 0)
                                              (g.leadingCoeff 0) α)
                                            true
                                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1)
                                              α))
                                          (AnalyticOnNhd.mono
                                            (smallValue_analytic_wide G g I κ word
                                              (weightedCharge (g.leadingNode 0)
                                                (g.leadingCoeff 0) α)
                                              true
                                              (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1)
                                                α))
                                            (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot
                                              (weightedCharge (g.leadingNode 0)
                                                (g.leadingCoeff 0) α)
                                              true
                                              (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1)
                                                α)))).extract
                                      j.val (LT.lt.le j.isLt) α)
                                    (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
                                  ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
                                    ‖((smallBasePres g (fastChartData A)
                                                  (weightedCharge (g.leadingNode 0)
                                                    (g.leadingCoeff 0) α)
                                                  hν).withRoomValue
                                              (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot
                                                (weightedCharge (g.leadingNode 0)
                                                  (g.leadingCoeff 0) α)
                                                true
                                                (fastFinalBin κ.gevrey κ.finalConstant
                                                  (g.retirementNode.val + 1) α))
                                              (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot
                                                (weightedCharge (g.leadingNode 0)
                                                  (g.leadingCoeff 0) α)
                                                true
                                                (fastFinalBin κ.gevrey κ.finalConstant
                                                  (g.retirementNode.val + 1) α))
                                              (smallValue g (fastChartData A) word κ.cutoff κ.gevrey
                                                (weightedCharge (g.leadingNode 0)
                                                  (g.leadingCoeff 0) α)
                                                true
                                                (fastFinalBin κ.gevrey κ.finalConstant
                                                  (g.retirementNode.val + 1) α))
                                              (AnalyticOnNhd.mono
                                                (smallValue_analytic_wide G g I κ word
                                                  (weightedCharge (g.leadingNode 0)
                                                    (g.leadingCoeff 0) α)
                                                  true
                                                  (fastFinalBin κ.gevrey κ.finalConstant
                                                    (g.retirementNode.val + 1) α))
                                                (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot
                                                  (weightedCharge (g.leadingNode 0)
                                                    (g.leadingCoeff 0) α)
                                                  true
                                                  (fastFinalBin κ.gevrey κ.finalConstant
                                                    (g.retirementNode.val + 1) α)))).extract
                                          j.val (LT.lt.le j.isLt) α x‖ ≤
                                      M * Real.exp (c * s) := by
  intro j α _ hν
  obtain ⟨C₀, ε₀, M, c, h1, h2, h3, h4, hb⟩ :=
    smallBall_true g G I κ word _ hν j.val (LT.lt.le j.isLt) α
      (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α)
  exact ⟨C₀, ε₀, M, c, h1, h2, h3, h4, fun W s hW hs x₀ hx₀ hWx hsx =>
    hb W s hW hs x₀ hx₀ (fun l hl => hWx l (Fin.le_iff_val_le_val.mpr hl))
      (fun l hl => hsx l (Fin.le_iff_val_le_val.mpr hl))⟩

end Hilbert16.MixedLayers
