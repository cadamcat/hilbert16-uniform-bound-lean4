import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Joint zero-section bounds for the small-slope presentation -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

open scoped BigOperators

/-- On the closed slot polydisc of radius `κ.slot`, each clock correction has norm at most `1/8`. -/
private theorem zeroSection_corrections_small {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (E : FlagChartExtension D) (y : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (hy : ∀ t, ‖y t‖ ≤ κ.slot) (w : ComplexSpace n) :
    ‖∑ t, (fastPoleRatio g E).numerator t w * y t‖ ≤ 1 / 8 ∧
      ‖∑ t, (fastPoleRatio g E).denominator t w * y t‖ ≤ 1 / 8 := by
  have hslot : κ.slot * (∑ s : FastSlotIndex g,
      (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) ≤ 1 / 8 := by
    calc
      κ.slot * (∑ s : FastSlotIndex g,
          (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) ≤
          κ.slot * (1 + ∑ s : FastSlotIndex g,
            (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt κ.slot_pos)
        exact le_add_of_nonneg_left (by norm_num)
      _ ≤ 1 / 8 := κ.slot_small
  have hbound (c : Fin 2) :
      ‖∑ t : Fin (Fintype.card (FastSlotIndex g)),
          fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * y t‖ ≤ 1 / 8 := by
    let e := fastSlotEquiv g
    have hreindex :
        (∑ t : Fin (Fintype.card (FastSlotIndex g)),
          fastThetaCoeff g c (e.symm t).1 * y t) =
        ∑ s : FastSlotIndex g, fastThetaCoeff g c s.1 * y (e s) := by
      simpa [e] using (e.symm.sum_comp fun s : FastSlotIndex g =>
        fastThetaCoeff g c s.1 * y (e s))
    have hterm (s : FastSlotIndex g) :
        ‖fastThetaCoeff g c s.1 * y (e s)‖ ≤
          (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) * κ.slot := by
      have hcoeff : ‖fastThetaCoeff g c s.1‖ ≤
          ‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖ := by
        fin_cases c
        · exact le_add_of_nonneg_right (norm_nonneg _)
        · exact le_add_of_nonneg_left (norm_nonneg _)
      rw [norm_mul]
      calc
        ‖fastThetaCoeff g c s.1‖ * ‖y (e s)‖ ≤
            ‖fastThetaCoeff g c s.1‖ * κ.slot :=
          mul_le_mul_of_nonneg_left (hy (e s)) (norm_nonneg _)
        _ ≤ (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) * κ.slot :=
          mul_le_mul_of_nonneg_right hcoeff (le_of_lt κ.slot_pos)
    rw [hreindex]
    calc
      ‖∑ s : FastSlotIndex g, fastThetaCoeff g c s.1 * y (e s)‖ ≤
          ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1 * y (e s)‖ := norm_sum_le _ _
      _ ≤ ∑ s : FastSlotIndex g,
            ((‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) * κ.slot) :=
          Finset.sum_le_sum fun s _ => hterm s
      _ = κ.slot * ∑ s : FastSlotIndex g,
            (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ 1 / 8 := hslot
  constructor
  · simpa [fastPoleRatio] using hbound 0
  · simpa [fastPoleRatio, otherMixedClock] using hbound 1

/-- On the doubled chart ball the ratio unit is at least `A₀/A₁ e^{-3B}`. -/
private theorem zeroSection_ratioUnit_lower_ball {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (w : ComplexSpace n) (hw : w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius)) :
    g.leadingCoeff 0 / g.leadingCoeff 1 * Real.exp (-3 * κ.backgroundBound) ≤
      ‖g.ratioUnit (fastExtension D) w‖ := by
  have h0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have h1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hB0 := κ.ball_background w hw (g.leadingNode 0)
  have hB1 := κ.ball_background w hw (g.leadingNode 1)
  have hBk := κ.ball_background w hw g.ratioNode
  have hreal : -3 * κ.backgroundBound ≤
      ((fastExtension D).background w (g.leadingNode 0) -
        (fastExtension D).background w (g.leadingNode 1) -
        (fastExtension D).background w g.ratioNode).re := by
    have h0' := (Complex.abs_re_le_norm _).trans hB0
    have h1' := (Complex.abs_re_le_norm _).trans hB1
    have hk' := (Complex.abs_re_le_norm _).trans hBk
    have h0lo : -κ.backgroundBound ≤ ((fastExtension D).background w (g.leadingNode 0)).re :=
      (abs_le.mp h0').1
    have h1hi : ((fastExtension D).background w (g.leadingNode 1)).re ≤ κ.backgroundBound :=
      (abs_le.mp h1').2
    have hkhi : ((fastExtension D).background w g.ratioNode).re ≤ κ.backgroundBound :=
      (abs_le.mp hk').2
    simp only [Complex.sub_re]
    linarith [h0lo, h1hi, hkhi]
  dsimp [MixedUnbalancedGeometry.ratioUnit, otherMixedClock]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos h0 h1), Complex.norm_exp]
  gcongr

/-- The coefficient room of the presentations lies in the coefficient room of the analytic records. -/
private theorem zeroSection_coefficientRoom_sub {G : MixedTreeCoefficients S} :
    smallCoefficientRoom G ⊆ mixedSmallCoefficientRoom G
      (64 * mixedContourBase (mixedRoomData S)) := by
  intro pt hpt
  let β := mixedContourBase (mixedRoomData S)
  have hβ : 1 ≤ β := one_le_mixedContourBase (mixedRoomData S)
  have hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  change pt ∈ mixedCoefficientBox S (2 * G.amplitude / (128 * β))
    (2 * G.inputRadius / (128 * β)) (2 * G.parameterRadius / (128 * β)) at hpt
  change pt ∈ mixedCoefficientBox S (2 * G.amplitude / (64 * β))
    (2 * G.inputRadius / (64 * β)) (2 * G.parameterRadius / (64 * β))
  rcases hpt with ⟨ha, hi, hs, hp⟩
  have hden₁ : 0 < 128 * β := by positivity
  have hden₂ : 0 < 64 * β := by positivity
  have hrA : 2 * G.amplitude / (128 * β) ≤ 2 * G.amplitude / (64 * β) := by
    rw [div_le_div_iff₀ hden₁ hden₂]
    nlinarith [G.amplitude_positive, hβ]
  have hrI : 2 * G.inputRadius / (128 * β) ≤ 2 * G.inputRadius / (64 * β) := by
    rw [div_le_div_iff₀ hden₁ hden₂]
    nlinarith [G.input_positive, hβ]
  have hrP : 2 * G.parameterRadius / (128 * β) ≤
      2 * G.parameterRadius / (64 * β) := by
    rw [div_le_div_iff₀ hden₁ hden₂]
    nlinarith [G.parameter_positive, hβ]
  exact ⟨ha.trans_le hrA, hi.trans_le hrA, hs.trans_le hrI, hp.trans_le hrP⟩

/-- On the closed slot polydisc, the unit floor makes both ratio factors nonzero. -/
private theorem zeroSection_factors_ne {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hz : ∀ t, ‖z.1 t‖ ≤ κ.slot)
    (hfloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) z.2‖) :
    g.ratioUnit (fastExtension D) z.2 *
        (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t z.2 * z.1 t) ≠ 0 ∧
      1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t z.2 * z.1 t ≠ 0 := by
  have hcorr := zeroSection_corrections_small g κ (fastExtension D) z.1 hz z.2
  have hne : ∀ s : ℂ, ‖s‖ ≤ 1 / 8 → (1 : ℂ) + s ≠ 0 := by
    intro s hs h0
    have : s = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at hs
    norm_num at hs
  have hunit : g.ratioUnit (fastExtension D) z.2 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hfloor
    linarith [κ.cutoff_pos]
  exact ⟨mul_ne_zero hunit (hne _ hcorr.1), hne _ hcorr.2⟩

/-- A fixed charge and bin have a uniform bounded analytic neighbourhood of the zero section over
the whole ordinary box, in the small arguments and ordinary inputs together.
Source: `08-mixed.tex:1230–1252,1375–1400`. -/
theorem smallPreChart_final_zero_section_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) :
    ∀ ν (hν : 0 ≤ ν) (p : ℤ), ∃ ρ M : ℝ, 0 < ρ ∧
      ∀ w ∈ κ.box,
        ∀ y : (Fin (smallBasePres g (fastChartData A) ν hν).count → ℂ) × ComplexSpace n,
        (∀ t, ‖y.1 t‖ ≤ ρ) → ‖y.2 - w‖ ≤ ρ →
          y ∈ smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p ∧
            ‖smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p y‖ ≤ M := by
  intro ν hν p
  let germ : ComplexSpace n := fun j => (b j : ℂ)
  let slotSpace := Fin (Fintype.card (FastSlotIndex g)) → ℂ
  let compactSet : Set (slotSpace × ComplexSpace n) :=
    Metric.closedBall (0 : slotSpace) κ.slot ×ˢ Metric.closedBall germ κ.radius
  have hdouble : Metric.closedBall germ κ.radius ⊆ Metric.closedBall germ (2 * κ.radius) :=
    Metric.closedBall_subset_closedBall (by nlinarith [κ.radius_pos])
  have hball_lt (c : ℝ) (hc : κ.radius < c) :
      Metric.closedBall germ κ.radius ⊆ Metric.ball germ c := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm]
    have hle : ‖w - germ‖ ≤ κ.radius := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.mp hw
    exact hle.trans_lt hc
  have hopen2 := hball_lt (2 * κ.radius) (by nlinarith [κ.radius_pos])
  have hopen4 := hball_lt (4 * κ.radius) (by nlinarith [κ.radius_pos])
  have hcompact : IsCompact compactSet :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let v := smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p
  have hsub : compactSet ⊆
      smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p := by
    intro y hy
    rcases hy with ⟨hslot, hord⟩
    have hslotNorm : ‖y.1‖ ≤ κ.slot := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hslot
    have hcoords : ∀ t, ‖y.1 t‖ ≤ κ.slot :=
      fun t => (norm_le_pi_norm y.1 t).trans hslotNorm
    have hord2 : y.2 ∈ Metric.closedBall germ (2 * κ.radius) := hdouble hord
    have hunit := zeroSection_ratioUnit_lower_ball g κ y.2 hord2
    have hfloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ := by
      have h4096 : 4096 * κ.cutoff ≤ ‖g.ratioUnit (fastExtension D) y.2‖ :=
        κ.cutoff_small.trans hunit
      nlinarith [κ.cutoff_pos, h4096]
    have hfac := zeroSection_factors_ne g κ (y.1, y.2) hcoords hfloor
    have hCoef : fastCoefficientPoint (fastChartData A) y.2 ∈
        mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) :=
      zeroSection_coefficientRoom_sub (κ.coefficient_cover y.2 (hopen2 hord))
    have hOrd : y.2 ∈ (fastChartData A).ordinaryDomain := κ.ball_inside (hopen4 hord)
    have hSlots : ∀ t, ‖y.1 t‖ < 2 * κ.slot := by
      intro t
      exact lt_of_le_of_lt (hcoords t) (by nlinarith [κ.slot_pos])
    refine ⟨hOrd, hCoef, hSlots, hfac.1, hfac.2, ?_, hfloor⟩
    intro hst
    cases hst
  have hcont : ContinuousOn v compactSet :=
    ((smallValue_analytic_wide G g I κ word ν true p).continuousOn).mono hsub
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hcont
  let ρ := min κ.slot (κ.radius / 4)
  have hρ : 0 < ρ := lt_min κ.slot_pos (div_pos κ.radius_pos (by norm_num))
  refine ⟨ρ, M, hρ, ?_⟩
  intro w hw
  suffices ∀ y : slotSpace × ComplexSpace n, (∀ t, ‖y.1 t‖ ≤ ρ) → ‖y.2 - w‖ ≤ ρ →
      y ∈ smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p ∧ ‖v y‖ ≤ M by
    intro y hySlot hyNear
    exact this y hySlot hyNear
  intro y hySlot hyNear
  have hy1 : y.1 ∈ Metric.closedBall (0 : slotSpace) κ.slot := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg κ.slot_pos.le).2
      (fun t => (hySlot t).trans (min_le_left _ _))
  have hwInner : ‖w - germ‖ < κ.radius / 2 := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp (κ.box_inner hw)
  have hyDist : ‖y.2 - w‖ ≤ κ.radius / 4 := hyNear.trans (min_le_right _ _)
  have hy2norm : ‖y.2 - germ‖ < κ.radius := by
    have htri : ‖y.2 - germ‖ ≤ ‖y.2 - w‖ + ‖w - germ‖ := by
      rw [← sub_add_sub_cancel y.2 w germ]
      exact norm_add_le _ _
    have hsum : ‖y.2 - w‖ + ‖w - germ‖ < κ.radius / 4 + κ.radius / 2 := by
      linarith [hyDist, hwInner]
    have hlt : ‖y.2 - germ‖ < κ.radius / 4 + κ.radius / 2 := htri.trans_lt hsum
    have h34 : κ.radius / 4 + κ.radius / 2 < κ.radius := by nlinarith [κ.radius_pos]
    exact hlt.trans h34
  have hy2 : y.2 ∈ Metric.closedBall germ κ.radius := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hy2norm.le
  have hyK : y ∈ compactSet := ⟨hy1, hy2⟩
  exact ⟨hsub hyK, hM y hyK⟩

end Hilbert16.MixedLayers
