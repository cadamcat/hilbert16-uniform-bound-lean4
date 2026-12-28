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
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallSlotExponent
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
set_option maxHeartbeats 1000000

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem smallPreChart_flagScaleVector_fixed (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  classical
  unfold flagScaleVector
  funext i
  let T := flagScaleStep F B X
  have hcoord : ∀ μ v, ∀ hv : v < m, m - v = μ → ∀ d, μ ≤ d →
      (T^[d] 0) ⟨v, hv⟩ = (T^[d + 1] 0) ⟨v, hv⟩ := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | h μ ih =>
      intro v hv hmeasure d hd
      cases d with
      | zero => omega
      | succ d' =>
        rw [Function.iterate_succ_apply' T d' 0,
          Function.iterate_succ_apply' T (d' + 1) 0]
        by_cases hfree : (⟨v, hv⟩ : Fin m) ∈ Set.range F.freeNode
        · simp [T, flagScaleStep, hfree]
        · have hsum :
            (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) * ((T^[d'] 0) j)) =
            (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) * ((T^[d' + 1] 0) j)) := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hzero : F.coefficient ⟨v, hv⟩ j = 0
            · simp [hzero]
            · have hlt : v < j.val := by
                by_contra hn
                have hle : j.val ≤ v := Nat.le_of_not_gt hn
                have htri := F.triangular ⟨v, hv⟩ j (Fin.le_iff_val_le_val.mpr hle)
                exact hzero htri
              have hmeasure' : m - j.val < μ := by omega
              have hstep : m - j.val ≤ d' := by omega
              have hrec := ih (m - j.val) hmeasure' j.val j.isLt rfl d' hstep
              rw [hrec]
          simpa [T, flagScaleStep, hfree, hsum]
  have hstable := hcoord (m - i.val) i.val i.isLt rfl m (by omega)
  rw [Function.iterate_succ_apply' T m 0] at hstable
  exact hstable.symm

theorem smallPreChart_inverse_mul_scale {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)) :
    (smallBasePres g (fastChartData A) ν hν).argument
        (fastPoleRatio g (fastExtension D)).inverseSlot x *
      flagScales (fastExtension D) x g.ratioNode = 1 := by
  classical
  let E : FlagChartExtension D := fastExtension D
  let i : Fin m := g.ratioNode
  let Z : Fin m → ℂ := flagScales E x
  have hfixed : flagScaleStep F (E.background (complexOrdinaryPart x))
      (complexFreePart x) Z = Z := by
    simpa [Z, flagScales] using
      smallPreChart_flagScaleVector_fixed F (E.background (complexOrdinaryPart x)) (complexFreePart x)
  have hi := congrFun hfixed i
  have hdep : i ∉ Set.range F.freeNode := g.ratio_dependent
  have hi' : Z i = Complex.exp
      (∑ l, (F.coefficient i l : ℂ) * Z l + E.background (complexOrdinaryPart x) i) := by
    simpa [flagScaleStep, hdep, Z] using hi.symm
  have hinv : (fastSlotEquiv g).symm ((fastPoleRatio g E).inverseSlot) =
      (⟨FastSlot.inverse, trivial⟩ : FastSlotIndex g) := by
    change (fastSlotEquiv g).symm
      ((fastSlotEquiv g) (⟨FastSlot.inverse, trivial⟩ : FastSlotIndex g)) = _
    exact Equiv.symm_apply_apply (fastSlotEquiv g) _
  have harg :
      (smallBasePres g (fastChartData A) ν hν).argument
          (fastPoleRatio g E).inverseSlot x =
        Complex.exp (-∑ l, (F.coefficient i l : ℂ) * Z l) *
          Complex.exp (-E.background (complexOrdinaryPart x) i) := by
    change flagShiftFrom E 0
        (smallSlotExponent g ν
          ((fastSlotEquiv g).symm ((fastPoleRatio g E).inverseSlot)).1) x *
      smallSlotFactor g (fastChartData A) ν
        ((fastSlotEquiv g).symm ((fastPoleRatio g E).inverseSlot)).1
        (complexOrdinaryPart x) = _
    rw [hinv]
    simp [flagShiftFrom, smallSlotExponent, smallSlotFactor, fastSlotExponent, fastSlotFactor, E, i, Z]
  rw [harg]
  change Complex.exp (-∑ l, (F.coefficient i l : ℂ) * Z l) *
      Complex.exp (-E.background (complexOrdinaryPart x) i) * Z i = 1
  rw [hi']
  let T : ℂ := ∑ l, (F.coefficient i l : ℂ) * Z l
  let B₀ : ℂ := E.background (complexOrdinaryPart x) i
  have hcancel : Complex.exp (-T) * Complex.exp (-B₀) * Complex.exp (T + B₀) = 1 := by
    calc
      Complex.exp (-T) * Complex.exp (-B₀) * Complex.exp (T + B₀) =
          Complex.exp ((-T) + (-B₀)) * Complex.exp (T + B₀) := by rw [← Complex.exp_add]
      _ = Complex.exp (-(T + B₀)) * Complex.exp (T + B₀) := by
            rw [show (-T) + (-B₀) = -(T + B₀) by ring]
      _ = Complex.exp (-(T + B₀) + (T + B₀)) := by rw [← Complex.exp_add]
      _ = 1 := by simp
  simpa [T, B₀] using hcancel

private theorem smallPreChart_ratio_corrections_small {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (y : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w : ComplexSpace n)
    (hy : ∀ t, ‖y t‖ ≤ κ.slot / 2) :
    ‖∑ t, (fastPoleRatio g (fastExtension D)).numerator t w * y t‖ ≤ 1 / 4 ∧
      ‖∑ t, (fastPoleRatio g (fastExtension D)).denominator t w * y t‖ ≤ 1 / 4 := by
  classical
  let Q := fastPoleRatio g (fastExtension D)
  have hnumCoeff :
      (∑ t : Fin (Fintype.card (FastSlotIndex g)), ‖Q.numerator t w‖) =
        ∑ s : FastSlotIndex g, ‖fastThetaCoeff g 0 s.1‖ := by
    simpa [Q, fastPoleRatio] using
      (fastSlotEquiv g).symm.sum_comp (fun s : FastSlotIndex g => ‖fastThetaCoeff g 0 s.1‖)
  have hdenCoeff :
      (∑ t : Fin (Fintype.card (FastSlotIndex g)), ‖Q.denominator t w‖) =
        ∑ s : FastSlotIndex g, ‖fastThetaCoeff g 1 s.1‖ := by
    simpa [Q, fastPoleRatio, otherMixedClock] using
      (fastSlotEquiv g).symm.sum_comp (fun s : FastSlotIndex g => ‖fastThetaCoeff g 1 s.1‖)
  have htotal : 0 ≤ ∑ s : FastSlotIndex g,
      (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by positivity
  have hslotSum : κ.slot *
      (∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) ≤ 1 / 8 := by
    have := κ.slot_small
    nlinarith [κ.slot_pos]
  have hnum : ‖∑ t, Q.numerator t w * y t‖ ≤ 1 / 4 := by
    calc
      ‖∑ t, Q.numerator t w * y t‖ ≤ ∑ t, ‖Q.numerator t w * y t‖ := norm_sum_le _ _
      _ ≤ ∑ t, ‖Q.numerator t w‖ * (κ.slot / 2) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hy t) (norm_nonneg _)
      _ = (∑ t, ‖Q.numerator t w‖) * (κ.slot / 2) := by rw [Finset.sum_mul]
      _ = (∑ s : FastSlotIndex g, ‖fastThetaCoeff g 0 s.1‖) * (κ.slot / 2) := by rw [hnumCoeff]
      _ ≤ (∑ s : FastSlotIndex g,
          (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) * (κ.slot / 2) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg κ.slot_pos.le (by norm_num))
        exact Finset.sum_le_sum fun _ _ => le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ 1 / 4 := by nlinarith [hslotSum, κ.slot_pos]
  have hden : ‖∑ t, Q.denominator t w * y t‖ ≤ 1 / 4 := by
    calc
      ‖∑ t, Q.denominator t w * y t‖ ≤ ∑ t, ‖Q.denominator t w * y t‖ := norm_sum_le _ _
      _ ≤ ∑ t, ‖Q.denominator t w‖ * (κ.slot / 2) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hy t) (norm_nonneg _)
      _ = (∑ t, ‖Q.denominator t w‖) * (κ.slot / 2) := by rw [Finset.sum_mul]
      _ = (∑ s : FastSlotIndex g, ‖fastThetaCoeff g 1 s.1‖) * (κ.slot / 2) := by rw [hdenCoeff]
      _ ≤ (∑ s : FastSlotIndex g,
          (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) * (κ.slot / 2) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg κ.slot_pos.le (by norm_num))
        exact Finset.sum_le_sum fun _ _ => le_add_of_nonneg_left (norm_nonneg _)
      _ ≤ 1 / 4 := by nlinarith [hslotSum, κ.slot_pos]
  exact ⟨hnum, hden⟩

theorem smallPreChart_ratioUnit_lower {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) (w : ComplexSpace n)
    (hw : w ∈ κ.box) : 4096 * κ.cutoff ≤ ‖g.ratioUnit (fastExtension D) w‖ := by
  have h0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have h1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hB0 := κ.box_background w hw (g.leadingNode 0)
  have hB1 := κ.box_background w hw (g.leadingNode 1)
  have hBk := κ.box_background w hw g.ratioNode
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
  calc
    4096 * κ.cutoff ≤ (g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (-3 * κ.backgroundBound) :=
      κ.cutoff_small
    _ ≤ (g.leadingCoeff 0 / g.leadingCoeff 1) *
        Real.exp (((fastExtension D).background w (g.leadingNode 0) -
          (fastExtension D).background w (g.leadingNode 1) -
          (fastExtension D).background w g.ratioNode).re) := by
      gcongr

/-- Before the bin transition this uses the sector of the retained ratio, inside the open sector of the chart domain. Small late arguments cover later extractions only at pole-admissible evaluation points on the meromorphic stage. After the ratio transition this extra condition is absent. Source: `08-mixed.tex:553–570,646–675,1144–1183`. -/
theorem smallPreChart_extract_small {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν),
      ∃ (eps : ℝ),
        0 < eps ∧
          ∀ (p : ℤ) (j : ℕ) (x : ComplexSpace (n + k)),
            (g.leadingNode 0).val < j →
              complexOrdinaryPart x ∈ κ.box →
                binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
                  (j ≤ g.ratioNode.val →
                      (fastPoleRatio g (fastExtension D)).Regular
                          ((smallBasePres g (fastChartData A) ν hν).pointAt j x) ∧
                        poleRatioSector (smallPoleInverseRadius S ν)
                            ((fastPoleRatio g (fastExtension D)).value
                              ((smallBasePres g (fastChartData A) ν hν).pointAt j x)) ∧
                          ∃ (δ : ℝ), 0 < δ ∧
                            (smallPoleLattices S ν).Separated
                              ((fastPoleRatio g (fastExtension D)).value
                                ((smallBasePres g (fastChartData A) ν hν).pointAt j x)) δ ∧
                            smallDetuning ν hν j x ≤ eps * δ) →
                    (∀ (t : Fin (smallBasePres g (fastChartData A) ν hν).count),
                        ¬(smallBasePres g (fastChartData A) ν hν).Early j t →
                          ‖(smallBasePres g (fastChartData A) ν hν).argument t x‖ ≤ eps) →
                      x ∈
                        (((smallBasePres g (fastChartData A) ν hν).withRoomValue
                                  (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν
                                    (bandStage g.ratioNode j) p)
                                  (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν
                                    (bandStage g.ratioNode j) p)
                                  (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν (bandStage g.ratioNode j) p)
                                  (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν (bandStage g.ratioNode j) p)
                                    (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot
                                      ν (bandStage g.ratioNode j) p))).restrictBall
                              κ.radius κ.radius_pos).extractDomain
                          j := by
  intro ν hν
  let eps : ℝ := min (κ.slot / 2) κ.cutoff
  have heps : 0 < eps := lt_min (half_pos κ.slot_pos) κ.cutoff_pos
  have hepsSlot : eps ≤ κ.slot / 2 := min_le_left _ _
  refine ⟨eps, heps, ?_⟩
  intro p j x hj hx hbin hPole harg
  let B := smallBasePres g (fastChartData A) ν hν
  let Q := fastPoleRatio g (fastExtension D)
  let y := B.pointAt j x
  have hy2 : y.2 = complexOrdinaryPart x := rfl
  have harg' : ∀ t, ¬ B.Early j t → ‖B.argument t x‖ ≤ κ.slot / 2 := by
    intro t ht
    exact (harg t ht).trans hepsSlot
  obtain ⟨hxr, hxb⟩ := κ.box_sub hx
  have hxo : complexOrdinaryPart x ∈ (fastChartData A).ordinaryDomain :=
    ((MixedChartData.mem_restrict_ordinaryDomain (fastChartData A) κ.radius κ.radius_pos).1 hxr).1
  have hbox2 : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) := by
    exact Metric.ball_subset_ball (by linarith [κ.radius_pos]) (κ.box_inner hx)
  have hcoeff : fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x) ∈ smallCoefficientRoom G :=
    κ.coefficient_cover _ hbox2
  have hslot : ∀ t, ‖y.1 t‖ ≤ κ.slot / 2 := by
    intro t
    by_cases ht : B.Early j t
    · simp [y, FlagPresentation.pointAt, ht]
      exact div_nonneg κ.slot_pos.le (by norm_num)
    · simpa [y, FlagPresentation.pointAt, ht] using harg' t ht
  have hslotRoom : ∀ t, ‖y.1 t‖ < κ.slot := by
    intro t
    exact lt_of_le_of_lt (hslot t) (by linarith [κ.slot_pos])
  have hcorrections := smallPreChart_ratio_corrections_small κ y.1 (complexOrdinaryPart x) hslot
  have hnumSmall := hcorrections.1
  have hdenSmall := hcorrections.2
  have hnumSmallY : ‖∑ t, Q.numerator t y.2 * y.1 t‖ ≤ 1 / 4 := by
    rw [hy2]
    exact hnumSmall
  have hdenSmallY : ‖∑ t, Q.denominator t y.2 * y.1 t‖ ≤ 1 / 4 := by
    rw [hy2]
    exact hdenSmall
  have hnumNe : 1 + ∑ t, Q.numerator t (complexOrdinaryPart x) * y.1 t ≠ 0 := by
    intro hz
    have hsum : ∑ t, Q.numerator t (complexOrdinaryPart x) * y.1 t = -1 := by
      linear_combination hz
    rw [hsum, norm_neg, norm_one] at hnumSmall
    norm_num at hnumSmall
  have hdenNe : 1 + ∑ t, Q.denominator t (complexOrdinaryPart x) * y.1 t ≠ 0 := by
    intro hz
    have hsum : ∑ t, Q.denominator t (complexOrdinaryPart x) * y.1 t = -1 := by
      linear_combination hz
    rw [hsum, norm_neg, norm_one] at hdenSmall
    norm_num at hdenSmall
  have hunitNe : g.ratioUnit (fastExtension D) (complexOrdinaryPart x) ≠ 0 := by
    have h0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
    have h1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
    have hratio : (((g.leadingCoeff 0 / g.leadingCoeff 1 : ℝ) : ℂ) ≠ 0) := by
      exact_mod_cast (ne_of_gt (div_pos h0 h1))
    change (((g.leadingCoeff 0 / g.leadingCoeff 1 : ℝ) : ℂ) *
      Complex.exp ((fastExtension D).background (complexOrdinaryPart x) (g.leadingNode 0) -
        (fastExtension D).background (complexOrdinaryPart x) (g.leadingNode 1) -
        (fastExtension D).background (complexOrdinaryPart x) g.ratioNode) ≠ 0)
    exact mul_ne_zero hratio (Complex.exp_ne_zero _)
  have hnumUnitNe : g.ratioUnit (fastExtension D) (complexOrdinaryPart x) *
      (1 + ∑ t, Q.numerator t (complexOrdinaryPart x) * y.1 t) ≠ 0 :=
    mul_ne_zero hunitNe hnumNe
  have hunitFloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ := by
    have hlower := smallPreChart_ratioUnit_lower g κ (complexOrdinaryPart x) hx
    calc
      2048 * κ.cutoff < 4096 * κ.cutoff := by nlinarith [κ.cutoff_pos]
      _ ≤ ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ := hlower
  by_cases hjratio : j ≤ g.ratioNode.val
  · have hp := hPole hjratio
    obtain ⟨hreg, hsec, δ, hδ, hsep, hdet⟩ := hp
    have hstage : bandStage g.ratioNode j = false := by simp [bandStage]; omega
    rw [hstage]
    have hlate : ¬ B.Early j Q.inverseSlot := by
      intro hearly
      have hz : y.1 Q.inverseSlot = 0 := by simp [y, FlagPresentation.pointAt, hearly]
      exact hreg.1 (by simpa [y] using hz)
    have hyinv : y.1 Q.inverseSlot = B.argument Q.inverseSlot x := by
      simp [y, FlagPresentation.pointAt, hlate]
    have hyZ : y.1 Q.inverseSlot * flagScales (fastExtension D) x g.ratioNode = 1 := by
      rw [hyinv]
      exact smallPreChart_inverse_mul_scale g ν hν x
    have hyZnorm : ‖y.1 Q.inverseSlot‖ * ‖flagScales (fastExtension D) x g.ratioNode‖ = 1 := by
      rw [← norm_mul, hyZ, norm_one]
    have hscaleLow : (2 : ℝ) ^ (p - 2) ≤ ‖flagScales (fastExtension D) x g.ratioNode‖ := hbin.1
    have hscalePos : 0 < ‖flagScales (fastExtension D) x g.ratioNode‖ :=
      (zpow_pos (by norm_num) _).trans_le hscaleLow
    set c := Q.value y with hc
    have hcne : c ≠ 0 := hsec.1
    have hsmallInv : smallInverseRatio g (fastExtension D) y = c⁻¹ := by
      dsimp [c]
      change y.1 Q.inverseSlot *
          (1 + ∑ t, Q.denominator t y.2 * y.1 t) /
          (Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t)) =
        (Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
          (y.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t y.2 * y.1 t)))⁻¹
      field_simp [hreg.1, hreg.2, hnumUnitNe] <;> ring
    have hsmallNorm : ‖smallInverseRatio g (fastExtension D) y‖ ≤ smallPoleInverseRadius S ν := by
      rw [hsmallInv]
      exact hsec.2.1
    have hLam : 1 ≤ mixedNegativeSlopeConstant S := by
      have hleft : 0 ≤ ∑ j,
          if 0 < S.left.intercept j then max 0 (-(S.left.slope j : ℝ) / (S.left.intercept j : ℝ)) else 0 := by
        apply Finset.sum_nonneg
        intro j hj
        split_ifs <;> positivity
      have hright : 0 ≤ ∑ j,
          if 0 < S.right.intercept j then max 0 (-(S.right.slope j : ℝ) / (S.right.intercept j : ℝ)) else 0 := by
        apply Finset.sum_nonneg
        intro j hj
        split_ifs <;> positivity
      unfold mixedNegativeSlopeConstant
      linarith [hleft, hright]
    have hretainedLe : mixedRetainedRadius S ≤ 1 / 8 := by
      unfold mixedRetainedRadius
      apply (div_le_iff₀ (by positivity : 0 < 4 * (1 + mixedNegativeSlopeConstant S))).2
      nlinarith [hLam]
    have hσ : 0 ≤ (mixedSmallSlopeShift S ν : ℝ) := Nat.cast_nonneg _
    have hsmallRadiusLe : smallPoleInverseRadius S ν ≤ 1 / 64 := by
      unfold smallPoleInverseRadius
      apply (div_le_iff₀ (by positivity : 0 < 8 * (1 + (mixedSmallSlopeShift S ν : ℝ)))).2
      nlinarith [hretainedLe, hσ]
    have hsmallNormLe : ‖smallInverseRatio g (fastExtension D) y‖ ≤ 1 / 64 :=
      hsmallNorm.trans hsmallRadiusLe
    have hsectorRe : -‖smallInverseRatio g (fastExtension D) y‖ / 2 <
        (smallInverseRatio g (fastExtension D) y).re := by
      rw [hsmallInv]
      have hnormpos : 0 < ‖c⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hcne)
      linarith [hsec.2.2]
    have hunitLower := smallPreChart_ratioUnit_lower g κ y.2 hx
    have hnumLower : 3 / 4 ≤ ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-∑ t, Q.numerator t y.2 * y.1 t)
      rw [norm_one, norm_neg, sub_neg_eq_add] at h
      calc
        3 / 4 ≤ 1 - ‖∑ t, Q.numerator t y.2 * y.1 t‖ := by nlinarith [hnumSmallY]
        _ ≤ ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ := h
    have hdenUpper : ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ ≤ 5 / 4 := by
      calc
        ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ ≤
            ‖(1 : ℂ)‖ + ‖∑ t, Q.denominator t y.2 * y.1 t‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 4 := by
          rw [norm_one]
          exact add_le_add le_rfl hdenSmallY
        _ ≤ 5 / 4 := by norm_num
    have hdenNormPos : 0 < ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ :=
      norm_pos_iff.mpr hreg.2
    have hinvNormPos : 0 < ‖y.1 Q.inverseSlot‖ := norm_pos_iff.mpr hreg.1
    have hscaleProduct : (2 : ℝ) ^ (p - 2) * ‖y.1 Q.inverseSlot‖ ≤ 1 := by
      calc
        (2 : ℝ) ^ (p - 2) * ‖y.1 Q.inverseSlot‖ ≤
            ‖flagScales (fastExtension D) x g.ratioNode‖ * ‖y.1 Q.inverseSlot‖ :=
          mul_le_mul_of_nonneg_right hscaleLow (norm_nonneg _)
        _ = 1 := by rw [mul_comm, hyZnorm]
    have hcval : c = Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
        (y.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t y.2 * y.1 t)) := by rfl
    have hCross : (3 / 5) * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) *
        (‖y.1 Q.inverseSlot‖ * ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖) ≤
          ‖Q.unit y.2‖ * ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ := by
      have hcore : ((2 : ℝ) ^ (p - 2) * ‖y.1 Q.inverseSlot‖) *
          ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ ≤ 1 * (5 / 4) :=
        mul_le_mul hscaleProduct hdenUpper (norm_nonneg _) (by norm_num)
      have hfactor : 0 ≤ (3 / 5) * (4096 * κ.cutoff) :=
        mul_nonneg (by norm_num) (mul_nonneg (by norm_num) κ.cutoff_pos.le)
      calc
        (3 / 5) * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) *
            (‖y.1 Q.inverseSlot‖ * ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖) =
          ((3 / 5) * (4096 * κ.cutoff)) *
            (((2 : ℝ) ^ (p - 2) * ‖y.1 Q.inverseSlot‖) *
              ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖) := by ring
        _ ≤ ((3 / 5) * (4096 * κ.cutoff)) * (1 * (5 / 4)) :=
          mul_le_mul_of_nonneg_left hcore hfactor
        _ = (4096 * κ.cutoff) * (3 / 4) := by ring
        _ ≤ ‖Q.unit y.2‖ * ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ :=
          mul_le_mul hunitLower hnumLower (by norm_num) (norm_nonneg _)
    have hcLower : (3 / 5) * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) ≤ ‖c‖ := by
      rw [hcval, norm_div, norm_mul, norm_mul]
      exact (le_div_iff₀ (mul_pos hinvNormPos hdenNormPos)).2 hCross
    have hp2 : (2 : ℝ) ^ (p - 2) = (2 : ℝ) ^ p / 4 := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    have hcutScale : 512 * (κ.cutoff * (2 : ℝ) ^ p) ≤ ‖c‖ := by
      calc
        512 * (κ.cutoff * (2 : ℝ) ^ p) ≤
            (3 / 5) * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) := by
          rw [hp2]
          have hnonneg : 0 ≤ κ.cutoff * (2 : ℝ) ^ p := mul_nonneg κ.cutoff_pos.le (zpow_nonneg (by norm_num) _)
          nlinarith
        _ ≤ ‖c‖ := hcLower
    have hcNormPos : 0 < ‖c‖ := norm_pos_iff.mpr hcne
    have hcutInv : (κ.cutoff * (2 : ℝ) ^ p) / ‖c‖ ≤ 1 / 512 := by
      apply (div_le_iff₀ hcNormPos).2
      nlinarith [hcutScale]
    have hcutInv' : (κ.cutoff * (2 : ℝ) ^ p) * ‖smallInverseRatio g (fastExtension D) y‖ ≤ 1 / 512 := by
      simpa [hsmallInv, norm_inv, div_eq_mul_inv] using hcutInv
    have hcutoffBound : (fastCutoff κ.cutoff p : ℝ) ≤ κ.cutoff * (2 : ℝ) ^ p + 1 := by
      simp only [fastCutoff, Nat.cast_add, Nat.cast_one]
      have hu : 0 ≤ κ.cutoff * (2 : ℝ) ^ p :=
        mul_nonneg κ.cutoff_pos.le (zpow_nonneg (by norm_num) _)
      have hfloor : (⌊κ.cutoff * (2 : ℝ) ^ p⌋₊ : ℝ) ≤ κ.cutoff * (2 : ℝ) ^ p :=
        Nat.floor_le hu
      linarith
    have hcutSlope : 4 * (fastCutoff κ.cutoff p : ℝ) *
        ‖smallInverseRatio g (fastExtension D) y‖ < 1 / 2 := by
      calc
        4 * (fastCutoff κ.cutoff p : ℝ) * ‖smallInverseRatio g (fastExtension D) y‖ ≤
            4 * (κ.cutoff * (2 : ℝ) ^ p + 1) * ‖smallInverseRatio g (fastExtension D) y‖ := by
          gcongr
        _ = 4 * ((κ.cutoff * (2 : ℝ) ^ p) * ‖smallInverseRatio g (fastExtension D) y‖ +
            ‖smallInverseRatio g (fastExtension D) y‖) := by ring
        _ ≤ 4 * (1 / 512 + 1 / 64) := by nlinarith [hcutInv', hsmallNormLe]
        _ < 1 / 2 := by norm_num
    have hshiftSlope : 4 * (mixedSmallSlopeShift S ν : ℝ) *
        ‖smallInverseRatio g (fastExtension D) y‖ < 1 / 2 := by
      have hrad := hsmallNorm
      have hrat : (mixedSmallSlopeShift S ν : ℝ) /
          (1 + (mixedSmallSlopeShift S ν : ℝ)) ≤ 1 := by
        apply (div_le_one₀ (by positivity)).2
        linarith
      have hbound : 4 * (mixedSmallSlopeShift S ν : ℝ) *
          ‖smallInverseRatio g (fastExtension D) y‖ ≤ mixedRetainedRadius S / 2 := by
        calc
          _ ≤ 4 * (mixedSmallSlopeShift S ν : ℝ) * smallPoleInverseRadius S ν :=
            mul_le_mul_of_nonneg_left hrad (by positivity)
          _ = ((mixedSmallSlopeShift S ν : ℝ) /
              (1 + (mixedSmallSlopeShift S ν : ℝ))) * (mixedRetainedRadius S / 2) := by
            unfold smallPoleInverseRadius
            field_simp
            <;> ring
          _ ≤ 1 * (mixedRetainedRadius S / 2) :=
            mul_le_mul_of_nonneg_right hrat (div_nonneg (le_of_lt (by
              unfold mixedRetainedRadius
              positivity)) (by norm_num))
          _ = mixedRetainedRadius S / 2 := by ring
      calc
        _ ≤ mixedRetainedRadius S / 2 := hbound
        _ ≤ 1 / 16 := by
          calc
            mixedRetainedRadius S / 2 ≤ (1 / 8 : ℝ) / 2 :=
              div_le_div_of_nonneg_right hretainedLe (by norm_num)
            _ = 1 / 16 := by norm_num
        _ < 1 / 2 := by norm_num
    have hdenomOne : 1 ≤ (mixedRateDenominator S : ℝ) := by
      have hn : 1 ≤ mixedRateDenominator S := Nat.succ_le_of_lt I.costs.denominator_positive
      exact_mod_cast hn
    have hslope : 4 * ((fastCutoff κ.cutoff p : ℝ) +
        (mixedSmallSlopeShift S ν : ℝ)) * ‖smallInverseRatio g (fastExtension D) y‖ <
          (mixedRateDenominator S : ℝ) := by
      calc
        _ < 1 := by linarith [hcutSlope, hshiftSlope]
        _ ≤ (mixedRateDenominator S : ℝ) := hdenomOne
    have hadm : (smallPoleLattices S ν).Admissible c := ⟨δ, hδ, hsep⟩
    have hroom : y ∈ smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p := by
      refine ⟨hxo, hcoeff, hslotRoom, hnumUnitNe, hdenNe, ?_, hunitFloor⟩
      intro _
      exact ⟨hreg.1, by
        rw [hsmallInv]
        exact lt_of_le_of_lt hsec.2.1 (by
          unfold smallPoleInverseRadius
          have hRpos : 0 < mixedRetainedRadius S := by unfold mixedRetainedRadius; positivity
          have hden : 1 < 8 * (1 + (mixedSmallSlopeShift S ν : ℝ)) := by nlinarith [hσ]
          exact div_lt_self hRpos hden), hsectorRe, hslope, hadm⟩
    change complexOrdinaryPart x ∈ B.ordinaryDomain ∩ Metric.ball (complexify b) κ.radius ∧
      B.pointAt j x ∈ smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p ∩
        {q | q.2 ∈ Metric.ball (complexify b) κ.radius}
    exact ⟨⟨hxo, hxb⟩, ⟨hroom, hxb⟩⟩
  · have hstage : bandStage g.ratioNode j = true := by simp [bandStage]; omega
    rw [hstage]
    have hroom : y ∈ smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p := by
      exact ⟨hxo, hcoeff, hslotRoom, hnumUnitNe, hdenNe, by simp, hunitFloor⟩
    change complexOrdinaryPart x ∈ B.ordinaryDomain ∩ Metric.ball (complexify b) κ.radius ∧
      B.pointAt j x ∈ smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p ∩
        {q | q.2 ∈ Metric.ball (complexify b) κ.radius}
    exact ⟨⟨hxo, hxb⟩, ⟨hroom, hxb⟩⟩

end Hilbert16.MixedLayers
