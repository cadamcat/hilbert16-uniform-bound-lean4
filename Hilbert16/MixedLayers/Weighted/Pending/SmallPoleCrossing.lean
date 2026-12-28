import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.BandScalePhase
import Hilbert16.MixedLayers.Weighted.Pending.ErrorSmall
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.FastPointMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastUnitLipschitz
import Hilbert16.MixedLayers.Weighted.Pending.FastUnitLower
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleInverseLate
import Hilbert16.MixedLayers.Weighted.Pending.SmallRatioRegular
import Hilbert16.MixedLayers.Weighted.Pending.SmallRatioShape
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.MixedLayers.Weighted.PoleMargins
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
/-!
# The crossing of the bin node (small charts)
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem crossing_flagScaleVector_fixed (F : FlagSignature m k) (B : ComplexSpace m)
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

private theorem crossing_inverse_mul_scale {A : PrimitiveFlagMap (.mixed S C) D}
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
      crossing_flagScaleVector_fixed F (E.background (complexOrdinaryPart x)) (complexFreePart x)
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

private theorem crossing_value_at {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k))
    (hreg : (fastPoleRatio g (fastExtension D)).Regular
      ((smallBasePres g (fastChartData A) ν hν).pointAt (g.ratioNode.val + 1) x)) :
    (fastPoleRatio g (fastExtension D)).value
        ((smallBasePres g (fastChartData A) ν hν).pointAt (g.ratioNode.val + 1) x) =
      flagScales (fastExtension D) x g.ratioNode *
        (g.ratioUnit (fastExtension D) (complexOrdinaryPart x) *
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t (complexOrdinaryPart x) *
              ((smallBasePres g (fastChartData A) ν hν).pointAt (g.ratioNode.val + 1) x).1 t) /
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t (complexOrdinaryPart x) *
              ((smallBasePres g (fastChartData A) ν hν).pointAt (g.ratioNode.val + 1) x).1 t)) := by
  let P := smallBasePres g (fastChartData A) ν hν
  let Q := fastPoleRatio g (fastExtension D)
  let Z := flagScales (fastExtension D) x g.ratioNode
  let y := P.pointAt (g.ratioNode.val + 1) x
  have hnot : ¬ P.Early (g.ratioNode.val + 1) Q.inverseSlot := by
    unfold FlagPresentation.Early
    dsimp [P, Q]
    exact not_lt.mpr (Nat.succ_le_of_lt (smallPreChart_pole_inverse_late g ν hν))
  have hslot : y.1 Q.inverseSlot = P.argument Q.inverseSlot x := by
    simp [y, FlagPresentation.pointAt, hnot]
  have hmul : P.argument Q.inverseSlot x * Z = 1 := crossing_inverse_mul_scale g ν hν x
  have hZ : Z ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    norm_num at hmul
  have harg : P.argument Q.inverseSlot x = Z⁻¹ := by
    calc
      P.argument Q.inverseSlot x = P.argument Q.inverseSlot x * (Z * Z⁻¹) := by
        rw [mul_inv_cancel₀ hZ, mul_one]
      _ = (P.argument Q.inverseSlot x * Z) * Z⁻¹ := by rw [← mul_assoc]
      _ = Z⁻¹ := by rw [hmul]; simp
  have hden : 1 + ∑ t, Q.denominator t y.2 * y.1 t ≠ 0 := hreg.2
  have hy2 : y.2 = complexOrdinaryPart x := by simp [y, FlagPresentation.pointAt]
  change Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
      (y.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t y.2 * y.1 t)) =
    Z * (Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
      (1 + ∑ t, Q.denominator t y.2 * y.1 t))
  rw [hslot, harg, hy2]
  field_simp [hZ, hden]
  <;> ring

private theorem crossing_theta_small {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (y : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w : ComplexSpace n)
    (hy : ∀ t, ‖y t‖ ≤ κ.slot / 8) :
    ‖∑ t, (fastPoleRatio g (fastExtension D)).numerator t w * y t‖ ≤ 1 / 64 ∧
      ‖∑ t, (fastPoleRatio g (fastExtension D)).denominator t w * y t‖ ≤ 1 / 64 := by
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
  have hslotSum : κ.slot *
      (∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) ≤ 1 / 8 := by
    have := κ.slot_small
    nlinarith [κ.slot_pos]
  have hnum : ‖∑ t, Q.numerator t w * y t‖ ≤ 1 / 64 := by
    calc
      ‖∑ t, Q.numerator t w * y t‖ ≤ ∑ t, ‖Q.numerator t w * y t‖ := norm_sum_le _ _
      _ ≤ ∑ t, ‖Q.numerator t w‖ * (κ.slot / 8) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hy t) (norm_nonneg _)
      _ = (∑ t, ‖Q.numerator t w‖) * (κ.slot / 8) := by rw [Finset.sum_mul]
      _ = (∑ s : FastSlotIndex g, ‖fastThetaCoeff g 0 s.1‖) * (κ.slot / 8) := by rw [hnumCoeff]
      _ ≤ (∑ s : FastSlotIndex g,
          (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) * (κ.slot / 8) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg κ.slot_pos.le (by norm_num))
        exact Finset.sum_le_sum fun _ _ => le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ 1 / 64 := by nlinarith [hslotSum, κ.slot_pos]
  have hden : ‖∑ t, Q.denominator t w * y t‖ ≤ 1 / 64 := by
    calc
      ‖∑ t, Q.denominator t w * y t‖ ≤ ∑ t, ‖Q.denominator t w * y t‖ := norm_sum_le _ _
      _ ≤ ∑ t, ‖Q.denominator t w‖ * (κ.slot / 8) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hy t) (norm_nonneg _)
      _ = (∑ t, ‖Q.denominator t w‖) * (κ.slot / 8) := by rw [Finset.sum_mul]
      _ = (∑ s : FastSlotIndex g, ‖fastThetaCoeff g 1 s.1‖) * (κ.slot / 8) := by rw [hdenCoeff]
      _ ≤ (∑ s : FastSlotIndex g,
          (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) * (κ.slot / 8) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg κ.slot_pos.le (by norm_num))
        exact Finset.sum_le_sum fun _ _ => le_add_of_nonneg_left (norm_nonneg _)
      _ ≤ 1 / 64 := by nlinarith [hslotSum, κ.slot_pos]
  exact ⟨hnum, hden⟩

private theorem crossing_unit_lower {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (w : ComplexSpace n) (hw : w ∈ κ.box) :
    g.leadingCoeff 0 / g.leadingCoeff 1 * Real.exp (-3 * κ.backgroundBound) ≤
      ‖g.ratioUnit (fastExtension D) w‖ := by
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
  gcongr

private theorem crossing_arg_one_add {s : ℂ} (hs : ‖s‖ ≤ 1 / 64) :
    |Complex.arg (1 + s)| ≤ 1 / 63 := by
  have hre : (63 / 64 : ℝ) ≤ (1 + s).re := by
    have hlo : -‖s‖ ≤ s.re := neg_le_of_abs_le (Complex.abs_re_le_norm s)
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hpos : 0 < (1 + s).re := by linarith
  have harg : |Complex.arg (1 + s)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hpos)
  have hle := Real.le_tan (abs_nonneg _) harg
  have htan_abs : Real.tan |Complex.arg (1 + s)| = |Real.tan (Complex.arg (1 + s))| := by
    rcases le_total 0 (Complex.arg (1 + s)) with h0 | h0
    · have hargLe : Complex.arg (1 + s) ≤ Real.pi / 2 := le_trans (le_abs_self _) harg.le
      rw [abs_of_nonneg h0, abs_of_nonneg
        (Real.tan_nonneg_of_nonneg_of_le_pi_div_two h0 hargLe)]
    · have hnn : 0 ≤ -Complex.arg (1 + s) := neg_nonneg.mpr h0
      have hpi : -Complex.arg (1 + s) ≤ Real.pi / 2 := by
        rw [← abs_of_nonpos h0]
        exact harg.le
      have htan : 0 ≤ Real.tan (-Complex.arg (1 + s)) :=
        Real.tan_nonneg_of_nonneg_of_le_pi_div_two hnn hpi
      have hnonpos : Real.tan (Complex.arg (1 + s)) ≤ 0 := by
        rw [Real.tan_neg] at htan
        linarith
      rw [abs_of_nonpos h0, Real.tan_neg, abs_of_nonpos hnonpos]
  rw [htan_abs, Complex.tan_arg, abs_div, abs_of_pos hpos] at hle
  have him : |(1 + s).im| ≤ 1 / 64 := by
    calc |(1 + s).im| ≤ ‖s‖ := by
          rw [Complex.add_im, Complex.one_im, zero_add]
          exact Complex.abs_im_le_norm s
      _ ≤ 1 / 64 := hs
  have hdiv : |(1 + s).im| / (1 + s).re ≤ (1 / 64) / (63 / 64) := by
    calc |(1 + s).im| / (1 + s).re ≤ (1 / 64) / (1 + s).re := by gcongr
      _ ≤ (1 / 64) / (63 / 64) := by gcongr
  have h63 : (1 / 64) / (63 / 64) = (1 / 63 : ℝ) := by norm_num
  linarith

private theorem crossing_abs_arg_exp_le_abs_im (w : ℂ) : |Complex.arg (Complex.exp w)| ≤ |w.im| := by
  have h : Complex.exp w = ((Real.exp w.re : ℝ) : ℂ) *
      (Complex.cos (w.im : ℂ) + Complex.sin (w.im : ℂ) * Complex.I) := by
    rw [Complex.exp_eq_exp_re_mul_sin_add_cos, Complex.ofReal_exp]
  rw [h, Complex.arg_real_mul _ (Real.exp_pos _)]
  by_cases hθ : w.im ∈ Set.Ioc (-Real.pi) Real.pi
  · exact le_of_eq (by rw [Complex.arg_cos_add_sin_mul_I hθ])
  · have hpi : Real.pi ≤ |w.im| := by
      by_cases hlo : -Real.pi < w.im
      · have hhi : Real.pi < w.im := by
          by_contra hc
          exact hθ ⟨hlo, not_lt.1 hc⟩
        exact hhi.le.trans (le_abs_self _)
      · exact le_abs.2 (Or.inr (by linarith [not_lt.1 hlo]))
    exact (Complex.abs_arg_le_pi _).trans hpi

private theorem crossing_unit_arg {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (M : ℝ) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ (W : PacketRequest m n k b) (pw : ℕ) (εm : VanishingModulus)
        (T : PacketTest F n b W),
        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
        ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign g.ratioNode).domain →
          H.Ready T.path z.re →
          |Complex.arg (g.ratioUnit (fastExtension D) (complexOrdinaryPart (T.input z)))| ≤
            (1 : ℝ) / 64 := by
  have hother : otherMixedClock (0 : Fin 2) = 1 := by simp [otherMixedClock]
  have hp0 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hp1 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  set p : ℝ := g.leadingCoeff 0 / g.leadingCoeff 1
  have hpq : 0 < p := div_pos hp1 hp0
  set ε : ℝ := 1 / (64 * max M 1)
  have hε : 0 < ε := by
    have hmax : (0 : ℝ) < max M 1 := lt_max_of_lt_right zero_lt_one
    exact div_pos one_pos (mul_pos (by norm_num) hmax)
  set R : ℝ := max (3 * M / ε) (Real.pi / ε)
  refine ⟨⟨[(RateExpression.logarithm g.ratioNode, max 1 (M * R))]⟩, ?_, ?_⟩
  · intro e he
    simp at he
    subst he
    exact Or.inl ⟨g.ratioNode, rfl⟩
  · intro W pw εm T hT sign z hz hready
    obtain ⟨h1, -, -, -, -, h6, -, h8, -, -, -, -, -⟩ := hT
    have hstart : (T.geometry.room sign g.ratioNode).start < z.re := hz.1
    have hMpos : 0 < M := lt_of_lt_of_le T.geometry.constant_positive h8
    have hR0 : 0 ≤ R := le_trans (div_nonneg Real.pi_nonneg hε.le) (le_max_right _ _)
    have hR1 : 3 * M ≤ R * ε := (div_le_iff₀ hε).1 (le_max_left _ _)
    have hR2 : Real.pi ≤ R * ε := (div_le_iff₀ hε).1 (le_max_right _ _)
    have hlog : M * R ≤ T.path.referenceLog g.ratioNode z.re :=
      le_trans (le_max_right _ _)
        (hready (RateExpression.logarithm g.ratioNode, max 1 (M * R)) (by simp))
    have hrate : R ≤ T.path.rate g.ratioNode z.re := by
      refine le_trans ?_ (T.geometry.real_rate_bounds sign g.ratioNode g.ratioNode z.re hstart).1
      rw [le_div_iff₀ T.geometry.constant_positive]
      nlinarith [mul_le_mul_of_nonneg_left h8 hR0]
    have hx : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
      funext i
      simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]
    have hunit : g.ratioUnit (fastExtension D) (complexOrdinaryPart (T.input z)) =
        (p : ℂ) * Complex.exp ((fastExtension D).background (T.ordinary.value z) (g.leadingNode 0) -
          (fastExtension D).background (T.ordinary.value z) (g.leadingNode 1) -
          (fastExtension D).background (T.ordinary.value z) g.ratioNode) := by
      rw [hx]
      simp only [MixedUnbalancedGeometry.ratioUnit, hother, p]
    have hBnd : ∀ l, ‖(fastExtension D).background (T.ordinary.value z) l‖ ≤ κ.backgroundBound :=
      fun l => κ.box_background _ (h1 sign g.ratioNode z hz) l
    set w : ℂ := (fastExtension D).background (T.ordinary.value z) (g.leadingNode 0) -
      (fastExtension D).background (T.ordinary.value z) (g.leadingNode 1) -
      (fastExtension D).background (T.ordinary.value z) g.ratioNode
    rw [hunit]
    rw [Complex.arg_real_mul _ hpq]
    have hwidth : |z.im| * T.path.rate g.ratioNode z.re ≤ M := by
      have hrt := T.geometry.rates_positive sign g.ratioNode z.re hstart
      have haw := T.geometry.angular_width sign g.ratioNode z hz
      exact le_trans ((le_div_iff₀ hrt).1 haw) h8
    suffices |Complex.arg (Complex.exp w)| ≤ ε * |z.im| * T.path.rate g.ratioNode z.re by
      calc |Complex.arg (Complex.exp w)| ≤ ε * |z.im| * T.path.rate g.ratioNode z.re := this
        _ = ε * (|z.im| * T.path.rate g.ratioNode z.re) := by ring
        _ ≤ ε * M := mul_le_mul_of_nonneg_left hwidth hε.le
        _ ≤ ε * max M 1 := mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le
        _ = 1 / 64 := by
            have hmax : max M 1 ≠ 0 := (lt_max_of_lt_right (zero_lt_one : (0 : ℝ) < 1)).ne'
            dsimp only [ε]
            field_simp [hmax]
    by_cases hzim : |z.im| ≤ 1
    · have hdr : ∀ l, ‖(fastExtension D).background (T.ordinary.value z) l -
          (T.path.referenceBackground z.re l : ℂ)‖ ≤ M * |z.im| :=
        fun l => h6 sign g.ratioNode z hz hzim l
      have hImB : ∀ l, |((fastExtension D).background (T.ordinary.value z) l).im| ≤ M * |z.im| := by
        intro l
        simpa using (Complex.abs_im_le_norm _).trans (hdr l)
      have hwim : |w.im| ≤ 3 * M * |z.im| := by
        have a1 := abs_le.1 (hImB (g.leadingNode 0))
        have a0 := abs_le.1 (hImB (g.leadingNode 1))
        have ar := abs_le.1 (hImB g.ratioNode)
        rw [Complex.sub_im, Complex.sub_im, abs_le]
        constructor <;> linarith [a1.1, a1.2, a0.1, a0.2, ar.1, ar.2]
      calc |Complex.arg (Complex.exp w)| ≤ |w.im| := crossing_abs_arg_exp_le_abs_im w
        _ ≤ 3 * M * |z.im| := hwim
        _ ≤ R * ε * |z.im| := mul_le_mul_of_nonneg_right hR1 (abs_nonneg _)
        _ = ε * |z.im| * R := by ring
        _ ≤ ε * |z.im| * T.path.rate g.ratioNode z.re :=
            mul_le_mul_of_nonneg_left hrate (mul_nonneg hε.le (abs_nonneg _))
    · have h1z : 1 ≤ |z.im| := le_of_lt (not_le.1 hzim)
      have hεr : 0 ≤ ε * T.path.rate g.ratioNode z.re :=
        mul_nonneg hε.le (hR0.trans hrate)
      calc |Complex.arg (Complex.exp w)| ≤ Real.pi := Complex.abs_arg_le_pi _
        _ ≤ R * ε := hR2
        _ = ε * R := mul_comm _ _
        _ ≤ ε * T.path.rate g.ratioNode z.re := mul_le_mul_of_nonneg_left hrate hε.le
        _ ≤ ε * T.path.rate g.ratioNode z.re * |z.im| := le_mul_of_one_le_right hεr h1z
        _ = ε * |z.im| * T.path.rate g.ratioNode z.re := by ring

private theorem crossing_arg_mul_div {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hs : Complex.arg a + Complex.arg b - Complex.arg c ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg (a * b / c) = Complex.arg a + Complex.arg b - Complex.arg c := by
  set s : ℝ := Complex.arg a + Complex.arg b - Complex.arg c
  have hmem : s ∈ Set.Ioc (-Real.pi) Real.pi := hs
  have hangle : (Complex.arg (a * b / c) : Real.Angle) = (s : Real.Angle) := by
    rw [Complex.arg_div_coe_angle (mul_ne_zero ha hb) hc, Complex.arg_mul_coe_angle ha hb]
    simp [s, Real.Angle.coe_add, Real.Angle.coe_sub]
  have hto_s : (s : Real.Angle).toReal = s :=
    Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.2 hmem
  have hto_arg : ((Complex.arg (a * b / c) : Real.Angle)).toReal = Complex.arg (a * b / c) :=
    Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.2 (Complex.arg_mem_Ioc _)
  have hto : ((Complex.arg (a * b / c) : Real.Angle)).toReal = (s : Real.Angle).toReal :=
    congrArg Real.Angle.toReal hangle
  rw [hto_arg, hto_s] at hto
  exact hto

private theorem crossing_phase_propagates {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc (min a b) (max a b)))
    (hcos : ∀ x ∈ Set.Icc (min a b) (max a b), 0 < Real.cos (f x))
    (ha : f a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    f b ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  by_cases hab : a ≤ b
  · have hf' : ContinuousOn f (Set.Icc a b) := by
      simpa [min_eq_left hab, max_eq_right hab] using hf
    have hcos' : ∀ x ∈ Set.Icc a b, 0 < Real.cos (f x) := by
      intro x hx
      exact hcos x (by simpa [min_eq_left hab, max_eq_right hab] using hx)
    constructor
    · by_contra h
      have hb : f b ≤ -(Real.pi / 2) := le_of_not_gt h
      have hc : -(Real.pi / 2) ∈ Set.Icc (f b) (f a) := ⟨hb, ha.1.le⟩
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab hf' hc
      have hcx := hcos' x hx
      rw [hfx, Real.cos_neg, Real.cos_pi_div_two] at hcx
      exact lt_irrefl _ hcx
    · by_contra h
      have hb : Real.pi / 2 ≤ f b := le_of_not_gt h
      have hc : Real.pi / 2 ∈ Set.Icc (f a) (f b) := ⟨ha.2.le, hb⟩
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hf' hc
      have hcx := hcos' x hx
      rw [hfx, Real.cos_pi_div_two] at hcx
      exact lt_irrefl _ hcx
  · have hba : b ≤ a := le_of_not_ge hab
    have hf' : ContinuousOn f (Set.Icc b a) := by
      simpa [min_eq_right hba, max_eq_left hba] using hf
    have hcos' : ∀ x ∈ Set.Icc b a, 0 < Real.cos (f x) := by
      intro x hx
      exact hcos x (by simpa [min_eq_right hba, max_eq_left hba] using hx)
    constructor
    · by_contra h
      have hb : f b ≤ -(Real.pi / 2) := le_of_not_gt h
      have hc : -(Real.pi / 2) ∈ Set.Icc (f b) (f a) := ⟨hb, ha.1.le⟩
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hba hf' hc
      have hcx := hcos' x hx
      rw [hfx, Real.cos_neg, Real.cos_pi_div_two] at hcx
      exact lt_irrefl _ hcx
    · by_contra h
      have hb : Real.pi / 2 ≤ f b := le_of_not_gt h
      have hc : Real.pi / 2 ∈ Set.Icc (f a) (f b) := ⟨ha.2.le, hb⟩
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hba hf' hc
      have hcx := hcos' x hx
      rw [hfx, Real.cos_pi_div_two] at hcx
      exact lt_irrefl _ hcx

private theorem crossing_slope_bounds {f f' : ℝ → ℝ} {a b lo hi : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hlo : ∀ x ∈ Set.Ioo a b, lo ≤ f' x) (hhi : ∀ x ∈ Set.Ioo a b, f' x ≤ hi) :
    lo * (b - a) ≤ f b - f a ∧ f b - f a ≤ hi * (b - a) := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h
    simp [sub_self, mul_zero]
  · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope f f' h hcont hd
    have hba : b - a ≠ 0 := sub_ne_zero.mpr h.ne'
    have hdiff : f b - f a = f' c * (b - a) := by
      rw [hceq]
      exact (div_mul_cancel₀ (f b - f a) hba).symm
    have hlo' := hlo c hc
    have hhi' := hhi c hc
    constructor <;> nlinarith [hdiff, hlo', hhi']

private theorem crossing_retainedRadius_bounds (S : MixedSpec) :
    0 < mixedRetainedRadius S ∧ mixedRetainedRadius S ≤ 1 / 4 := by
  have hneg : 0 ≤ mixedNegativeSlopeConstant S := by
    unfold mixedNegativeSlopeConstant
    positivity
  unfold mixedRetainedRadius
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

private theorem crossing_poleInverseRadius_bounds (S : MixedSpec) (ν : ℝ) :
    0 < smallPoleInverseRadius S ν ∧
      8 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * smallPoleInverseRadius S ν =
        mixedRetainedRadius S := by
  obtain ⟨hR0, _⟩ := crossing_retainedRadius_bounds S
  unfold smallPoleInverseRadius
  refine ⟨by positivity, ?_⟩
  field_simp

private theorem crossing_inverseRatio_eq_inv {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    smallInverseRatio g (fastExtension D) y =
      ((fastPoleRatio g (fastExtension D)).value y)⁻¹ := by
  simp only [smallInverseRatio, RationalPoleRatio.value, fastPoleRatio, inv_div]

private theorem crossing_sector_inv {c : ℂ} {θ : ℝ} (hc : c ≠ 0) (h : -(θ * ‖c‖) ≤ c.re) :
    -(θ * ‖c⁻¹‖) ≤ (c⁻¹).re := by
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [Complex.inv_re, norm_inv, Complex.normSq_eq_norm_sq]
  rw [div_eq_mul_inv, show -(θ * ‖c‖⁻¹) = -(θ * ‖c‖) * (‖c‖ ^ 2)⁻¹ by field_simp]
  exact mul_le_mul_of_nonneg_right h (by positivity)

private theorem crossing_fringe_cos {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (G.room sign j).fringe)
    (herr : G.error.value z.re ≤ 1 / 4) :
    ((G.determination sign j).logarithm j z).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      Real.cos ((G.determination sign j).logarithm j z).im ≤
        2 * G.epsilon j / P.rate j z.re := by
  have hs2 : lateralSign sign * lateralSign sign = 1 := by
    cases sign <;> simp [lateralSign]
  have hcosSign : ∀ x : ℝ, Real.cos (lateralSign sign * x) = Real.cos x := by
    intro x
    cases sign <;> simp [lateralSign]
  have hstart : (G.room sign j).start < z.re := hz.1.1
  have hsz_low : (G.room sign j).lower z.re < signedHeight sign z := hz.1.2.1
  have hsz_up : signedHeight sign z < (G.room sign j).upper z.re := hz.1.2.2
  have hord := (G.room sign j).ordered z.re hstart
  have hcol := (G.room sign j).collar_positive z.re hstart
  have hside := (G.room sign j).side_positive z.re hstart
  have hgood_low : (G.room sign j).lower z.re < (G.room sign j).good z.re := by
    linarith [hord.1, hcol]
  have hgood_up : (G.room sign j).good z.re < (G.room sign j).upper z.re := by
    linarith [hord.2.1, hord.2.2, hcol, hside]
  have hΛ : 0 < P.rate j z.re := G.rates_positive sign j z.re hstart
  have hε : 0 < G.epsilon j := G.epsilon_positive j
  have hgeq := G.good_equation sign j z.re hstart
  have hquarter := G.collar_width_quarter sign j z.re hstart
  obtain ⟨phase, hphase⟩ : ∃ phase : ℝ → ℝ, ∀ τ : ℝ,
      phase τ = lateralSign sign *
        ((G.determination sign j).logarithm j (atHeight sign z.re τ)).im :=
    ⟨fun τ => lateralSign sign *
        ((G.determination sign j).logarithm j (atHeight sign z.re τ)).im, fun τ => rfl⟩
  have hphaseFun : phase = fun τ : ℝ =>
      lateralSign sign * ((G.determination sign j).logarithm j (atHeight sign z.re τ)).im :=
    funext hphase
  have hre : ∀ τ : ℝ, (atHeight sign z.re τ).re = z.re := fun τ => by simp [atHeight]
  have himτ : ∀ τ : ℝ, (atHeight sign z.re τ).im = lateralSign sign * τ :=
    fun τ => by simp [atHeight]
  have hsig : ∀ τ : ℝ, signedHeight sign (atHeight sign z.re τ) = τ := by
    intro τ
    unfold signedHeight
    rw [himτ, ← mul_assoc, hs2, one_mul]
  have hatz : atHeight sign z.re (signedHeight sign z) = z := by
    apply Complex.ext
    · rw [hre]
    · rw [himτ]
      unfold signedHeight
      rw [← mul_assoc, hs2, one_mul]
  have hline : ∀ τ : ℝ, (G.room sign j).lower z.re < τ → τ < (G.room sign j).upper z.re →
      atHeight sign z.re τ ∈ (G.room sign j).domain := by
    intro τ hl1 hl2
    refine ⟨?_, ?_, ?_⟩
    · rw [hre]; exact hstart
    · rw [hre, hsig]; exact hl1
    · rw [hre, hsig]; exact hl2
  have hbd : ∀ τ : ℝ, (G.room sign j).lower z.re < τ → τ < (G.room sign j).upper z.re →
      3 / 4 * P.rate j z.re ≤
        fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
          (atHeight sign z.re τ) Complex.I ∧
      fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
          (atHeight sign z.re τ) Complex.I ≤ 5 / 4 * P.rate j z.re := by
    intro τ hl1 hl2
    have h := G.angular_speed sign j j (atHeight sign z.re τ) (le_refl j) (hline τ hl1 hl2)
    rw [hre] at h
    have herr' : G.error.value z.re * P.rate j z.re ≤ 1 / 4 * P.rate j z.re :=
      mul_le_mul_of_nonneg_right herr hΛ.le
    have habs := abs_le.mp h
    constructor <;> linarith [habs.1, habs.2]
  have hderiv : ∀ τ : ℝ, (G.room sign j).lower z.re < τ → τ < (G.room sign j).upper z.re →
      HasDerivAt phase (fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign z.re τ) Complex.I) τ := by
    intro τ hl1 hl2
    have hDmem : atHeight sign z.re τ ∈ (G.determination sign j).domain :=
      G.domain_inside sign j (hline τ hl1 hl2)
    have hdiffΦ : DifferentiableAt ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign z.re τ) := by
      have hL := ((G.determination sign j).logarithm_smooth j).contDiffAt
        ((G.determination sign j).domain_open.mem_nhds hDmem)
      have hLd := hL.differentiableAt (by simp)
      exact DifferentiableAt.comp (atHeight sign z.re τ) Complex.imCLM.differentiableAt hLd
    have hw : HasDerivAt (fun τ' : ℝ => atHeight sign z.re τ')
        (Complex.I * (lateralSign sign : ℂ)) τ := by
      have h0 : HasDerivAt (fun τ' : ℝ => lateralSign sign * τ') (lateralSign sign) τ := by
        simpa using (hasDerivAt_id τ).const_mul (lateralSign sign)
      have h0c := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ h0
      have h1c := (h0c.const_mul Complex.I).const_add (z.re : ℂ)
      simpa [atHeight, Complex.ofRealCLM_apply] using h1c
    have hc1 := hdiffΦ.hasFDerivAt.comp_hasDerivAt τ hw
    have hc2 : fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign z.re τ) (Complex.I * (lateralSign sign : ℂ)) =
        lateralSign sign * fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
          (atHeight sign z.re τ) Complex.I := by
      rw [show Complex.I * (lateralSign sign : ℂ) = lateralSign sign • Complex.I by
        rw [Complex.real_smul, mul_comm], map_smul, smul_eq_mul]
    have hc3 := hc1.const_mul (lateralSign sign)
    rw [hc2, ← mul_assoc, hs2, one_mul] at hc3
    rw [hphaseFun]
    exact hc3
  have hslope : ∀ a b : ℝ, (G.room sign j).lower z.re < a → a ≤ b →
      b < (G.room sign j).upper z.re →
      3 / 4 * P.rate j z.re * (b - a) ≤ phase b - phase a ∧
        phase b - phase a ≤ 5 / 4 * P.rate j z.re * (b - a) := by
    intro a b ha hab hb
    exact crossing_slope_bounds hab
      (fun x hx => (hderiv x (lt_of_lt_of_le ha hx.1) (lt_of_le_of_lt hx.2 hb)).continuousAt.continuousWithinAt)
      (fun x hx => hderiv x (lt_trans ha hx.1) (lt_trans hx.2 hb))
      (fun x hx => (hbd x (lt_trans ha hx.1) (lt_trans hx.2 hb)).1)
      (fun x hx => (hbd x (lt_trans ha hx.1) (lt_trans hx.2 hb)).2)
  set amin : ℝ := min ((G.room sign j).good z.re) (signedHeight sign z)
  set amax : ℝ := max ((G.room sign j).good z.re) (signedHeight sign z)
  have hAmin : (G.room sign j).lower z.re < amin := lt_min hgood_low hsz_low
  have hAmax : amax < (G.room sign j).upper z.re := max_lt hgood_up hsz_up
  have himFun : ContinuousOn (fun τ : ℝ =>
      ((G.determination sign j).logarithm j (atHeight sign z.re τ)).im) (Set.Icc amin amax) := by
    have hat : Continuous fun τ : ℝ => atHeight sign z.re τ := by
      unfold atHeight
      exact continuous_const.add (continuous_const.mul
        (continuous_const.mul Complex.continuous_ofReal))
    have hmap : Set.MapsTo (fun τ : ℝ => atHeight sign z.re τ) (Set.Icc amin amax)
        (G.determination sign j).domain := by
      intro τ hτ
      exact G.domain_inside sign j
        (hline τ (lt_of_lt_of_le hAmin hτ.1) (lt_of_le_of_lt hτ.2 hAmax))
    exact Complex.continuous_im.comp_continuousOn
      ((((G.determination sign j).logarithm_smooth j).continuousOn).comp hat.continuousOn hmap)
  have hcosPos : ∀ τ ∈ Set.Icc amin amax,
      0 < Real.cos (((G.determination sign j).logarithm j (atHeight sign z.re τ)).im) := by
    intro τ hτ
    have hmem := hline τ (lt_of_lt_of_le hAmin hτ.1) (lt_of_le_of_lt hτ.2 hAmax)
    have hret := G.retained_buffer sign j j (atHeight sign z.re τ) (le_refl j) hmem
    have hstartτ : (G.room sign j).start < (atHeight sign z.re τ).re := by
      rw [hre]; exact hstart
    have href := G.reference_positive sign j j (atHeight sign z.re τ).re hstartτ
    have hden : 0 < (1 + P.referenceLog j (atHeight sign z.re τ).re) ^ G.bufferPower := by
      apply pow_pos
      linarith
    have hnum : 0 < P.scale j (atHeight sign z.re τ).re := by
      change 0 < Real.exp (P.referenceLog j (atHeight sign z.re τ).re)
      exact Real.exp_pos _
    have hreS : 0 < ((G.determination sign j).scale j (atHeight sign z.re τ)).re :=
      (div_pos hnum hden).trans_le hret
    rw [BandDetermination.scale, Complex.exp_re] at hreS
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hreS
  have hgoodIm : ((G.determination sign j).logarithm j
      (atHeight sign z.re ((G.room sign j).good z.re))).im ∈
        Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have hph := G.good_phase sign j z.re hstart
    set θg : ℝ := ((G.determination sign j).logarithm j
      (atHeight sign z.re ((G.room sign j).good z.re))).im
    have hs1 : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
    have hposθ : 0 < lateralSign sign * θg := by simpa [θg] using hph.1
    have hltθ : lateralSign sign * θg < Real.pi / 2 := by simpa [θg] using hph.2
    have habsθ : |θg| < Real.pi / 2 := by
      rw [← abs_of_pos hposθ] at hltθ
      rwa [abs_mul, hs1, one_mul] at hltθ
    simpa [θg] using abs_lt.mp habsθ
  have himInt := crossing_phase_propagates himFun hcosPos hgoodIm
  rw [hatz] at himInt
  have hcos_g : Real.cos (phase ((G.room sign j).good z.re)) = G.epsilon j / P.rate j z.re := by
    rw [hphase, hcosSign]
    exact hgeq
  have hg0 : 0 ≤ phase ((G.room sign j).good z.re) := by
    rw [hphase]
    exact (G.good_phase sign j z.re hstart).1.le
  have hphasez : phase (signedHeight sign z) =
      lateralSign sign * ((G.determination sign j).logarithm j z).im := by
    rw [hphase, hatz]
  have hcos_z : Real.cos ((G.determination sign j).logarithm j z).im =
      Real.cos (phase (signedHeight sign z)) := by
    rw [hphasez, hcosSign]
  have hphase_lt : phase (signedHeight sign z) < Real.pi / 2 := by
    rw [hphasez]
    cases sign <;> simp [lateralSign] at himInt ⊢ <;> linarith [himInt.1, himInt.2]
  have htwo : 2 * G.epsilon j / P.rate j z.re = 2 * (G.epsilon j / P.rate j z.re) := by ring
  refine ⟨himInt, ?_⟩
  rw [hcos_z, htwo]
  rcases le_total ((G.room sign j).good z.re) (signedHeight sign z) with hle | hle
  · have hsl := hslope _ _ hgood_low hle hsz_up
    have hmono : phase ((G.room sign j).good z.re) ≤ phase (signedHeight sign z) := by
      have hnn := mul_nonneg (by linarith : 0 ≤ 3 / 4 * P.rate j z.re) (sub_nonneg.mpr hle)
      linarith [hsl.1]
    have hcm := Real.cos_le_cos_of_nonneg_of_le_pi hg0
      (le_trans hphase_lt.le (by linarith [Real.pi_pos])) hmono
    calc Real.cos (phase (signedHeight sign z))
        ≤ Real.cos (phase ((G.room sign j).good z.re)) := hcm
      _ = G.epsilon j / P.rate j z.re := hcos_g
      _ ≤ 2 * (G.epsilon j / P.rate j z.re) := by
          have hnn : 0 ≤ G.epsilon j / P.rate j z.re := (div_pos hε hΛ).le
          linarith
  · have hsl := hslope _ _ hsz_low hle hgood_up
    have hlow0 : 0 ≤ phase ((G.room sign j).good z.re) - phase (signedHeight sign z) := by
      have hnn := mul_nonneg (by linarith : 0 ≤ 3 / 4 * P.rate j z.re) (sub_nonneg.mpr hle)
      linarith [hsl.1]
    have hgap : (G.room sign j).good z.re - signedHeight sign z <
        G.epsilon j / (4 * (P.rate j z.re) ^ 2) := by
      have hcol : (G.room sign j).good z.re - signedHeight sign z <
          (G.room sign j).collarWidth z.re := by linarith [hz.2.1]
      exact lt_of_lt_of_le hcol hquarter
    have hup : phase ((G.room sign j).good z.re) - phase (signedHeight sign z) <
        5 / 4 * P.rate j z.re * (G.epsilon j / (4 * (P.rate j z.re) ^ 2)) := by
      exact lt_of_le_of_lt hsl.2 (mul_lt_mul_of_pos_left hgap (by linarith))
    have hkey : 5 / 4 * P.rate j z.re * (G.epsilon j / (4 * (P.rate j z.re) ^ 2)) =
        5 / 16 * (G.epsilon j / P.rate j z.re) := by
      field_simp
      ring
    have hlip := Real.abs_cos_sub_cos_le (phase (signedHeight sign z))
      (phase ((G.room sign j).good z.re))
    have habs : |phase (signedHeight sign z) - phase ((G.room sign j).good z.re)| =
        phase ((G.room sign j).good z.re) - phase (signedHeight sign z) := by
      rw [abs_sub_comm, abs_of_nonneg hlow0]
    have hcosle : Real.cos (phase (signedHeight sign z)) ≤
        Real.cos (phase ((G.room sign j).good z.re)) +
          (phase ((G.room sign j).good z.re) - phase (signedHeight sign z)) := by
      rw [← habs]
      have := (abs_le.mp hlip).2
      linarith
    have hbound : Real.cos (phase ((G.room sign j).good z.re)) +
        (phase ((G.room sign j).good z.re) - phase (signedHeight sign z)) <
        G.epsilon j / P.rate j z.re + 5 / 16 * (G.epsilon j / P.rate j z.re) := by
      linarith [hcos_g, hkey, hup]
    have hsum : G.epsilon j / P.rate j z.re + 5 / 16 * (G.epsilon j / P.rate j z.re) ≤
        2 * (G.epsilon j / P.rate j z.re) := by
      linarith
    linarith [hcosle, hbound, hsum]

private lemma crossing_sin_ge_one_sub_cos {θ : ℝ}
    (hpos : 0 < Real.cos θ) (hle : Real.cos θ ≤ 1 / 32) :
    1 - Real.cos θ ≤ |Real.sin θ| := by
  set c := Real.cos θ
  set s := Real.sin θ
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr (hle.trans (by norm_num))
  have hpyth : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hs : s ^ 2 = 1 - c ^ 2 := eq_sub_of_add_eq hpyth
  have hdiff : s ^ 2 - (1 - c) ^ 2 = 2 * c * (1 - c) := by
    rw [hs]
    ring
  have hnn : 0 ≤ s ^ 2 - (1 - c) ^ 2 := by
    rw [hdiff]
    exact mul_nonneg (mul_nonneg (by norm_num) hpos.le) h1c
  have hsq : (1 - c) ^ 2 ≤ s ^ 2 := sub_nonneg.mp hnn
  have habs : |1 - c| ≤ |s| := (sq_le_sq).mp hsq
  simpa [abs_of_nonneg h1c, c, s] using habs

private lemma crossing_main_factor (c t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    4 * (c * t) ≤ (1 / 4) * ((3 / 5) * (4096 * c) * (t / 4)) := by
  nlinarith

private lemma crossing_half_lt_sixteenth (a : ℝ) (ha : 0 < a) : -a / 2 < -a / 16 := by
  nlinarith

private lemma crossing_quarter_le_sixteenth (a : ℝ) (ha : 0 ≤ a) : -a / 4 ≤ -a / 16 := by
  nlinarith

private lemma crossing_shift_radius (ρ σ : ℝ) (hσ : (0 : ℝ) ≤ σ) :
    4 * (1 + σ) * (ρ / (8 * (1 + σ))) = ρ / 2 := by
  have hs : (1 + σ) ≠ 0 := (add_pos_of_pos_of_nonneg one_pos hσ).ne'
  field_simp [hs]
  ring

private lemma crossing_sixteenth_div (a : ℝ) : -a / 16 = -((1 / 16) * a) := by
  ring

private lemma crossing_half_le_double (a : ℝ) (ha : 0 ≤ a) : a / 2 ≤ 2 * a := by
  nlinarith

private lemma crossing_three_quarter (a : ℝ) : 3 * a / 4 = (3 / 4) * a := by
  ring

/-- Stage-false membership in `smallPresRoom`, assembled from the separate conjuncts.
Source: `08-mixed.tex:120–126,529–570,646–651,664–675,1138–1183`. -/
private theorem crossing_presRoom_false
    {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S)
    (ε r ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hord : y.2 ∈ (fastChartData A).ordinaryDomain)
    (hcoef : fastCoefficientPoint (fastChartData A) y.2 ∈ smallCoefficientRoom G)
    (hslots : ∀ t, ‖y.1 t‖ < r)
    (Q : RationalPoleRatio (Fintype.card (FastSlotIndex g)) n)
    (hQ : Q = fastPoleRatio g (fastExtension D))
    (θn θd U N : ℂ)
    (hθn : θn = ∑ t, Q.numerator t y.2 * y.1 t)
    (hθd : θd = ∑ t, Q.denominator t y.2 * y.1 t)
    (hU : U = g.ratioUnit (fastExtension D) y.2)
    (hN : N = 1 + θn)
    (hnum : U * N ≠ 0)
    (hden : 1 + θd ≠ 0)
    (hinv : y.1 Q.inverseSlot ≠ 0)
    (h : ℂ)
    (hh : smallInverseRatio g (fastExtension D) y = h)
    (hnorm : ‖h‖ < mixedRetainedRadius S)
    (hhalf : -‖h‖ / 2 < h.re)
    (hbudget : 4 * ((fastCutoff ε p : ℝ) + (mixedSmallSlopeShift S ν : ℝ)) * ‖h‖ <
        (mixedRateDenominator S : ℝ))
    (hadm : (smallPoleLattices S ν).Admissible (Q.value y))
    (hunit : 2048 * ε < ‖U‖) :
    y ∈ smallPresRoom G g (fastChartData A) ε r ν false p := by
  unfold smallPresRoom
  show _ ∧ _
  refine ⟨hord, hcoef, hslots, ?_, ?_, fun _ => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← hU, ← hQ, ← hθn, ← hN]
    exact hnum
  · rw [← hQ, ← hθd]
    exact hden
  · rw [← hQ]
    exact hinv
  · rw [hh]
    exact hnorm
  · rw [hh]
    exact hhalf
  · rw [hh]
    exact hbudget
  · rw [← hQ]
    exact hadm
  · rw [← hU]
    exact hunit

set_option maxHeartbeats 4000000 in
/-- The crossing of the bin node (field `pole_crossing`): on the fringe of band `g.ratioNode` the test input lies in the
stage-false extraction domain at `g.ratioNode + 1`, and the retained ratio at `pointAt (g.ratioNode + 1)` is regular, in the
sector, transverse (`poleRatioTransverse`) and separated from the pole lattices with the fringe loss. Source: `08-mixed.tex:129–140,611–613,1057–1061,1144–1183`. -/
theorem smallPreChart_pole_crossing {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (aword : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (W : PacketRequest m n k b), 2 + (fastExtraWeight g + smallSlopeWeight g) ≤ W.minimumSideWeight →
      ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus), ∃ Ka e₀ : ℝ, 0 ≤ Ka ∧ 0 < e₀ ∧ ∀ eps : ℝ, 0 < eps →
        ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
          ∀ T : PacketTest F n b W,
            ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
          ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign g.ratioNode).fringe → H.Ready T.path z.re →
            (ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T ∨ ∃ p : ℤ, T.input z ∈
              (((smallBasePres g (fastChartData A) ν hν).withRoomValue
              (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
              (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
              (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p)
              (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ aword ν false p)
                (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false p))).restrictBall κ.radius κ.radius_pos).extractDomain g.ratioNode.val) →
          ∀ p : ℤ, binModulus (fastExtension D) g.ratioNode (T.input z) ∈ binRange p →
            (∀ t, ¬ (smallBasePres g (fastChartData A) ν hν).Early (g.ratioNode.val + 1) t →
              ‖(smallBasePres g (fastChartData A) ν hν).argument t (T.input z)‖ ≤ e₀) →
            T.input z ∈ ((smallBasePres g (fastChartData A) ν hν).withRoomValue
              (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
              (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
              (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p)
              (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ aword ν false p)
                (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false p))).extractDomain (g.ratioNode.val + 1) ∧
            (fastPoleRatio g (fastExtension D)).Regular ((smallBasePres g (fastChartData A) ν hν).pointAt (g.ratioNode.val + 1) (T.input z)) ∧
            poleRatioSector (smallPoleInverseRadius S ν) ((fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt (g.ratioNode.val + 1) (T.input z))) ∧
            poleRatioTransverse ((fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt (g.ratioNode.val + 1) (T.input z))) ∧
            ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
              (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt (g.ratioNode.val + 1) (T.input z))) delta ∧
              Real.log delta⁻¹ ≤ Ka + eps * ((T.geometry.determination sign g.ratioNode).scale g.ratioNode z).re := by
  intro ν hν W hW M pw εm
  have _ := hW
  refine ⟨0, κ.slot / 8, le_rfl, div_pos κ.slot_pos (by norm_num), ?_⟩
  intro eps heps
  classical
  obtain ⟨hretPos, hretLe⟩ := crossing_retainedRadius_bounds S
  obtain ⟨hrPos, _⟩ := crossing_poleInverseRadius_bounds S ν
  set cLower : ℝ := g.leadingCoeff 0 / g.leadingCoeff 1 * Real.exp (-3 * κ.backgroundBound)
  have hcLower : 0 < cLower :=
    mul_pos (div_pos (g.leading_pos 0) (g.leading_pos 1)) (Real.exp_pos _)
  have hcutLower : 4096 * κ.cutoff ≤ cLower := by simpa [cLower] using κ.cutoff_small
  set r : ℝ := smallPoleInverseRadius S ν
  have hr : 0 < r := by simpa [r] using hrPos
  have hrLt : r < mixedRetainedRadius S := by
    have hdiv : (1 : ℝ) < 8 * (1 + (mixedSmallSlopeShift S ν : ℝ)) := by
      have hσ : (0 : ℝ) ≤ mixedSmallSlopeShift S ν := Nat.cast_nonneg _
      nlinarith
    simpa [r, smallPoleInverseRadius] using div_lt_self hretPos hdiv
  set Lsum : ℝ := 1 + ∑ i, ((smallPoleLattices S ν).multiple i)⁻¹
  have hLnn : 0 ≤ ∑ i, ((smallPoleLattices S ν).multiple i)⁻¹ :=
    Finset.sum_nonneg fun i _ => inv_nonneg.mpr (le_of_lt ((smallPoleLattices S ν).multiple_positive i))
  have hLsum : 1 ≤ Lsum := by
    unfold Lsum
    linarith
  set frac : ℝ := (63 / 65) * cLower
  have hfrac : 0 < frac := mul_pos (by norm_num) hcLower
  set R₀ : ℝ := max 1 (max (1 / (r * frac)) (Lsum * 32 / (29 * frac)))
  have hR₀_one : (1 : ℝ) ≤ R₀ := le_max_left _ _
  have hR₀_rad : 1 / (r * frac) ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hR₀_im : Lsum * 32 / (29 * frac) ≤ R₀ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Hphase, hHphase, hphase⟩ :=
    bandScale_phase g.ratioNode g.ratioNode (le_refl _) W M pw εm R₀
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le g.ratioNode.val) g.ratioNode.isLt
  obtain ⟨Hvan, hHvan, hvan⟩ := vanishingModulus_le_of_ready hm εm (1 / 4) (by norm_num)
  obtain ⟨Hunit, hHunit, hunit⟩ := crossing_unit_arg g κ M
  let Hlog : RateThreshold m :=
    ⟨[(RateExpression.logarithm g.ratioNode, 64 * W.maximumJoinEpsilon g.ratioNode * M)]⟩
  have hHlog : ∀ e ∈ Hlog.comparisons, ChartComparison e := by
    intro e he
    simp [Hlog] at he
    subst he
    exact Or.inl ⟨g.ratioNode, rfl⟩
  refine ⟨thresholdJoin Hphase (thresholdJoin Hvan (thresholdJoin Hunit Hlog)), ?_, ?_⟩
  · exact thresholdJoin_comparisons hHphase
      (thresholdJoin_comparisons hHvan (thresholdJoin_comparisons hHunit hHlog))
  · intro T hT sign z hz hready hside p hbin he0
    have _ := hside
    have hctrl := hT
    obtain ⟨hBox, hBg, -, -, -, -, -, hConst, -, -, hErr, -, -⟩ := hctrl
    have hdom : z ∈ (T.geometry.room sign g.ratioNode).domain := hz.1
    have hstart : (T.geometry.room sign g.ratioNode).start < z.re := hdom.1
    obtain ⟨hReadyPhase, hReadyRest⟩ := ready_thresholdJoin.mp hready
    obtain ⟨hReadyVan, hReadyRest2⟩ := ready_thresholdJoin.mp hReadyRest
    obtain ⟨hReadyUnit, hReadyLog⟩ := ready_thresholdJoin.mp hReadyRest2
    have hphase3 := hphase T (ChartControlledTest.testControls hT) sign z hdom hReadyPhase
    have hRe : R₀ ≤ ((T.geometry.determination sign g.ratioNode).scale g.ratioNode z).re :=
      hphase3.1
    set x : ComplexSpace (n + k) := T.input z
    have hZeq := flagScales_input_eq_scale (fastExtension D) T hdom
      (hBg sign g.ratioNode z hdom) g.ratioNode
    set Z : ℂ := flagScales (fastExtension D) x g.ratioNode
    have hZscale : Z = (T.geometry.determination sign g.ratioNode).scale g.ratioNode z := by
      simpa [Z, x] using hZeq
    have hZre : R₀ ≤ Z.re := by
      rw [hZscale]
      exact hRe
    have hnormZ : R₀ ≤ ‖Z‖ := hZre.trans ((le_abs_self Z.re).trans (Complex.abs_re_le_norm Z))
    have hZ0 : Z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnormZ
      linarith
    have hcommon : T.geometry.commonStart < z.re := by
      rw [← T.geometry.common_start sign g.ratioNode]
      exact hstart
    have hpath : T.path.start < z.re := lt_of_le_of_lt T.geometry.path_start hcommon
    have herr : T.geometry.error.value z.re ≤ 1 / 4 :=
      (hErr z.re hcommon.le).trans (hvan T.path z.re hpath hReadyVan)
    obtain ⟨himInt, hcosLe⟩ := crossing_fringe_cos T.geometry hz herr
    have hMpos : 0 < M := lt_of_lt_of_le T.geometry.constant_positive hConst
    have hEpos : 0 < W.maximumJoinEpsilon g.ratioNode := W.maximumJoinEpsilon_positive _
    have hεle : T.geometry.epsilon g.ratioNode ≤ W.maximumJoinEpsilon g.ratioNode :=
      T.join_epsilon_guard g.ratioNode
    have href : 64 * W.maximumJoinEpsilon g.ratioNode * M ≤
        T.path.referenceLog g.ratioNode z.re := by
      have h := hReadyLog (RateExpression.logarithm g.ratioNode,
        64 * W.maximumJoinEpsilon g.ratioNode * M) (by simp [Hlog])
      simpa [RateExpression.eval] using h
    have hrate := (T.geometry.real_rate_bounds sign g.ratioNode g.ratioNode z.re hstart).1
    have hrefPos : 1 < T.path.referenceLog g.ratioNode z.re :=
      T.geometry.reference_positive sign g.ratioNode g.ratioNode z.re hstart
    have hrateM : T.path.referenceLog g.ratioNode z.re / M ≤ T.path.rate g.ratioNode z.re :=
      (div_le_div_of_nonneg_left (by linarith) T.geometry.constant_positive hConst).trans hrate
    have h64 : 64 * W.maximumJoinEpsilon g.ratioNode ≤
        T.path.referenceLog g.ratioNode z.re / M := by
      rw [le_div_iff₀ hMpos]
      nlinarith
    have hrate64 : 64 * W.maximumJoinEpsilon g.ratioNode ≤ T.path.rate g.ratioNode z.re :=
      h64.trans hrateM
    have hratePos : 0 < T.path.rate g.ratioNode z.re :=
      T.geometry.rates_positive sign g.ratioNode z.re hstart
    have hcosCap : Real.cos
        ((T.geometry.determination sign g.ratioNode).logarithm g.ratioNode z).im ≤ 1 / 32 := by
      refine hcosLe.trans ?_
      have hErate : W.maximumJoinEpsilon g.ratioNode ≤ T.path.rate g.ratioNode z.re / 64 := by
        rw [le_div_iff₀ (by norm_num), mul_comm]
        exact hrate64
      have hεr : T.geometry.epsilon g.ratioNode / T.path.rate g.ratioNode z.re ≤ 1 / 64 := by
        rw [div_le_iff₀ hratePos]
        calc T.geometry.epsilon g.ratioNode
            ≤ W.maximumJoinEpsilon g.ratioNode := hεle
          _ ≤ T.path.rate g.ratioNode z.re / 64 := hErate
          _ = (1 / 64) * T.path.rate g.ratioNode z.re := by
              rw [div_eq_mul_one_div, mul_comm]
      have h2 : 2 * (T.geometry.epsilon g.ratioNode / T.path.rate g.ratioNode z.re) ≤ 1 / 32 :=
        (mul_le_mul_of_nonneg_left hεr (by norm_num)).trans_eq (by norm_num)
      rw [← mul_div_assoc] at h2
      exact h2
    have hargZ : Complex.arg Z =
        ((T.geometry.determination sign g.ratioNode).logarithm g.ratioNode z).im := by
      rw [hZscale, BandDetermination.scale, Complex.arg_exp]
      exact (toIocMod_eq_self Real.two_pi_pos).2
        ⟨by linarith [himInt.1, Real.pi_pos], by linarith [himInt.2, Real.pi_pos]⟩
    set P := smallBasePres g (fastChartData A) ν hν
    set Q := fastPoleRatio g (fastExtension D)
    set y := P.pointAt (g.ratioNode.val + 1) x
    have hy2 : y.2 = complexOrdinaryPart x := by simp [y, FlagPresentation.pointAt]
    have hw : complexOrdinaryPart x = T.ordinary.value z := by
      funext i
      simp [complexOrdinaryPart, PacketTest.input, x, Fin.append_left]
    have hwbox : complexOrdinaryPart x ∈ κ.box := by
      rw [hw]
      exact hBox sign g.ratioNode z hdom
    have hθle : ∀ t, ‖y.1 t‖ ≤ κ.slot / 8 := by
      intro t
      by_cases hE : P.Early (g.ratioNode.val + 1) t
      · have hzero : y.1 t = 0 := by simp [y, FlagPresentation.pointAt, hE]
        rw [hzero, norm_zero]
        exact div_nonneg κ.slot_pos.le (by norm_num)
      · have harg : y.1 t = P.argument t x := by simp [y, FlagPresentation.pointAt, hE]
        rw [harg]
        exact he0 t hE
    obtain ⟨hθn, hθd⟩ := crossing_theta_small g κ y.1 (complexOrdinaryPart x) hθle
    set θn : ℂ := ∑ t, Q.numerator t y.2 * y.1 t
    set θd : ℂ := ∑ t, Q.denominator t y.2 * y.1 t
    have hθn' : ‖θn‖ ≤ 1 / 64 := by simpa [θn, hy2, Q] using hθn
    have hθd' : ‖θd‖ ≤ 1 / 64 := by simpa [θd, hy2, Q] using hθd
    have hNre : (63 / 64 : ℝ) ≤ (1 + θn).re := by
      have hlo : -‖θn‖ ≤ θn.re := neg_le_of_abs_le (Complex.abs_re_le_norm θn)
      rw [Complex.add_re, Complex.one_re]
      linarith
    have hN0 : 1 + θn ≠ 0 := by
      intro h
      have : (1 + θn).re = 0 := by rw [h, Complex.zero_re]
      linarith
    have hD0 : 1 + θd ≠ 0 := by
      intro h
      have hDre : (63 / 64 : ℝ) ≤ (1 + θd).re := by
        have hlo : -‖θd‖ ≤ θd.re := neg_le_of_abs_le (Complex.abs_re_le_norm θd)
        rw [Complex.add_re, Complex.one_re]
        linarith
      have : (1 + θd).re = 0 := by rw [h, Complex.zero_re]
      linarith
    have hnot : ¬ P.Early (g.ratioNode.val + 1) Q.inverseSlot := by
      unfold FlagPresentation.Early
      dsimp [P, Q]
      exact not_lt.mpr (Nat.succ_le_of_lt (smallPreChart_pole_inverse_late g ν hν))
    have hslotInv : y.1 Q.inverseSlot = P.argument Q.inverseSlot x := by
      simp [y, FlagPresentation.pointAt, hnot]
    have hmul : P.argument Q.inverseSlot x * Z = 1 := by
      simpa [P, Q, Z, x] using crossing_inverse_mul_scale g ν hν x
    have hinv0 : y.1 Q.inverseSlot ≠ 0 := by
      intro h0
      rw [hslotInv] at h0
      rw [h0, zero_mul] at hmul
      norm_num at hmul
    have hreg : Q.Regular y := ⟨hinv0, by simpa [θd] using hD0⟩
    have hval := crossing_value_at g ν hν x hreg
    set U : ℂ := g.ratioUnit (fastExtension D) y.2
    set N : ℂ := 1 + θn
    set Dθ : ℂ := 1 + θd
    have hUeq : Q.unit y.2 = U := by simp [U, Q, fastPoleRatio]
    have hCform : Q.value y = Z * (U * N / Dθ) := by
      simpa only [Q, y, Z, P, U, N, Dθ, θn, θd, hy2] using hval
    have hCmul : Q.value y = (Z * (U * N)) / Dθ := by
      rw [hCform, ← mul_div_assoc Z (U * N) Dθ]
    have hUnorm : cLower ≤ ‖U‖ := by
      dsimp only [U]
      rw [hy2]
      exact crossing_unit_lower g κ _ hwbox
    have hU0 : U ≠ 0 := by
      intro h0
      have : ‖U‖ = 0 := by simp [h0]
      linarith [hcLower, hUnorm]
    have hNnorm : 63 / 64 ≤ ‖N‖ := by
      have h := norm_add_le N (-θn)
      have h1 : ‖(1 : ℂ)‖ ≤ ‖N‖ + ‖θn‖ := by simpa [N, norm_neg] using h
      simp at h1
      linarith [hθn']
    have hDnorm : ‖Dθ‖ ≤ 65 / 64 := by
      calc ‖Dθ‖ = ‖(1 : ℂ) + θd‖ := rfl
        _ ≤ 1 + ‖θd‖ := by simpa [norm_one] using norm_add_le (1 : ℂ) θd
        _ ≤ 1 + 1 / 64 := add_le_add_right hθd' 1
        _ = 65 / 64 := by norm_num
    have hDpos : 0 < ‖Dθ‖ := norm_pos_iff.mpr (by
      rw [show Dθ = (1 : ℂ) + θd from rfl]
      exact hD0)
    have hCnorm : frac * ‖Z‖ ≤ ‖Q.value y‖ := by
      have hfracEq : frac = cLower * (63 / 64) / (65 / 64) := by
        unfold frac
        ring
      have hnumle : cLower * (63 / 64) ≤ ‖U‖ * ‖N‖ :=
        mul_le_mul hUnorm hNnorm (by norm_num) (norm_nonneg _)
      have hbase : cLower * (63 / 64) / (65 / 64) ≤ (‖U‖ * ‖N‖) / ‖Dθ‖ := by
        have hdiv1 : cLower * (63 / 64) / (65 / 64) ≤ (‖U‖ * ‖N‖) / (65 / 64) :=
          div_le_div_of_nonneg_right hnumle (by norm_num)
        have hdiv2 : (‖U‖ * ‖N‖) / (65 / 64) ≤ (‖U‖ * ‖N‖) / ‖Dθ‖ :=
          div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hDpos hDnorm
        exact hdiv1.trans hdiv2
      have hnorm : ‖(Z * (U * N)) / Dθ‖ = ‖Z‖ * ((‖U‖ * ‖N‖) / ‖Dθ‖) := by
        rw [norm_div, norm_mul, norm_mul, ← mul_div_assoc]
      rw [hCmul]
      calc frac * ‖Z‖ = ‖Z‖ * (cLower * (63 / 64) / (65 / 64)) := by
            rw [hfracEq, mul_comm]
        _ ≤ ‖Z‖ * ((‖U‖ * ‖N‖) / ‖Dθ‖) :=
            mul_le_mul_of_nonneg_left hbase (norm_nonneg _)
        _ = ‖(Z * (U * N)) / Dθ‖ := hnorm.symm
    have hUarg : |Complex.arg U| ≤ 1 / 64 := by
      dsimp only [U]
      rw [hy2]
      simpa [x] using hunit W pw εm T hT sign z hdom hReadyUnit
    have hNarg : |Complex.arg N| ≤ 1 / 63 := by simpa [N] using crossing_arg_one_add hθn'
    have hDarg : |Complex.arg Dθ| ≤ 1 / 63 := by simpa [Dθ] using crossing_arg_one_add hθd'
    have hUNmem : Complex.arg U + Complex.arg N - Complex.arg 1 ∈ Set.Ioc (-Real.pi) Real.pi := by
      simp [Complex.arg_one]
      refine ⟨?_, ?_⟩
      · have hu := (abs_le.mp hUarg).1
        have hn := (abs_le.mp hNarg).1
        linarith [hu, hn, Real.two_le_pi]
      · have hu := (abs_le.mp hUarg).2
        have hn := (abs_le.mp hNarg).2
        linarith [hu, hn, Real.two_le_pi]
    have hUNarg : Complex.arg (U * N) = Complex.arg U + Complex.arg N := by
      have h := crossing_arg_mul_div hU0 (by simpa [N] using hN0) one_ne_zero hUNmem
      simpa [div_one, Complex.arg_one] using h
    have hnumArg : (1 : ℝ) / 64 + 1 / 63 + 1 / 63 ≤ 1 / 16 := by norm_num
    have hsumMem : Complex.arg Z + Complex.arg (U * N) - Complex.arg Dθ ∈
        Set.Ioc (-Real.pi) Real.pi := by
      rw [hUNarg]
      refine ⟨?_, ?_⟩
      · have hZlo : -(Real.pi / 2) < Complex.arg Z := by rw [hargZ]; exact himInt.1
        linarith [hZlo, (abs_le.mp hUarg).1, (abs_le.mp hNarg).1, (abs_le.mp hDarg).2,
          hnumArg, Real.two_le_pi]
      · have hZhi : Complex.arg Z < Real.pi / 2 := by rw [hargZ]; exact himInt.2
        linarith [hZhi, (abs_le.mp hUarg).2, (abs_le.mp hNarg).2, (abs_le.mp hDarg).1,
          hnumArg, Real.two_le_pi]
    have hCarg : Complex.arg (Q.value y) =
        Complex.arg Z + Complex.arg U + Complex.arg N - Complex.arg Dθ := by
      rw [hCmul]
      have h := crossing_arg_mul_div hZ0 (mul_ne_zero hU0 (by simpa [N] using hN0))
        (by simpa [Dθ] using hD0) hsumMem
      rw [h, hUNarg]
      ring
    set φ : ℝ := Complex.arg U + Complex.arg N - Complex.arg Dθ
    have hφ : |φ| ≤ 1 / 16 := by
      dsimp only [φ]
      have h1 := abs_add_le (Complex.arg U) (Complex.arg N)
      have h2 := abs_sub (Complex.arg U + Complex.arg N) (Complex.arg Dθ)
      have habs : |Complex.arg U| + |Complex.arg N| + |Complex.arg Dθ| ≤
          1 / 64 + 1 / 63 + 1 / 63 :=
        add_le_add (add_le_add hUarg hNarg) hDarg
      exact (h2.trans (add_le_add h1 le_rfl)).trans (habs.trans hnumArg)
    have hargφ : Complex.arg (Q.value y) = Complex.arg Z + φ := by
      rw [hCarg]
      dsimp only [φ]
      ring
    have hcosZpos : 0 < Real.cos (Complex.arg Z) := by
      rw [hargZ]
      exact Real.cos_pos_of_mem_Ioo himInt
    have hcosZle : Real.cos (Complex.arg Z) ≤ 1 / 32 := by
      rw [hargZ]
      exact hcosCap
    have hsinZge : 1 - Real.cos (Complex.arg Z) ≤ |Real.sin (Complex.arg Z)| :=
      crossing_sin_ge_one_sub_cos hcosZpos hcosZle
    have hsinC : 29 / 32 ≤ |Real.sin (Complex.arg (Q.value y))| := by
      have hdiff := Real.abs_sin_sub_sin_le (Complex.arg (Q.value y)) (Complex.arg Z)
      rw [hargφ, add_sub_cancel_left] at hdiff
      have hdrop : |Real.sin (Complex.arg Z)| - |φ| ≤ |Real.sin (Complex.arg Z + φ)| := by
        have htri := abs_add_le (Real.sin (Complex.arg Z + φ))
          (-(Real.sin (Complex.arg Z + φ) - Real.sin (Complex.arg Z)))
        have hleft : Real.sin (Complex.arg Z + φ) +
            (-(Real.sin (Complex.arg Z + φ) - Real.sin (Complex.arg Z))) =
            Real.sin (Complex.arg Z) := by ring
        rw [hleft, abs_neg] at htri
        have hsum : |Real.sin (Complex.arg Z)| ≤ |Real.sin (Complex.arg Z + φ)| + |φ| :=
          htri.trans (add_le_add_right hdiff _)
        have hshift := add_le_add_right hsum (-|φ|)
        convert hshift using 1 <;> ring
      have h31 : (31 / 32 : ℝ) ≤ |Real.sin (Complex.arg Z)| := by
        have hsub : (1 : ℝ) - 1 / 32 ≤ 1 - Real.cos (Complex.arg Z) :=
          sub_le_sub_left hcosZle 1
        rw [show (1 : ℝ) - 1 / 32 = 31 / 32 by norm_num] at hsub
        exact hsub.trans hsinZge
      calc (29 / 32 : ℝ) = 31 / 32 - 1 / 16 := by norm_num
        _ ≤ |Real.sin (Complex.arg Z)| - 1 / 16 := sub_le_sub_right h31 _
        _ ≤ |Real.sin (Complex.arg Z)| - |φ| := sub_le_sub_left hφ _
        _ ≤ |Real.sin (Complex.arg Z + φ)| := hdrop
        _ = |Real.sin (Complex.arg (Q.value y))| := by rw [hargφ]
    have hcosC : -(1 / 16) ≤ Real.cos (Complex.arg (Q.value y)) := by
      have hlip := Real.abs_cos_sub_cos_le (Complex.arg (Q.value y)) (Complex.arg Z)
      rw [hargφ, add_sub_cancel_left] at hlip
      have hdrop : Real.cos (Complex.arg Z) - |φ| ≤ Real.cos (Complex.arg Z + φ) := by
        have h := add_le_add_left ((abs_le.mp hlip).1) (Real.cos (Complex.arg Z))
        convert h using 1 <;> ring
      calc -(1 / 16 : ℝ) ≤ -|φ| := neg_le_neg hφ
        _ = 0 - |φ| := by ring
        _ ≤ Real.cos (Complex.arg Z) - |φ| := sub_le_sub_right hcosZpos.le _
        _ ≤ Real.cos (Complex.arg Z + φ) := hdrop
        _ = Real.cos (Complex.arg (Q.value y)) := by rw [← hargφ]
    have hC0 : Q.value y ≠ 0 := by
      intro h0
      have hzero : ‖Q.value y‖ = 0 := norm_eq_zero.mpr h0
      have hpos : 0 < frac * ‖Z‖ :=
        mul_pos hfrac (lt_of_lt_of_le (by norm_num) (le_trans hR₀_one hnormZ))
      exact hpos.not_ge (hCnorm.trans_eq hzero)
    have hCpos : 0 < ‖Q.value y‖ := norm_pos_iff.mpr hC0
    have hCre : -((1 / 16) * ‖Q.value y‖) ≤ (Q.value y).re := by
      have hquot : (Q.value y).re / ‖Q.value y‖ = Real.cos (Complex.arg (Q.value y)) :=
        (Complex.cos_arg hC0).symm
      rw [← hquot, le_div_iff₀ hCpos, neg_mul] at hcosC
      exact hcosC
    have hhnorm : ‖(Q.value y)⁻¹‖ ≤ r := by
      rw [norm_inv]
      have hge : frac * R₀ ≤ ‖Q.value y‖ := by
        calc frac * R₀ ≤ frac * ‖Z‖ := by gcongr
          _ ≤ ‖Q.value y‖ := hCnorm
      have hbase : 0 < frac * R₀ := mul_pos hfrac (lt_of_lt_of_le (by norm_num) hR₀_one)
      have hinvle : ‖Q.value y‖⁻¹ ≤ (frac * R₀)⁻¹ := inv_anti₀ hbase hge
      have hlast : (frac * R₀)⁻¹ ≤ r := by
        rw [inv_le_iff_one_le_mul₀' hbase]
        have h1 : 1 ≤ R₀ * (r * frac) := (div_le_iff₀ (mul_pos hr hfrac)).mp hR₀_rad
        exact h1.trans_eq (by ring)
      exact hinvle.trans hlast
    have himC : Lsum ≤ |(Q.value y).im| := by
      have hratio : |Real.sin (Complex.arg (Q.value y))| = |(Q.value y).im| / ‖Q.value y‖ := by
        rw [Complex.sin_arg, abs_div, abs_of_pos hCpos]
      have himge : (29 / 32) * ‖Q.value y‖ ≤ |(Q.value y).im| := by
        have : 29 / 32 ≤ |(Q.value y).im| / ‖Q.value y‖ := by
          rw [← hratio]
          exact hsinC
        rwa [le_div_iff₀ hCpos] at this
      have hfloor : Lsum ≤ (29 / 32) * frac * R₀ := by
        have h1 : Lsum * 32 ≤ R₀ * (29 * frac) :=
          (div_le_iff₀ (mul_pos (by norm_num) hfrac)).mp hR₀_im
        calc Lsum ≤ R₀ * (29 * frac) / 32 := (le_div_iff₀ (by norm_num)).mpr h1
          _ = (29 / 32) * frac * R₀ := by ring
      calc Lsum ≤ (29 / 32) * frac * R₀ := hfloor
        _ = (29 / 32) * (frac * R₀) := by rw [mul_assoc]
        _ ≤ (29 / 32) * ‖Q.value y‖ :=
            mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left hnormZ hfrac.le).trans hCnorm) (by norm_num)
        _ ≤ |(Q.value y).im| := himge
    have hsep : (smallPoleLattices S ν).Separated (Q.value y) 1 := by
      apply (smallPoleLattices S ν).separated_of_im
      rw [show (1 + ∑ i, ((smallPoleLattices S ν).multiple i)⁻¹) = Lsum from rfl]
      have hLpos : Lsum ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hLsum)
      exact (le_of_eq (inv_mul_cancel₀ hLpos).symm).trans
        (mul_le_mul_of_nonneg_left himC (inv_nonneg.mpr (le_trans (by norm_num) hLsum)))
    have hbinZ : (2 : ℝ) ^ (p - 2) ≤ ‖Z‖ := by
      simpa [binModulus, Z, x] using hbin.1
    have hCbin : (3 / 5) * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) ≤ ‖Q.value y‖ := by
      have h35 : (3 / 5 : ℝ) ≤ 63 / 65 := by norm_num
      have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (p - 2) := (zpow_pos (by norm_num) _).le
      have hcutnn : 0 ≤ 4096 * κ.cutoff := mul_nonneg (by norm_num) κ.cutoff_pos.le
      calc (3 / 5) * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2)
          ≤ (63 / 65) * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h35 hcutnn) hpow
        _ ≤ (63 / 65) * (4096 * κ.cutoff) * ‖Z‖ :=
            mul_le_mul_of_nonneg_left hbinZ (mul_nonneg (by norm_num) hcutnn)
        _ ≤ (63 / 65) * cLower * ‖Z‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcutLower (by norm_num)) (norm_nonneg _)
        _ = frac * ‖Z‖ := by
            dsimp only [frac]
        _ ≤ ‖Q.value y‖ := hCnorm
    set hzC : ℂ := (Q.value y)⁻¹
    have hbudget : 4 * ((fastCutoff κ.cutoff p : ℝ) + (mixedSmallSlopeShift S ν : ℝ)) * ‖hzC‖ <
        (mixedRateDenominator S : ℝ) := by
      have hp2 : (2 : ℝ) ^ (p - 2) = (2 : ℝ) ^ p / 4 := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      have hcut : (fastCutoff κ.cutoff p : ℝ) ≤ κ.cutoff * (2 : ℝ) ^ p + 1 := by
        simp only [fastCutoff, Nat.cast_add, Nat.cast_one]
        exact add_le_add_left (Nat.floor_le
          (mul_nonneg κ.cutoff_pos.le (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _))) 1
      have hmain : 4 * (κ.cutoff * (2 : ℝ) ^ p) * ‖hzC‖ ≤ 1 / 4 := by
        have hnormh : ‖hzC‖ = ‖Q.value y‖⁻¹ := by
          dsimp only [hzC]
          rw [norm_inv]
        rw [hnormh, ← div_eq_mul_inv, div_le_iff₀ hCpos]
        rw [hp2] at hCbin
        exact (crossing_main_factor κ.cutoff ((2 : ℝ) ^ p) κ.cutoff_pos.le
            (zpow_nonneg (by norm_num) _)).trans
          (mul_le_mul_of_nonneg_left hCbin (by norm_num))
      have hshift : 4 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * ‖hzC‖ ≤ 1 / 8 := by
        have hle_r : ‖hzC‖ ≤ r := by
          dsimp only [hzC]
          exact hhnorm
        calc 4 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * ‖hzC‖
            ≤ 4 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * r :=
              mul_le_mul_of_nonneg_left hle_r
                (mul_nonneg (by norm_num) (add_nonneg (by norm_num) (Nat.cast_nonneg _)))
          _ = mixedRetainedRadius S / 2 := by
              rw [show r = mixedRetainedRadius S /
                  (8 * (1 + (mixedSmallSlopeShift S ν : ℝ))) from rfl]
              exact crossing_shift_radius _ _ (Nat.cast_nonneg _)
          _ ≤ (1 / 4) / 2 := div_le_div_of_nonneg_right hretLe (by norm_num)
          _ = 1 / 8 := by norm_num
      have hden1 : (1 : ℝ) ≤ mixedRateDenominator S := by
        exact_mod_cast Nat.succ_le_of_lt I.costs.denominator_positive
      have hle : 4 * ((fastCutoff κ.cutoff p : ℝ) + (mixedSmallSlopeShift S ν : ℝ)) * ‖hzC‖ ≤
          1 / 4 + 1 / 8 := by
        have hmid : 4 * ((fastCutoff κ.cutoff p : ℝ) + (mixedSmallSlopeShift S ν : ℝ)) ≤
            4 * ((κ.cutoff * (2 : ℝ) ^ p + 1) + (mixedSmallSlopeShift S ν : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add_left hcut (mixedSmallSlopeShift S ν : ℝ)) (by norm_num)
        calc 4 * ((fastCutoff κ.cutoff p : ℝ) + (mixedSmallSlopeShift S ν : ℝ)) * ‖hzC‖
            ≤ 4 * ((κ.cutoff * (2 : ℝ) ^ p + 1) + (mixedSmallSlopeShift S ν : ℝ)) * ‖hzC‖ :=
              mul_le_mul_of_nonneg_right hmid (norm_nonneg _)
          _ = 4 * (κ.cutoff * (2 : ℝ) ^ p) * ‖hzC‖ +
                4 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * ‖hzC‖ := by ring
          _ ≤ 1 / 4 + 1 / 8 := add_le_add hmain hshift
      exact lt_of_le_of_lt hle (lt_of_lt_of_le (by norm_num) hden1)
    have hord : complexOrdinaryPart x ∈ (fastChartData A).ordinaryDomain :=
      (((fastChartData A).mem_restrict_ordinaryDomain κ.radius κ.radius_pos).1
        (κ.box_sub hwbox).1).1
    have hcoef : fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x) ∈
        smallCoefficientRoom G :=
      κ.coefficient_cover _ (Metric.ball_subset_ball
        (crossing_half_le_double _ κ.radius_pos.le) (κ.box_inner hwbox))
    have hslots : ∀ t, ‖y.1 t‖ < κ.slot := by
      intro t
      exact lt_of_le_of_lt (hθle t) (div_lt_self κ.slot_pos (by norm_num))
    have hnumNe : U * N ≠ 0 := mul_ne_zero hU0 (by simpa [N] using hN0)
    have hunitFloor : 2048 * κ.cutoff < ‖U‖ := by
      have hlt : (2048 : ℝ) * κ.cutoff < 4096 * κ.cutoff :=
        mul_lt_mul_of_pos_right (by norm_num) κ.cutoff_pos
      exact hlt.trans_le (hcutLower.trans hUnorm)
    have hinvRe : -((1 / 16) * ‖hzC‖) ≤ hzC.re :=
      crossing_sector_inv hC0 hCre
    have h16 : -‖hzC‖ / 16 ≤ hzC.re := by
      rw [crossing_sixteenth_div]
      exact hinvRe
    have hposh : 0 < ‖hzC‖ := by
      dsimp only [hzC]
      rw [norm_inv]
      exact inv_pos.mpr hCpos
    have hhalf : -‖hzC‖ / 2 < hzC.re :=
      (crossing_half_lt_sixteenth _ hposh).trans_le h16
    have hsecRe : -‖hzC‖ / 4 ≤ hzC.re :=
      (crossing_quarter_le_sixteenth _ (norm_nonneg _)).trans h16
    have htrans : 3 * ‖hzC‖ / 4 < |hzC.im| := by
      have hIm : (29 / 32) * ‖Q.value y‖ ≤ |(Q.value y).im| := by
        have hsinEq : |Real.sin (Complex.arg (Q.value y))| =
            |(Q.value y).im| / ‖Q.value y‖ := by
          rw [Complex.sin_arg, abs_div, abs_of_pos hCpos]
        have : 29 / 32 ≤ |(Q.value y).im| / ‖Q.value y‖ := by
          rw [← hsinEq]
          exact hsinC
        exact (le_div_iff₀ hCpos).mp this
      have hge : (29 / 32) * ‖hzC‖ ≤ |hzC.im| := by
        have hnormInv : ‖hzC‖ = ‖Q.value y‖⁻¹ := by
          dsimp only [hzC]
          rw [norm_inv]
        have himAbs : |hzC.im| = |(Q.value y).im| / ‖Q.value y‖ ^ 2 := by
          dsimp only [hzC]
          rw [Complex.inv_im, abs_div, abs_neg, abs_of_nonneg (Complex.normSq_nonneg _),
            Complex.normSq_eq_norm_sq]
        rw [hnormInv, himAbs, le_div_iff₀ (sq_pos_of_pos hCpos)]
        have hpow : ‖Q.value y‖⁻¹ * ‖Q.value y‖ ^ 2 = ‖Q.value y‖ := by
          rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hCpos.ne', one_mul]
        calc (29 / 32) * ‖Q.value y‖⁻¹ * ‖Q.value y‖ ^ 2
            = (29 / 32) * (‖Q.value y‖⁻¹ * ‖Q.value y‖ ^ 2) := by rw [mul_assoc]
          _ = (29 / 32) * ‖Q.value y‖ := by rw [hpow]
          _ ≤ |(Q.value y).im| := hIm
      have h34 : (3 : ℝ) * ‖hzC‖ / 4 < (29 / 32) * ‖hzC‖ := by
        rw [crossing_three_quarter]
        exact mul_lt_mul_of_pos_right (by norm_num) hposh
      exact h34.trans_le hge
    have hinvEq : smallInverseRatio g (fastExtension D) y = hzC := by
      refine (crossing_inverseRatio_eq_inv g y).trans ?_
      dsimp only [hzC]
    have hordY : y.2 ∈ (fastChartData A).ordinaryDomain := by
      rw [hy2]
      exact hord
    have hcoefY : fastCoefficientPoint (fastChartData A) y.2 ∈ smallCoefficientRoom G := by
      rw [hy2]
      exact hcoef
    have hadmY : (smallPoleLattices S ν).Admissible (Q.value y) := ⟨1, by norm_num, hsep⟩
    have hroom :=
      crossing_presRoom_false g G κ.cutoff κ.slot ν p y
        hordY hcoefY hslots
        Q (Eq.refl Q)
        θn θd U N
        (Eq.refl θn) (Eq.refl θd) (Eq.refl U) (Eq.refl N)
        hnumNe hD0
        hinv0
        hzC hinvEq
        (lt_of_le_of_lt hhnorm hrLt)
        hhalf hbudget
        hadmY hunitFloor
    have hpres : x ∈ ((P.withRoomValue
        (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
        (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
        (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν false p)
        (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ aword ν false p)
          (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false p))).extractDomain
        (g.ratioNode.val + 1)) := by
      rw [FlagPresentation.extractDomain, Set.mem_setOf_eq]
      exact ⟨hord, hroom⟩
    refine ⟨hpres, hreg, ?_, ?_, ?_⟩
    · refine ⟨hC0, hhnorm, hsecRe⟩
    · exact htrans
    · refine ⟨1, by norm_num, le_rfl, hsep, ?_⟩
      rw [inv_one, Real.log_one, ← hZscale, zero_add]
      exact mul_nonneg heps.le (le_trans (by norm_num) (le_trans hR₀_one hZre))

end Hilbert16.MixedLayers
