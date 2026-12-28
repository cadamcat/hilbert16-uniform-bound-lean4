import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastBall
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastExtraWeightBound
import Hilbert16.MixedLayers.Weighted.Pending.FastFactorBound
import Hilbert16.MixedLayers.Weighted.Pending.FastInverseScale
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioCorrections
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioPointValue
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioRegular
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioShape
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioUnitShape
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.PoleAngularFree
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.MixedLayers.Weighted.PoleMargins
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.LayerLeadIndex
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmallBox
/-!
# Regularity, sector and pole margins of the retained ratio on the meromorphic bands
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- On the disk `‖w‖ ≤ 1/8`, `1 + w` stays in the closed annulus from `7/8` to `9/8`. -/
private theorem one_add_ball_bounds (w : ℂ) (hw : ‖w‖ ≤ (1 : ℝ) / 8) :
    7 / 8 ≤ ‖1 + w‖ ∧ ‖1 + w‖ ≤ 9 / 8 := by
  have hlow : 1 - ‖w‖ ≤ ‖1 + w‖ := by
    have htri := norm_add_le ((1 : ℂ) + w) (-w)
    simp [add_neg_cancel_right, norm_neg, norm_one] at htri
    linarith
  have hup : ‖1 + w‖ ≤ 1 + ‖w‖ := by
    simpa using norm_add_le (1 : ℂ) w
  constructor <;> linarith [hw, hlow, hup]

/-- `|arg(1 + w)| ≤ (8/7) |Im w|` whenever `‖w‖ ≤ 1/8`. The real part of `1 + w` is at least `7/8`,
so the argument is `arctan(Im w / Re(1 + w))`, and `|arctan t| ≤ |t|`. -/
private theorem abs_arg_one_add_le (w : ℂ) (hw : ‖w‖ ≤ (1 : ℝ) / 8) :
    |Complex.arg (1 + w)| ≤ (8 / 7) * |w.im| := by
  have habs : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hre : (7 : ℝ) / 8 ≤ (1 + w).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith [(abs_le.mp habs).1]
  have hre_pos : 0 < (1 + w).re := by linarith
  have harg : -(Real.pi / 2) < Complex.arg (1 + w) ∧ Complex.arg (1 + w) < Real.pi / 2 :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos))
  have heq : Complex.arg (1 + w) = Real.arctan ((1 + w).im / (1 + w).re) := by
    rw [← Complex.tan_arg (1 + w), Real.arctan_tan harg.1 harg.2]
  rw [heq, Complex.add_im, Complex.one_im, zero_add]
  have hratio : |w.im / (1 + w).re| ≤ (8 / 7) * |w.im| := by
    rw [abs_div, abs_of_pos hre_pos]
    have hdiv : |w.im| / (1 + w).re ≤ |w.im| / ((7 : ℝ) / 8) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hre
    have hrewrite : |w.im| / ((7 : ℝ) / 8) = (8 / 7) * |w.im| := by ring
    exact hdiv.trans (le_of_eq hrewrite)
  exact (Real.abs_arctan_le_abs (x := w.im / (1 + w).re)).trans hratio

/-- The principal argument of a product is the sum of the arguments when that sum lies in `(-π, π]`. -/
private theorem abs_arg_mul_le {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : |x.arg| + |y.arg| < Real.pi) : |(x * y).arg| ≤ |x.arg| + |y.arg| := by
  have hmem : x.arg + y.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le x.arg, neg_abs_le y.arg]
    · linarith [le_abs_self x.arg, le_abs_self y.arg]
  rw [Complex.arg_mul hx hy hmem]
  exact abs_add_le x.arg y.arg

/-- The principal argument of a quotient is at most the sum of the absolute arguments, when that sum
is strictly less than `π`. -/
private theorem abs_arg_div_le {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : |x.arg| + |y.arg| < Real.pi) : |(x / y).arg| ≤ |x.arg| + |y.arg| := by
  have hy' : y⁻¹ ≠ 0 := inv_ne_zero hy
  have hinv : |y⁻¹.arg| = |y.arg| := Complex.abs_arg_inv y
  have h' : |x.arg| + |y⁻¹.arg| < Real.pi := by simpa [hinv] using h
  simpa [div_eq_mul_inv, hinv] using abs_arg_mul_le hx hy' h'

/-- The principal argument of a three-factor quotient is at most the sum of the absolute arguments. -/
private theorem abs_arg_mul_div_le {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : |a.arg| + |b.arg| + |c.arg| < Real.pi) :
    |(a * b / c).arg| ≤ |a.arg| + |b.arg| + |c.arg| := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have habs : |(a * b).arg| ≤ |a.arg| + |b.arg| :=
    abs_arg_mul_le ha hb (by linarith [abs_nonneg c.arg])
  have hdiv : |(a * b / c).arg| ≤ |(a * b).arg| + |c.arg| :=
    abs_arg_div_le hab hc (by linarith [habs])
  linarith

/-- At a band up to the ratio node the inverse-slot coordinate of the band point is the inverse scale,
hence nonzero. -/
private theorem fastRatio_pointAt_inverse_ne_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j ≤ g.ratioNode.val)
    (x : ComplexSpace (n + k)) :
    ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x).1
        (fastPoleRatio g (fastExtension D)).inverseSlot ≠ 0 := by
  classical
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  let Q := fastPoleRatio g (fastExtension D)
  have hexp : P.exponent Q.inverseSlot = F.coefficient g.ratioNode := by
    let s : FastSlotIndex g := ⟨.inverse, trivial⟩
    change fastSlotExponent g (fastOmega S) ν
      (((fastSlotEquiv g).symm (fastSlotEquiv g s)).1) = F.coefficient g.ratioNode
    rw [(fastSlotEquiv g).symm_apply_apply s]
    rfl
  have hlate : g.ratioNode.val < flagFirstIndex (P.exponent Q.inverseSlot) := by
    rw [hexp]
    let h : ∃ l : ℕ, ∃ hl : l < m, F.coefficient g.ratioNode ⟨l, hl⟩ ≠ 0 :=
      ⟨g.retirementNode.val, g.retirementNode.isLt, ne_of_gt g.retirement_pos⟩
    rw [flagFirstIndex, dif_pos h]
    by_contra hnot
    have hratio : g.ratioNode.val < g.retirementNode.val := by
      simpa only [Fin.lt_def] using g.ratio_lt_retirement
    have hfind_lt : Nat.find h < g.retirementNode.val :=
      lt_of_le_of_lt (Nat.le_of_not_gt hnot) hratio
    rcases Nat.find_spec h with ⟨hfind_bound, hfind_ne⟩
    have hzero := g.retirement_before ⟨Nat.find h, hfind_bound⟩ hfind_lt
    exact hfind_ne hzero
  have hnot : ¬ P.Early j Q.inverseSlot := by
    unfold FlagPresentation.Early
    exact not_lt_of_ge (hj.trans hlate.le)
  have hslot : (P.pointAt j x).1 Q.inverseSlot = P.argument Q.inverseSlot x := by
    rw [show (P.pointAt j x).1 Q.inverseSlot =
        if P.Early j Q.inverseSlot then 0 else P.argument Q.inverseSlot x from rfl,
      if_neg hnot]
  have hmul := fastPoleInverse_mul_scale g ν hν x
  intro hzero
  rw [hslot] at hzero
  rw [hzero, zero_mul] at hmul
  exact zero_ne_one hmul

/-- On each meromorphic band the retained ratio at a test input is the ratio-node scale times a bounded factor whose argument is small against the angular phase. -/
private theorem ratioShape_for_pole_family (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m),
      g.leadingNode 1 < j →
        j ≤ g.ratioNode →
          RetainedRatioShape ((fastExtension D).restrict κ.radius κ.radius_pos)
            ((fastExtension D).restrict κ.radius κ.radius_pos).domain g.ratioNode j (fun (x : ComplexSpace (n + k)) =>
            (fastPoleRatio g (fastExtension D)).value
              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x)) (fastExtraWeight g) := by
  intro ν hν j hlj hjk
  obtain ⟨c₀, hc₀, hunit⟩ := fastRatioUnit_shape g Φ κ j hjk
  refine ⟨c₀ / 2, div_pos hc₀ two_pos, ?_⟩
  intro W hW M pw εm ε hε
  set ε' : ℝ := min (1 / 8) (ε / 8)
  have hε'pos : 0 < ε' := lt_min (by norm_num) (div_pos hε (by norm_num))
  have hε'8 : ε' ≤ 1 / 8 := min_le_left _ _
  have hε'ε : ε' ≤ ε / 8 := min_le_right _ _
  have hε4 : 0 < ε / 4 := div_pos hε (by norm_num)
  obtain ⟨Hu, hHu, hu⟩ := hunit W M pw εm (ε / 4) hε4
  obtain ⟨Hc, hHc, hc⟩ :=
    fastRatioCorrections_small h g Φ κ ν hν j hlj hjk W hW M pw εm ε' hε'pos
  refine ⟨thresholdJoin Hu Hc, thresholdJoin_comparisons hHu hHc, ?_⟩
  intro T hT sign z hz hready hrooms
  rw [ready_thresholdJoin] at hready
  rcases hready with ⟨hreadyU, hreadyC⟩
  rcases hu T hT sign z hz hreadyU with ⟨hunit_lo, hunit_hi, hunit_arg⟩
  rcases hc T hT sign z hz hreadyC hrooms with ⟨⟨hΘn_norm, hΘn_im⟩, ⟨hΘd_norm, hΘd_im⟩⟩
  set x : ComplexSpace (n + k) := T.input z
  set P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  set Q := fastPoleRatio g (fastExtension D)
  set y := P.pointAt j.val x
  set Θn : ℂ := ∑ t, Q.numerator t (complexOrdinaryPart x) * y.1 t
  set Θd : ℂ := ∑ t, Q.denominator t (complexOrdinaryPart x) * y.1 t
  set unit : ℂ := g.ratioUnit (fastExtension D) (complexOrdinaryPart x)
  set U : ℂ := unit * (1 + Θn) / (1 + Θd)
  have hn := one_add_ball_bounds Θn (hΘn_norm.trans hε'8)
  have hd := one_add_ball_bounds Θd (hΘd_norm.trans hε'8)
  have hdpos : (0 : ℝ) < ‖1 + Θd‖ := lt_of_lt_of_le (by norm_num) hd.1
  have hnpos : (0 : ℝ) < ‖1 + Θn‖ := lt_of_lt_of_le (by norm_num) hn.1
  have hunit_ne : unit ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc₀ hunit_lo)
  have hone_n : 1 + Θn ≠ 0 := norm_pos_iff.mp hnpos
  have hone_d : 1 + Θd ≠ 0 := norm_pos_iff.mp hdpos
  have hjval : j.val ≤ g.ratioNode.val := Fin.le_iff_val_le_val.mp hjk
  have hinv : y.1 Q.inverseSlot ≠ 0 := fastRatio_pointAt_inverse_ne_zero g ν hν j.val hjval x
  have hy2 : y.2 = complexOrdinaryPart x := by simp [y, FlagPresentation.pointAt]
  have hreg : Q.Regular y := by
    refine ⟨hinv, ?_⟩
    rw [hy2]
    simpa [Θd] using hone_d
  have hval := fastPoleRatio_value_pointAt g ν hν j.val hjval x hreg
  have hscale : flagScales ((fastExtension D).restrict κ.radius κ.radius_pos) x g.ratioNode =
      flagScales (fastExtension D) x g.ratioNode := by
    simp [flagScales, FlagChartExtension.restrict]
  have hfac : (fun (x : ComplexSpace (n + k)) => Q.value (P.pointAt j.val x)) x =
      flagScales ((fastExtension D).restrict κ.radius κ.radius_pos) x g.ratioNode * U := by
    change (fastPoleRatio g (fastExtension D)).value
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x) =
      flagScales ((fastExtension D).restrict κ.radius κ.radius_pos) x g.ratioNode *
        (g.ratioUnit (fastExtension D) (complexOrdinaryPart x) *
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t (complexOrdinaryPart x) *
              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x).1 t) /
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t (complexOrdinaryPart x) *
              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x).1 t))
    rw [hval, ← hscale]
  have hquot_lo : (7 : ℝ) / 9 ≤ ‖1 + Θn‖ / ‖1 + Θd‖ := by
    rw [le_div_iff₀ hdpos]
    have hupper : (7 : ℝ) / 9 * ‖1 + Θd‖ ≤ (7 : ℝ) / 9 * (9 / 8) :=
      mul_le_mul_of_nonneg_left hd.2 (by norm_num)
    have heq : (7 : ℝ) / 9 * (9 / 8) = 7 / 8 := by ring
    linarith [hn.1]
  have hquot_hi : ‖1 + Θn‖ / ‖1 + Θd‖ ≤ (9 : ℝ) / 7 := by
    rw [div_le_iff₀ hdpos]
    have hlower : (9 : ℝ) / 7 * (7 / 8) ≤ (9 : ℝ) / 7 * ‖1 + Θd‖ :=
      mul_le_mul_of_nonneg_left hd.1 (by norm_num)
    have heq : (9 : ℝ) / 7 * (7 / 8) = 9 / 8 := by ring
    linarith [hn.2]
  have hUnorm : ‖U‖ = ‖unit‖ * (‖1 + Θn‖ / ‖1 + Θd‖) := by
    change ‖unit * (1 + Θn) / (1 + Θd)‖ = _
    rw [norm_div, norm_mul, ← mul_div_assoc]
  have hlo : c₀ / 2 ≤ ‖U‖ := by
    calc c₀ / 2 = c₀ * (1 / 2) := by ring
      _ ≤ c₀ * (7 / 9) := mul_le_mul_of_nonneg_left (by norm_num) hc₀.le
      _ ≤ ‖unit‖ * (7 / 9) := mul_le_mul_of_nonneg_right hunit_lo (by norm_num)
      _ ≤ ‖unit‖ * (‖1 + Θn‖ / ‖1 + Θd‖) :=
          mul_le_mul_of_nonneg_left hquot_lo (norm_nonneg _)
      _ = ‖U‖ := hUnorm.symm
  have hhi : ‖U‖ ≤ (c₀ / 2)⁻¹ := by
    have hcinv : 0 ≤ c₀⁻¹ := inv_nonneg.mpr hc₀.le
    calc ‖U‖ = ‖unit‖ * (‖1 + Θn‖ / ‖1 + Θd‖) := hUnorm
      _ ≤ c₀⁻¹ * (‖1 + Θn‖ / ‖1 + Θd‖) :=
          mul_le_mul_of_nonneg_right hunit_hi (div_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ c₀⁻¹ * (9 / 7) := mul_le_mul_of_nonneg_left hquot_hi hcinv
      _ ≤ c₀⁻¹ * 2 := mul_le_mul_of_nonneg_left (by norm_num) hcinv
      _ = (c₀ / 2)⁻¹ := by rw [inv_div]; field_simp [hc₀.ne']
  set φ0 : ℝ := |z.im| * T.path.rate g.ratioNode z.re
  have hφ0 : 0 ≤ φ0 := by
    by_contra hneg
    have hbound : |unit.arg| ≤ (ε / 4) * φ0 := by simpa [φ0, mul_assoc] using hunit_arg
    have hneg' : (ε / 4) * φ0 < 0 := mul_neg_of_pos_of_neg hε4 (lt_of_not_ge hneg)
    linarith [abs_nonneg unit.arg, hbound, hneg']
  have hunitφ : |unit.arg| ≤ (ε / 4) * φ0 := by
    simpa [φ0, mul_assoc] using hunit_arg
  have hImn : |Θn.im| ≤ ε' * φ0 := by
    simpa only [φ0, mul_assoc] using hΘn_im
  have hImd : |Θd.im| ≤ ε' * φ0 := by
    simpa only [φ0, mul_assoc] using hΘd_im
  have hargn : |(1 + Θn).arg| ≤ (ε / 7) * φ0 := by
    calc |(1 + Θn).arg| ≤ (8 / 7) * |Θn.im| := abs_arg_one_add_le Θn (hΘn_norm.trans hε'8)
      _ ≤ (8 / 7) * (ε' * φ0) := mul_le_mul_of_nonneg_left hImn (by norm_num)
      _ ≤ (8 / 7) * ((ε / 8) * φ0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε'ε hφ0) (by norm_num)
      _ = (ε / 7) * φ0 := by ring
  have hargd : |(1 + Θd).arg| ≤ (ε / 7) * φ0 := by
    calc |(1 + Θd).arg| ≤ (8 / 7) * |Θd.im| := abs_arg_one_add_le Θd (hΘd_norm.trans hε'8)
      _ ≤ (8 / 7) * (ε' * φ0) := mul_le_mul_of_nonneg_left hImd (by norm_num)
      _ ≤ (8 / 7) * ((ε / 8) * φ0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε'ε hφ0) (by norm_num)
      _ = (ε / 7) * φ0 := by ring
  have harg : |U.arg| ≤ ε * |z.im| * T.path.rate g.ratioNode z.re := by
    by_cases hbig : Real.pi ≤ ε * φ0
    · calc |U.arg| ≤ Real.pi := Complex.abs_arg_le_pi U
        _ ≤ ε * φ0 := hbig
        _ = ε * |z.im| * T.path.rate g.ratioNode z.re := by simp [φ0, mul_assoc]
    · have hsmall : ε * φ0 < Real.pi := lt_of_not_ge hbig
      have hsum : |unit.arg| + |(1 + Θn).arg| + |(1 + Θd).arg| ≤ (15 / 28) * (ε * φ0) := by
        have hcomb : (ε / 4) * φ0 + (ε / 7) * φ0 + (ε / 7) * φ0 = (15 / 28) * (ε * φ0) := by ring
        linarith [hunitφ, hargn, hargd]
      have hstrict : |unit.arg| + |(1 + Θn).arg| + |(1 + Θd).arg| < Real.pi := by
        have h15 : (15 / 28) * (ε * φ0) < Real.pi := by
          rcases eq_or_lt_of_le (mul_nonneg hε.le hφ0) with h0 | hpos
          · rw [← h0, mul_zero]
            exact Real.pi_pos
          · calc (15 / 28) * (ε * φ0) < 1 * (ε * φ0) :=
                mul_lt_mul_of_pos_right (by norm_num) hpos
              _ = ε * φ0 := one_mul _
              _ < Real.pi := hsmall
        linarith
      calc |U.arg| ≤ |unit.arg| + |(1 + Θn).arg| + |(1 + Θd).arg| :=
            abs_arg_mul_div_le hunit_ne hone_n hone_d hstrict
        _ ≤ (15 / 28) * (ε * φ0) := hsum
        _ ≤ 1 * (ε * φ0) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hε.le hφ0)
        _ = ε * |z.im| * T.path.rate g.ratioNode z.re := by simp [φ0, mul_assoc, one_mul]
  exact ⟨U, hfac, hlo, hhi, harg⟩

/-- On a meromorphic band, at the evaluated room points of any test with the chart rooms, of a request whose side weight exceeds `2` plus the extra weight, whose rooms lie in the chart domain, whose path follows the global free-node rules, whose anchor is at least minus an allowance and whose positive entering bands start within that allowance of the anchor, the retained ratio is regular and in the sector, and it is separated from its pole lattices with the permitted loss: the logarithm of the margin is at most the band growth plus the entering exceptional constant, and on the fringe at most the band growth. The constant is fixed before the request, the bounds of the test and the allowance; only the threshold depends on them. Source: `08-mixed.tex:129–140,579–613`; `02-flags.tex:627–633,793–836`. -/
theorem fastPreChart_pole_family (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m),
      g.leadingNode 1 < j →
        j ≤ g.ratioNode →
          ∃ (Ka : ℝ),
            0 ≤ Ka ∧
              ∀ (W : PacketRequest m n k b), 2 + fastExtraWeight g ≤ W.minimumSideWeight →
              ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (floor : ℝ),
                ∃ (H : RateThreshold m),
                  (∀ e ∈ H.comparisons, ChartComparison e) ∧
                    ∀ (T : PacketTest F n b W),
                      ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos)
                          ((fastExtension D).restrict κ.radius κ.radius_pos).domain M pw εm T →
                        FollowsFreeRules T.path →
                          -floor ≤ T.path.anchor →
                            (∀ (sign : Bool) (i : Fin m),
                                0 < i.val → T.path.anchor - floor ≤ (T.geometry.room sign i).start) →
                              ∀ (sign : Bool),
                                ∀ z ∈ (T.geometry.room sign j).domain,
                                  H.Ready T.path z.re →
                                  ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
                                    (∃ (p : ℤ),
                                        T.input z ∈
                                          (((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                                                    (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                                      κ.parameter ν false p)
                                                    (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude
                                                      κ.state κ.parameter ν false p)
                                                    (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p)
                                                    (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν false p)
                                                      (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude
                                                        κ.state κ.parameter ν false p))).restrictBall
                                                κ.radius κ.radius_pos).extractDomain
                                            j.val) →
                                      (fastPoleRatio g (fastExtension D)).Regular
                                          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val
                                            (T.input z)) ∧
                                        poleRatioSector (1 / 256)
                                            ((fastPoleRatio g (fastExtension D)).value
                                              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val
                                                (T.input z))) ∧
                                          ∃ (delta : ℝ),
                                            0 < delta ∧
                                              delta ≤ 1 ∧
                                                (fastPoleLattices S ν).Separated
                                                    ((fastPoleRatio g (fastExtension D)).value
                                                      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt
                                                        j.val (T.input z)))
                                                    delta ∧
                                                  Real.log delta⁻¹ ≤
                                                      Ka * ((T.geometry.determination sign j).scale j z).re +
                                                        Ka * T.path.enteringExceptional j ∧
                                                    (z ∈ (T.geometry.room sign j).fringe →
                                                      Real.log delta⁻¹ ≤
                                                        Ka * ((T.geometry.determination sign j).scale j z).re) := by
  intro ν hν j hlj hjk
  have hj : 0 < j.val :=
    lt_of_le_of_lt (Nat.zero_le (g.leadingNode 1).val) (Fin.lt_iff_val_lt_val.mp hlj)
  have hV := ratioShape_for_pole_family h g Φ κ ν hν j hlj hjk
  obtain ⟨Ka, hKa, hmargin⟩ :=
    poleAngular_of_ratioShape_free hj hjk hV (fastPoleLattices S ν)
  refine ⟨Ka, hKa, fun W hW M pw εm floor => ?_⟩
  obtain ⟨H₁, hH₁, h₁⟩ := hmargin W hW M pw εm floor
  obtain ⟨H₂, hH₂, h₂⟩ :=
    poleSector_of_ratioShape hjk hV (r := (1 : ℝ) / 256) (by norm_num) W hW M pw εm
  refine ⟨thresholdJoin H₁ H₂, thresholdJoin_comparisons hH₁ hH₂, ?_⟩
  intro T hT hFR hanchor hstart sign z hz hready hrooms hex
  rw [ready_thresholdJoin] at hready
  obtain ⟨p, hp⟩ := hex
  obtain ⟨-, -, -, -, -, -, hst, -⟩ := hp.2.1
  exact ⟨(hst rfl).1, h₂ T hT sign z hz hready.2 hrooms,
    h₁ T hT hFR hanchor hstart sign z hz hready.1 hrooms⟩

end Hilbert16.MixedLayers
