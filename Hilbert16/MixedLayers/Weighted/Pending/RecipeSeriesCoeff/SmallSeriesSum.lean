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
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.SmallBasic
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# The stage-true small-damping value as a series of residue terms
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The other clock of the dominant clock zero is clock one. -/
private theorem smallSum_other_zero : otherMixedClock 0 = 1 := by
  simp [otherMixedClock]

/-- The leading coefficients are positive. -/
private theorem smallSum_lead_pos {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (j : Fin 2) : 0 < g.leadingCoeff j :=
  g.leading_pos j

/-- The ratio unit is analytic on the ordinary domain of a chart with the chart extension. -/
private theorem smallSum_ratioUnit_analytic {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 0) (Y : MixedChartData A E) :
    AnalyticOnNhd ℂ (g.ratioUnit E) Y.ordinaryDomain := by
  have hE : Y.ordinaryDomain ⊆ E.domain := by
    intro w hw
    have hw' : w ∈ E.domain ∩ (Y.clock 0).domain ∩ (Y.clock 1).domain ∩
        ⋂ j, (Y.bounded j).domain := by simpa [MixedChartData.ordinaryDomain] using hw
    rcases hw' with ⟨⟨⟨hE, _⟩, _⟩, _⟩
    exact hE
  have h0 := (E.background_analytic (g.leadingNode 0)).mono hE
  have h1 := (E.background_analytic (g.leadingNode (otherMixedClock 0))).mono hE
  have hr := (E.background_analytic g.ratioNode).mono hE
  have hexp : AnalyticOnNhd ℂ (fun w => Complex.exp
      (E.background w (g.leadingNode 0) - E.background w (g.leadingNode (otherMixedClock 0)) -
        E.background w g.ratioNode)) Y.ordinaryDomain := by
    exact (h0.sub h1 |>.sub hr).cexp
  have hconst : AnalyticOnNhd ℂ
      (fun _ : ComplexSpace n => ((g.leadingCoeff 0 / g.leadingCoeff (otherMixedClock 0) : ℝ) : ℂ))
      Y.ordinaryDomain := analyticOnNhd_const
  change AnalyticOnNhd ℂ (fun w : ComplexSpace n =>
    ((g.leadingCoeff 0 / g.leadingCoeff (otherMixedClock 0) : ℝ) : ℂ) *
      Complex.exp (E.background w (g.leadingNode 0) -
        E.background w (g.leadingNode (otherMixedClock 0)) - E.background w g.ratioNode))
    Y.ordinaryDomain
  exact hconst.mul hexp

/-- The box lies in the ordinary domain of the chart data. -/
private theorem smallSum_box_mem {A : PrimitiveFlagMap (.mixed S C) D} {G : MixedTreeCoefficients S}
    {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G) {w : ComplexSpace n}
    (hw : w ∈ κ.box) : w ∈ (fastChartData A).ordinaryDomain :=
  ((MixedChartData.mem_restrict_ordinaryDomain (fastChartData A) κ.radius κ.radius_pos).1
    (κ.box_sub hw).1).1

/-- On the box the ratio unit clears the floor `2048 κ.cutoff`. -/
private theorem smallSum_ratioUnit_floor {A : PrimitiveFlagMap (.mixed S C) D}
    {G : MixedTreeCoefficients S} {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G)
    {w : ComplexSpace n} (hw : w ∈ κ.box) :
    2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) w‖ := by
  have hb1 := κ.box_background w hw (g.leadingNode 0)
  have hb2 := κ.box_background w hw (g.leadingNode (otherMixedClock 0))
  have hbk := κ.box_background w hw g.ratioNode
  have hre : -3 * κ.backgroundBound ≤
      ((fastExtension D).background w (g.leadingNode 0) -
        (fastExtension D).background w (g.leadingNode (otherMixedClock 0)) -
        (fastExtension D).background w g.ratioNode).re := by
    have e1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hb1)
    have e2 := abs_le.1 ((Complex.abs_re_le_norm _).trans hb2)
    have e3 := abs_le.1 ((Complex.abs_re_le_norm _).trans hbk)
    rw [Complex.sub_re, Complex.sub_re]
    linarith [e1.1, e2.2, e3.2]
  have hlead : 0 < g.leadingCoeff 0 := smallSum_lead_pos g 0
  have hlead1 : 0 < g.leadingCoeff (otherMixedClock 0) := smallSum_lead_pos g _
  have hc : 0 ≤ g.leadingCoeff 0 / g.leadingCoeff (otherMixedClock 0) :=
    div_nonneg hlead.le hlead1.le
  have hnorm : ‖g.ratioUnit (fastExtension D) w‖ =
      g.leadingCoeff 0 / g.leadingCoeff (otherMixedClock 0) *
        Real.exp ((fastExtension D).background w (g.leadingNode 0) -
          (fastExtension D).background w (g.leadingNode (otherMixedClock 0)) -
          (fastExtension D).background w g.ratioNode).re := by
    unfold MixedUnbalancedGeometry.ratioUnit
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  have hfin : g.leadingCoeff 0 / g.leadingCoeff (otherMixedClock 0) *
      Real.exp (-3 * κ.backgroundBound) ≤
      g.leadingCoeff 0 / g.leadingCoeff (otherMixedClock 0) *
        Real.exp ((fastExtension D).background w (g.leadingNode 0) -
          (fastExtension D).background w (g.leadingNode (otherMixedClock 0)) -
          (fastExtension D).background w g.ratioNode).re :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hre) hc
  have hcs : 4096 * κ.cutoff ≤ g.leadingCoeff 0 / g.leadingCoeff (otherMixedClock 0) *
      Real.exp (-3 * κ.backgroundBound) := by
    rw [smallSum_other_zero]
    exact κ.cutoff_small
  rw [hnorm]
  linarith [κ.cutoff_pos]

/-- The correction `θ_c` is at most `1/4` on the small arguments. -/
private theorem smallSum_theta_norm_le {A : PrimitiveFlagMap (.mixed S C) D} {G : MixedTreeCoefficients S}
    {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G) (c : Fin 2)
    {z : Fin (Fintype.card (FastSlotIndex g)) → ℂ} (hz : ∀ t, ‖z t‖ < 2 * κ.slot) :
    ‖smallTheta g c z‖ ≤ 1 / 4 := by
  have hslot := κ.slot_small
  have hpos := κ.slot_pos
  have hsum : ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ ≤
      ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by
    apply Finset.sum_le_sum
    intro s _
    fin_cases c <;> simp [norm_nonneg]
  have hS : κ.slot * ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) ≤ 1 / 8 := by
    have h1 : κ.slot * (1 + ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) =
        κ.slot + κ.slot * ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by
      ring
    linarith
  have hterm : ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖ ≤
      (∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖) * (2 * κ.slot) := by
    calc ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖
        ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖ := norm_sum_le _ _
      _ ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ * (2 * κ.slot) := by
          apply Finset.sum_le_sum
          intro t _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hz t).le (norm_nonneg _)
      _ = (∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖) * (2 * κ.slot) := by
          rw [← Finset.sum_mul]
          congr 1
          exact Equiv.sum_comp (fastSlotEquiv g).symm (fun s : FastSlotIndex g => ‖fastThetaCoeff g c s.1‖)
  unfold smallTheta
  refine hterm.trans ?_
  have hS2 : 0 ≤ 2 * κ.slot := by linarith
  have hsum' := mul_le_mul_of_nonneg_right hsum hS2
  have hexp : (∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) * (2 * κ.slot) =
      2 * (κ.slot * ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) := by
    ring
  linarith

/-- The coordinates of the small arguments are analytic. -/
private theorem smallSum_coord_analytic {N : ℕ} (t : Fin N) (z : Fin N → ℂ) :
    AnalyticAt ℂ (fun w : Fin N → ℂ => w t) z :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) t).analyticAt z

/-- The correction `θ_c` is analytic in the small arguments. -/
private theorem smallSum_theta_analytic {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (c : Fin 2) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    AnalyticAt ℂ (fun w : Fin (Fintype.card (FastSlotIndex g)) → ℂ => smallTheta g c w) z := by
  unfold smallTheta
  apply Finset.analyticAt_fun_sum Finset.univ
  intro t _
  exact analyticAt_const.mul (smallSum_coord_analytic t z)

/-- The inverse ratio with its two correction factors written out. -/
private theorem smallSum_inverseRatio_eq {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    smallInverseRatio g (fastExtension D) y =
      y.1 (fastSlotEquiv g ⟨.inverse, trivial⟩) * (1 + smallTheta g (otherMixedClock 0) y.1) /
        ((g.ratioUnit (fastExtension D)) y.2 * (1 + smallTheta g 0 y.1)) := rfl

/-- The factor `1 + θ` lies in the annulus `3/4 ≤ ‖·‖ ≤ 5/4`. -/
private theorem smallSum_one_add_bounds {θ : ℂ} (h : ‖θ‖ ≤ 1 / 4) :
    3 / 4 ≤ ‖1 + θ‖ ∧ ‖1 + θ‖ ≤ 5 / 4 := by
  constructor
  · have := norm_sub_norm_le (1 : ℂ) (-θ)
    simp only [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  · have := norm_add_le (1 : ℂ) θ
    simp only [norm_one] at this
    linarith

/-- The inverse ratio is analytic at a small point whose box point has a nonvanishing denominator. -/
private theorem smallSum_inverseRatio_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    {G : MixedTreeCoefficients S} {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G)
    (x : SmallActionPoint g) (hz : ∀ t, ‖x.1.1 t‖ < 2 * κ.slot) (hb : x.1.2 ∈ κ.box) :
    AnalyticAt ℂ (fun x : SmallActionPoint g => smallInverseRatio g (fastExtension D) x.1) x := by
  have hz1 : AnalyticAt ℂ (fun x : SmallActionPoint g => x.1.1) x :=
    analyticAt_fst.comp analyticAt_fst
  have hb1 : AnalyticAt ℂ (fun x : SmallActionPoint g => x.1.2) x :=
    analyticAt_snd.comp analyticAt_fst
  have hunit : AnalyticAt ℂ (fun x : SmallActionPoint g => (g.ratioUnit (fastExtension D)) x.1.2) x :=
    (smallSum_ratioUnit_analytic g (fastChartData A) x.1.2 (smallSum_box_mem κ hb)).comp
      (f := fun y : SmallActionPoint g => y.1.2) hb1
  have hθ0 : AnalyticAt ℂ (fun x : SmallActionPoint g => 1 + smallTheta g 0 x.1.1) x :=
    analyticAt_const.add
      ((smallSum_theta_analytic g 0 x.1.1).comp (f := fun y : SmallActionPoint g => y.1.1) hz1)
  have hθ1 : AnalyticAt ℂ (fun x : SmallActionPoint g => 1 + smallTheta g (otherMixedClock 0) x.1.1) x :=
    analyticAt_const.add
      ((smallSum_theta_analytic g (otherMixedClock 0) x.1.1).comp (f := fun y : SmallActionPoint g => y.1.1) hz1)
  have hcoord : AnalyticAt ℂ (fun x : SmallActionPoint g => x.1.1 (fastSlotEquiv g ⟨.inverse, trivial⟩)) x :=
    (smallSum_coord_analytic (fastSlotEquiv g ⟨.inverse, trivial⟩) x.1.1).comp
      (f := fun y : SmallActionPoint g => y.1.1) hz1
  have hθ0le : ‖smallTheta g 0 x.1.1‖ ≤ 1 / 4 := smallSum_theta_norm_le κ 0 hz
  have hunitpos : 0 < ‖g.ratioUnit (fastExtension D) x.1.2‖ :=
    lt_trans (by linarith [κ.cutoff_pos]) (smallSum_ratioUnit_floor κ hb)
  have hden0 : g.ratioUnit (fastExtension D) x.1.2 * (1 + smallTheta g 0 x.1.1) ≠ 0 := by
    apply mul_ne_zero
    · exact fun h => by simp [h] at hunitpos
    · intro h
      have := (smallSum_one_add_bounds hθ0le).1
      rw [show (1 : ℂ) + smallTheta g 0 x.1.1 = 0 from h] at this
      norm_num at this
  have hfun : (fun x : SmallActionPoint g => smallInverseRatio g (fastExtension D) x.1) =
      fun x => (x.1.1 (fastSlotEquiv g ⟨.inverse, trivial⟩) * (1 + smallTheta g (otherMixedClock 0) x.1.1)) *
        (g.ratioUnit (fastExtension D) x.1.2 * (1 + smallTheta g 0 x.1.1))⁻¹ := by
    funext x'
    rw [smallSum_inverseRatio_eq, div_eq_mul_inv]
  rw [hfun]
  exact (hcoord.mul hθ1).mul ((hunit.mul hθ0).inv hden0)

/-- The inverse ratio is bounded by `1 / κ.cutoff` on the small region. -/
private theorem smallSum_inverseRatio_norm_le {A : PrimitiveFlagMap (.mixed S C) D}
    {G : MixedTreeCoefficients S} {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G)
    (x : SmallActionPoint g) (hz : ∀ t, ‖x.1.1 t‖ < 2 * κ.slot) (hb : x.1.2 ∈ κ.box) :
    ‖smallInverseRatio g (fastExtension D) x.1‖ ≤ 1 / κ.cutoff := by
  have hcut := κ.cutoff_pos
  have hunit := smallSum_ratioUnit_floor κ hb
  have hθ0le : ‖smallTheta g 0 x.1.1‖ ≤ 1 / 4 := smallSum_theta_norm_le κ 0 hz
  have hθ1le : ‖smallTheta g (otherMixedClock 0) x.1.1‖ ≤ 1 / 4 := smallSum_theta_norm_le κ _ hz
  have hb0 := (smallSum_one_add_bounds hθ0le)
  have hb1 := (smallSum_one_add_bounds hθ1le)
  have hzi : ‖x.1.1 (fastSlotEquiv g ⟨.inverse, trivial⟩)‖ ≤ 1 / 8 := by
    have := hz (fastSlotEquiv g ⟨.inverse, trivial⟩)
    linarith [κ.slot_le]
  rw [smallSum_inverseRatio_eq, norm_div, norm_mul, norm_mul]
  have hA : ‖x.1.1 (fastSlotEquiv g ⟨.inverse, trivial⟩)‖ * ‖1 + smallTheta g (otherMixedClock 0) x.1.1‖
      ≤ 5 / 32 := by
    have := mul_le_mul hzi hb1.2 (norm_nonneg _) (by norm_num)
    linarith
  have hB : 1536 * κ.cutoff ≤ ‖g.ratioUnit (fastExtension D) x.1.2‖ * ‖1 + smallTheta g 0 x.1.1‖ := by
    have := mul_le_mul (le_of_lt hunit) hb0.1 (by linarith) (by linarith)
    linarith
  have hpos : 0 < ‖g.ratioUnit (fastExtension D) x.1.2‖ * ‖1 + smallTheta g 0 x.1.1‖ := by
    have : 0 < 1536 * κ.cutoff := by linarith
    linarith
  rw [div_le_iff₀ hpos]
  calc ‖x.1.1 (fastSlotEquiv g ⟨.inverse, trivial⟩)‖ * ‖1 + smallTheta g (otherMixedClock 0) x.1.1‖
      ≤ 5 / 32 := hA
    _ ≤ 1536 := by norm_num
    _ = 1 / κ.cutoff * (1536 * κ.cutoff) := by field_simp
    _ ≤ 1 / κ.cutoff * (‖g.ratioUnit (fastExtension D) x.1.2‖ * ‖1 + smallTheta g 0 x.1.1‖) :=
        mul_le_mul_of_nonneg_left hB (by positivity)

/-- The constant of the clock-power prefactor of clock power `l`. -/
private noncomputable def smallSum_KP {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ν : ℝ) (l : ℕ) : ℝ :=
  (g.leadingCoeff 0 * (5 / 4)) ^ (l + mixedSmallInverseShift S ν) *
    ((4 / 3) / g.leadingCoeff (otherMixedClock 0)) ^ mixedSmallInverseShift S ν

/-- The Cauchy constant of the separated coefficients at slow index `e`. -/
private noncomputable def smallSum_Cc (G : MixedTreeCoefficients S) (ν : ℝ) (e : ℤ) : ℝ :=
  max (2 * ∑' T : OrderedMixedTree S, mixedSmallSeparatedMajorant G ν e T) 0

/-- The Cauchy constant is nonnegative. -/
private theorem smallSum_Cc_nonneg {G : MixedTreeCoefficients S} (ν : ℝ) (e : ℤ) :
    0 ≤ smallSum_Cc G ν e :=
  le_max_right _ _

/-- The clock-power constant is nonnegative. -/
private theorem smallSum_KP_nonneg {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ν : ℝ) (l : ℕ) : 0 ≤ smallSum_KP g ν l := by
  unfold smallSum_KP
  have h0 := smallSum_lead_pos g 0
  have h1 := smallSum_lead_pos g (otherMixedClock 0)
  exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (div_nonneg (by norm_num) h1.le) _)

/-- The bound of a term of index `(l, q, m')` through the constant of the clock power and inverse-ratio degree. -/
private noncomputable def smallSum_K {A : PrimitiveFlagMap (.mixed S C) D} {G : MixedTreeCoefficients S}
    {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G) (ν : ℝ) (Q l q : ℕ) : ℝ :=
  if l < mixedSmallClusterBound S ν ∧ q ≤ Q then
    smallSum_KP g ν l * smallSum_Cc G ν (mixedSmallInverseIndex S ν q) * (1 / κ.cutoff) ^ q
  else 0

/-- A small slot coordinate has norm at most `1/8`. -/
private theorem smallSum_slot_norm_le {A : PrimitiveFlagMap (.mixed S C) D} {G : MixedTreeCoefficients S}
    {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G) (s : FastSlot m) (hs : s.Valid g)
    (x : SmallActionPoint g) (hz : ∀ t, ‖x.1.1 t‖ < 2 * κ.slot) :
    ‖fastSlotAt g x.1.1 s hs‖ ≤ 1 / 8 := by
  have := hz (fastSlotEquiv g ⟨s, hs⟩)
  unfold fastSlotAt
  linarith [κ.slot_le]

/-- The correction factor `1 + θ_c` is nonzero on the small arguments. -/
private theorem smallSum_one_add_ne {A : PrimitiveFlagMap (.mixed S C) D} {G : MixedTreeCoefficients S}
    {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G) (c : Fin 2)
    {z : Fin (Fintype.card (FastSlotIndex g)) → ℂ} (hz : ∀ t, ‖z t‖ < 2 * κ.slot) :
    (1 : ℂ) + smallTheta g c z ≠ 0 := by
  intro h
  have := (smallSum_one_add_bounds (smallSum_theta_norm_le κ c hz)).1
  rw [h, norm_zero] at this
  norm_num at this

/-- The clock-power prefactor is analytic on the small region. -/
private theorem smallSum_clockPrefactor_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    {G : MixedTreeCoefficients S} {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G)
    (ν : ℝ) (l : ℕ) (x : SmallActionPoint g) (hz : ∀ t, ‖x.1.1 t‖ < 2 * κ.slot) :
    AnalyticAt ℂ (fun x : SmallActionPoint g => smallClockPrefactor g ν l x.1.1) x := by
  have hz1 : AnalyticAt ℂ (fun x : SmallActionPoint g => x.1.1) x :=
    analyticAt_fst.comp analyticAt_fst
  have hA0 : AnalyticAt ℂ (fun x : SmallActionPoint g =>
      ((g.leadingCoeff 0 : ℝ) : ℂ) * (1 + smallTheta g 0 x.1.1)) x :=
    analyticAt_const.mul
      (analyticAt_const.add ((smallSum_theta_analytic g 0 x.1.1).comp
        (f := fun y : SmallActionPoint g => y.1.1) hz1))
  have hA1 : AnalyticAt ℂ (fun x : SmallActionPoint g =>
      ((g.leadingCoeff (otherMixedClock 0) : ℝ) : ℂ) * (1 + smallTheta g (otherMixedClock 0) x.1.1)) x :=
    analyticAt_const.mul
      (analyticAt_const.add ((smallSum_theta_analytic g (otherMixedClock 0) x.1.1).comp
        (f := fun y : SmallActionPoint g => y.1.1) hz1))
  have hzl : AnalyticAt ℂ (fun x : SmallActionPoint g => fastSlotAt g x.1.1 (.leadInverse 0) trivial) x :=
    (smallSum_coord_analytic (fastSlotEquiv g ⟨.leadInverse 0, trivial⟩) x.1.1).comp
      (f := fun y : SmallActionPoint g => y.1.1) hz1
  have hzo : AnalyticAt ℂ (fun x : SmallActionPoint g =>
      fastSlotAt g x.1.1 (.leadInverse (otherMixedClock 0)) trivial) x :=
    (smallSum_coord_analytic (fastSlotEquiv g ⟨.leadInverse (otherMixedClock 0), trivial⟩) x.1.1).comp
      (f := fun y : SmallActionPoint g => y.1.1) hz1
  have hne : ((g.leadingCoeff (otherMixedClock 0) : ℝ) : ℂ) * (1 + smallTheta g (otherMixedClock 0) x.1.1) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (smallSum_lead_pos g _).ne')
      (smallSum_one_add_ne κ _ hz)
  have hinv := hA1.inv hne
  unfold smallClockPrefactor
  exact ((hA0.pow _).mul (hzl.pow _)).mul ((hinv.mul hzo).pow _)

/-- The clock-power prefactor is bounded on the small region. -/
private theorem smallSum_clockPrefactor_norm_le {A : PrimitiveFlagMap (.mixed S C) D}
    {G : MixedTreeCoefficients S} {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G)
    (ν : ℝ) (l : ℕ) (x : SmallActionPoint g) (hz : ∀ t, ‖x.1.1 t‖ < 2 * κ.slot) :
    ‖smallClockPrefactor g ν l x.1.1‖ ≤ smallSum_KP g ν l := by
  unfold smallSum_KP smallClockPrefactor
  have hA0 := smallSum_lead_pos g 0
  have hA1 := smallSum_lead_pos g (otherMixedClock 0)
  have hθ0 := smallSum_one_add_bounds (smallSum_theta_norm_le κ 0 hz)
  have hθ1 := smallSum_one_add_bounds (smallSum_theta_norm_le κ (otherMixedClock 0) hz)
  have na : ‖((g.leadingCoeff 0 : ℝ) : ℂ) * (1 + smallTheta g 0 x.1.1)‖ ≤ g.leadingCoeff 0 * (5 / 4) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA0.le]
    exact mul_le_mul_of_nonneg_left hθ0.2 hA0.le
  have nz0 : ‖fastSlotAt g x.1.1 (.leadInverse 0) trivial‖ ≤ 1 := by
    have := smallSum_slot_norm_le κ (.leadInverse 0) trivial x hz
    linarith
  have hc : ‖(((g.leadingCoeff (otherMixedClock 0) : ℝ) : ℂ) *
      (1 + smallTheta g (otherMixedClock 0) x.1.1))⁻¹ *
        fastSlotAt g x.1.1 (.leadInverse (otherMixedClock 0)) trivial‖ ≤
      (4 / 3) / g.leadingCoeff (otherMixedClock 0) := by
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA1.le]
    have hzo := smallSum_slot_norm_le κ (.leadInverse (otherMixedClock 0)) trivial x hz
    have hpos : 0 < g.leadingCoeff (otherMixedClock 0) * ‖1 + smallTheta g (otherMixedClock 0) x.1.1‖ :=
      mul_pos hA1 (by linarith [hθ1.1])
    have hinv : (g.leadingCoeff (otherMixedClock 0) * ‖1 + smallTheta g (otherMixedClock 0) x.1.1‖)⁻¹ ≤
        (4 / 3) / g.leadingCoeff (otherMixedClock 0) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hpos hA1]
      nlinarith [mul_le_mul_of_nonneg_left hθ1.1 hA1.le]
    calc (g.leadingCoeff (otherMixedClock 0) * ‖1 + smallTheta g (otherMixedClock 0) x.1.1‖)⁻¹ *
          ‖fastSlotAt g x.1.1 (.leadInverse (otherMixedClock 0)) trivial‖
        ≤ (g.leadingCoeff (otherMixedClock 0) * ‖1 + smallTheta g (otherMixedClock 0) x.1.1‖)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (4 / 3) / g.leadingCoeff (otherMixedClock 0) := by rw [mul_one]; exact hinv
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  have ha := pow_le_pow_left₀ (norm_nonneg _) na (l + mixedSmallInverseShift S ν)
  have hb : ‖fastSlotAt g x.1.1 (.leadInverse 0) trivial‖ ^
      (smallLeadPower S ν - (l + mixedSmallInverseShift S ν)) ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) nz0
  have hc' := pow_le_pow_left₀ (norm_nonneg _) hc (mixedSmallInverseShift S ν)
  have hX : 0 ≤ g.leadingCoeff 0 * (5 / 4) := by linarith
  calc _ ≤ (g.leadingCoeff 0 * (5 / 4)) ^ (l + mixedSmallInverseShift S ν) * 1 *
        ((4 / 3) / g.leadingCoeff (otherMixedClock 0)) ^ mixedSmallInverseShift S ν :=
        mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity)) hc' (by positivity) (by positivity)
    _ = _ := by ring

/-- The charge argument is analytic on the small region. -/
private theorem smallSum_charge_analyticAt {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 0}
    (ν : ℝ) (x : SmallActionPoint g) :
    AnalyticAt ℂ (fun x : SmallActionPoint g => smallChargeFactor g ν x.1.1) x := by
  by_cases h0 : ν = 0
  · simp only [smallChargeFactor, h0, ↓reduceIte]
    exact analyticAt_const
  · simp only [smallChargeFactor, h0, ↓reduceIte]
    exact (smallSum_coord_analytic (fastSlotEquiv g ⟨.charge, trivial⟩) x.1.1).comp
      (f := fun y : SmallActionPoint g => y.1.1) (analyticAt_fst.comp analyticAt_fst)

/-- The charge argument is bounded by one on the small region. -/
private theorem smallSum_charge_norm_le {A : PrimitiveFlagMap (.mixed S C) D} {G : MixedTreeCoefficients S}
    {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G) (ν : ℝ)
    (x : SmallActionPoint g) (hz : ∀ t, ‖x.1.1 t‖ < 2 * κ.slot) :
    ‖smallChargeFactor g ν x.1.1‖ ≤ 1 := by
  by_cases h0 : ν = 0
  · simp only [smallChargeFactor, h0, ↓reduceIte, norm_one, le_refl]
  · simp only [smallChargeFactor, h0, ↓reduceIte]
    have := smallSum_slot_norm_le κ (.charge) trivial x hz
    linarith

/-- The shift argument `D` is analytic on the small region. -/
private theorem smallSum_shift_analyticAt {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 0}
    (x : SmallActionPoint g) :
    AnalyticAt ℂ (fun x : SmallActionPoint g => fastSlotAt g x.1.1 .shift trivial) x :=
  (smallSum_coord_analytic (fastSlotEquiv g ⟨.shift, trivial⟩) x.1.1).comp
    (f := fun y : SmallActionPoint g => y.1.1) (analyticAt_fst.comp analyticAt_fst)

/-- The free term is analytic on the small region. -/
private theorem smallSum_free_analyticAt {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 0}
    (ν : ℝ) (x : SmallActionPoint g) :
    AnalyticAt ℂ (fun x : SmallActionPoint g => smallFreeTerm S ν (fastSlotAt g x.1.1 .shift trivial) x.2) x := by
  have hD : AnalyticAt ℂ (fun x : SmallActionPoint g => fastSlotAt g x.1.1 .shift trivial) x :=
    smallSum_shift_analyticAt x
  have hpt : AnalyticAt ℂ (fun x : SmallActionPoint g => x.2.2.2.1) x :=
    analyticAt_fst.comp (f := fun y : SmallActionPoint g => y.2.2.2)
      (analyticAt_snd.comp (f := fun y : SmallActionPoint g => y.2.2)
        (analyticAt_snd.comp (f := fun y : SmallActionPoint g => y.2) analyticAt_snd))
  unfold smallFreeTerm
  by_cases h0 : ν = 0
  · simp only [h0, ↓reduceIte]
    by_cases hd : S.damped
    · simp only [hd, ↓reduceIte]
      exact (hD.pow _).mul hpt
    · simp only [hd, ↓reduceIte]
      exact analyticAt_const.mul hpt
  · simp only [h0, ↓reduceIte]
    exact analyticAt_const

/-- The free term is bounded by the state coordinate of the coefficient point. -/
private theorem smallSum_free_norm_le (ν : ℝ) (Dv : ℂ) (hD : ‖Dv‖ ≤ 1) (pt : MixedCoefficientPoint S) :
    ‖smallFreeTerm S ν Dv pt‖ ≤ ‖pt.2.2.1‖ := by
  unfold smallFreeTerm
  by_cases h0 : ν = 0
  · by_cases hd : S.damped
    · simp only [h0, hd, ↓reduceIte, norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hD)
    · simp only [h0, hd, Bool.false_eq_true, ↓reduceIte, norm_mul, norm_one, one_mul, le_refl]
  · simp only [h0, ↓reduceIte, norm_zero]
    exact norm_nonneg _

/-- The state coordinate of a point in the ordinary coefficient box is bounded. -/
private theorem smallSum_state_bound {G : MixedTreeCoefficients S} (lamRoom : ℝ) :
    ∃ Bf : ℝ, ∀ pt ∈ mixedSmallCoefficientRoom G lamRoom, ‖pt.2.2.1‖ ≤ Bf := by
  refine ⟨‖(S.stateCenter : ℂ)‖ + 2 * G.inputRadius / lamRoom, fun pt hpt => ?_⟩
  simp only [mixedSmallCoefficientRoom, mixedCoefficientBox, Set.mem_setOf_eq] at hpt
  obtain ⟨-, -, h3, -⟩ := hpt
  have := norm_sub_norm_le pt.2.2.1 (S.stateCenter : ℂ)
  linarith

/-- The Taylor coefficients of the small-damping series are bounded by the Cauchy estimate. -/
private theorem smallSum_taylor_norm_le {G : MixedTreeCoefficients S} {lamRoom : ℝ}
    (X : MixedSmallChargeFunctions G lamRoom) (ν : ℝ) (hν0 : 0 ≤ ν) (l : ℕ) (e : ℤ)
    {pt : MixedCoefficientPoint S} (hpt : pt ∈ mixedSmallCoefficientRoom G lamRoom) (m : ℕ) :
    ‖mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν m) l e pt‖ ≤
      smallSum_Cc G ν e * 4 ^ m := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => mixedSmallDampingSeries S ν l e (z, pt))
      (closure (Metric.ball (0 : ℂ) (1 / 4))) := by
    rw [closure_ball (0 : ℂ) (by norm_num)]
    intro z hz
    have hzn : ‖z‖ ≤ 1 / 4 := by simpa using hz
    have hmem : (z, pt) ∈ mixedSmallDampingRoom G lamRoom :=
      ⟨lt_of_le_of_lt hzn (by norm_num), hpt⟩
    have hA := X.analytic ν hν0 l e (z, pt) hmem
    have hd : DifferentiableAt ℂ (fun w : ℂ => (w, pt)) z :=
      differentiableAt_id.prodMk (differentiableAt_const pt)
    exact ((hA.differentiableAt).comp z hd).differentiableWithinAt
  have hcont := DifferentiableOn.diffContOnCl hdiff
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 4),
      ‖(fun z : ℂ => mixedSmallDampingSeries S ν l e (z, pt)) z‖ ≤ smallSum_Cc G ν e := by
    intro z hz
    have hzn : ‖z‖ = 1 / 4 := by simpa using hz
    have hmem : (z, pt) ∈ mixedSmallDampingRoom G lamRoom :=
      ⟨by rw [show ‖z‖ = 1 / 4 from hzn]; norm_num, hpt⟩
    exact (X.bounded ν hν0 l e (z, pt) hmem).trans (le_max_left _ _)
  have key := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
    (by norm_num : (0 : ℝ) < 1 / 4) hcont hbound
  have hcoef := X.coefficient ν hν0 l e pt hpt m
  rw [← hcoef, norm_div, Complex.norm_natCast]
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  calc ‖iteratedDeriv m (fun z : ℂ => mixedSmallDampingSeries S ν l e (z, pt)) 0‖ / (m.factorial : ℝ)
      ≤ ((m.factorial : ℝ) * smallSum_Cc G ν e / (1 / 4) ^ m) / (m.factorial : ℝ) := by
        gcongr
    _ = smallSum_Cc G ν e * 4 ^ m := by
        rw [show ((1 : ℝ) / 4) ^ m = 1 / 4 ^ m from by rw [one_div_pow]]
        field_simp <;> ring

/-- The value of a residue term is analytic on the small region. -/
private theorem smallSum_term_analyticAt {A : PrimitiveFlagMap (.mixed S C) D} {G : MixedTreeCoefficients S}
    {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G) (ν : ℝ) (Q : ℕ)
    (hT : ∀ (l : ℕ) (e : ℤ) (m' : ℕ), AnalyticOnNhd ℂ
      (mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν m') l e) (smallSeriesCoefficientRoom G))
    (i : Option (ℕ × ℕ × ℕ)) (x : SmallActionPoint g) (hz : ∀ t, ‖x.1.1 t‖ < 2 * κ.slot)
    (hb : x.1.2 ∈ κ.box) (hc : x.2 ∈ smallSeriesCoefficientRoom G) :
    AnalyticAt ℂ (fun x : SmallActionPoint g => smallSeriesTerm g (fastExtension D) ν Q i x) x := by
  rcases i with _ | ⟨l, q, m'⟩
  · exact smallSum_free_analyticAt ν x
  · by_cases hcond : l < mixedSmallClusterBound S ν ∧ q ≤ Q
    · simp only [smallSeriesTerm, hcond, and_self, ↓reduceIte]
      have hT' : AnalyticAt ℂ (fun x : SmallActionPoint g =>
          mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν m') l
            (mixedSmallInverseIndex S ν q) x.2) x :=
        (hT l (mixedSmallInverseIndex S ν q) m' x.2 hc).comp (f := fun y : SmallActionPoint g => y.2)
          analyticAt_snd
      exact (smallSum_charge_analyticAt ν x).mul
        (((smallSum_clockPrefactor_analyticAt κ ν l x hz).mul
          (hT'.mul ((smallSum_shift_analyticAt x).pow m'))).mul
          ((smallSum_inverseRatio_analyticAt κ x hz hb).pow q))
    · simp only [smallSeriesTerm, hcond, and_self, ↓reduceIte]
      exact analyticAt_const

/-- The residue term of index `(l, q, m')` is bounded by its constant times `2⁻ᵐ'`. -/
private theorem smallSum_term_norm_le {A : PrimitiveFlagMap (.mixed S C) D} {G : MixedTreeCoefficients S}
    {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G) (I : MixedSmallInputs G)
    (ν : ℝ) (hν0 : 0 ≤ ν) (Q l q m' : ℕ) (x : SmallActionPoint g) (hz : ∀ t, ‖x.1.1 t‖ < 2 * κ.slot)
    (hb : x.1.2 ∈ κ.box) (hc : x.2 ∈ smallSeriesCoefficientRoom G) :
    ‖smallSeriesTerm g (fastExtension D) ν Q (some (l, q, m')) x‖ ≤
      smallSum_K κ ν Q l q * (1 / 2 : ℝ) ^ m' := by
  by_cases hcond : l < mixedSmallClusterBound S ν ∧ q ≤ Q
  · simp only [smallSeriesTerm, hcond, and_self, ↓reduceIte, smallSum_K]
    have hχ := smallSum_charge_norm_le κ ν x hz
    have hP := smallSum_clockPrefactor_norm_le κ ν l x hz
    have hT := smallSum_taylor_norm_le I.charges ν hν0 l (mixedSmallInverseIndex S ν q) hc m'
    have hD := smallSum_slot_norm_le κ .shift trivial x hz
    have hh := smallSum_inverseRatio_norm_le κ x hz hb
    have hD' : ‖fastSlotAt g x.1.1 .shift trivial‖ ^ m' ≤ (1 / 8 : ℝ) ^ m' :=
      pow_le_pow_left₀ (norm_nonneg _) hD m'
    have hh' : ‖smallInverseRatio g (fastExtension D) x.1‖ ^ q ≤ (1 / κ.cutoff) ^ q :=
      pow_le_pow_left₀ (norm_nonneg _) hh q
    have hTD : ‖mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν m') l
        (mixedSmallInverseIndex S ν q) x.2 * fastSlotAt g x.1.1 .shift trivial ^ m'‖ ≤
        smallSum_Cc G ν (mixedSmallInverseIndex S ν q) * (1 / 2 : ℝ) ^ m' := by
      rw [norm_mul, norm_pow]
      calc _ ≤ (smallSum_Cc G ν (mixedSmallInverseIndex S ν q) * 4 ^ m') * (1 / 8 : ℝ) ^ m' :=
            mul_le_mul hT hD' (by positivity) (mul_nonneg (smallSum_Cc_nonneg ν _) (by positivity))
        _ = smallSum_Cc G ν (mixedSmallInverseIndex S ν q) * (1 / 2 : ℝ) ^ m' := by
            rw [mul_assoc, ← mul_pow]; norm_num
    rw [norm_mul, norm_mul, norm_mul, norm_pow]
    calc ‖smallChargeFactor g ν x.1.1‖ * (‖smallClockPrefactor g ν l x.1.1‖ *
          ‖mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν m') l
            (mixedSmallInverseIndex S ν q) x.2 * fastSlotAt g x.1.1 .shift trivial ^ m'‖ *
          ‖smallInverseRatio g (fastExtension D) x.1‖ ^ q)
        ≤ 1 * (smallSum_KP g ν l * (smallSum_Cc G ν (mixedSmallInverseIndex S ν q) * (1 / 2 : ℝ) ^ m') *
            (1 / κ.cutoff) ^ q) := by
          gcongr
          all_goals first
            | exact smallSum_KP_nonneg g ν l
            | exact mul_nonneg (smallSum_KP_nonneg g ν l) (mul_nonneg (smallSum_Cc_nonneg ν _) (by positivity))
            | positivity
      _ = smallSum_KP g ν l * smallSum_Cc G ν (mixedSmallInverseIndex S ν q) * (1 / κ.cutoff) ^ q *
            (1 / 2 : ℝ) ^ m' := by ring
  · simp [smallSeriesTerm, hcond, smallSum_K]

/-- The Option-indexed family sums to its `none` term plus the sum of the `some` terms. -/
private theorem smallSum_hasSum_option (F : Option (ℕ × ℕ × ℕ) → ℂ)
    (hF : Summable (fun p : ℕ × ℕ × ℕ => F (some p))) :
    HasSum F (F none + ∑' p : ℕ × ℕ × ℕ, F (some p)) := by
  have h1 : HasSum (fun i : Option (ℕ × ℕ × ℕ) => if i = none then F none else 0) (F none) :=
    hasSum_ite_eq none (F none)
  have h2 : HasSum (fun i : Option (ℕ × ℕ × ℕ) => Option.elim i 0 (fun p => F (some p)))
      (∑' p : ℕ × ℕ × ℕ, F (some p)) := by
    refine ((Option.some_injective (ℕ × ℕ × ℕ)).hasSum_iff ?_).1 hF.hasSum
    intro x hx
    cases x with
    | none => rfl
    | some y => exact absurd ⟨y, rfl⟩ hx
  convert h1.add h2 using 1
  funext i
  cases i <;> simp

/-- The coefficient of the clock power `l` and the inverse-ratio degree `q` in the residue sum. -/
private noncomputable def smallSum_Phi {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 0}
    (ν : ℝ) (l q : ℕ) (x : SmallActionPoint g) : ℂ :=
  smallChargeFactor g ν x.1.1 * smallClockPrefactor g ν l x.1.1 * smallInverseRatio g (fastExtension D) x.1 ^ q *
    mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν q) (fastSlotAt g x.1.1 .shift trivial, x.2)

/-- The sum of the `some` terms is the charge factor times the clock-power sums of the damping series. -/
private theorem smallSum_some_tsum {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 0}
    (ν : ℝ) (Q : ℕ) (x : SmallActionPoint g)
    (hsum : Summable (fun p : ℕ × ℕ × ℕ => smallSeriesTerm g (fastExtension D) ν Q (some p) x)) :
    ∑' p : ℕ × ℕ × ℕ, smallSeriesTerm g (fastExtension D) ν Q (some p) x =
      smallChargeFactor g ν x.1.1 * ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        smallClockPrefactor g ν l x.1.1 * ∑ q ∈ Finset.range (Q + 1),
          mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν q)
            (fastSlotAt g x.1.1 .shift trivial, x.2) * smallInverseRatio g (fastExtension D) x.1 ^ q := by
  have hfib : ∀ l q : ℕ, ∑' m : ℕ, smallSeriesTerm g (fastExtension D) ν Q (some (l, q, m)) x =
      if l < mixedSmallClusterBound S ν ∧ q ≤ Q then smallSum_Phi ν l q x else 0 := by
    intro l q
    by_cases hcond : l < mixedSmallClusterBound S ν ∧ q ≤ Q
    · rw [if_pos hcond]
      have hterm : ∀ m : ℕ, smallSeriesTerm g (fastExtension D) ν Q (some (l, q, m)) x =
          (smallChargeFactor g ν x.1.1 * smallClockPrefactor g ν l x.1.1 *
            smallInverseRatio g (fastExtension D) x.1 ^ q) *
          (mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν m) l
            (mixedSmallInverseIndex S ν q) x.2 * fastSlotAt g x.1.1 .shift trivial ^ m) := by
        intro m
        simp only [smallSeriesTerm, hcond, and_self, ↓reduceIte]
        ring
      simp only [hterm]
      rw [tsum_mul_left]
      rfl
    · rw [if_neg hcond]
      simp only [smallSeriesTerm, hcond, and_self, ↓reduceIte, tsum_zero]
  rw [Summable.tsum_prod' hsum (fun l => hsum.prod_factor l)]
  have hinner : ∀ l : ℕ, ∑' qm : ℕ × ℕ, smallSeriesTerm g (fastExtension D) ν Q (some (l, qm)) x =
      ∑' q : ℕ, ∑' m : ℕ, smallSeriesTerm g (fastExtension D) ν Q (some (l, q, m)) x := fun l =>
    Summable.tsum_prod' (hsum.prod_factor l) (fun q => (hsum.prod_factor l).prod_factor q)
  rw [tsum_congr hinner]
  simp only [hfib]
  have houter : ∀ l ∉ Finset.range (mixedSmallClusterBound S ν),
      (∑' q : ℕ, if l < mixedSmallClusterBound S ν ∧ q ≤ Q then smallSum_Phi ν l q x else 0) = 0 := by
    intro l hl
    have hl' : ¬ l < mixedSmallClusterBound S ν := fun h => hl (Finset.mem_range.2 h)
    simp [hl']
  rw [tsum_eq_sum houter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hl' : l < mixedSmallClusterBound S ν := Finset.mem_range.1 hl
  have hinn : ∀ q ∉ Finset.range (Q + 1),
      (if l < mixedSmallClusterBound S ν ∧ q ≤ Q then smallSum_Phi ν l q x else 0) = 0 := by
    intro q hq
    have hq' : ¬ q ≤ Q := fun h => hq (Finset.mem_range.2 (Nat.lt_succ_of_le h))
    simp [hq']
  rw [tsum_eq_sum hinn, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hq' : q ≤ Q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)
  simp only [hl', hq', and_self, if_true]
  unfold smallSum_Phi
  ring

/-- The stage-true small-damping value is the free term plus the clock-power sums of the residue series. -/
private theorem smallSum_base_eq {A : PrimitiveFlagMap (.mixed S C) D} {G : MixedTreeCoefficients S}
    {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G) (ν : ℝ) (hν : ν ∈ smallChargeSet S)
    (p : ℤ) (x : SmallActionPoint g) :
    smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν true p x.1 x.2 =
      smallFreeTerm S ν (fastSlotAt g x.1.1 .shift trivial) x.2 +
        smallChargeFactor g ν x.1.1 * ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
          smallClockPrefactor g ν l x.1.1 * ∑ q ∈ Finset.range (fastGevreyDegree κ.gevrey p + 1),
            mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν q)
              (fastSlotAt g x.1.1 .shift trivial, x.2) * smallInverseRatio g (fastExtension D) x.1 ^ q := by
  unfold smallBaseValueAt
  rw [if_pos hν]
  simp only [↓reduceIte, mixedSmallFullPolynomial]

set_option maxHeartbeats 1000000 in
/-- The residue constants are summable against the geometric weights `2⁻ᵐ'`. -/
private theorem smallSum_K_summable {A : PrimitiveFlagMap (.mixed S C) D} {G : MixedTreeCoefficients S}
    {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G) (ν : ℝ) (Q : ℕ) :
    Summable (fun q : ℕ × ℕ × ℕ => smallSum_K κ ν Q q.1 q.2.1 * (1 / 2 : ℝ) ^ q.2.2) := by
  have hK0 : ∀ l q, 0 ≤ smallSum_K κ ν Q l q := by
    intro l q
    unfold smallSum_K
    split_ifs
    · exact mul_nonneg (mul_nonneg (smallSum_KP_nonneg g ν l) (smallSum_Cc_nonneg ν _))
        (pow_nonneg (div_nonneg zero_le_one κ.cutoff_pos.le) _)
    · exact le_rfl
  have hsumK2 : Summable (fun r : ℕ × ℕ => smallSum_K κ ν Q r.1 r.2) := by
    refine summable_of_ne_finset_zero
      (s := Finset.range (mixedSmallClusterBound S ν) ×ˢ Finset.range (Q + 1)) ?_
    intro r hr
    have hc : ¬ (r.1 < mixedSmallClusterBound S ν ∧ r.2 ≤ Q) := by
      rintro ⟨h1, h2⟩
      exact hr (Finset.mem_product.2 ⟨Finset.mem_range.2 h1, Finset.mem_range.2 (Nat.lt_succ_of_le h2)⟩)
    unfold smallSum_K
    exact if_neg hc
  have hsumprod : Summable (fun r : (ℕ × ℕ) × ℕ => smallSum_K κ ν Q r.1.1 r.1.2 * (1 / 2 : ℝ) ^ r.2) :=
    Summable.mul_of_nonneg hsumK2 summable_geometric_two (fun r => hK0 r.1 r.2)
      (fun m => pow_nonneg (by norm_num) m)
  exact (Equiv.summable_iff (Equiv.prodAssoc ℕ ℕ ℕ)).1 hsumprod

/-- The bound of the residue family: the free term on `none`, the residue constants on `some`. -/
private noncomputable def smallSum_bound {A : PrimitiveFlagMap (.mixed S C) D} {G : MixedTreeCoefficients S}
    {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G) (ν : ℝ) (Q : ℕ) (Bf : ℝ)
    (i : Option (ℕ × ℕ × ℕ)) : ℝ :=
  (if i = none then Bf else 0) +
    Option.elim i 0 (fun q : ℕ × ℕ × ℕ => smallSum_K κ ν Q q.1 q.2.1 * (1 / 2 : ℝ) ^ q.2.2)

/-- The bound of the residue family is summable. -/
private theorem smallSum_bound_summable {A : PrimitiveFlagMap (.mixed S C) D} {G : MixedTreeCoefficients S}
    {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G) (ν : ℝ) (Q : ℕ) (Bf : ℝ) :
    Summable (smallSum_bound κ ν Q Bf) := by
  unfold smallSum_bound
  refine Summable.add (hasSum_ite_eq none Bf).summable ?_
  refine ((Option.some_injective (ℕ × ℕ × ℕ)).summable_iff ?_).mp (smallSum_K_summable κ ν Q)
  intro x hx
  cases x with
  | none => rfl
  | some y => exact absurd ⟨y, rfl⟩ hx

/-- Every residue term on the region is bounded by the family `smallSum_bound`. -/
private theorem smallSum_region_bound {A : PrimitiveFlagMap (.mixed S C) D} {G : MixedTreeCoefficients S}
    {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G) (I : MixedSmallInputs G) (ν : ℝ)
    (hν0 : 0 ≤ ν) (Q : ℕ) (Bf : ℝ) (hBf : ∀ pt ∈ smallSeriesCoefficientRoom G, ‖pt.2.2.1‖ ≤ Bf)
    (x : SmallActionPoint g) (hx : x ∈ smallSeriesRegion g κ) (i : Option (ℕ × ℕ × ℕ)) :
    ‖smallSeriesTerm g (fastExtension D) ν Q i x‖ ≤ smallSum_bound κ ν Q Bf i := by
  obtain ⟨hz, hb, hc⟩ := hx
  rcases i with _ | ⟨l, q, m⟩
  · have hD1 : ‖fastSlotAt g x.1.1 .shift trivial‖ ≤ 1 :=
      (smallSum_slot_norm_le κ .shift trivial x hz).trans (by norm_num)
    unfold smallSum_bound
    rw [if_pos rfl]
    show ‖smallFreeTerm S ν (fastSlotAt g x.1.1 .shift trivial) x.2‖ ≤ Bf + 0
    rw [add_zero]
    exact (smallSum_free_norm_le ν _ hD1 x.2).trans (hBf _ hc)
  · unfold smallSum_bound
    rw [if_neg (Option.some_ne_none _), zero_add]
    exact smallSum_term_norm_le κ I ν hν0 Q l q m x hz hb hc

/-- On the region, the residue series of the stage-true value has the sum `smallBaseValueAt`. -/
private theorem smallSum_region_hasSum {A : PrimitiveFlagMap (.mixed S C) D} {G : MixedTreeCoefficients S}
    {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G) (I : MixedSmallInputs G) (ν : ℝ)
    (hν0 : 0 ≤ ν) (hν : ν ∈ smallChargeSet S) (p : ℤ) (x : SmallActionPoint g)
    (hx : x ∈ smallSeriesRegion g κ) :
    HasSum (fun i => smallSeriesTerm g (fastExtension D) ν (fastGevreyDegree κ.gevrey p) i x)
      (smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν true p x.1 x.2) := by
  obtain ⟨hz, hb, hc⟩ := hx
  have hF : Summable (fun q : ℕ × ℕ × ℕ =>
      smallSeriesTerm g (fastExtension D) ν (fastGevreyDegree κ.gevrey p) (some q) x) :=
    Summable.of_norm_bounded (smallSum_K_summable κ ν (fastGevreyDegree κ.gevrey p))
      (fun q => smallSum_term_norm_le κ I ν hν0 _ q.1 q.2.1 q.2.2 x hz hb hc)
  have hval : smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν true p x.1 x.2 =
      smallSeriesTerm g (fastExtension D) ν (fastGevreyDegree κ.gevrey p) none x +
        ∑' q : ℕ × ℕ × ℕ, smallSeriesTerm g (fastExtension D) ν (fastGevreyDegree κ.gevrey p) (some q) x := by
    rw [smallSum_some_tsum _ _ x hF, smallSum_base_eq κ ν hν p x]
    rfl
  rw [hval]
  exact smallSum_hasSum_option _ hF

/-- **The stage-true small-damping value is the series of its residue terms.** On the region, the presentation value
of a charge `ν` at bin `p` after the bin transition is the sum of the free term and the residue terms of clock power below
the cluster bound and inverse-ratio degree at most the bin's truncation degree, each holomorphic on the region and bounded
there by a summable family. Source: `08-mixed.tex:525–553,691–705,737–768,1166–1183`. -/
theorem smallRecipeSeries_hasSum {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (ν : ℝ) (hν0 : 0 ≤ ν)
    (hν : ν ∈ smallChargeSet S) (p : ℤ)
    (hT : ∀ (l : ℕ) (e : ℤ) (m' : ℕ),
      AnalyticOnNhd ℂ (mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν m') l e)
        (smallSeriesCoefficientRoom G)) :
    ∃ u : Option (ℕ × ℕ × ℕ) → ℝ, Summable u ∧
      (∀ i, AnalyticOnNhd ℂ (smallSeriesTerm g (fastExtension D) ν (fastGevreyDegree κ.gevrey p) i)
        (smallSeriesRegion g κ)) ∧
      ∀ x ∈ smallSeriesRegion g κ,
        (∀ i, ‖smallSeriesTerm g (fastExtension D) ν (fastGevreyDegree κ.gevrey p) i x‖ ≤ u i) ∧
        HasSum (fun i => smallSeriesTerm g (fastExtension D) ν (fastGevreyDegree κ.gevrey p) i x)
          (smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν true p x.1 x.2) := by
  classical
  obtain ⟨Bf, hBf⟩ := smallSum_state_bound (G := G) (64 * mixedContourBase (mixedRoomData S))
  exact ⟨smallSum_bound κ ν (fastGevreyDegree κ.gevrey p) Bf, smallSum_bound_summable κ ν _ Bf,
    fun i x hx => smallSum_term_analyticAt κ ν _ hT i x hx.1 hx.2.1 hx.2.2,
    fun x hx => ⟨smallSum_region_bound κ I ν hν0 _ Bf hBf x hx, smallSum_region_hasSum κ I ν hν0 hν p x hx⟩⟩

end Hilbert16.MixedLayers
