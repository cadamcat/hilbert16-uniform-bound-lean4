import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleUnitNeZero
import Hilbert16.MixedLayers.Weighted.Pending.FastTrueAnalyticWide
import Hilbert16.MixedLayers.Weighted.Pending.FastWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
/-!
# Taylor coefficients of a fixed full-chart presentation value
-/

noncomputable section

open Hilbert16.AdditivePrimitives

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem fastCoefficientPoint_continuousOn {A : PrimitiveFlagMap (.mixed S C) D}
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

private def fastSliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem fastSliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    fastSliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [fastSliceDirs]

private theorem fastSliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (fastSliceDirs (n := n) (i :: w)) = fastSliceDirs w := by
  funext r
  change fastSliceDirs (n := n) (i :: w) r.succ = fastSliceDirs (n := n) w r
  simp [fastSliceDirs]

open scoped Topology

open scoped ContDiff in
private theorem fastProfileJet_slice_eq_iterated {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    complexProfileJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (fastSliceDirs word) := by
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
        fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (fastSliceDirs rest) := by
      filter_upwards [hopen.mem_nhds hX] with Z hZ
      exact ih hZ
    rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons, coordDeriv, hev.fderiv_eq]
    let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
      fun y => iteratedFDeriv ℂ rest.length v y (fastSliceDirs rest)
    have hg : DifferentiableAt ℂ g (X, c) :=
      hdiff.continuousMultilinear_apply_const (fastSliceDirs rest)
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
      hdiff.iteratedFDeriv_succ_apply_left' (m := fastSliceDirs (n := n) (i :: rest))
    rw [fastSliceDirs_cons_zero, fastSliceDirs_cons_tail] at hsucc
    dsimp only [g] at hchain
    rw [hchain]
    exact hsucc.symm

private theorem fastSmallTaylorCoeff_eq_slice_jet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [smallTaylorCoeff, ← hyeta]
  have h := fastProfileJet_slice_eq_iterated hroom hv y.2 (multiIndexList β)
    (hyeta.symm ▸ hy)
  unfold fastSliceDirs at h
  rw [← h]

private theorem fastSmallTaylorCoeff_norm_le {p n : ℕ}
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
  rw [fastSmallTaylorCoeff_eq_slice_jet hroom hv hy0.1 β]
  simpa [g, hpow, multiIndexList] using hjet

private theorem fastTaylorFixed_ratioUnit_lower_ball {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (w : ComplexSpace n)
    (hw : w ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius)) :
    g.leadingCoeff 1 / g.leadingCoeff 0 * Real.exp (-3 * κ.backgroundBound) ≤
      ‖g.ratioUnit (fastExtension D) w‖ := by
  have hball2 : w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.closedBall_subset_closedBall (by nlinarith [κ.radius_pos]) hw
  have hbg1 := κ.ball_background w hball2 (g.leadingNode 1)
  have hbg0 := κ.ball_background w hball2 (g.leadingNode 0)
  have hbgR := κ.ball_background w hball2 g.ratioNode
  have hRe1 : -κ.backgroundBound ≤
      ((fastExtension D).background w (g.leadingNode 1)).re :=
    neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hbg1)
  have hRe0 : ((fastExtension D).background w (g.leadingNode 0)).re ≤ κ.backgroundBound :=
    (Complex.re_le_norm _).trans hbg0
  have hReR : ((fastExtension D).background w g.ratioNode).re ≤ κ.backgroundBound :=
    (Complex.re_le_norm _).trans hbgR
  have hExp : -3 * κ.backgroundBound ≤
      ((fastExtension D).background w (g.leadingNode 1) -
        (fastExtension D).background w (g.leadingNode 0) -
        (fastExtension D).background w g.ratioNode).re := by
    simp only [Complex.sub_re]
    linarith
  have hratio : 0 < g.leadingCoeff 1 / g.leadingCoeff 0 :=
    div_pos (g.leading_pos 1) (g.leading_pos 0)
  have hlead1 : 0 < g.leadingCoeff 1 := by
    simpa [MixedUnbalancedGeometry.leadingCoeff] using g.leading_pos 1
  have hlead0 : 0 < g.leadingCoeff 0 := by
    simpa [MixedUnbalancedGeometry.leadingCoeff] using g.leading_pos 0
  calc
    g.leadingCoeff 1 / g.leadingCoeff 0 * Real.exp (-3 * κ.backgroundBound) ≤
        g.leadingCoeff 1 / g.leadingCoeff 0 * Real.exp
          ((fastExtension D).background w (g.leadingNode 1) -
            (fastExtension D).background w (g.leadingNode 0) -
            (fastExtension D).background w g.ratioNode).re :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) hratio.le
    _ = ‖g.ratioUnit (fastExtension D) w‖ := by
      rw [MixedUnbalancedGeometry.ratioUnit]
      simp [otherMixedClock, Complex.norm_real, Complex.norm_exp]
      rw [abs_of_pos hlead1, abs_of_pos hlead0]

/-- After the bin transition, for a fixed bin, every Taylor coefficient in the small arguments of the presentation
value is bounded on the points whose ordinary part lies in the `3/2` chart ball, whose coefficient point lies in the
`3/2` room radii and whose small arguments lie in the `3/2` slot polydisc. Source: `08-mixed.tex:664–675,1138–1183`. -/
theorem fastValue_true_smallTaylorCoeff_bound {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) (p : ℤ)
    (β : Fin (Fintype.card (FastSlotIndex g)) → ℕ) :
    ∃ M : ℝ, ∀ y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
      y.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) →
      ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2)‖ ≤ 3 / 2 * κ.amplitude →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.1‖ ≤ 3 / 2 * κ.state →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.2 - complexify S.parameterCenter‖ ≤
        3 / 2 * κ.parameter →
      (∀ t, ‖y.1 t‖ ≤ 3 / 2 * κ.slot) →
      ‖smallTaylorCoeff (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p) y β‖ ≤ M := by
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
    {pt | ‖fastAmplitudes pt‖ ≤ 3 / 2 * κ.amplitude ∧
      ‖pt.2.2.1‖ ≤ 3 / 2 * κ.state ∧
      ‖pt.2.2.2 - complexify S.parameterCenter‖ ≤ 3 / 2 * κ.parameter}
  have hAmpCont : Continuous (fun pt : MixedCoefficientPoint S => ‖fastAmplitudes pt‖) := by
    fun_prop [fastAmplitudes]
  have hStateCont : Continuous (fun pt : MixedCoefficientPoint S => ‖pt.2.2.1‖) := by
    fun_prop
  have hParamCont : Continuous
      (fun pt : MixedCoefficientPoint S => ‖pt.2.2.2 - complexify S.parameterCenter‖) := by
    fun_prop
  have hcoeffCondition : IsClosed coeffCondition := by
    change IsClosed
      ({pt | ‖fastAmplitudes pt‖ ≤ 3 / 2 * κ.amplitude} ∩
        ({pt | ‖pt.2.2.1‖ ≤ 3 / 2 * κ.state} ∩
          {pt | ‖pt.2.2.2 - complexify S.parameterCenter‖ ≤ 3 / 2 * κ.parameter}))
    exact (isClosed_Iic.preimage hAmpCont).inter
      ((isClosed_Iic.preimage hStateCont).inter (isClosed_Iic.preimage hParamCont))
  have hcoeffFnOn : ContinuousOn (fastCoefficientPoint (fastChartData A)) coeffBall :=
    (fastCoefficientPoint_continuousOn (fastChartData A)).mono hcoeffBall_domain
  have hcoeffFn : Continuous (fun w : coeffBall => fastCoefficientPoint (fastChartData A) w.1) := by
    exact continuousOn_iff_continuous_domRestrict.mp hcoeffFnOn
  let coeffAdmissible : Set coeffBall :=
    {w | fastCoefficientPoint (fastChartData A) w.1 ∈ coeffCondition}
  have hcoeffAdmissible : IsClosed coeffAdmissible := by
    exact hcoeffCondition.preimage hcoeffFn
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
  have hKsubset : Kset ⊆ fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot
      κ.amplitude κ.state κ.parameter ν true p := by
    intro z hz
    rcases Set.mem_prod.mp hz with ⟨hzslot, hzordinary⟩
    rcases hzordinary with ⟨w, hw, hEq⟩
    have hzordinaryBall : z.2 ∈ coeffBall := hEq ▸ w.2
    have hzOrd : z.2 ∈ (fastChartData A).ordinaryDomain :=
      hcoeffBall_domain hzordinaryBall
    have hzCond : fastCoefficientPoint (fastChartData A) z.2 ∈ coeffCondition := by
      simpa [coeffAdmissible, hEq] using hw
    rcases hzCond with ⟨hAmp, hState, hParam⟩
    have hzslotNorm : ‖z.1‖ ≤ 7 / 4 * κ.slot := by
      change dist z.1 0 ≤ 7 / 4 * κ.slot at hzslot
      simpa [dist_zero_right] using hzslot
    have hzSlots : ∀ t, ‖z.1 t‖ ≤ 7 / 4 * κ.slot :=
      (pi_norm_le_iff_of_nonneg (by linarith [κ.slot_pos])).1 hzslotNorm
    have hzAmp : ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) z.2)‖ <
        2 * κ.amplitude := by
      exact lt_of_le_of_lt hAmp (by nlinarith [κ.amplitude_pos])
    have hzState : ‖(fastCoefficientPoint (fastChartData A) z.2).2.2.1‖ <
        2 * κ.state := by
      exact lt_of_le_of_lt hState (by nlinarith [κ.state_pos])
    have hzParam :
        ‖(fastCoefficientPoint (fastChartData A) z.2).2.2.2 -
          complexify S.parameterCenter‖ < 2 * κ.parameter := by
      exact lt_of_le_of_lt hParam (by nlinarith [κ.parameter_pos])
    have hunitLower := fastTaylorFixed_ratioUnit_lower_ball g Φ κ z.2 hzordinaryBall
    have hfloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) z.2‖ := by
      have hcut := κ.cutoff_small
      have hcutPos := κ.cutoff_pos
      linarith
    have hunitPos : 0 < g.leadingCoeff 1 / g.leadingCoeff 0 *
        Real.exp (-3 * κ.backgroundBound) :=
      mul_pos (div_pos (g.leading_pos 1) (g.leading_pos 0)) (Real.exp_pos _)
    have hordUnit : g.ratioUnit (fastExtension D) z.2 ≠ 0 := by
      intro hzero
      rw [hzero, norm_zero] at hunitLower
      linarith
    obtain ⟨hnum, -⟩ := fastPoleRatio_corrections_small g Φ κ (fastExtension D) z.1
      (fun t => (hzSlots t).trans (by nlinarith [κ.slot_pos])) z.2
    have hnum_ne :
        1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t z.2 * z.1 t ≠ 0 := by
      intro hzero
      have hsum :
          ∑ t, (fastPoleRatio g (fastExtension D)).numerator t z.2 * z.1 t = -1 := by
        linear_combination hzero
      rw [hsum] at hnum
      norm_num at hnum
    have hprod : g.ratioUnit (fastExtension D) z.2 *
        (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t z.2 * z.1 t) ≠ 0 :=
      mul_ne_zero hordUnit hnum_ne
    change z.2 ∈ (fastChartData A).ordinaryDomain ∧
      ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) z.2)‖ < 2 * κ.amplitude ∧
      ‖(fastCoefficientPoint (fastChartData A) z.2).2.2.1‖ < 2 * κ.state ∧
      ‖(fastCoefficientPoint (fastChartData A) z.2).2.2.2 -
        complexify S.parameterCenter‖ < 2 * κ.parameter ∧
      (∀ t, ‖z.1 t‖ < 2 * κ.slot) ∧
      g.ratioUnit (fastExtension D) z.2 *
        (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t z.2 * z.1 t) ≠ 0 ∧
      (true = false → _) ∧ 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) z.2‖
    exact ⟨hzOrd, hzAmp, hzState, hzParam,
      fun t => lt_of_le_of_lt (hzSlots t) (by nlinarith [κ.slot_pos]), hprod,
      (by intro h; cases h), hfloor⟩
  let v : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n → ℂ :=
    fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p
  have hv : AnalyticOnNhd ℂ v
      (fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p) :=
    fastValue_analytic_wide g Φ κ word ν true p
  have hroom : IsOpen
      (fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p) :=
    fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p
  have hcont : ContinuousOn v Kset := hv.continuousOn.mono hKsubset
  obtain ⟨M₀, hM₀⟩ := hKset.exists_bound_of_continuousOn hcont
  refine ⟨M₀ * (κ.slot / 4)⁻¹ ^ (∑ t, β t), ?_⟩
  intro y hyb ha hs hp hsl
  have hyOrdinary : y.2 ∈ coeffBall := hyb
  have hyAdmissible : y.2 ∈ ordinaryAdmissible := by
    refine ⟨⟨y.2, hyOrdinary⟩, ?_, rfl⟩
    change fastCoefficientPoint (fastChartData A) y.2 ∈ coeffCondition
    exact ⟨ha, hs, hp⟩
  have hpoly : ∀ z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
      z.2 = y.2 → (∀ t, ‖z.1 t - y.1 t‖ ≤ κ.slot / 4) →
      z ∈ fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p ∧
        ‖v z‖ ≤ M₀ := by
    intro z hz2 hzdisp
    have hzSlotNorm : ‖z.1‖ ≤ 7 / 4 * κ.slot := by
      apply (pi_norm_le_iff_of_nonneg (by linarith [κ.slot_pos])).2
      intro t
      calc
        ‖z.1 t‖ = ‖(z.1 t - y.1 t) + y.1 t‖ := by congr 1 <;> ring
        _ ≤ ‖z.1 t - y.1 t‖ + ‖y.1 t‖ := norm_add_le _ _
        _ ≤ κ.slot / 4 + 3 / 2 * κ.slot := add_le_add (hzdisp t) (hsl t)
        _ = 7 / 4 * κ.slot := by ring
    have hzSlot : z.1 ∈ slotBall := by
      change dist z.1 0 ≤ 7 / 4 * κ.slot
      rw [dist_zero_right]
      exact hzSlotNorm
    have hzAdmissible : z.2 ∈ ordinaryAdmissible := by simpa [hz2] using hyAdmissible
    have hzK : z ∈ Kset := by
      exact Set.mem_prod.mpr ⟨hzSlot, hzAdmissible⟩
    exact ⟨hKsubset hzK, hM₀ z hzK⟩
  exact fastSmallTaylorCoeff_norm_le hroom hv (by linarith [κ.slot_pos]) hpoly β

end Hilbert16.MixedLayers
