import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastBall
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.ExtractBallScaled
import Hilbert16.MixedLayers.Weighted.Pending.FastInverseRelativeMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastInverseScale
import Hilbert16.MixedLayers.Weighted.Pending.FastJetUniformBound
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.FastPointMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleInverseFirst
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleUnitNeZero
import Hilbert16.MixedLayers.Weighted.Pending.FastUnitLowerBall
import Hilbert16.MixedLayers.Weighted.Pending.FastWideRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallTaylorOff
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Ball bounds of the full-chart extractions uniform in the bin

After the ratio transition the presentation value of a bin is the endpoint expansion truncated at
inverse-ratio degree `Q_p = ⌊ε' 2^p⌋`. With Gevrey-1 coefficients of a rate independent of the charge and of
the balanced degree, and the inverse ratio of size `O(2^{-p})` in the bin, the truncated sum is dominated by a
geometric series of ratio `1/2`: the value is bounded independently of the bin, and so are its Taylor
coefficients in the extracted small arguments (Cauchy with the inverse argument frozen). The fixed-bin ball
assembly then gives constants independent of the bin. Source: `08-mixed.tex:1073–1137,1152–1183`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- After the ratio transition, with the inverse argument frozen, every Taylor coefficient in the other small arguments
of the presentation value is bounded independently of the bin wherever the truncated inverse-ratio series is
geometrically dominated. Source: `08-mixed.tex:664–675,1073–1137,1152–1183`. -/
theorem fastValue_true_smallTaylorCoeff_uniform {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ)
    (hν : 0 ≤ ν) (β : Fin (Fintype.card (FastSlotIndex g)) → ℕ)
    (hβ : β (fastPoleRatio g (fastExtension D)).inverseSlot = 0) :
    ∃ M : ℝ, ∀ (p : ℤ) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n),
      y.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) →
      ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2)‖ ≤ 3 / 2 * κ.amplitude →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.1‖ ≤ 3 / 2 * κ.state →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.2 - complexify S.parameterCenter‖ ≤
        3 / 2 * κ.parameter →
      (∀ t, ‖y.1 t‖ ≤ 3 / 2 * κ.slot) →
      (fastGevreyDegree κ.gevrey p : ℝ) * κ.gevreyRate *
          (4 * ‖y.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖) ≤
        ‖g.ratioUnit (fastExtension D) y.2‖ →
      ‖smallTaylorCoeff (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p) y β‖ ≤ M := by
  obtain ⟨M₀, hM₀, hUV⟩ := fastValue_true_uniform_bound g Φ κ word ν
  refine ⟨M₀ * (κ.slot / 4)⁻¹ ^ (∑ t, β t), ?_⟩
  intro p y hyb ha hs hp hsl hgev
  set Q := fastPoleRatio g (fastExtension D) with hQ
  have hr := κ.slot_pos
  have hra := κ.amplitude_pos
  have hrs := κ.state_pos
  have hrp := κ.parameter_pos
  have hrad := κ.radius_pos
  have hcut := κ.cutoff_pos
  have hK := κ.gevreyRate_pos
  refine smallTaylorCoeff_norm_le_frozen (fastPresWideRoom_isOpen g (fastChartData A) Φ _ _ _ _ _ ν true p)
    (fastValue_analytic_wide g Φ κ word ν true p) (by positivity) Q.inverseSlot ?_ β hβ
  intro y' hy2 hyinv hyd
  have hord : y'.2 ∈ (fastChartData A).ordinaryDomain := by
    rw [hy2]; exact κ.ball_inside (Metric.closedBall_subset_ball (by linarith) hyb)
  have hsl' : ∀ t, ‖y'.1 t‖ ≤ 7 / 4 * κ.slot := fun t => by
    have := norm_sub_norm_le (y'.1 t) (y.1 t)
    linarith [hyd t, hsl t]
  obtain ⟨hN, hDn⟩ := fastPoleRatio_corrections_small g Φ κ (fastExtension D) y'.1
    (fun t => by linarith [hsl' t]) y'.2
  have hunit := fastPreChart_pole_unit_ne_zero g ν hν y'.2 hord
  have hne : g.ratioUnit (fastExtension D) y'.2 * (1 + ∑ t, Q.numerator t y'.2 * y'.1 t) ≠ 0 := by
    refine mul_ne_zero hunit ?_
    intro h0
    have h1 : ∑ t, Q.numerator t y'.2 * y'.1 t = -1 := by linear_combination h0
    rw [h1, norm_neg, norm_one] at hN
    norm_num at hN
  have hfloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y'.2‖ :=
    fastRatioUnit_room_floor κ (fastRatioUnit_lower_ball g Φ κ _ (by rw [hy2]; exact hyb))
  refine ⟨⟨hord, by rw [hy2]; linarith, by rw [hy2]; linarith, by rw [hy2]; linarith,
    fun t => by linarith [hsl' t], hne, (fun h => by cases h), hfloor⟩, ?_⟩
  refine hUV p y' hord (by rw [hy2]; linarith) (by rw [hy2]; linarith) (by rw [hy2]; linarith)
    hsl' hfloor ?_
  -- the truncated series is dominated at `y'`
  have hval : (Q.value y')⁻¹ = y'.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t y'.2 * y'.1 t) /
      (Q.unit y'.2 * (1 + ∑ t, Q.numerator t y'.2 * y'.1 t)) := by
    simp only [RationalPoleRatio.value]; rw [inv_div]
  have hN' : 3 / 4 ≤ ‖1 + ∑ t, Q.numerator t y'.2 * y'.1 t‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(∑ t, Q.numerator t y'.2 * y'.1 t))
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have hD' : ‖1 + ∑ t, Q.denominator t y'.2 * y'.1 t‖ ≤ 5 / 4 := by
    have := norm_add_le (1 : ℂ) (∑ t, Q.denominator t y'.2 * y'.1 t)
    rw [norm_one] at this
    linarith
  set u := ‖g.ratioUnit (fastExtension D) y.2‖ with hudef
  have hu' : ‖Q.unit y'.2‖ = u := by rw [hy2]; rfl
  have hu0 : 0 < u := by rw [← hu']; exact lt_trans (by positivity) hfloor
  have hbound : ‖(Q.value y')⁻¹‖ ≤ ‖y.1 Q.inverseSlot‖ * (5 / 4) / (u * (3 / 4)) := by
    rw [hval, norm_div, norm_mul, norm_mul, hyinv, hu']
    gcongr
  have hQK : 0 ≤ (fastGevreyDegree κ.gevrey p : ℝ) * κ.gevreyRate := by positivity
  calc (fastGevreyDegree κ.gevrey p : ℝ) * κ.gevreyRate * ‖(Q.value y')⁻¹‖
      ≤ (fastGevreyDegree κ.gevrey p : ℝ) * κ.gevreyRate * (‖y.1 Q.inverseSlot‖ * (5 / 4) / (u * (3 / 4))) :=
        mul_le_mul_of_nonneg_left hbound hQK
    _ = 5 / 12 * ((fastGevreyDegree κ.gevrey p : ℝ) * κ.gevreyRate * (4 * ‖y.1 Q.inverseSlot‖)) / u := by
        field_simp; ring
    _ ≤ 5 / 12 * u / u := by gcongr
    _ ≤ 5 / 12 := by rw [mul_div_assoc, div_self hu0.ne']; norm_num

set_option maxHeartbeats 3200000 in
/-- After the ratio transition and before the retirement node, the extraction of a fast-damping presentation at a band
and a prefix is holomorphic and bounded by `M exp (c s)` on complex balls of radius `ε₀ exp (-c s) (C₀ W)^{-(m+1)}`
about every point of its restricted extraction domain in the bin whose scales from the band on are bounded by
`W ≥ 1` with real parts at most `s`; all constants precede the bin. Source: `08-mixed.tex:1152–1183`. -/
theorem fastPrefixBall_true {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j ≤ m)
    (hjr : j ≤ g.retirementNode.val) (α : Space j) :
    ∃ C₀ ε₀ M c : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ ∀ (p : ℤ) (W s : ℝ), 1 ≤ W → 0 ≤ s →
      ∀ x₀ ∈ ((fastStagePres g Φ κ word ν hν true p).restrictBall κ.radius κ.radius_pos).extractDomain j,
        binModulus (fastExtension D) g.ratioNode x₀ ∈ binRange p →
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
        (∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x₀ l).re| ≤ s) →
        AnalyticOnNhd ℂ ((fastStagePres g Φ κ word ν hν true p).extract j hj α)
          (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
          ‖(fastStagePres g Φ κ word ν hν true p).extract j hj α x‖ ≤ M * Real.exp (c * s) := by
  classical
  set Y := fastChartData A with hY
  set B := fastBasePres g Y (fastOmega_pos S) ν hν with hB
  set Q := fastPoleRatio g (fastExtension D) with hQ
  obtain ⟨C₁, K₁, κ₁, c₁, hC₁, hK₁, hκ₁, hc₁, hmot⟩ := fastPoint_motion g Φ κ ν hν
  obtain ⟨C₃, κ₃, c₃, hC₃, hκ₃, hc₃, hrel⟩ := fastInverseArgument_relative_motion g Φ κ ν hν
  have hT : ∀ β : Fin B.count → ℕ, ∃ Mβ : ℝ, β Q.inverseSlot = 0 → ∀ (p : ℤ)
      (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n),
      y.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) →
      ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2)‖ ≤ 3 / 2 * κ.amplitude →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.1‖ ≤ 3 / 2 * κ.state →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.2 - complexify S.parameterCenter‖ ≤
        3 / 2 * κ.parameter →
      (∀ t, ‖y.1 t‖ ≤ 3 / 2 * κ.slot) →
      (fastGevreyDegree κ.gevrey p : ℝ) * κ.gevreyRate * (4 * ‖y.1 Q.inverseSlot‖) ≤
        ‖g.ratioUnit (fastExtension D) y.2‖ →
      ‖smallTaylorCoeff (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p) y β‖ ≤ Mβ := by
    intro β
    by_cases hβ : β Q.inverseSlot = 0
    · obtain ⟨Mβ, h⟩ := fastValue_true_smallTaylorCoeff_uniform g Φ κ word ν hν β hβ
      exact ⟨Mβ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hβ⟩
  choose Mb hMb using hT
  -- the inverse slot is not extracted before the retirement node
  have hlate : ¬ B.Early j Q.inverseSlot := by
    have h : flagFirstIndex (B.exponent Q.inverseSlot) = g.retirementNode.val + 1 - 1 :=
      fastPreChart_pole_inverse_first g ν hν
    unfold FlagPresentation.Early
    omega
  obtain ⟨M, c₂, hM, hc₂, hball⟩ := B.extract_ball_of_scaled_bounds j hj α K₁ Mb
  set C₀ := max C₁ C₃ with hC₀def
  have hC₀ : 1 ≤ C₀ := le_trans hC₁ (le_max_left _ _)
  have hra := κ.amplitude_pos
  have hrs := κ.state_pos
  have hrp := κ.parameter_pos
  have hr := κ.slot_pos
  set c := c₁ + c₂ + c₃ with hc
  have hc0 : 0 ≤ c := by positivity
  set ε₀ := min (1 / (κ₃ + 1)) (min 1 (min (κ.amplitude / 2) (min (κ.state / 2) (min (κ.parameter / 2)
    (κ.slot / (4 * κ₁)))))) with hε₀
  have hε₀0 : 0 < ε₀ := by
    simp only [hε₀]
    exact lt_min (by positivity) (lt_min one_pos (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity)))))
  have hε₀k : ε₀ * κ₃ ≤ 1 := by
    have h : ε₀ ≤ 1 / (κ₃ + 1) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hε₀' : ε₀ ≤ min 1 (min (κ.amplitude / 2) (min (κ.state / 2) (min (κ.parameter / 2)
      (κ.slot / (4 * κ₁))))) := min_le_right _ _
  have hε₀1 : ε₀ ≤ 1 := hε₀'.trans (min_le_left _ _)
  have hε₀a : ε₀ ≤ κ.amplitude / 2 := hε₀'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀s : ε₀ ≤ κ.state / 2 :=
    hε₀'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε₀p : ε₀ ≤ κ.parameter / 2 :=
    hε₀'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hε₀r : ε₀ * κ₁ ≤ κ.slot / 4 := by
    have h : ε₀ ≤ κ.slot / (4 * κ₁) :=
      hε₀'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _))))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  refine ⟨C₀, ε₀, M, c, hC₀, hε₀0, hM, hc0, ?_⟩
  intro p W s hW hs x₀ hx₀ hbin hWx hsx
  set ε := ε₀ * Real.exp (-(c * s)) with hε
  have hεpos : 0 < ε := by positivity
  have hexp1 : Real.exp (-(c * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hεε₀ : ε ≤ ε₀ := by
    calc ε = ε₀ * Real.exp (-(c * s)) := rfl
      _ ≤ ε₀ * 1 := mul_le_mul_of_nonneg_left hexp1 hε₀0.le
      _ = ε₀ := mul_one _
  have hε1 : ε ≤ 1 := hεε₀.trans hε₀1
  have hεκ₃ : ε * κ₃ * Real.exp (c₃ * s) ≤ 1 := by
    have h1 : Real.exp (-(c * s)) * Real.exp (c₃ * s) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    calc ε * κ₃ * Real.exp (c₃ * s) = ε₀ * κ₃ * (Real.exp (-(c * s)) * Real.exp (c₃ * s)) := by
          rw [hε]; ring
      _ ≤ ε₀ * κ₃ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 := by linarith
  have hεκ : ε * κ₁ * Real.exp (c₁ * s) ≤ κ.slot / 4 := by
    have h1 : Real.exp (-(c * s)) * Real.exp (c₁ * s) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    calc ε * κ₁ * Real.exp (c₁ * s) = ε₀ * κ₁ * (Real.exp (-(c * s)) * Real.exp (c₁ * s)) := by
          rw [hε]; ring
      _ ≤ ε₀ * κ₁ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ κ.slot / 4 := by linarith
  -- facts at the centre
  have hx₀o : complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius := hx₀.1.2
  have hx₀room : B.pointAt j x₀ ∈
      fastPresRoom g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p := hx₀.2.1
  obtain ⟨-, hx₀a, hx₀s, hx₀p, hx₀r, -, -⟩ := hx₀room
  have hx₀a' : ‖fastAmplitudes (fastCoefficientPoint Y (complexOrdinaryPart x₀))‖ < κ.amplitude := hx₀a
  have hx₀s' : ‖(fastCoefficientPoint Y (complexOrdinaryPart x₀)).2.2.1‖ < κ.state := hx₀s
  have hx₀p' : ‖(fastCoefficientPoint Y (complexOrdinaryPart x₀)).2.2.2 - complexify S.parameterCenter‖ <
      κ.parameter := hx₀p
  -- the inverse argument at the centre
  have hW0 : 0 < W := by linarith
  have hradC : ∀ C' : ℝ, 1 ≤ C' → C' ≤ C₀ →
      ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1) ≤ ε / (C' * W) ^ (m + 1) := by
    intro C' hC' hCC
    exact div_le_div_of_nonneg_left hεpos.le (pow_pos (by positivity) _)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hCC hW0.le) _)
  have hinv₀ : ‖B.argument Q.inverseSlot x₀‖ ≤ (2 : ℝ) ^ (2 - p) := by
    have hZ := fastPoleInverse_mul_scale g ν hν x₀
    have hbin1 : (2 : ℝ) ^ (p - 2) ≤ ‖flagScales (fastExtension D) x₀ g.ratioNode‖ := hbin.1
    have h1 : ‖B.argument Q.inverseSlot x₀‖ * ‖flagScales (fastExtension D) x₀ g.ratioNode‖ = 1 := by
      rw [← norm_mul, hZ, norm_one]
    have h2 : (2 : ℝ) ^ (p - 2) * (2 : ℝ) ^ (2 - p) = 1 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
    have h3 : 0 ≤ (2 : ℝ) ^ (2 - p) := by positivity
    calc ‖B.argument Q.inverseSlot x₀‖ = ‖B.argument Q.inverseSlot x₀‖ * ((2 : ℝ) ^ (p - 2) * (2 : ℝ) ^ (2 - p)) := by
          rw [h2, mul_one]
      _ ≤ ‖B.argument Q.inverseSlot x₀‖ * (‖flagScales (fastExtension D) x₀ g.ratioNode‖ * (2 : ℝ) ^ (2 - p)) := by
          gcongr
      _ = (2 : ℝ) ^ (2 - p) := by rw [← mul_assoc, h1, one_mul]
  -- facts on the ball
  have hfacts : ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
      x ∈ (fastWidePres g Φ κ word ν hν true p).extractDomain j ∧
      complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) ∧
      ‖fastAmplitudes (fastCoefficientPoint Y (complexOrdinaryPart x))‖ ≤ 3 / 2 * κ.amplitude ∧
      ‖(fastCoefficientPoint Y (complexOrdinaryPart x)).2.2.1‖ ≤ 3 / 2 * κ.state ∧
      ‖(fastCoefficientPoint Y (complexOrdinaryPart x)).2.2.2 - complexify S.parameterCenter‖ ≤
        3 / 2 * κ.parameter ∧
      (∀ t, ‖(B.pointAt j x).1 t‖ ≤ 3 / 2 * κ.slot) ∧
      (∀ t, ‖B.factor t (complexOrdinaryPart x)‖ ≤ K₁) ∧
      (∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x l).re| ≤ s + 1) ∧
      ‖(B.pointAt j x).1 Q.inverseSlot‖ ≤ 2 * (2 : ℝ) ^ (2 - p) := by
    intro x hx
    have hd0 : ‖x - x₀‖ < ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1) := by
      rw [Metric.mem_ball, dist_eq_norm] at hx; exact hx
    have hd : ‖x - x₀‖ < ε / (C₁ * W) ^ (m + 1) := lt_of_lt_of_le hd0 (hradC C₁ hC₁ (le_max_left _ _))
    have hd3 : ‖x - x₀‖ < ε / (C₃ * W) ^ (m + 1) := lt_of_lt_of_le hd0 (hradC C₃ hC₃ (le_max_right _ _))
    obtain ⟨hxo, hxb, hma, hms, hmp, hre, hfac, harg⟩ :=
      hmot j W s ε hW hs hεpos hε1 x₀ x hx₀o hWx hsx hd
    have hinvx : ‖(B.pointAt j x).1 Q.inverseSlot‖ ≤ 2 * (2 : ℝ) ^ (2 - p) := by
      have h1 : (B.pointAt j x).1 Q.inverseSlot = B.argument Q.inverseSlot x := by
        simp [FlagPresentation.pointAt, hlate]
      rw [h1]
      have h2 := hrel j W s ε hjr hW hs hεpos hε1 x₀ x hx₀o hWx hsx hd3
      have h3 := norm_sub_norm_le (B.argument Q.inverseSlot x) (B.argument Q.inverseSlot x₀)
      have h4 : ε * κ₃ * Real.exp (c₃ * s) * ‖B.argument Q.inverseSlot x₀‖ ≤ ‖B.argument Q.inverseSlot x₀‖ := by
        have := norm_nonneg (B.argument Q.inverseSlot x₀)
        nlinarith
      linarith
    have ha : ‖fastAmplitudes (fastCoefficientPoint Y (complexOrdinaryPart x))‖ ≤ 3 / 2 * κ.amplitude := by
      have := norm_sub_norm_le (fastAmplitudes (fastCoefficientPoint Y (complexOrdinaryPart x)))
        (fastAmplitudes (fastCoefficientPoint Y (complexOrdinaryPart x₀)))
      linarith
    have hs' : ‖(fastCoefficientPoint Y (complexOrdinaryPart x)).2.2.1‖ ≤ 3 / 2 * κ.state := by
      have := norm_sub_norm_le ((fastCoefficientPoint Y (complexOrdinaryPart x)).2.2.1)
        ((fastCoefficientPoint Y (complexOrdinaryPart x₀)).2.2.1)
      linarith
    have hp' : ‖(fastCoefficientPoint Y (complexOrdinaryPart x)).2.2.2 - complexify S.parameterCenter‖ ≤
        3 / 2 * κ.parameter := by
      have h1 : (fastCoefficientPoint Y (complexOrdinaryPart x)).2.2.2 - complexify S.parameterCenter =
          ((fastCoefficientPoint Y (complexOrdinaryPart x)).2.2.2 -
            (fastCoefficientPoint Y (complexOrdinaryPart x₀)).2.2.2) +
          ((fastCoefficientPoint Y (complexOrdinaryPart x₀)).2.2.2 - complexify S.parameterCenter) := by
        abel
      rw [h1]
      have := norm_add_le ((fastCoefficientPoint Y (complexOrdinaryPart x)).2.2.2 -
            (fastCoefficientPoint Y (complexOrdinaryPart x₀)).2.2.2)
          ((fastCoefficientPoint Y (complexOrdinaryPart x₀)).2.2.2 - complexify S.parameterCenter)
      linarith
    have hslot : ∀ t, ‖(B.pointAt j x).1 t‖ ≤ 5 / 4 * κ.slot := by
      intro t
      by_cases he : B.Early j t
      · have h0 : (B.pointAt j x).1 t = 0 := by simp [FlagPresentation.pointAt, he]
        rw [h0, norm_zero]; positivity
      · have h1 : (B.pointAt j x).1 t = B.argument t x := by simp [FlagPresentation.pointAt, he]
        have h2 : (B.pointAt j x₀).1 t = B.argument t x₀ := by simp [FlagPresentation.pointAt, he]
        have h3 := hx₀r t
        rw [h2] at h3
        rw [h1]
        have := norm_sub_norm_le (B.argument t x) (B.argument t x₀)
        linarith [harg t he]
    have hwide : B.pointAt j x ∈
        fastPresWideRoom g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p := by
      have hsmall := (fastPoleRatio_corrections_small g Φ κ (fastExtension D) (B.pointAt j x).1
        (fun t => by linarith [hslot t]) (complexOrdinaryPart x)).1
      have hunit := fastPreChart_pole_unit_ne_zero g ν hν (complexOrdinaryPart x) hxo
      have hne : g.ratioUnit (fastExtension D) (complexOrdinaryPart x) *
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t (complexOrdinaryPart x) *
            (B.pointAt j x).1 t) ≠ 0 := by
        refine mul_ne_zero hunit ?_
        intro h0
        have h1 : ∑ t, (fastPoleRatio g (fastExtension D)).numerator t (complexOrdinaryPart x) *
            (B.pointAt j x).1 t = -1 := by linear_combination h0
        rw [h1, norm_neg, norm_one] at hsmall
        norm_num at hsmall
      exact ⟨hxo, lt_of_le_of_lt ha (by linarith), lt_of_le_of_lt hs' (by linarith),
        lt_of_le_of_lt hp' (by linarith), fun t => lt_of_le_of_lt (hslot t) (by linarith), hne,
        (fun h => by cases h), fastRatioUnit_room_floor κ (fastRatioUnit_lower_ball g Φ κ _ (Metric.ball_subset_closedBall hxb))⟩
    refine ⟨⟨hxo, hwide⟩, Metric.ball_subset_closedBall hxb, ha, hs', hp',
      fun t => by linarith [hslot t], hfac, hre, hinvx⟩
  obtain ⟨han, hbd⟩ := hball
    (fastPresWideRoom g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
    (fastPresWideRoom_isOpen g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
    (fastValue g Y Φ word κ.cutoff κ.gevrey ν true p) (fastValue_analytic_wide g Φ κ word ν true p)
    (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) s 1 hs zero_le_one
    (fun x hx => (hfacts x hx).1)
    (fun β hβm x hx => by
      obtain ⟨-, hxb, ha, hs', hp', hslot, -, -, hinvx⟩ := hfacts x hx
      have hβ0 : β Q.inverseSlot = 0 := hβm.1 Q.inverseSlot hlate
      rw [one_mul]
      refine hMb β hβ0 p (B.pointAt j x) hxb ha hs' hp' hslot ?_
      have hfl : (fastGevreyDegree κ.gevrey p : ℝ) ≤ κ.gevrey * (2 : ℝ) ^ p :=
        Nat.floor_le (by have := κ.gevrey_pos; positivity)
      have hK := κ.gevreyRate_pos
      have hgs := κ.gevrey_small
      have hpp : (2 : ℝ) ^ p * (2 : ℝ) ^ (2 - p) = 4 := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      have hu : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) (B.pointAt j x).2‖ :=
        fastRatioUnit_room_floor κ (fastRatioUnit_lower_ball g Φ κ _ hxb)
      have hQ0 : (0 : ℝ) ≤ (fastGevreyDegree κ.gevrey p : ℝ) := Nat.cast_nonneg _
      calc (fastGevreyDegree κ.gevrey p : ℝ) * κ.gevreyRate * (4 * ‖(B.pointAt j x).1 Q.inverseSlot‖)
          ≤ (κ.gevrey * (2 : ℝ) ^ p) * κ.gevreyRate * (4 * (2 * (2 : ℝ) ^ (2 - p))) := by
            have hg0 : 0 ≤ κ.gevrey * (2 : ℝ) ^ p := by have := κ.gevrey_pos; positivity
            gcongr
            all_goals first | exact hg0 | exact hinvx | positivity
        _ = 32 * (κ.gevrey * κ.gevreyRate) * ((2 : ℝ) ^ p * (2 : ℝ) ^ (2 - p)) / 4 := by ring
        _ ≤ 32 * (64 * κ.cutoff) * 4 / 4 := by rw [hpp]; gcongr
        _ ≤ ‖g.ratioUnit (fastExtension D) (B.pointAt j x).2‖ := by linarith)
    (fun x hx => (hfacts x hx).2.2.2.2.2.2.1)
    (fun x hx => (hfacts x hx).2.2.2.2.2.2.2.1)
  refine ⟨han, fun x hx => (hbd x hx).trans ?_⟩
  have : Real.exp (c₂ * s) ≤ Real.exp (c * s) := Real.exp_le_exp.mpr (by nlinarith)
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left this hM

end Hilbert16.MixedLayers
