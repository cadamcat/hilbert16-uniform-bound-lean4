import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.ExtractBallScaled
import Hilbert16.MixedLayers.Weighted.Pending.FastInverseScale
import Hilbert16.MixedLayers.Weighted.Pending.FastJetBounded
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.FastPointMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleFree
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleFreeDisc
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleFreeNear
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleInverseLate
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleMargin
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleUnitNeZero
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFixed
import Hilbert16.MixedLayers.Weighted.Pending.FastUnitLipschitz
import Hilbert16.MixedLayers.Weighted.Pending.FastUnitLower
import Hilbert16.MixedLayers.Weighted.Pending.FastUnitLowerBall
import Hilbert16.MixedLayers.Weighted.Pending.FastWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractBallOfBounds
import Hilbert16.OneRateLayers.Pending.MatchesFinite
/-!
# Extractions of the fast-damping presentations on small balls

For a fixed bin after the bin transition, the extraction of a fast-damping presentation is holomorphic and bounded
by `M exp (c s)` on complex balls of radius `ε₀ exp (-c s) (C₀ W)^{-(m+1)}` about every point of its restricted
extraction domain whose scales from the band on are bounded by `W` and have real parts of modulus at most `s`: the
chart data and the arguments move little, so the evaluation point stays in the wide room and in a fixed compact set
where the Taylor coefficients of the value are bounded.

Source: `08-mixed.tex:438–517,664–675,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- A ratio unit above the box bound clears the room's unit floor `2048 ε`. -/
theorem fastRatioUnit_room_floor {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 1}
    {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ) {u : ℝ}
    (hu : g.leadingCoeff 1 / g.leadingCoeff 0 * Real.exp (-3 * κ.backgroundBound) ≤ u) :
    2048 * κ.cutoff < u := by
  have h1 := κ.cutoff_small
  have h2 := κ.cutoff_pos
  linarith

/-- The fast-damping presentation of a charge at a stage and a bin, on its room. -/
abbrev fastStagePres {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (st : Bool) (p : ℤ) :
    FlagPresentation (fastExtension D) :=
  (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
    (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν st p)
    (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν st p)
    (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν st p)
    (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν st p)
      (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν st p))

/-- The same presentation on its wide room. -/
abbrev fastWidePres {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (st : Bool) (p : ℤ) :
    FlagPresentation (fastExtension D) :=
  (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
    (fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν st p)
    (fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν st p)
    (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν st p)
    (fastValue_analytic_wide g Φ κ word ν st p)

/-- For a fixed bin after the bin transition, the extraction of a fast-damping presentation at a band and a prefix
is holomorphic and bounded by `M exp (c s)` on complex balls of radius `ε₀ exp (-c s) (C₀ W)^{-(m+1)}` about every
point of its restricted extraction domain whose scales from the band on are bounded by `W ≥ 1` and have real parts of
modulus at most `s`. Source: `08-mixed.tex:438–517,664–675,1138–1225`. -/
theorem fastBall_true {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j ≤ m)
    (α : Space j) (p : ℤ) :
    ∃ C₀ ε₀ M c : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
      ∀ x₀ ∈ ((fastStagePres g Φ κ word ν hν true p).restrictBall κ.radius κ.radius_pos).extractDomain j,
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
        (∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x₀ l).re| ≤ s) →
        AnalyticOnNhd ℂ ((fastStagePres g Φ κ word ν hν true p).extract j hj α)
          (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
          ‖(fastStagePres g Φ κ word ν hν true p).extract j hj α x‖ ≤ M * Real.exp (c * s) := by
  classical
  set Y := fastChartData A with hY
  set B := fastBasePres g Y (fastOmega_pos S) ν hν with hB
  set Pw := fastWidePres g Φ κ word ν hν true p with hPw
  obtain ⟨C₀, K₁, κ₁, c₁, hC₀, hK₁, hκ₁, hc₁, hmot⟩ := fastPoint_motion g Φ κ ν hν
  choose Mb hMb using fun β => fastValue_true_smallTaylorCoeff_bound g Φ κ word ν p β
  obtain ⟨M, c₂, hM, hc₂, hball⟩ := Pw.extract_ball_of_bounds j hj α K₁ Mb
  have hra := κ.amplitude_pos
  have hrs := κ.state_pos
  have hrp := κ.parameter_pos
  have hr := κ.slot_pos
  set c := c₁ + c₂ with hc
  have hc0 : 0 ≤ c := add_nonneg hc₁ hc₂
  set ε₀ := min 1 (min (κ.amplitude / 2) (min (κ.state / 2) (min (κ.parameter / 2) (κ.slot / (4 * κ₁)))))
    with hε₀
  have hε₀0 : 0 < ε₀ := by
    simp only [hε₀]
    exact lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (by positivity))))
  have hε₀1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀a : ε₀ ≤ κ.amplitude / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀s : ε₀ ≤ κ.state / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀p : ε₀ ≤ κ.parameter / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε₀r : ε₀ * κ₁ ≤ κ.slot / 4 := by
    have h : ε₀ ≤ κ.slot / (4 * κ₁) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  refine ⟨C₀, ε₀, M, c, hC₀, hε₀0, hM, hc0, ?_⟩
  intro W s hW hs x₀ hx₀ hWx hsx
  set ε := ε₀ * Real.exp (-(c * s)) with hε
  have hεpos : 0 < ε := by positivity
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
  -- facts on the ball
  have hfacts : ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
      x ∈ Pw.extractDomain j ∧
      complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) ∧
      ‖fastAmplitudes (fastCoefficientPoint Y (complexOrdinaryPart x))‖ ≤ 3 / 2 * κ.amplitude ∧
      ‖(fastCoefficientPoint Y (complexOrdinaryPart x)).2.2.1‖ ≤ 3 / 2 * κ.state ∧
      ‖(fastCoefficientPoint Y (complexOrdinaryPart x)).2.2.2 - complexify S.parameterCenter‖ ≤
        3 / 2 * κ.parameter ∧
      (∀ t, ‖(B.pointAt j x).1 t‖ ≤ 3 / 2 * κ.slot) ∧
      (∀ t, ‖B.factor t (complexOrdinaryPart x)‖ ≤ K₁) ∧
      (∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x l).re| ≤ s + 1) := by
    intro x hx
    have hd : ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) := by
      rw [Metric.mem_ball, dist_eq_norm] at hx; exact hx
    obtain ⟨hxo, hxb, hma, hms, hmp, hre, hfac, harg⟩ :=
      hmot j W s ε hW hs hεpos hε1 x₀ x hx₀o hWx hsx hd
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
      fun t => by linarith [hslot t], hfac, hre⟩
  obtain ⟨han, hbd⟩ := hball (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) s hs
    (fun x hx => (hfacts x hx).1)
    (fun β _ x hx => by
      obtain ⟨-, hxb, ha, hs', hp', hslot, -, -⟩ := hfacts x hx
      exact hMb β (B.pointAt j x) hxb ha hs' hp' hslot)
    (fun x hx => (hfacts x hx).2.2.2.2.2.2.1)
    (fun x hx => (hfacts x hx).2.2.2.2.2.2.2)
  refine ⟨han, fun x hx => (hbd x hx).trans ?_⟩
  have : Real.exp (c₂ * s) ≤ Real.exp (c * s) := Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul_of_nonneg_left this hM

/-- After the bin transition, points with ordinary part in the box and small late arguments lie in the restricted
extraction domain of every bin. Source: `08-mixed.tex:1138–1183,1206–1210`. -/
theorem fastSmall_true {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ) (j : ℕ)
    (x : ComplexSpace (n + k)) (hx : complexOrdinaryPart x ∈ κ.box)
    (harg : ∀ t, ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t →
      ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t x‖ ≤ κ.slot / 2) :
    x ∈ ((fastStagePres g Φ κ word ν hν true p).restrictBall κ.radius κ.radius_pos).extractDomain j := by
  classical
  set Y := fastChartData A with hY
  set B := fastBasePres g Y (fastOmega_pos S) ν hν with hB
  have hr := κ.slot_pos
  obtain ⟨hxr, hxb⟩ := κ.box_sub hx
  have hxo : complexOrdinaryPart x ∈ Y.ordinaryDomain := ((Y.mem_restrict_ordinaryDomain _ _).1 hxr).1
  have hslot : ∀ t, ‖(B.pointAt j x).1 t‖ ≤ κ.slot / 2 := by
    intro t
    by_cases he : B.Early j t
    · have h0 : (B.pointAt j x).1 t = 0 := by simp [FlagPresentation.pointAt, he]
      rw [h0, norm_zero]; positivity
    · have h1 : (B.pointAt j x).1 t = B.argument t x := by simp [FlagPresentation.pointAt, he]
      rw [h1]; exact harg t he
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
  have hroom : B.pointAt j x ∈
      fastPresRoom g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p :=
    ⟨hxo, κ.amplitude_cover _ hx, κ.state_cover _ hx, κ.parameter_cover _ hx,
      fun t => lt_of_le_of_lt (hslot t) (by linarith), hne, (fun h => by cases h),
      fastRatioUnit_room_floor κ (fastRatioUnit_lower g Φ κ _ hx)⟩
  exact ⟨⟨hxo, hxb⟩, ⟨hroom, hxb⟩⟩

/-- A ratio in the pole sector lies in the closed quarter sector. -/
theorem quarter_sector_of_poleRatioSector {r : ℝ} {c : ℂ} (h : poleRatioSector r c) : -(‖c‖ / 4) ≤ c.re := by
  obtain ⟨hc, -, hsec⟩ := h
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [Complex.inv_re, norm_inv, Complex.normSq_eq_norm_sq] at hsec
  have h2 : 0 < ‖c‖ ^ 2 := by positivity
  rw [le_div_iff₀ h2] at hsec
  have heq : -‖c‖⁻¹ / 4 * ‖c‖ ^ 2 = -(‖c‖ / 4) := by field_simp
  linarith

/-- A ratio in the quarter sector lies in the open half sector of the charts. -/
theorem half_sector_of_poleRatioSector {r : ℝ} {c : ℂ} (h : poleRatioSector r c) : -‖c‖ / 2 < c.re := by
  have hq := quarter_sector_of_poleRatioSector h
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr h.1
  linarith

/-- A ratio of the sector radius `1/256` has modulus at least `256`. -/
theorem norm_ge_of_poleRatioSector {c : ℂ} (h : poleRatioSector (1 / 256) c) : 256 ≤ ‖c‖ := by
  obtain ⟨hc, hr, -⟩ := h
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [norm_inv, inv_le_comm₀ hn (by norm_num)] at hr
  simpa using hr

/-- Before the bin transition, on the meromorphic bands, points with ordinary part in the box, in the bin, at which
the retained ratio is regular, in the pole sector and separated from the pole lattices by four fiber orders times the
damping argument, and whose late arguments are small, lie in the restricted extraction domain of their bin. The cutoff of the bin fits: the ratio is at least a fixed multiple of the
ratio node's scale, which the bin bounds below. Source: `08-mixed.tex:544–570,664–675,791–815,1144–1183`. -/
theorem fastSmall_false {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ) (j : ℕ)
    (x : ComplexSpace (n + k)) (hj : j ≤ g.ratioNode.val) (hx : complexOrdinaryPart x ∈ κ.box)
    (hbin : binModulus (fastExtension D) g.ratioNode x ∈ binRange p)
    (hreg : (fastPoleRatio g (fastExtension D)).Regular
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x))
    (hsec : poleRatioSector (1 / 256) ((fastPoleRatio g (fastExtension D)).value
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)))
    (hdet : ∃ δ : ℝ, 0 < δ ∧ (fastPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)) δ ∧
      4 * (fastFiberOrder ν : ℝ) * fastDetuning g (fastChartData A) (fastOmega_pos S) ν hν j x ≤ δ)
    (harg : ∀ t, ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t →
      ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t x‖ ≤ κ.slot / 2) :
    x ∈ ((fastStagePres g Φ κ word ν hν false p).restrictBall κ.radius κ.radius_pos).extractDomain j := by
  classical
  set Y := fastChartData A with hY
  set B := fastBasePres g Y (fastOmega_pos S) ν hν with hB
  set Q := fastPoleRatio g (fastExtension D) with hQ
  set y := B.pointAt j x with hy
  have hr := κ.slot_pos
  obtain ⟨hxr, hxb⟩ := κ.box_sub hx
  have hxo : complexOrdinaryPart x ∈ Y.ordinaryDomain := ((Y.mem_restrict_ordinaryDomain _ _).1 hxr).1
  have hslot : ∀ t, ‖y.1 t‖ ≤ κ.slot / 2 := by
    intro t
    by_cases he : B.Early j t
    · have h0 : y.1 t = 0 := by simp [hy, FlagPresentation.pointAt, he]
      rw [h0, norm_zero]; positivity
    · have h1 : y.1 t = B.argument t x := by simp [hy, FlagPresentation.pointAt, he]
      rw [h1]; exact harg t he
  obtain ⟨hN, hDn⟩ := fastPoleRatio_corrections_small g Φ κ (fastExtension D) y.1
    (fun t => by linarith [hslot t]) y.2
  have hunit := fastPreChart_pole_unit_ne_zero g ν hν (complexOrdinaryPart x) hxo
  have hne : g.ratioUnit (fastExtension D) y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) ≠ 0 := by
    refine mul_ne_zero hunit ?_
    intro h0
    have h1 : ∑ t, Q.numerator t y.2 * y.1 t = -1 := by linear_combination h0
    rw [h1, norm_neg, norm_one] at hN
    norm_num at hN
  -- the inverse slot is late, so its value is the inverse of the ratio node's scale
  have hlate : ¬ B.Early j Q.inverseSlot := by
    have h : g.ratioNode.val < flagFirstIndex (B.exponent Q.inverseSlot) :=
      fastPreChart_pole_inverse_late g ν hν
    unfold FlagPresentation.Early
    omega
  have hyinv : y.1 Q.inverseSlot = B.argument Q.inverseSlot x := by
    simp [hy, FlagPresentation.pointAt, hlate]
  have hZ := fastPoleInverse_mul_scale g ν hν x
  set Z := flagScales (fastExtension D) x g.ratioNode with hZdef
  have hbin1 : (2 : ℝ) ^ (p - 2) ≤ ‖Z‖ := hbin.1
  have hpos2 : 0 < (2 : ℝ) ^ (p - 2) := zpow_pos (by norm_num) _
  have hZpos : 0 < ‖Z‖ := lt_of_lt_of_le hpos2 hbin1
  have hyinvZ : ‖y.1 Q.inverseSlot‖ * ‖Z‖ = 1 := by
    rw [hyinv, ← norm_mul, hZ, norm_one]
  -- the size of the ratio
  set c := Q.value y with hc
  have hcval : c = Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
      (y.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t y.2 * y.1 t)) := rfl
  have hN' : 3 / 4 ≤ ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(∑ t, Q.numerator t y.2 * y.1 t))
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have hD' : ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ ≤ 5 / 4 := by
    have := norm_add_le (1 : ℂ) (∑ t, Q.denominator t y.2 * y.1 t)
    rw [norm_one] at this
    linarith
  have hDpos : 0 < ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ := norm_pos_iff.mpr hreg.2
  have hyinvpos : 0 < ‖y.1 Q.inverseSlot‖ := norm_pos_iff.mpr hreg.1
  have hu := fastRatioUnit_lower g Φ κ (complexOrdinaryPart x) hx
  have hunorm : 4096 * κ.cutoff ≤ ‖Q.unit y.2‖ := le_trans κ.cutoff_small hu
  have hclow : 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) ≤ ‖c‖ := by
    rw [hcval, norm_div, norm_mul, norm_mul]
    rw [le_div_iff₀ (mul_pos hyinvpos hDpos)]
    have hyZ : ‖y.1 Q.inverseSlot‖ = ‖Z‖⁻¹ := by
      exact eq_inv_of_mul_eq_one_left hyinvZ
    rw [hyZ]
    have hcut := κ.cutoff_pos
    have h1 : 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) * (‖Z‖⁻¹ * (5 / 4)) ≤
        ‖Q.unit y.2‖ * (3 / 4) := by
      have h2 : (2 : ℝ) ^ (p - 2) * ‖Z‖⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hZpos]; exact hbin1
      nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3 / 5) (by positivity : (0:ℝ) ≤ 4096 * κ.cutoff))
        (sub_nonneg.mpr h2)]
    calc 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) * (‖Z‖⁻¹ * ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖)
        ≤ 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) * (‖Z‖⁻¹ * (5 / 4)) := by gcongr
      _ ≤ ‖Q.unit y.2‖ * (3 / 4) := h1
      _ ≤ ‖Q.unit y.2‖ * ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ := by gcongr
  have hc256 := norm_ge_of_poleRatioSector hsec
  have hcut : 64 * ((fastCutoff κ.cutoff p : ℝ) + 1) < ‖c‖ := by
    have hcutpos := κ.cutoff_pos
    have hp2 : (2 : ℝ) ^ (p - 2) = (2 : ℝ) ^ p / 4 := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have hpp : 0 < (2 : ℝ) ^ p := zpow_pos (by norm_num) _
    simp only [fastCutoff, Nat.cast_add, Nat.cast_one]
    rcases lt_or_ge (κ.cutoff * (2 : ℝ) ^ p) 1 with hlt | hge
    · rw [Nat.floor_eq_zero.mpr hlt]; push_cast; linarith
    · have hfl : (⌊κ.cutoff * (2 : ℝ) ^ p⌋₊ : ℝ) ≤ κ.cutoff * (2 : ℝ) ^ p :=
        Nat.floor_le (by positivity)
      rw [hp2] at hclow
      nlinarith
  have hroom : y ∈ fastPresRoom g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p := by
    refine ⟨hxo, κ.amplitude_cover _ hx, κ.state_cover _ hx, κ.parameter_cover _ hx,
      fun t => lt_of_le_of_lt (hslot t) (by linarith), hne, fun _ => ⟨hreg, ?_, ?_⟩,
      fastRatioUnit_room_floor κ (fastRatioUnit_lower g Φ κ _ hx)⟩
    · obtain ⟨δ, hδ, hsep, -⟩ := hdet
      have hpf := fastPoleFree_of_admissible S ν c ⟨δ, hδ, hsep⟩
      exact ⟨hcut, half_sector_of_poleRatioSector hsec, by simp, κ.parameter_cover _ hx, hpf, hpf⟩
    · obtain ⟨δ, hδ, hsep, hδD⟩ := hdet
      intro z hz
      refine fastPoleFree_of_separated_small S ν c δ hsep z ?_
      have hM : (0 : ℝ) ≤ (fastFiberOrder ν : ℝ) := Nat.cast_nonneg _
      have hdz : (fastFiberOrder ν : ℝ) * ‖z‖ ≤
          (fastFiberOrder ν : ℝ) * (2 * fastDetuning g (fastChartData A) (fastOmega_pos S) ν hν j x) :=
        mul_le_mul_of_nonneg_left hz hM
      have hdpos : 0 ≤ fastDetuning g (fastChartData A) (fastOmega_pos S) ν hν j x := norm_nonneg _
      nlinarith
  exact ⟨⟨hxo, hxb⟩, ⟨hroom, hxb⟩⟩

/-- Before the bin transition the retained ratio at band `j` is regular and comparable to the ratio unit times the
ratio node's scale, when the small arguments lie in twice the slot polydisc. Source: `08-mixed.tex:105–127,1170–1175`. -/
theorem fastRatio_norm_bounds {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ)
    (x : ComplexSpace (n + k)) (hjk : j ≤ g.ratioNode.val)
    (hslot : ∀ t, ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x).1 t‖ ≤ 2 * κ.slot) :
    (fastPoleRatio g (fastExtension D)).Regular
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x) ∧
      3 / 5 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ *
          ‖flagScales (fastExtension D) x g.ratioNode‖ ≤
        ‖(fastPoleRatio g (fastExtension D)).value
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)‖ ∧
      ‖(fastPoleRatio g (fastExtension D)).value
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)‖ ≤
        5 / 3 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ *
          ‖flagScales (fastExtension D) x g.ratioNode‖ := by
  classical
  set B := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν with hB
  set Q := fastPoleRatio g (fastExtension D) with hQ
  set y := B.pointAt j x with hy
  obtain ⟨hN, hDn⟩ := fastPoleRatio_corrections_small g Φ κ (fastExtension D) y.1 hslot y.2
  have hlate : ¬ B.Early j Q.inverseSlot := by
    have h : g.ratioNode.val < flagFirstIndex (B.exponent Q.inverseSlot) :=
      fastPreChart_pole_inverse_late g ν hν
    unfold FlagPresentation.Early
    omega
  have hyinv : y.1 Q.inverseSlot = B.argument Q.inverseSlot x := by
    simp [hy, FlagPresentation.pointAt, hlate]
  have hZ := fastPoleInverse_mul_scale g ν hν x
  set Z := flagScales (fastExtension D) x g.ratioNode with hZdef
  have hyZ : y.1 Q.inverseSlot * Z = 1 := by rw [hyinv]; exact hZ
  have hyinv0 : y.1 Q.inverseSlot ≠ 0 := left_ne_zero_of_mul_eq_one hyZ
  have hZ0 : Z ≠ 0 := right_ne_zero_of_mul_eq_one hyZ
  have hN1 : 3 / 4 ≤ ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(∑ t, Q.numerator t y.2 * y.1 t))
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have hN2 : ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ ≤ 5 / 4 := by
    have := norm_add_le (1 : ℂ) (∑ t, Q.numerator t y.2 * y.1 t)
    rw [norm_one] at this
    linarith
  have hD1 : 3 / 4 ≤ ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(∑ t, Q.denominator t y.2 * y.1 t))
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have hD2 : ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ ≤ 5 / 4 := by
    have := norm_add_le (1 : ℂ) (∑ t, Q.denominator t y.2 * y.1 t)
    rw [norm_one] at this
    linarith
  have hD0 : 1 + ∑ t, Q.denominator t y.2 * y.1 t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hD1; norm_num at hD1
  have hval : ‖Q.value y‖ = ‖Q.unit y.2‖ * ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ * ‖Z‖ /
      ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ := by
    have hinv : y.1 Q.inverseSlot = Z⁻¹ := eq_inv_of_mul_eq_one_left hyZ
    show ‖Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
      (y.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t y.2 * y.1 t))‖ = _
    rw [hinv, norm_div, norm_mul, norm_mul, norm_inv]
    field_simp
  have hU0 : 0 ≤ ‖Q.unit y.2‖ := norm_nonneg _
  have hZn : 0 ≤ ‖Z‖ := norm_nonneg _
  have hDpos : 0 < ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ := by linarith
  refine ⟨⟨hyinv0, hD0⟩, ?_, ?_⟩
  · show 3 / 5 * ‖Q.unit y.2‖ * ‖Z‖ ≤ ‖Q.value y‖
    rw [hval, le_div_iff₀ hDpos]
    have h1 : 3 / 5 * ‖Q.unit y.2‖ * ‖Z‖ * ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ ≤
        3 / 5 * ‖Q.unit y.2‖ * ‖Z‖ * (5 / 4) := by gcongr
    have h2 : ‖Q.unit y.2‖ * (3 / 4) * ‖Z‖ ≤
        ‖Q.unit y.2‖ * ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ * ‖Z‖ := by gcongr
    nlinarith
  · show ‖Q.value y‖ ≤ 5 / 3 * ‖Q.unit y.2‖ * ‖Z‖
    rw [hval, div_le_iff₀ hDpos]
    have h1 : ‖Q.unit y.2‖ * ‖1 + ∑ t, Q.numerator t y.2 * y.1 t‖ * ‖Z‖ ≤
        ‖Q.unit y.2‖ * (5 / 4) * ‖Z‖ := by gcongr
    have h2 : 5 / 3 * ‖Q.unit y.2‖ * ‖Z‖ * (3 / 4) ≤
        5 / 3 * ‖Q.unit y.2‖ * ‖Z‖ * ‖1 + ∑ t, Q.denominator t y.2 * y.1 t‖ := by gcongr
    nlinarith

/-- The cutoff of a bin fits with room to spare under a ratio of modulus at least `256` and at least a fixed multiple
of the bin's scale. Source: `08-mixed.tex:791–815,1206–1210`. -/
theorem fastCutoff_margin {ε cn : ℝ} {p : ℤ} (hε : 0 < ε)
    (h1 : 3 / 5 * (4096 * ε) * (2 : ℝ) ^ (p - 2) ≤ cn) (h2 : 256 ≤ cn) :
    96 * ((fastCutoff ε p : ℝ) + 1) + 1 ≤ cn := by
  have hp2 : (2 : ℝ) ^ (p - 2) = (2 : ℝ) ^ p / 4 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have hpp : 0 < (2 : ℝ) ^ p := zpow_pos (by norm_num) _
  simp only [fastCutoff, Nat.cast_add, Nat.cast_one]
  rcases lt_or_ge (ε * (2 : ℝ) ^ p) 1 with hlt | hge
  · rw [Nat.floor_eq_zero.mpr hlt]; push_cast; linarith
  · have hfl : (⌊ε * (2 : ℝ) ^ p⌋₊ : ℝ) ≤ ε * (2 : ℝ) ^ p := Nat.floor_le (by positivity)
    rw [hp2] at h1
    nlinarith

set_option maxHeartbeats 3200000 in
/-- Before the bin transition, on the meromorphic bands, the extraction of a fast-damping presentation at a band and a
prefix is holomorphic and bounded by `M W^N δ^{-N} exp (c s)` on complex balls of radius
`ε₀ δ^N exp (-c s) (C₀ W)^{-(m+1+N)}` about every point of its restricted extraction domain in the bin whose scales from
the band on are bounded by `W ≥ 1` with real parts at most `s`, at which the retained ratio is regular, in the pole sector
and `δ`-separated from the pole lattices; all constants precede the bin and `δ`.
Source: `08-mixed.tex:553–570,607–610,646–675,1299–1303`. -/
theorem fastPoleBall_false {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j ≤ m)
    (hjk : j ≤ g.ratioNode.val) (α : Space j) :
    ∃ (C₀ ε₀ M c : ℝ) (N : ℕ), 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧
      ∀ (p : ℤ) (W s δ : ℝ), 1 ≤ W → 0 ≤ s → 0 < δ → δ ≤ 1 →
      ∀ x₀ ∈ ((fastStagePres g Φ κ word ν hν false p).restrictBall κ.radius κ.radius_pos).extractDomain j,
        binModulus (fastExtension D) g.ratioNode x₀ ∈ binRange p →
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
        (∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x₀ l).re| ≤ s) →
        (fastPoleRatio g (fastExtension D)).Regular
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x₀) →
        poleRatioSector (1 / 256) ((fastPoleRatio g (fastExtension D)).value
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x₀)) →
        (fastPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x₀)) δ →
        AnalyticOnNhd ℂ ((fastStagePres g Φ κ word ν hν false p).extract j hj α)
          (Metric.ball x₀ (poleCauchyRadius m N C₀ ε₀ c W s δ)) ∧
        ∀ x ∈ Metric.ball x₀ (poleCauchyRadius m N C₀ ε₀ c W s δ),
          ‖(fastStagePres g Φ κ word ν hν false p).extract j hj α x‖ ≤ M * W ^ N * δ⁻¹ ^ N * Real.exp (c * s) := by
  classical
  set Y := fastChartData A with hY
  set B := fastBasePres g Y (fastOmega_pos S) ν hν with hB
  set Q := fastPoleRatio g (fastExtension D) with hQ
  set Mf := fastFiberOrder ν with hMf
  obtain ⟨C₁, K₁, κ₁, c₁, hC₁, hK₁, hκ₁, hc₁, hmot⟩ := fastPoint_motion g Φ κ ν hν
  obtain ⟨C₂, κ₂, c₂, hC₂, hκ₂, hc₂, hrat⟩ := fastRatio_motion g Φ κ ν hν
  obtain ⟨Lu, U, hLu, hU, hunitb⟩ := fastRatioUnit_lipschitz g Φ κ
  have hT : ∀ β : Fin B.count → ℕ, ∃ (M₀ : ℝ) (N₀ : ℕ), 0 ≤ M₀ ∧
      ((∀ t, β t ≠ 0 → B.Early j t) → ∀ (p : ℤ) (W δ : ℝ), 1 ≤ W → 0 < δ → δ ≤ 1 →
        ∀ y : (Fin B.count → ℂ) × ComplexSpace n,
        y.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) →
        ‖fastAmplitudes (fastCoefficientPoint Y y.2)‖ ≤ 3 / 2 * κ.amplitude →
        ‖(fastCoefficientPoint Y y.2).2.2.1‖ ≤ 3 / 2 * κ.state →
        ‖(fastCoefficientPoint Y y.2).2.2.2 - complexify S.parameterCenter‖ ≤ 3 / 2 * κ.parameter →
        (∀ t, ‖y.1 t‖ ≤ 3 / 2 * κ.slot) → (∀ t, B.Early j t → y.1 t = 0) → Q.Regular y →
        96 * ((fastCutoff κ.cutoff p : ℝ) + 1) ≤ ‖Q.value y‖ → -‖Q.value y‖ / 3 ≤ (Q.value y).re →
        ‖Q.value y‖ ≤ W →
        (∀ (μ : MixedFastIndex S) (l : ℤ), l ≠ 0 → l.natAbs ≤ Mf →
          δ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (Q.value y - 0)‖) →
        (∀ z : ℂ, ‖z‖ ≤ ‖fastSlotAt g y.1 .shift trivial‖ → mixedChartPoleFree S Mf (Q.value y) z) →
        ‖smallTaylorCoeff (fastValue g Y Φ word κ.cutoff κ.gevrey ν false p) y β‖ ≤ M₀ * W ^ N₀ * δ⁻¹ ^ N₀) := by
    intro β
    by_cases hβ : ∀ t, β t ≠ 0 → B.Early j t
    · obtain ⟨M₀, N₀, hM₀, h⟩ := fastValue_false_smallTaylorCoeff_bound g Φ κ word ν hν j hjk β hβ
      exact ⟨M₀, N₀, hM₀, fun _ => h⟩
    · exact ⟨0, 0, le_rfl, fun h => absurd h hβ⟩
  choose M₀ N₀ hM₀ hT' using hT
  have hfin := B.matches_finite j hj α
  set Nmax := hfin.toFinset.sup N₀ with hNmax
  set N := Nmax + 1 with hN
  set Wc := 5 / 3 * U + 1 with hWc
  have hWc1 : 1 ≤ Wc := by simp only [hWc]; linarith
  set Mb : (Fin B.count → ℕ) → ℝ := fun β => M₀ β * (2 * Wc) ^ Nmax with hMb
  obtain ⟨M, c₃, hM, hc₃, hball⟩ := B.extract_ball_of_scaled_bounds j hj α K₁ Mb
  have hra := κ.amplitude_pos
  have hrs := κ.state_pos
  have hrp := κ.parameter_pos
  have hr := κ.slot_pos
  set c := c₁ + c₂ + c₃ with hc
  have hc0 : 0 ≤ c := by positivity
  set C₀ := max C₁ C₂ with hC₀
  have hC₀1 : 1 ≤ C₀ := le_trans hC₁ (le_max_left _ _)
  set ε₀ := min 1 (min (κ.amplitude / 2) (min (κ.state / 2) (min (κ.parameter / 2)
    (min (κ.slot / (4 * κ₁)) (min (1 / (4 * (κ₂ + 1) * ((Mf : ℝ) + 1)))
      (1 / (16 * (κ₁ + 1) * ((Mf : ℝ) + 1)))))))) with hε₀
  have hε₀0 : 0 < ε₀ := by
    simp only [hε₀]
    exact lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  have hε₀1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀a : ε₀ ≤ κ.amplitude / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀s : ε₀ ≤ κ.state / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀p : ε₀ ≤ κ.parameter / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε₀r : ε₀ * κ₁ ≤ κ.slot / 4 := by
    have h : ε₀ ≤ κ.slot / (4 * κ₁) := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hε₀k : ε₀ * (κ₂ + 1) * ((Mf : ℝ) + 1) ≤ 1 / 4 := by
    have h : ε₀ ≤ 1 / (4 * (κ₂ + 1) * ((Mf : ℝ) + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hε₀d : ε₀ * (κ₁ + 1) * ((Mf : ℝ) + 1) ≤ 1 / 16 := by
    have h : ε₀ ≤ 1 / (16 * (κ₁ + 1) * ((Mf : ℝ) + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  refine ⟨C₀, ε₀, M, c, N, hC₀1, hε₀0, hM, hc0, ?_⟩
  intro p W s δ hW hs hδ hδ1 x₀ hx₀ hbin hWx hsx hreg₀ hsec₀ hsep₀
  have hN1 : N ≠ 0 := by simp [hN]
  have hCW : 1 ≤ C₀ * W := one_le_mul_of_one_le_of_one_le hC₀1 hW
  set ε := ε₀ * δ ^ N * Real.exp (-(c * s)) / (C₀ * W) ^ N with hε
  have hrad : poleCauchyRadius m N C₀ ε₀ c W s δ = ε / (C₀ * W) ^ (m + 1) := by
    show ε₀ * δ ^ N * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1 + N) = ε / (C₀ * W) ^ (m + 1)
    rw [show m + 1 + N = N + (m + 1) by ring, pow_add (C₀ * W) N (m + 1), ← div_div]
  have hCWN : 1 ≤ (C₀ * W) ^ N := one_le_pow₀ hCW
  have hεpos : 0 < ε := by positivity
  have hexp1 : Real.exp (-(c * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hδN : δ ^ N ≤ δ := pow_le_of_le_one hδ.le hδ1 hN1
  have hεW : ε * W ≤ ε₀ * δ * Real.exp (-(c * s)) := by
    have hW' : W ≤ (C₀ * W) ^ N :=
      le_trans (le_mul_of_one_le_left (by linarith) hC₀1) (le_self_pow₀ hCW hN1)
    have hq : W / (C₀ * W) ^ N ≤ 1 := by rw [div_le_one (by positivity)]; exact hW'
    calc ε * W = ε₀ * δ ^ N * Real.exp (-(c * s)) * (W / (C₀ * W) ^ N) := by rw [hε]; ring
      _ ≤ ε₀ * δ ^ N * Real.exp (-(c * s)) * 1 := by gcongr
      _ ≤ ε₀ * δ * Real.exp (-(c * s)) := by rw [mul_one]; gcongr
  have hεle : ε ≤ ε₀ * Real.exp (-(c * s)) := by
    have : ε ≤ ε * W := le_mul_of_one_le_right hεpos.le hW
    have h2 : ε₀ * δ * Real.exp (-(c * s)) ≤ ε₀ * Real.exp (-(c * s)) := by
      have := Real.exp_pos (-(c * s)); nlinarith
    linarith
  have hεε₀ : ε ≤ ε₀ := le_trans hεle (by nlinarith [Real.exp_pos (-(c * s))])
  have hε1 : ε ≤ 1 := hεε₀.trans hε₀1
  have hεκ : ε * κ₁ * Real.exp (c₁ * s) ≤ κ.slot / 4 := by
    have h1 : Real.exp (-(c * s)) * Real.exp (c₁ * s) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    calc ε * κ₁ * Real.exp (c₁ * s) ≤ ε₀ * Real.exp (-(c * s)) * κ₁ * Real.exp (c₁ * s) := by gcongr
      _ = ε₀ * κ₁ * (Real.exp (-(c * s)) * Real.exp (c₁ * s)) := by ring
      _ ≤ ε₀ * κ₁ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ κ.slot / 4 := by linarith
  have hΔ : ε * κ₂ * W * Real.exp (c₂ * s) ≤ δ / (4 * ((Mf : ℝ) + 1)) := by
    have h1 : Real.exp (-(c * s)) * Real.exp (c₂ * s) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : ε * κ₂ * W * Real.exp (c₂ * s) ≤ ε₀ * κ₂ * δ := by
      calc ε * κ₂ * W * Real.exp (c₂ * s) = κ₂ * (ε * W) * Real.exp (c₂ * s) := by ring
        _ ≤ κ₂ * (ε₀ * δ * Real.exp (-(c * s))) * Real.exp (c₂ * s) := by gcongr
        _ = ε₀ * κ₂ * δ * (Real.exp (-(c * s)) * Real.exp (c₂ * s)) := by ring
        _ ≤ ε₀ * κ₂ * δ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ε₀ * κ₂ * δ := mul_one _
    rw [le_div_iff₀ (by positivity)]
    have h3 : ε₀ * κ₂ * δ * (4 * ((Mf : ℝ) + 1)) ≤ δ := by
      have : ε₀ * κ₂ * ((Mf : ℝ) + 1) ≤ ε₀ * (κ₂ + 1) * ((Mf : ℝ) + 1) := by gcongr; linarith
      nlinarith
    nlinarith
  have hΔD : ε * κ₁ * Real.exp (c₁ * s) ≤ δ / (4 * ((Mf : ℝ) + 1)) := by
    have h1 : Real.exp (-(c * s)) * Real.exp (c₁ * s) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hεδ : ε ≤ ε₀ * δ * Real.exp (-(c * s)) := le_trans (le_mul_of_one_le_right hεpos.le hW) hεW
    have h2 : ε * κ₁ * Real.exp (c₁ * s) ≤ ε₀ * κ₁ * δ := by
      calc ε * κ₁ * Real.exp (c₁ * s) ≤ ε₀ * δ * Real.exp (-(c * s)) * κ₁ * Real.exp (c₁ * s) := by gcongr
        _ = ε₀ * κ₁ * δ * (Real.exp (-(c * s)) * Real.exp (c₁ * s)) := by ring
        _ ≤ ε₀ * κ₁ * δ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ε₀ * κ₁ * δ := mul_one _
    rw [le_div_iff₀ (by positivity)]
    have h3 : ε₀ * κ₁ * ((Mf : ℝ) + 1) ≤ ε₀ * (κ₁ + 1) * ((Mf : ℝ) + 1) := by gcongr; linarith
    nlinarith
  have hΔ1 : δ / (4 * ((Mf : ℝ) + 1)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  -- facts at the centre
  have hx₀o : complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius := hx₀.1.2
  have hx₀cb : complexOrdinaryPart x₀ ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) :=
    Metric.closedBall_subset_closedBall (by linarith [κ.radius_pos]) (Metric.ball_subset_closedBall hx₀o)
  have hx₀room : B.pointAt j x₀ ∈
      fastPresRoom g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p := hx₀.2.1
  obtain ⟨-, hx₀a, hx₀s, hx₀p, hx₀r, -, hx₀st, -⟩ := hx₀room
  have hx₀cl : ∀ z : ℂ, ‖z‖ ≤ 2 * ‖fastSlotAt g (B.pointAt j x₀).1 .shift trivial‖ →
      mixedChartPoleFree S Mf (Q.value (B.pointAt j x₀)) z := (hx₀st rfl).2.2
  have hx₀a' : ‖fastAmplitudes (fastCoefficientPoint Y (complexOrdinaryPart x₀))‖ < κ.amplitude := hx₀a
  have hx₀s' : ‖(fastCoefficientPoint Y (complexOrdinaryPart x₀)).2.2.1‖ < κ.state := hx₀s
  have hx₀p' : ‖(fastCoefficientPoint Y (complexOrdinaryPart x₀)).2.2.2 - complexify S.parameterCenter‖ <
      κ.parameter := hx₀p
  set c₀ := Q.value (B.pointAt j x₀) with hc₀
  obtain ⟨-, hc₀lo, hc₀up⟩ := fastRatio_norm_bounds g Φ κ ν hν j x₀ hjk (fun t => by linarith [hx₀r t])
  have hZ₀ : ‖flagScales (fastExtension D) x₀ g.ratioNode‖ ≤ W := hWx g.ratioNode hjk
  have hbin1 : (2 : ℝ) ^ (p - 2) ≤ ‖flagScales (fastExtension D) x₀ g.ratioNode‖ := hbin.1
  have hU₀ := (hunitb _ hx₀cb).1
  have hUlow : 4096 * κ.cutoff ≤ ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x₀)‖ :=
    le_trans κ.cutoff_small (fastRatioUnit_lower_ball g Φ κ _ hx₀cb)
  have hcut := κ.cutoff_pos
  have hc₀big : 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) ≤ ‖c₀‖ := by
    refine le_trans ?_ hc₀lo
    have h2p : 0 < (2 : ℝ) ^ (p - 2) := zpow_pos (by norm_num) _
    gcongr
  have hc₀256 := norm_ge_of_poleRatioSector hsec₀
  have hmargin₀ := fastCutoff_margin hcut hc₀big hc₀256
  have hc₀up' : ‖c₀‖ ≤ 5 / 3 * U * W := by
    calc ‖c₀‖ ≤ 5 / 3 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x₀)‖ *
          ‖flagScales (fastExtension D) x₀ g.ratioNode‖ := hc₀up
      _ ≤ 5 / 3 * U * W := by gcongr
  have hq₀ := quarter_sector_of_poleRatioSector hsec₀
  have hpm₀ := fastPoleMargin_of_separated S ν c₀ δ hsep₀
  -- facts on the ball
  have hfacts : ∀ x ∈ Metric.ball x₀ (poleCauchyRadius m N C₀ ε₀ c W s δ),
      x ∈ (B.withRoomValue
        (fastPresWideRoom g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
        (fastPresWideRoom_isOpen g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
        (fastValue g Y Φ word κ.cutoff κ.gevrey ν false p) (fastValue_analytic_wide g Φ κ word ν false p)).extractDomain j ∧
      complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) ∧
      ‖fastAmplitudes (fastCoefficientPoint Y (complexOrdinaryPart x))‖ ≤ 3 / 2 * κ.amplitude ∧
      ‖(fastCoefficientPoint Y (complexOrdinaryPart x)).2.2.1‖ ≤ 3 / 2 * κ.state ∧
      ‖(fastCoefficientPoint Y (complexOrdinaryPart x)).2.2.2 - complexify S.parameterCenter‖ ≤
        3 / 2 * κ.parameter ∧
      (∀ t, ‖(B.pointAt j x).1 t‖ ≤ 3 / 2 * κ.slot) ∧
      (∀ t, B.Early j t → (B.pointAt j x).1 t = 0) ∧
      Q.Regular (B.pointAt j x) ∧
      96 * ((fastCutoff κ.cutoff p : ℝ) + 1) ≤ ‖Q.value (B.pointAt j x)‖ ∧
      -‖Q.value (B.pointAt j x)‖ / 3 ≤ (Q.value (B.pointAt j x)).re ∧
      ‖Q.value (B.pointAt j x)‖ ≤ Wc * W ∧
      (∀ (μ : MixedFastIndex S) (l : ℤ), l ≠ 0 → l.natAbs ≤ Mf →
        δ / 2 ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (Q.value (B.pointAt j x) - 0)‖) ∧
      (∀ t, ‖B.factor t (complexOrdinaryPart x)‖ ≤ K₁) ∧
      (∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x l).re| ≤ s + 1) ∧
      (∀ z : ℂ, ‖z‖ ≤ ‖fastSlotAt g (B.pointAt j x).1 .shift trivial‖ →
        mixedChartPoleFree S Mf (Q.value (B.pointAt j x)) z) := by
    intro x hx
    have hd : ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) := by
      rw [Metric.mem_ball, dist_eq_norm, hrad] at hx; exact hx
    have hd₁ : ‖x - x₀‖ < ε / (C₁ * W) ^ (m + 1) := by
      refine lt_of_lt_of_le hd (div_le_div_of_nonneg_left hεpos.le (by positivity) ?_)
      exact pow_le_pow_left₀ (by positivity) (by gcongr; exact le_max_left _ _) _
    have hd₂ : ‖x - x₀‖ < ε / (C₂ * W) ^ (m + 1) := by
      refine lt_of_lt_of_le hd (div_le_div_of_nonneg_left hεpos.le (by positivity) ?_)
      exact pow_le_pow_left₀ (by positivity) (by gcongr; exact le_max_right _ _) _
    obtain ⟨hxo, hxb, hma, hms, hmp, hre, hfac, harg⟩ :=
      hmot j W s ε hW hs hεpos hε1 x₀ x hx₀o hWx hsx hd₁
    have hcm := hrat j W s ε hjk hW hs hεpos hε1 x₀ x hx₀o hWx hsx (fun t => (hx₀r t).le) hd₂
    have hcm' : ‖Q.value (B.pointAt j x) - c₀‖ ≤ δ / (4 * ((Mf : ℝ) + 1)) := hcm.trans hΔ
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
    have hearly : ∀ t, B.Early j t → (B.pointAt j x).1 t = 0 := by
      intro t he; simp [FlagPresentation.pointAt, he]
    have hslot : ∀ t, ‖(B.pointAt j x).1 t‖ ≤ 5 / 4 * κ.slot := by
      intro t
      by_cases he : B.Early j t
      · rw [hearly t he, norm_zero]; positivity
      · have h1 : (B.pointAt j x).1 t = B.argument t x := by simp [FlagPresentation.pointAt, he]
        have h2 : (B.pointAt j x₀).1 t = B.argument t x₀ := by simp [FlagPresentation.pointAt, he]
        have h3 := hx₀r t
        rw [h2] at h3
        rw [h1]
        have := norm_sub_norm_le (B.argument t x) (B.argument t x₀)
        linarith [harg t he]
    obtain ⟨hregx, -, -⟩ := fastRatio_norm_bounds g Φ κ ν hν j x hjk (fun t => by linarith [hslot t])
    set cx := Q.value (B.pointAt j x) with hcx
    have hcxlo : 96 * ((fastCutoff κ.cutoff p : ℝ) + 1) + 3 / 4 ≤ ‖cx‖ := by
      have := norm_sub_norm_le c₀ cx
      rw [norm_sub_rev] at this
      linarith
    have hcxup : ‖cx‖ ≤ Wc * W := by
      have := norm_sub_norm_le cx c₀
      have h2 : 5 / 3 * U * W + 1 / 4 ≤ Wc * W := by
        have : Wc * W = 5 / 3 * U * W + W := by simp only [hWc]; ring
        linarith
      linarith
    have hcxre : -‖cx‖ / 3 ≤ cx.re := by
      have h1 : |cx.re - c₀.re| ≤ ‖cx - c₀‖ := by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
      have h2 := norm_sub_norm_le c₀ cx
      rw [norm_sub_rev] at h2
      have h3 := abs_le.mp h1
      have hcut0 : (0 : ℝ) ≤ (fastCutoff κ.cutoff p : ℝ) := Nat.cast_nonneg _
      linarith
    have hpmx : ∀ (μ : MixedFastIndex S) (l : ℤ), l ≠ 0 → l.natAbs ≤ Mf →
        δ / 2 ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (cx - 0)‖ := by
      intro μ l hl hlM
      have h0 := hpm₀ μ l hl hlM
      have hsplit : (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (cx - 0) =
          ((mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c₀ - 0)) + (l : ℂ) * (cx - c₀) := by ring
      have hl' : ‖(l : ℂ)‖ ≤ (Mf : ℝ) := by
        rw [Complex.norm_intCast]
        have h1 : |l| ≤ (Mf : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hlM
        exact_mod_cast h1
      have hlv : ‖(l : ℂ) * (cx - c₀)‖ ≤ δ / 4 := by
        rw [norm_mul]
        calc ‖(l : ℂ)‖ * ‖cx - c₀‖ ≤ (Mf : ℝ) * (δ / (4 * ((Mf : ℝ) + 1))) := by gcongr
          _ ≤ ((Mf : ℝ) + 1) * (δ / (4 * ((Mf : ℝ) + 1))) := by gcongr; linarith
          _ = δ / 4 := by field_simp
      have := norm_sub_le ((mixedChartImbalance S μ : ℂ) + (l : ℂ) * (cx - 0)) ((l : ℂ) * (cx - c₀))
      rw [hsplit, add_sub_cancel_right] at this
      rw [hsplit]
      linarith
    have hpfx : mixedChartPoleFree S Mf cx 0 := by
      intro μ l hl hlM h0
      have := hpmx μ l hl hlM
      rw [h0, norm_zero] at this
      linarith
    have hclx : ∀ z : ℂ, ‖z‖ ≤ ‖fastSlotAt g (B.pointAt j x).1 .shift trivial‖ →
        mixedChartPoleFree S Mf cx z := by
      have hDm : ‖fastSlotAt g (B.pointAt j x).1 .shift trivial -
          fastSlotAt g (B.pointAt j x₀).1 .shift trivial‖ ≤ δ / (4 * ((Mf : ℝ) + 1)) := by
        by_cases he : B.Early j (fastSlotEquiv g ⟨.shift, trivial⟩)
        · have h1 : (B.pointAt j x).1 (fastSlotEquiv g ⟨.shift, trivial⟩) = 0 := hearly _ he
          have h2 : (B.pointAt j x₀).1 (fastSlotEquiv g ⟨.shift, trivial⟩) = 0 := by
            simp [FlagPresentation.pointAt, he]
          show ‖(B.pointAt j x).1 (fastSlotEquiv g ⟨.shift, trivial⟩) -
            (B.pointAt j x₀).1 (fastSlotEquiv g ⟨.shift, trivial⟩)‖ ≤ _
          rw [h1, h2, sub_zero, norm_zero]; positivity
        · have h1 : (B.pointAt j x).1 (fastSlotEquiv g ⟨.shift, trivial⟩) =
              B.argument (fastSlotEquiv g ⟨.shift, trivial⟩) x := by
            simp [FlagPresentation.pointAt, he]
          have h2 : (B.pointAt j x₀).1 (fastSlotEquiv g ⟨.shift, trivial⟩) =
              B.argument (fastSlotEquiv g ⟨.shift, trivial⟩) x₀ := by
            simp [FlagPresentation.pointAt, he]
          show ‖(B.pointAt j x).1 (fastSlotEquiv g ⟨.shift, trivial⟩) -
            (B.pointAt j x₀).1 (fastSlotEquiv g ⟨.shift, trivial⟩)‖ ≤ _
          rw [h1, h2]
          exact (harg _ he).trans hΔD
      have hη : 4 * (fastFiberOrder ν : ℝ) * (δ / (4 * ((Mf : ℝ) + 1))) < δ := by
        rw [← hMf]
        have hMf0 : (0 : ℝ) ≤ (Mf : ℝ) := Nat.cast_nonneg _
        rw [show 4 * (Mf : ℝ) * (δ / (4 * ((Mf : ℝ) + 1))) = δ * ((Mf : ℝ) / ((Mf : ℝ) + 1)) by
          field_simp]
        have : (Mf : ℝ) / ((Mf : ℝ) + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
        nlinarith
      exact fastPoleFree_disc_of_near S ν c₀ cx _ _ δ (δ / (4 * ((Mf : ℝ) + 1))) hsep₀ hx₀cl hcm' hDm hη
    have hwide : B.pointAt j x ∈
        fastPresWideRoom g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p := by
      have hsmall := (fastPoleRatio_corrections_small g Φ κ (fastExtension D) (B.pointAt j x).1
        (fun t => by linarith [hslot t]) (B.pointAt j x).2).1
      have hunit := fastPreChart_pole_unit_ne_zero g ν hν (complexOrdinaryPart x) hxo
      have hne : g.ratioUnit (fastExtension D) (B.pointAt j x).2 *
          (1 + ∑ t, Q.numerator t (B.pointAt j x).2 * (B.pointAt j x).1 t) ≠ 0 := by
        refine mul_ne_zero hunit ?_
        intro h0
        have h1 : ∑ t, Q.numerator t (B.pointAt j x).2 * (B.pointAt j x).1 t = -1 := by
          linear_combination h0
        rw [h1, norm_neg, norm_one] at hsmall
        norm_num at hsmall
      have hcxpos : 0 < ‖cx‖ := by
        have : (0 : ℝ) ≤ (fastCutoff κ.cutoff p : ℝ) := Nat.cast_nonneg _
        linarith
      refine ⟨hxo, lt_of_le_of_lt ha (by linarith), lt_of_le_of_lt hs' (by linarith),
        lt_of_le_of_lt hp' (by linarith), fun t => lt_of_le_of_lt (hslot t) (by linarith), hne,
        fun _ => ⟨hregx, ⟨?_, ?_, by simp, lt_of_le_of_lt hp' (by linarith), hpfx, hpfx⟩, hclx⟩,
        fastRatioUnit_room_floor κ (fastRatioUnit_lower_ball g Φ κ _ (Metric.ball_subset_closedBall hxb))⟩
      · have : (0 : ℝ) ≤ (fastCutoff κ.cutoff p : ℝ) := Nat.cast_nonneg _
        show 64 * ((fastCutoff κ.cutoff p : ℝ) + 1) < ‖cx‖
        linarith
      · show -‖cx‖ / 2 < cx.re
        linarith
    exact ⟨⟨hxo, hwide⟩, Metric.ball_subset_closedBall hxb, ha, hs', hp',
      fun t => by linarith [hslot t], hearly, hregx, by linarith, hcxre, hcxup, hpmx, hfac, hre, hclx⟩
  set Λ := W ^ Nmax * δ⁻¹ ^ Nmax with hΛ
  have hδinv : 1 ≤ δ⁻¹ := one_le_inv₀ hδ |>.mpr hδ1
  have hΛ0 : 0 ≤ Λ := by positivity
  obtain ⟨han, hbd⟩ := hball
    (fastPresWideRoom g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
    (fastPresWideRoom_isOpen g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
    (fastValue g Y Φ word κ.cutoff κ.gevrey ν false p) (fastValue_analytic_wide g Φ κ word ν false p)
    (Metric.ball x₀ (poleCauchyRadius m N C₀ ε₀ c W s δ)) s Λ hs hΛ0
    (fun x hx => (hfacts x hx).1)
    (fun β hmatch x hx => by
      obtain ⟨-, hxb, ha, hs', hp', hslot, hearly, hregx, hcut', hre', hup, hpm, -, -, hcl⟩ := hfacts x hx
      have hβ : ∀ t, β t ≠ 0 → B.Early j t := by
        intro t ht; by_contra he; exact ht (hmatch.1 t he)
      have hWc' : 1 ≤ Wc * W := one_le_mul_of_one_le_of_one_le hWc1 hW
      have h := hT' β hβ p (Wc * W) (δ / 2) hWc' (half_pos hδ) (by linarith) (B.pointAt j x)
        hxb ha hs' hp' hslot hearly hregx hcut' hre' hup hpm hcl
      have hle : N₀ β ≤ Nmax := Finset.le_sup ((Set.Finite.mem_toFinset hfin).2 hmatch)
      set X := 2 * Wc * W * δ⁻¹ with hX
      have hX1 : 1 ≤ X := by
        have : 1 ≤ 2 * Wc * W := by linarith [show 2 * Wc * W = 2 * (Wc * W) by ring]
        calc (1 : ℝ) ≤ 2 * Wc * W * 1 := by linarith
          _ ≤ X := by rw [hX]; gcongr
      have hpow : (Wc * W) ^ N₀ β * (δ / 2)⁻¹ ^ N₀ β = X ^ N₀ β := by
        rw [← mul_pow]; congr 1; rw [hX]; field_simp
      have hXle : X ^ N₀ β ≤ X ^ Nmax := pow_le_pow_right₀ hX1 hle
      have hXeq : X ^ Nmax = (2 * Wc) ^ Nmax * Λ := by
        rw [hX, hΛ, ← mul_pow, ← mul_pow]; congr 1; ring
      calc ‖smallTaylorCoeff (fastValue g Y Φ word κ.cutoff κ.gevrey ν false p) (B.pointAt j x) β‖
          ≤ M₀ β * (Wc * W) ^ N₀ β * (δ / 2)⁻¹ ^ N₀ β := h
        _ = M₀ β * X ^ N₀ β := by rw [mul_assoc, hpow]
        _ ≤ M₀ β * X ^ Nmax := mul_le_mul_of_nonneg_left hXle (hM₀ β)
        _ = Λ * Mb β := by rw [hXeq, hMb]; ring)
    (fun x hx => (hfacts x hx).2.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun x hx => (hfacts x hx).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  refine ⟨han, fun x hx => (hbd x hx).trans ?_⟩
  have hNle : Nmax ≤ N := Nat.le_succ _
  have h1 : W ^ Nmax ≤ W ^ N := pow_le_pow_right₀ hW hNle
  have h2 : δ⁻¹ ^ Nmax ≤ δ⁻¹ ^ N := pow_le_pow_right₀ hδinv hNle
  have h3 : Real.exp (c₃ * s) ≤ Real.exp (c * s) := Real.exp_le_exp.mpr (by nlinarith)
  calc Λ * M * Real.exp (c₃ * s) = M * (W ^ Nmax * δ⁻¹ ^ Nmax) * Real.exp (c₃ * s) := by rw [hΛ]; ring
    _ ≤ M * (W ^ N * δ⁻¹ ^ N) * Real.exp (c * s) := by gcongr
    _ = M * W ^ N * δ⁻¹ ^ N * Real.exp (c * s) := by ring
/-- Final cutoff-free extractions use ordinary fixed polydiscs: with radius half the slot radius, the polydisc about the
point at band `j + 1` of a point of the extraction domain at band `j` stays in the wide room, where the value is
bounded. Source: `08-mixed.tex:1175–1183`. -/
theorem fastLaterBound_true {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (p : ℤ) :
    ∃ M : ℝ,
      ∀ x ∈ (fastStagePres g Φ κ word ν hν true p).extractDomain j,
        ∀ y : (Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count → ℂ) × ComplexSpace n,
          y.2 = ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (j + 1) x).2 →
          (∀ t, ‖y.1 t - ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (j + 1) x).1 t‖ ≤
            κ.slot / 2) →
          y ∈ fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p ∧
            ‖fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p y‖ ≤ M := by
  classical
  set B := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν with hB
  obtain ⟨M, hM⟩ := fastValue_true_bounded g Φ κ word ν p
  refine ⟨M, ?_⟩
  intro x hx y hy2 hyd
  have hx2 : B.pointAt j x ∈
      fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p := hx.2
  obtain ⟨hxo, ha, hs, hp, hr, -, -, hu⟩ := hx2
  have hy2' : y.2 = (B.pointAt j x).2 := by rw [hy2]; rfl
  have hslot : ∀ t, ‖y.1 t‖ < 3 / 2 * κ.slot := by
    intro t
    have h1 := hyd t
    by_cases he : B.Early (j + 1) t
    · have h0 : (B.pointAt (j + 1) x).1 t = 0 := by simp [FlagPresentation.pointAt, he]
      rw [h0, sub_zero] at h1
      linarith [κ.slot_pos]
    · have he' : ¬ B.Early j t := fun h => he (by unfold FlagPresentation.Early at h ⊢; omega)
      have h2 : (B.pointAt (j + 1) x).1 t = (B.pointAt j x).1 t := by
        simp [FlagPresentation.pointAt, he, he']
      rw [h2] at h1
      have h3 := hr t
      have := norm_sub_norm_le (y.1 t) ((B.pointAt j x).1 t)
      linarith
  rw [← hy2'] at hxo ha hs hp hu
  have hsmall := (fastPoleRatio_corrections_small g Φ κ (fastExtension D) y.1
    (fun t => by linarith [hslot t, κ.slot_pos]) y.2).1
  have hunit : g.ratioUnit (fastExtension D) y.2 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu
    linarith [κ.cutoff_pos]
  have hne : g.ratioUnit (fastExtension D) y.2 *
      (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t) ≠ 0 := by
    refine mul_ne_zero hunit ?_
    intro h0
    have h1 : ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t = -1 := by
      linear_combination h0
    rw [h1, norm_neg, norm_one] at hsmall
    norm_num at hsmall
  refine ⟨⟨hxo, by linarith [κ.amplitude_pos], by linarith [κ.state_pos], by linarith [κ.parameter_pos],
    (fun t => by linarith [hslot t, κ.slot_pos]), hne, (fun h => by cases h), hu⟩,
    hM y hxo ha hs hp (fun t => (hslot t).le) hu⟩

end Hilbert16.MixedLayers
