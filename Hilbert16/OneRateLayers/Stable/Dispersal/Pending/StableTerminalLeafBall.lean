import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.ChartRestriction
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableExponentPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableFactorAnalytic
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableJetGevreyWide
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableLeafDegree
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableValueWide
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableLeafBridge
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.PrefixSupport
/-! # Uniform balls of the terminal stable values -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- A nonzero exponent tuple has a first nonzero coordinate, so its first index is below the length. -/
private theorem terminalLeafFirstIndex_of_exists {m : ℕ} (ν : Space m)
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν < m := by
  unfold flagFirstIndex
  rw [dif_pos h]
  obtain ⟨hl, -⟩ := Nat.find_spec h
  exact hl

/-- A lexicographically positive exponent tuple has a first index below its length. -/
private theorem terminalLeafFirstIndex_of_pos {m : ℕ} (ν : Space m)
    (h : 0 < exponentOfCoordinates m ν) : flagFirstIndex ν < m := by
  by_contra hcon
  have hz : ν = 0 := by
    funext l
    by_contra hne
    exact hcon (terminalLeafFirstIndex_of_exists ν ⟨l.val, l.isLt, hne⟩)
  rw [hz, exponentOfCoordinates_zero] at h
  exact lt_irrefl _ h

/-- The ordinary part of a point whose free coordinates are zero is the given ordinary point. -/
private theorem terminalLeafOrdinaryPart_append {n k : ℕ} (w : ComplexSpace n) :
    complexOrdinaryPart (Fin.append w (0 : ComplexSpace k)) = w := by
  funext j
  simp [complexOrdinaryPart, Fin.append_left]

/-- Membership in the ordinary domain of a restricted chart: restricting to a smaller complex ball
keeps the domains of the ordinary data and cuts only the chart domain. -/
private theorem terminalLeafMem_restrict {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D} (Y : StableChartData A E)
    {ρ : ℝ} (hρ : 0 < ρ) {w : ComplexSpace n} (hw : w ∈ Y.ordinaryDomain)
    (hball : w ∈ Metric.ball (complexify b) ρ) : w ∈ (Y.restrict ρ hρ).ordinaryDomain := by
  obtain ⟨⟨hE, hclock⟩, hbound⟩ := hw
  exact ⟨⟨⟨hE, hball⟩, hclock⟩, hbound⟩

/-- The complexified bounded arguments of stable chart data are analytic on its ordinary domain. -/
private theorem terminalLeafAnalytic_boundedPoint {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D} (Y : StableChartData A E)
    (w : ComplexSpace n) (hw : w ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z => stableBoundedPointAt Y z) w := by
  change w ∈ (E.domain ∩ Y.clock.domain) ∩ ⋂ j, (Y.bounded j).domain at hw
  have hboundedValues : AnalyticAt ℂ
      (fun z : ComplexSpace n => fun j : Fin a => (Y.bounded j).value z) w := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hj : w ∈ (Y.bounded j).domain := Set.mem_iInter.mp hw.2 j
    exact (Y.bounded j).analytic _ hj
  let layoutCLM : ComplexSpace a →L[ℂ] ℂ × StableBoundedPoint S :=
    LinearMap.toContinuousLinearMap
      { toFun := stableComplexLayout C
        map_add' := by
          intro x z
          simp [stableComplexLayout, Finset.sum_add_distrib, add_smul]
        map_smul' := by
          intro c x
          simp [stableComplexLayout, Finset.smul_sum, smul_smul] }
  have hlayout : AnalyticAt ℂ
      (fun z : ComplexSpace n => stableComplexLayout C (fun j => (Y.bounded j).value z)) w :=
    layoutCLM.analyticAt _ |>.comp hboundedValues
  have hpart : AnalyticAt ℂ
      (fun z : ComplexSpace n => (stableComplexLayout C (fun j => (Y.bounded j).value z)).2) w :=
    analyticAt_snd.comp hlayout
  exact hpart

/-- Taylor coefficients in the small arguments of a function analytic on a set, at the points with
zero small arguments, are analytic in the ordinary point. -/
private theorem terminalLeafAnalytic_smallTaylorCoeff {p : ℕ}
    (f : (Fin p → ℂ) × ComplexSpace n → ℂ)
    {U : Set ((Fin p → ℂ) × ComplexSpace n)} (hf : AnalyticOnNhd ℂ f U) (β : Fin p → ℕ) :
    AnalyticOnNhd ℂ (fun w : ComplexSpace n => smallTaylorCoeff f (0, w) β)
      {w | ((0 : Fin p → ℂ), w) ∈ U} := by
  intro w hw
  have hI : AnalyticAt ℂ (iteratedFDeriv ℂ (multiIndexList β).length f)
      ((0 : Fin p → ℂ), w) := hf.iteratedFDeriv (multiIndexList β).length ((0 : Fin p → ℂ), w) hw
  have hφ : AnalyticAt ℂ (fun w' : ComplexSpace n => ((0 : Fin p → ℂ), w')) w :=
    analyticAt_const.prod analyticAt_id
  have hcomp := hI.comp hφ
  set v : Fin (multiIndexList β).length → (Fin p → ℂ) × ComplexSpace n :=
    fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ComplexSpace n))
  have hev : AnalyticAt ℂ (fun g : ContinuousMultilinearMap ℂ
      (fun _ : Fin (multiIndexList β).length => (Fin p → ℂ) × ComplexSpace n) ℂ => g v)
      (iteratedFDeriv ℂ (multiIndexList β).length f ((0 : Fin p → ℂ), w)) :=
    (ContinuousMultilinearMap.apply ℂ _ ℂ v).analyticAt _
  have hcomp : AnalyticAt ℂ (fun w' : ComplexSpace n =>
      iteratedFDeriv ℂ (multiIndexList β).length f ((0 : Fin p → ℂ), w')) w := hI.comp hφ
  have h2 : AnalyticAt ℂ (fun w' : ComplexSpace n =>
      iteratedFDeriv ℂ (multiIndexList β).length f ((0 : Fin p → ℂ), w') v) w :=
    AnalyticAt.comp (f := fun w' : ComplexSpace n =>
      iteratedFDeriv ℂ (multiIndexList β).length f ((0 : Fin p → ℂ), w')) (x := w) hev hcomp
  have hne : (∏ t, ((β t).factorial : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro t _
    exact_mod_cast Nat.factorial_ne_zero _
  unfold smallTaylorCoeff
  exact h2.div analyticAt_const hne

/-- **Uniform balls of the terminal stable values**: for every exponent tuple there are a radius and a
bound such that the terminal function `stableLeafValue` is analytic and bounded on the ball of that radius
about every point of the stable box room.
Source: `07-regular.tex:478–509`; `08-mixed.tex:1240–1246`. -/
theorem stableLeafValue_ball_bound (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) (ν : Space m) :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ w ∈ stableBoxRoom B (stableChartData A),
      AnalyticOnNhd ℂ (stableLeafValue X C word A ν) (Metric.ball w r) ∧
        ∀ w' ∈ Metric.ball w r, ‖stableLeafValue X C word A ν w'‖ ≤ M := by
  obtain ⟨Dd, hDd⟩ := stableLeafExtract_degree_zero X C word A ν
  have hρ : 0 < stableChartRadius A := stableChartRadius_pos A
  have hR : 0 < B.inputRadius := B.input_positive
  have hRp : 0 < B.parameterRadius := B.parameter_positive
  have hmarg : 0 ≤ stableBoxMargin B A := le_max_left _ _
  set ρc := stableChartRadius A with hρc
  have h2ρ : 0 < 2 * ρc := by linarith
  set Y₀ := stableBaseChartData A with hY₀
  set Y₂ := Y₀.restrict (2 * ρc) h2ρ with hY₂
  set κ := stableCharge A ν with hκ
  -- the chart data of the stable atlas and the restriction `Y₂` have the same value functions
  have hVeq : ∀ d, stableValue X C word (stableChartData A) κ d = stableValue X C word Y₂ κ d :=
    fun _ => rfl
  have hEarly : ∀ d t, (stablePresentation X C word (stableChartData A) κ d).Early m t :=
    fun _ t => terminalLeafFirstIndex_of_pos _ (stableExponent_positive A t)
  -- the ball `ball (complexify b) (4 ρc)` lies in the base ordinary domain
  have hsubB : Metric.ball (complexify b) (4 * ρc) ⊆ Y₀.ordinaryDomain := ball_stableChartRadius A
  have hcl2 : Metric.closedBall (complexify b) (2 * ρc) ⊆ Y₀.ordinaryDomain :=
    (Metric.closedBall_subset_ball (by linarith)).trans hsubB
  -- uniform continuity of the bounded arguments on the closed ball of radius `2 ρc`
  have hcontB : ContinuousOn (fun z : ComplexSpace n => stableBoundedPointAt Y₀ z)
      (Metric.closedBall (complexify b) (2 * ρc)) :=
    fun z hz => (terminalLeafAnalytic_boundedPoint Y₀ z (hcl2 hz)).continuousAt.continuousWithinAt
  have hεpos : 0 < min (B.inputRadius / 2) (B.parameterRadius / 2) :=
    lt_min (by linarith) (by linarith)
  obtain ⟨δ₀, hδ₀, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous hcontB) _ hεpos
  obtain ⟨δ, hδpos, hδρ, hδunif⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρc / 2 ∧
      ∀ x ∈ Metric.closedBall (complexify b) (2 * ρc),
        ∀ y ∈ Metric.closedBall (complexify b) (2 * ρc), dist x y < δ →
          dist (stableBoundedPointAt Y₀ x) (stableBoundedPointAt Y₀ y) <
            min (B.inputRadius / 2) (B.parameterRadius / 2) :=
    ⟨min δ₀ (ρc / 2), lt_min hδ₀ (by linarith), min_le_right _ _, fun x hx y hy h =>
      hunif x hx y hy (lt_of_lt_of_le h (min_le_left _ _))⟩
  -- the radius-`δ` neighbourhood of a box point stays in the closed ball of radius `3 ρc / 2`
  have hnear : ∀ w ∈ stableBoxRoom B (stableChartData A), ∀ w' ∈ Metric.ball w δ,
      w ∈ Metric.ball (complexify b) ρc ∧ w' ∈ Metric.closedBall (complexify b) (3 / 2 * ρc) := by
    intro w hw w' hw'
    have hwb : w ∈ Metric.ball (complexify b) ρc :=
      (StableChartData.restrict_ordinaryDomain (stableBaseChartData A) ρc hρ hw.1).2
    refine ⟨hwb, ?_⟩
    rw [Metric.mem_ball] at hwb hw'
    rw [Metric.mem_closedBall]
    have := dist_triangle w' w (complexify b)
    linarith
  -- the bounded arguments stay in the enlarged library box near the box room
  have hboxB : ∀ w ∈ stableBoxRoom B (stableChartData A), ∀ w' ∈ Metric.ball w δ,
      stableBoundedPointAt Y₀ w' ∈
        stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) := by
    intro w hw w' hw'
    obtain ⟨hwb, hw'b⟩ := hnear w hw w' hw'
    have hwK : w ∈ Metric.closedBall (complexify b) (2 * ρc) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hwb)
    have hw'K : w' ∈ Metric.closedBall (complexify b) (2 * ρc) :=
      Metric.closedBall_subset_closedBall (by linarith) hw'b
    have hd := hδunif w' hw'K w hwK (Metric.mem_ball.mp hw')
    set p' := stableBoundedPointAt Y₀ w' with hp'
    set p := stableBoundedPointAt Y₀ w with hp
    rw [Prod.dist_eq] at hd
    have hd1 : dist p'.1 p.1 < B.inputRadius / 2 :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hd) (min_le_left _ _)
    have hd2 : dist p'.2 p.2 < B.parameterRadius / 2 :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hd) (min_le_right _ _)
    have hm : p ∈ stableBoundedBox S (B.inputRadius - stableBoxMargin B A)
        (B.parameterRadius - stableBoxMargin B A) := hw.2
    obtain ⟨hm1, hm2⟩ := hm
    show ‖p'.1‖ < 3 / 2 * B.inputRadius ∧ ‖p'.2 - complexify S.parameterCenter‖ < 3 / 2 * B.parameterRadius
    have t1 := dist_triangle p'.1 p.1 0
    have t2 := dist_triangle p'.2 p.2 (complexify S.parameterCenter)
    simp only [dist_eq_norm, sub_zero] at t1 t2 hd1 hd2 hm1 hm2 ⊢
    exact ⟨by linarith, by linarith⟩
  -- the compact set of ordinary points near the box whose bounded arguments lie in a closed box
  obtain ⟨Kset, hKset⟩ : ∃ K : Set (ComplexSpace n), K =
      Metric.closedBall (complexify b) (3 / 2 * ρc) ∩
        stableBoundedPointAt Y₀ ⁻¹' (Metric.closedBall (0 : ℂ) (3 / 2 * B.inputRadius) ×ˢ
          Metric.closedBall (complexify S.parameterCenter) (3 / 2 * B.parameterRadius)) :=
    ⟨_, rfl⟩
  have hKc : IsCompact Kset := by
    rw [hKset]
    have hcontK : ContinuousOn (fun z : ComplexSpace n => stableBoundedPointAt Y₀ z)
        (Metric.closedBall (complexify b) (3 / 2 * ρc)) :=
      hcontB.mono (Metric.closedBall_subset_closedBall (by linarith))
    have hclosed : IsClosed (Metric.closedBall (complexify b) (3 / 2 * ρc) ∩
        stableBoundedPointAt Y₀ ⁻¹' (Metric.closedBall (0 : ℂ) (3 / 2 * B.inputRadius) ×ˢ
          Metric.closedBall (complexify S.parameterCenter) (3 / 2 * B.parameterRadius))) :=
      hcontK.preimage_isClosed_of_isClosed Metric.isClosed_closedBall
        (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)
    exact (isCompact_closedBall _ _).of_isClosed_subset hclosed Set.inter_subset_left
  have hKmem : ∀ w ∈ stableBoxRoom B (stableChartData A), ∀ w' ∈ Metric.ball w δ, w' ∈ Kset := by
    intro w hw w' hw'
    obtain ⟨-, hw'b⟩ := hnear w hw w' hw'
    obtain ⟨hb1, hb2⟩ := hboxB w hw w' hw'
    rw [hKset, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    refine ⟨hw'b, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt hb1
    · rw [Metric.mem_closedBall, dist_eq_norm]
      exact le_of_lt hb2
  -- on `Kset` the zero section lies in the wide room of the restricted chart
  have hKwide : ∀ w' ∈ Kset, ((0 : Fin (m + 3) → ℂ), w') ∈ stableWideRoom (B := B) Y₂ := by
    intro w' hw'
    rw [hKset, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod] at hw'
    obtain ⟨hc, hp1, hp2⟩ := hw'
    rw [Metric.mem_closedBall, dist_zero_right] at hp1
    rw [Metric.mem_closedBall, dist_eq_norm] at hp2
    have hY0 : w' ∈ Y₀.ordinaryDomain :=
      hcl2 (Metric.closedBall_subset_closedBall (by linarith) hc)
    have hY2 : w' ∈ Y₂.ordinaryDomain :=
      terminalLeafMem_restrict Y₀ h2ρ hY0 (Metric.closedBall_subset_ball (by linarith) hc)
    show w' ∈ Y₂.ordinaryDomain ∧
      stableBoundedPointAt Y₂ w' ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) ∧
      ‖stableTheta Y₂ ((0 : Fin (m + 3) → ℂ), w')‖ < 1 / 2
    refine ⟨hY2, ?_, ?_⟩
    · show ‖(stableBoundedPointAt Y₀ w').1‖ < 2 * B.inputRadius ∧
        ‖(stableBoundedPointAt Y₀ w').2 - complexify S.parameterCenter‖ < 2 * B.parameterRadius
      exact ⟨by linarith, by linarith⟩
    · norm_num [stableTheta]
  -- the wide room contains the zero section over the box neighbourhood
  have hwide : ∀ w ∈ stableBoxRoom B (stableChartData A), ∀ w' ∈ Metric.ball w δ,
      ((0 : Fin (m + 3) → ℂ), w') ∈ stableWideRoom (B := B) Y₂ :=
    fun w hw w' hw' => hKwide w' (hKmem w hw w' hw')
  -- the value of each degree is analytic at zero small arguments near the box
  have hana : ∀ w ∈ stableBoxRoom B (stableChartData A), ∀ w' ∈ Metric.ball w δ, ∀ d,
      AnalyticAt ℂ (stableValue X C word (stableChartData A) κ d) ((0 : Fin (m + 3) → ℂ), w') := by
    intro w hw w' hw' d
    rw [hVeq d]
    exact analyticOnNhd_stableValue_wide X C word Y₂ κ d _ (hwide w hw w' hw')
  -- the leading-degree cut: only finitely many degrees contribute near the box
  have hsum : ∀ w ∈ stableBoxRoom B (stableChartData A), ∀ w' ∈ Metric.ball w δ,
      stableLeafValue X C word A ν w' = ∑ d ∈ Finset.range (Dd + 1),
        (stablePresentation X C word (stableChartData A) κ d).extract m le_rfl ν
          (Fin.append w' 0) := by
    intro w hw w' hw'
    have hsupp : Function.support (fun d : ℕ =>
        (stablePresentation X C word (stableChartData A) κ d).extract m le_rfl ν
          (Fin.append w' 0)) ⊆ ↑(Finset.range (Dd + 1)) := by
      intro d hd
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hcon
      exact (Function.mem_support.mp hd) (hDd d (by omega) w' (hana w hw w' hw' d))
    exact finsum_eq_sum_of_support_subset _ hsupp
  -- the presentation at the band `m`: the point and the shifts are the chart point and factors
  have hpt : ∀ d (w' : ComplexSpace n),
      (stablePresentation X C word (stableChartData A) κ d).pointAt m (Fin.append w' 0) =
        ((0 : Fin (m + 3) → ℂ), w') := by
    intro d w'
    unfold FlagPresentation.pointAt
    refine Prod.ext (funext fun t => ?_) (terminalLeafOrdinaryPart_append w')
    exact (if_pos (hEarly d t)).trans rfl
  have hshift : ∀ d t (w' : ComplexSpace n),
      (stablePresentation X C word (stableChartData A) κ d).shifted m t (Fin.append w' 0) =
        stableFactor Y₀ t w' := by
    intro d t w'
    have hlt : ∀ l : Fin m, ¬ (m ≤ (l : ℕ)) := fun l => not_le.mpr l.isLt
    have h1 : flagShiftFrom (stableChartExtension A) m (stableExponent A t) (Fin.append w' 0) = 1 := by
      simp [flagShiftFrom, hlt]
    show flagShiftFrom _ m (stableExponent A t) (Fin.append w' 0) *
      stableFactor (stableChartData A) t (complexOrdinaryPart (Fin.append w' 0)) = stableFactor Y₀ t w'
    rw [h1, one_mul, terminalLeafOrdinaryPart_append]
    rfl
  -- the extraction at a point is the finite sum over matching multi-indices
  have hext : ∀ d (w' : ComplexSpace n),
      (stablePresentation X C word (stableChartData A) κ d).extract m le_rfl ν (Fin.append w' 0) =
        ∑ β ∈ (FlagPresentation.matches_finite
            (stablePresentation X C word (stableChartData A) κ d) m le_rfl ν).toFinset,
          smallTaylorCoeff (stableValue X C word Y₂ κ d) ((0 : Fin (m + 3) → ℂ), w') β *
            ∏ t, stableFactor Y₀ t w' ^ β t := by
    intro d w'
    rw [FlagPresentation.extract_eq_sum _ m le_rfl ν
      (FlagPresentation.matches_finite _ m le_rfl ν) (Fin.append w' 0)]
    simp only [hpt, hshift]
    rfl
  -- analyticity of the Taylor coefficients of each degree near the box
  have hTermA : ∀ w ∈ stableBoxRoom B (stableChartData A), ∀ d (β : Fin (m + 3) → ℕ),
      AnalyticOnNhd ℂ (fun w' : ComplexSpace n =>
        smallTaylorCoeff (stableValue X C word Y₂ κ d) ((0 : Fin (m + 3) → ℂ), w') β *
          ∏ t, stableFactor Y₀ t w' ^ β t) (Metric.ball w δ) := by
    intro w hw d β w' hw'
    have hY0 : w' ∈ Y₀.ordinaryDomain :=
      hcl2 (Metric.closedBall_subset_closedBall (by linarith) (hnear w hw w' hw').2)
    have hs : AnalyticAt ℂ (fun z : ComplexSpace n =>
        smallTaylorCoeff (stableValue X C word Y₂ κ d) ((0 : Fin (m + 3) → ℂ), z) β) w' :=
      terminalLeafAnalytic_smallTaylorCoeff _ (analyticOnNhd_stableValue_wide X C word Y₂ κ d) β
        w' (hwide w hw w' hw')
    have hp : AnalyticAt ℂ (fun z : ComplexSpace n => ∏ t, stableFactor Y₀ t z ^ β t) w' :=
      Finset.analyticAt_fun_prod _ fun t _ => ((analyticOnNhd_stableFactor Y₀ t) w' hY0).pow (β t)
    exact hs.mul hp
  -- the uniform bounds: factors and Taylor coefficients
  obtain ⟨Kf, hKf0, hKf⟩ : ∃ Kf : ℝ, 0 ≤ Kf ∧ ∀ t : Fin (m + 3),
      ∀ z ∈ Metric.closedBall (complexify b) (2 * ρc), ‖stableFactor Y₀ t z‖ ≤ Kf := by
    have hc : ContinuousOn (fun z : ComplexSpace n => fun t : Fin (m + 3) => stableFactor Y₀ t z)
        (Metric.closedBall (complexify b) (2 * ρc)) :=
      continuousOn_pi.mpr fun t z hz =>
        ((analyticOnNhd_stableFactor Y₀ t) z (hcl2 hz)).continuousAt.continuousWithinAt
    obtain ⟨C₁, hC₁⟩ :=
      (isCompact_closedBall (complexify b) (2 * ρc)).exists_bound_of_continuousOn hc
    refine ⟨max C₁ 0, le_max_right _ _, fun t z hz => ?_⟩
    exact (norm_le_pi_norm (fun t => stableFactor Y₀ t z) t).trans
      ((hC₁ z hz).trans (le_max_left _ _))
  -- the Taylor coefficients of each degree are continuous on the compact set `Kset`, hence bounded there
  have hcontT : ∀ (d : ℕ) (β : Fin (m + 3) → ℕ), ContinuousOn (fun w' : ComplexSpace n =>
      smallTaylorCoeff (stableValue X C word Y₂ κ d) ((0 : Fin (m + 3) → ℂ), w') β) Kset := by
    intro d β w' hw'
    exact (terminalLeafAnalytic_smallTaylorCoeff _ (analyticOnNhd_stableValue_wide X C word Y₂ κ d)
      β w' (hKwide w' hw')).continuousAt.continuousWithinAt
  choose Cb hCb using fun (d : ℕ) (β : Fin (m + 3) → ℕ) => hKc.exists_bound_of_continuousOn (hcontT d β)
  have hTermB : ∀ w ∈ stableBoxRoom B (stableChartData A), ∀ w' ∈ Metric.ball w δ,
      ∀ d (β : Fin (m + 3) → ℕ),
      ‖smallTaylorCoeff (stableValue X C word Y₂ κ d) ((0 : Fin (m + 3) → ℂ), w') β *
          ∏ t, stableFactor Y₀ t w' ^ β t‖ ≤
        |Cb d β| * (max Kf 0) ^ (∑ t, β t) := by
    intro w hw w' hw' d β
    have hs : ‖smallTaylorCoeff (stableValue X C word Y₂ κ d) ((0 : Fin (m + 3) → ℂ), w') β‖ ≤
        |Cb d β| :=
      (hCb d β w' (hKmem w hw w' hw')).trans (le_abs_self _)
    have hfac : ∀ t, ‖stableFactor Y₀ t w'‖ ≤ max Kf 0 := fun t =>
      (hKf t w' (Metric.closedBall_subset_closedBall (by linarith) (hnear w hw w' hw').2)).trans
        (le_max_left _ _)
    have hp : ‖∏ t, stableFactor Y₀ t w' ^ β t‖ ≤ (max Kf 0) ^ (∑ t, β t) := by
      rw [← Finset.prod_pow_eq_pow_sum, norm_prod]
      gcongr with t
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hfac t) _
    rw [norm_mul]
    exact mul_le_mul hs hp (norm_nonneg _) (abs_nonneg _)
  -- the bound on the ball: finitely many degrees, finitely many multi-indices
  obtain ⟨M, hM0, hMbound⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ stableBoxRoom B (stableChartData A),
      ∀ w' ∈ Metric.ball w δ, ‖stableLeafValue X C word A ν w'‖ ≤ M := by
    refine ⟨∑ d ∈ Finset.range (Dd + 1), ∑ β ∈ (FlagPresentation.matches_finite
        (stablePresentation X C word (stableChartData A) κ d) m le_rfl ν).toFinset,
        |Cb d β| * (max Kf 0) ^ (∑ t, β t), ?_, ?_⟩
    · exact Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun β _ =>
        mul_nonneg (abs_nonneg _) (pow_nonneg (le_max_right _ _) _)
    · intro w hw w' hw'
      rw [hsum w hw w' hw']
      simp only [hext]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => hTermB w hw w' hw' d β))
  refine ⟨δ, M, hδpos, hM0, fun w hw => ⟨?_, fun w' hw' => hMbound w hw w' hw'⟩⟩
  -- analyticity on the ball: the leaf value is a finite sum of analytic terms there
  have hEq : Set.EqOn (fun w' : ComplexSpace n => ∑ d ∈ Finset.range (Dd + 1),
      ∑ β ∈ (FlagPresentation.matches_finite
        (stablePresentation X C word (stableChartData A) κ d) m le_rfl ν).toFinset,
        smallTaylorCoeff (stableValue X C word Y₂ κ d) ((0 : Fin (m + 3) → ℂ), w') β *
          ∏ t, stableFactor Y₀ t w' ^ β t)
      (stableLeafValue X C word A ν) (Metric.ball w δ) := by
    intro w' hw'
    rw [hsum w hw w' hw']
    simp only [hext]
  refine AnalyticOnNhd.congr Metric.isOpen_ball ?_ hEq
  exact Finset.analyticOnNhd_fun_sum _ fun d _ =>
    Finset.analyticOnNhd_fun_sum _ fun β _ => hTermA w hw d β

end Hilbert16.OneRateLayers
