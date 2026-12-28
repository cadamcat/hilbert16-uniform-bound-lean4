import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AbsoluteBoundedJoinRatios
import Hilbert16.CleanRoom.Calculus.AbsoluteCentralComparisons
import Hilbert16.CleanRoom.Calculus.AbsoluteCentralJoinRatios
import Hilbert16.CleanRoom.Calculus.AbsoluteCutoffGtBounded
import Hilbert16.CleanRoom.Calculus.AbsoluteFringeComparisons
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberCutoffEqLarge
import Hilbert16.CleanRoom.Calculus.NumberCutoffGtLarge
import Hilbert16.CleanRoom.Calculus.NumberExplicitRatios
import Hilbert16.CleanRoom.Calculus.NumberJoinSlopeRatios
import Hilbert16.CleanRoom.Calculus.NumberSlopeSourceRatios
import Hilbert16.CleanRoom.Calculus.TerminalInnerComparisonClock
import Hilbert16.CleanRoom.Calculus.TerminalRatioBoundedCutoffEqClock
import Hilbert16.CleanRoom.Calculus.TerminalRatioBoundedCutoffGtClock
import Hilbert16.CleanRoom.Calculus.TerminalRatioBoundedCutoffLtClock
import Hilbert16.CleanRoom.Calculus.TerminalRatioBoundedJoinClock
import Hilbert16.CleanRoom.Calculus.TerminalRatioCentralJoinClock
import Hilbert16.CleanRoom.Calculus.TerminalRatioLargeCutoffEqClock
import Hilbert16.CleanRoom.Calculus.TerminalRatioLargeCutoffGtClock
import Hilbert16.CleanRoom.Calculus.TerminalRatioLargeCutoffLtClock
import Hilbert16.CleanRoom.Calculus.TerminalRatioLargeJoinClock
import Hilbert16.CleanRoom.Calculus.TerminalWeightedComparisons
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.SlopeRatios
/-! # Common numerical readiness for the weighted source ratios

Source: `03-separation.tex:521–795,1335–1427`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Assemble the source mechanisms with the same clock allowance. -/
theorem exists_bounded_slope_source_ratio_explicit_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (far : CoupledFarThreshold G)
    {v : ℝ} (farClock : ClockValuesAtMost far.threshold v) (proxyClock : ClockValuesAtMost B.far.threshold v)
    (controlClock : ClockValuesAtMost Q.far.threshold v)
    (e : ℝ) (he : 0 < e) (heps : ∀ i j, j < p → e ≤ (A.test i).geometry.epsilon j) :
    ∀ ρ M : ℝ, 0 < ρ → 0 < M →
      ∃ H : CoupledFarThreshold G, ClockValuesAtMost H.threshold v ∧
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i sign (hp : 0 < p.val) a,
          a ∈ precedingFringeTargets B i sign hp → H.threshold.Ready (A.test i).path a.re →
          precedingSlope (A.test i).path p hp a.re ≤ M →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            (A.test i).geometry.commonStart + 1 ≤ z.re →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            boundedSlopeFactor G.sourcePrecision B.comparison ρ M (∑ j, Q.epsilon j) e *
              Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  intro ρ M hρ hM
  obtain ⟨H₁, clock₁, h₁, hjoin⟩ := exists_bounded_slope_ratio_join_of_window_absolute_clockWithin G Q B far farClock proxyClock controlClock ρ M hρ hM
  obtain ⟨farc, fClock, _, hfringe⟩ := exists_proxy_fringe_comparisons_absolute_clockWithin Q B proxyClock controlClock
  obtain ⟨H₂, clock₂, _, hlt⟩ := exists_bounded_slope_ratio_cutoff_lt_of_window_one_clockWithin G Q B far farClock proxyClock controlClock ρ M hρ hM
  obtain ⟨H₃, clock₃, h₃, heq⟩ := exists_bounded_cutoff_eq_ratio_core_clockWithin G Q B (combineCoupledFarThreshold far farc)
    (clockValuesAtMost_combine farClock fClock)
    ρ M proxyFringeComparison hρ hM proxyFringeComparison_pos
  obtain ⟨H₄, clock₄, h₄, hgt⟩ := exists_bounded_cutoff_gt_ratio_core_absolute_clockWithin G Q B
    (combineCoupledFarThreshold far farc) (clockValuesAtMost_combine farClock fClock) e he heps ρ M proxyFringeComparison hρ hM proxyFringeComparison_pos
  refine ⟨combineCoupledFarThreshold H₁ (combineCoupledFarThreshold H₂ (combineCoupledFarThreshold H₃ H₄)),
    clockValuesAtMost_combine clock₁ (clockValuesAtMost_combine clock₂ (clockValuesAtMost_combine clock₃ clock₄)),
    fun i u h => h₁ i u (combineCoupledFarThreshold_ready h).1, ?_⟩
  intro i sign hp a ha hready hslope sourceSign q z hz hmz hnz hx
  have hr₁ := combineCoupledFarThreshold_ready hready
  have hr₂ := combineCoupledFarThreshold_ready hr₁.2
  have hr₃ := combineCoupledFarThreshold_ready hr₂.2
  have hadom : a ∈ B.domain i := ⟨sign, ha.1⟩
  have hxa := B.positive i a hadom
  have hxz : 0 ≤ B.x i z := le_trans (mul_pos hρ hxa).le hx
  have hfactor : 0 ≤ Real.exp (precedingGap (A.test i).path p hp a.re) /
      precedingGapSpeed (A.test i).path p hp a.re * B.x i z :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le
      (precedingGapSpeed_pos_of_proxy B hp hadom).le) hxz
  set f := boundedSlopeFactor G.sourcePrecision B.comparison ρ M (∑ j, Q.epsilon j) e with hf
  have hmono : ∀ c, f ≤ c →
      f * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
      c * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re * B.x i z := by
    intro c hc
    have := mul_le_mul_of_nonneg_right hc hfactor
    calc _ = f * (Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re * B.x i z) := by ring
      _ ≤ c * (Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re * B.x i z) := this
      _ = _ := by ring
  cases hmech : ((G.packet i sourceSign).source q).mechanism with
  | cutoff rule r hrj hr hbefore cosineNode hlater =>
    obtain ⟨child, _, hpositive, hchildbefore⟩ := F.leading r hr
    rcases le_or_gt child p with hchild | hchild
    · rcases lt_or_eq_of_le hchild with hlt' | heq'
      · exact (hmono 1 ((min_le_right _ _).trans (min_le_left _ _))).trans
          (hlt i sign hp a ha hr₂.1 hslope sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode
            hlater hmech child hpositive hchildbefore hlt')
      · rw [heq'] at hpositive hchildbefore
        exact (hmono 1 ((min_le_right _ _).trans (min_le_left _ _))).trans
          (heq i hp a hadom hr₃.1 hslope
            (hfringe proxyFringeComparison le_rfl i sign hp a ha
              (combineCoupledFarThreshold_ready (h₃ i a.re hr₃.1)).2).1
            sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode hlater hmech hpositive hchildbefore)
    · exact (hmono _ ((min_le_right _ _).trans (min_le_right _ _))).trans
        (hgt i hp a hadom hr₃.2 hslope
          (hfringe proxyFringeComparison le_rfl i sign hp a ha
            (combineCoupledFarThreshold_ready (h₄ i a.re hr₃.2)).2).1
          sourceSign q z hz hmz hnz hx rule r hrj hr hbefore cosineNode hlater hmech child hpositive
          hchildbefore hchild)
  | join t ht =>
    exact (hmono _ (min_le_left _ _)).trans
      (hjoin i sign hp a ha hr₁.1 hslope sourceSign q z hz hnz hx t ht hmech)

/-- Assemble the source mechanisms with the same clock allowance. -/
theorem exists_bounded_central_slope_source_ratio_explicit_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (far : CoupledFarThreshold G)
    {v : ℝ} (farClock : ClockValuesAtMost far.threshold v) (proxyClock : ClockValuesAtMost B.far.threshold v)
    (e : ℝ) (he : 0 < e) (heps : ∀ i j, j < p → e ≤ (A.test i).geometry.epsilon j) :
    ∀ ρ low high : ℝ, 0 < ρ → 0 < low → low ≤ high →
      ∃ H : CoupledFarThreshold G, ClockValuesAtMost H.threshold v ∧
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
          H.threshold.Ready (A.test i).path a.re →
          low ≤ precedingSlope (A.test i).path p hp a.re →
          precedingSlope (A.test i).path p hp a.re ≤ high →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            (A.test i).geometry.commonStart + 1 ≤ z.re →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            boundedCentralSlopeFactor G.sourcePrecision B.comparison ρ high (∑ j, Q.epsilon j) e *
              Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  intro ρ low high hρ hlow hlh
  have hhigh : 0 < high := hlow.trans_le hlh
  obtain ⟨H₁, clock₁, h₁, hjoin⟩ :=
    exists_bounded_central_slope_ratio_join_of_window_absolute_clockWithin G Q B far farClock proxyClock ρ low high hρ hlow hlh
  obtain ⟨farc, fClock, _, hcentral⟩ := exists_proxy_central_comparisons_explicit_clockWithin B proxyClock
  set compc : ℝ := proxyCentralComparison B.comparison with hcompcdef
  have hcompc : 0 < compc := proxyCentralComparison_pos B.comparison_positive
  obtain ⟨H₂, clock₂, _, hlt⟩ :=
    exists_bounded_central_slope_ratio_cutoff_lt_of_window_one_clockWithin G Q B far farClock proxyClock ρ low high hρ hlow hlh
  obtain ⟨H₃, clock₃, h₃, heq⟩ := exists_bounded_cutoff_eq_ratio_core_clockWithin G Q B (combineCoupledFarThreshold far farc)
    (clockValuesAtMost_combine farClock fClock)
    ρ high compc hρ hhigh hcompc
  obtain ⟨H₄, clock₄, h₄, hgt⟩ := exists_bounded_cutoff_gt_ratio_core_absolute_clockWithin G Q B
    (combineCoupledFarThreshold far farc) (clockValuesAtMost_combine farClock fClock) e he heps ρ high compc hρ hhigh hcompc
  refine ⟨combineCoupledFarThreshold H₁ (combineCoupledFarThreshold H₂ (combineCoupledFarThreshold H₃ H₄)),
    clockValuesAtMost_combine clock₁ (clockValuesAtMost_combine clock₂ (clockValuesAtMost_combine clock₃ clock₄)),
    fun i u h => h₁ i u (combineCoupledFarThreshold_ready h).1, ?_⟩
  intro i hp a ha hready hlowa hslope sourceSign q z hz hmz hnz hx
  have hr₁ := combineCoupledFarThreshold_ready hready
  have hr₂ := combineCoupledFarThreshold_ready hr₁.2
  have hr₃ := combineCoupledFarThreshold_ready hr₂.2
  have hadom : a ∈ B.domain i := ha.1
  have hxa := B.positive i a hadom
  have hxz : 0 ≤ B.x i z := le_trans (mul_pos hρ hxa).le hx
  have hfactor : 0 ≤ Real.exp (precedingGap (A.test i).path p hp a.re) /
      precedingGapSpeed (A.test i).path p hp a.re * B.x i z :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le
      (precedingGapSpeed_pos_of_proxy B hp hadom).le) hxz
  have hr0 : 0 < precedingSlope (A.test i).path p hp a.re := hlow.trans_le hlowa
  have hexpected : ∀ x0, (A.test i).path.scale p a.re / compc ≤ x0 →
      (A.test i).path.scale p a.re * precedingSlope (A.test i).path p hp a.re /
        (1 + precedingSlope (A.test i).path p hp a.re) / compc ≤ x0 := by
    intro x0 hx0
    refine le_trans (div_le_div_of_nonneg_right ?_ hcompc.le) hx0
    rw [div_le_iff₀ (by linarith)]
    have := Real.exp_pos ((A.test i).path.referenceLog p a.re)
    change Real.exp _ * _ ≤ Real.exp _ * (1 + _)
    nlinarith
  set f := boundedCentralSlopeFactor G.sourcePrecision B.comparison ρ high (∑ j, Q.epsilon j) e with hf
  have hmono : ∀ c, f ≤ c →
      f * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
      c * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re * B.x i z := by
    intro c hc
    have := mul_le_mul_of_nonneg_right hc hfactor
    calc _ = f * (Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re * B.x i z) := by ring
      _ ≤ c * (Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re * B.x i z) := this
      _ = _ := by ring
  cases hmech : ((G.packet i sourceSign).source q).mechanism with
  | cutoff rule r hrj hr hbefore cosineNode hlater =>
    obtain ⟨child, _, hpositive, hchildbefore⟩ := F.leading r hr
    rcases le_or_gt child p with hchild | hchild
    · rcases lt_or_eq_of_le hchild with hlt' | heq'
      · exact (hmono 1 ((min_le_right _ _).trans (min_le_left _ _))).trans
          (hlt i hp a ha hr₂.1 hlowa hslope sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode
            hlater hmech child hpositive hchildbefore hlt')
      · rw [heq'] at hpositive hchildbefore
        exact (hmono 1 ((min_le_right _ _).trans (min_le_left _ _))).trans
          (heq i hp a hadom hr₃.1 hslope
            (hexpected _ (hcentral i a ha (combineCoupledFarThreshold_ready (h₃ i a.re hr₃.1)).2).1)
            sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode hlater hmech hpositive hchildbefore)
    · exact (hmono _ ((min_le_right _ _).trans (min_le_right _ _))).trans
        (hgt i hp a hadom hr₃.2 hslope
          (hexpected _ (hcentral i a ha (combineCoupledFarThreshold_ready (h₄ i a.re hr₃.2)).2).1)
          sourceSign q z hz hmz hnz hx rule r hrj hr hbefore cosineNode hlater hmech child hpositive
          hchildbefore hchild)
  | join t ht =>
    exact (hmono _ (min_le_left _ _)).trans
      (hjoin i hp a ha hr₁.1 hlowa hslope sourceSign q z hz hnz hx t ht hmech)

/-- Assemble the source mechanisms with the same clock allowance. -/
theorem exists_large_slope_source_ratio_explicit_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (far : CoupledFarThreshold G)
    {v : ℝ} (farClock : ClockValuesAtMost far.threshold v) (proxyClock : ClockValuesAtMost B.far.threshold v)
    (N L₀ : ℝ) (hN : 0 ≤ N)
    (hspeed : ∀ i (j : Fin m) (hj : j.val + 1 < m) u, (A.test i).geometry.commonStart < u →
      L₀ ≤ (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      L₀ ≤ (A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      ((A.test i).path.rate j u - (A.test i).path.rate ⟨j.val + 1, hj⟩ u) /
          ((A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u) ≤
        N * (A.test i).path.rate ⟨j.val + 1, hj⟩ u)
    (acoef : ℝ) (hacoefpos : 0 < acoef)
    (hacoeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child) :
    ∀ ρ : ℝ, 0 < ρ → ∃ M : ℝ, M = 1 ∧ 0 < M ∧
      ∃ H : CoupledFarThreshold G, ClockValuesAtMost H.threshold v ∧
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
          H.threshold.Ready (A.test i).path a.re →
          M ≤ precedingSlope (A.test i).path p hp a.re →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            (A.test i).geometry.commonStart + 1 ≤ z.re →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            Real.exp (largeSlopeSourceFactor N B.comparison ρ acoef (∑ r, ∑ l, |F.coefficient r l|) *
              precedingGap (A.test i).path p hp a.re) * B.x i z ≤
              ((G.packet i sourceSign).source q).cost z := by
  intro ρ hρ
  obtain ⟨M₁, hM₁Eq, hM₁, H₁, clock₁, h₁, hjoin⟩ :=
    exists_large_slope_ratio_join_of_window_of_speed_clockWithin G Q B far farClock proxyClock N L₀ hN hspeed ρ hρ
  obtain ⟨M₂, hM₂Eq, hM₂, H₂, clock₂, _, hlt⟩ :=
    exists_large_slope_ratio_cutoff_lt_of_window_of_speed_clockWithin G Q B far farClock proxyClock N L₀ hN hspeed ρ hρ
  obtain ⟨M₃, hM₃Eq, hM₃, H₃, clock₃, _, heq⟩ :=
    exists_large_slope_ratio_cutoff_eq_of_window_explicit_clockWithin G Q B far farClock proxyClock acoef hacoefpos hacoeff ρ hρ
  obtain ⟨M₄, hM₄Eq, hM₄, H₄, clock₄, _, hgt⟩ :=
    exists_large_slope_ratio_cutoff_gt_of_window_of_speed_clockWithin G Q B far farClock proxyClock N L₀ hN hspeed acoef hacoefpos hacoeff
      ρ hρ
  let H := enlargeCoupledFarThresholdClockFree
    (combineCoupledFarThreshold H₁ (combineCoupledFarThreshold H₂ (combineCoupledFarThreshold H₃ H₄))) 0
  refine ⟨max M₁ (max M₂ (max M₃ M₄)), by rw [hM₁Eq, hM₂Eq, hM₃Eq, hM₄Eq, max_self, max_self, max_self],
    lt_max_of_lt_left hM₁, H,
    (clockValuesAtMost_combine clock₁ (clockValuesAtMost_combine clock₂ (clockValuesAtMost_combine clock₃ clock₄))).enlargeClockFree _,
    fun i u h => h₁ i u (combineCoupledFarThreshold_ready (raiseComparisonThreshold_ready_base h)).1, ?_⟩
  intro i hp a ha hready hslope sourceSign q z hz hmz hnz hx
  have hbase := raiseComparisonThreshold_ready_base hready
  have hr₁ := combineCoupledFarThreshold_ready hbase
  have hr₂ := combineCoupledFarThreshold_ready hr₁.2
  have hr₃ := combineCoupledFarThreshold_ready hr₂.2
  have horder := referenceLog_antitone_of_clockFree_ready _ le_rfl hready
  have hgap : 0 ≤ precedingGap (A.test i).path p hp a.re := by
    have hlt : previousLevel p hp ≤ p := by change p.val - 1 ≤ p.val; omega
    have := horder hlt
    unfold precedingGap
    linarith
  have hadom : a ∈ B.domain i := ha.1
  have hxa := B.positive i a hadom
  have hxz : 0 ≤ B.x i z := le_trans (mul_pos hρ hxa).le hx
  set f := largeSlopeSourceFactor N B.comparison ρ acoef (∑ r, ∑ l, |F.coefficient r l|) with hf
  have hmono : ∀ c, f ≤ c →
      Real.exp (f * precedingGap (A.test i).path p hp a.re) * B.x i z ≤
        Real.exp (c * precedingGap (A.test i).path p hp a.re) * B.x i z := fun c hc =>
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc hgap)) hxz
  have hM1 : M₁ ≤ precedingSlope (A.test i).path p hp a.re := (le_max_left _ _).trans hslope
  have hM2 : M₂ ≤ precedingSlope (A.test i).path p hp a.re :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hslope
  have hM3 : M₃ ≤ precedingSlope (A.test i).path p hp a.re :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hslope
  have hM4 : M₄ ≤ precedingSlope (A.test i).path p hp a.re :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hslope
  cases hmech : ((G.packet i sourceSign).source q).mechanism with
  | cutoff rule r hrj hr hbefore cosineNode hlater =>
    obtain ⟨child, _, hpositive, hchildbefore⟩ := F.leading r hr
    rcases le_or_gt child p with hchild | hchild
    · rcases lt_or_eq_of_le hchild with hlt' | heq'
      · exact (hmono _ (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))).trans
          (hlt i hp a ha hr₂.1 hM2 sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode hlater hmech
            child hpositive hchildbefore hlt')
      · exact (hmono _ (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))).trans
          (heq i hp a ha hr₃.1 hM3 sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode hlater hmech
            child hpositive hchildbefore heq')
    · exact (hmono _ ((min_le_right _ _).trans (min_le_right _ _))).trans
        (hgt i hp a ha hr₃.2 hM4 sourceSign q z hz hmz hnz hx rule r hrj hr hbefore cosineNode hlater hmech
          child hpositive hchildbefore hchild)
  | join t ht =>
    exact (hmono _ (min_le_left _ _)).trans
      (hjoin i hp a ha hr₁.1 hM1 sourceSign q z hz hnz hx t ht hmech)

#print axioms exists_bounded_slope_source_ratio_explicit_clockWithin
#print axioms exists_bounded_central_slope_source_ratio_explicit_clockWithin
#print axioms exists_large_slope_source_ratio_explicit_clockWithin

end Hilbert16.CleanRoom
