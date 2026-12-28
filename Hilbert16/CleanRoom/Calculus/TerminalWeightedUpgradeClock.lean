import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NarrowingStartColumns.Part1
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberBoundedSlopePackage
import Hilbert16.CleanRoom.Calculus.NumberExplicitRatios
import Hilbert16.CleanRoom.Calculus.NumberLargeSlopePackage
import Hilbert16.CleanRoom.Calculus.NumberRateBounds
import Hilbert16.CleanRoom.Calculus.NumberRectangleUpgrades
import Hilbert16.CleanRoom.Calculus.NumberSlopeSourceRatios
import Hilbert16.CleanRoom.Calculus.NumberStoppedRectangle
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.NumberZeroUpgradeBound
import Hilbert16.CleanRoom.Calculus.TerminalGrowthGeometryClock
import Hilbert16.CleanRoom.Calculus.TerminalInnerComparisonClock
import Hilbert16.CleanRoom.Calculus.TerminalRatioRecordClock
import Hilbert16.CleanRoom.Calculus.TerminalSlopeSuppressionClock
import Hilbert16.CleanRoom.Calculus.TerminalStoppedRectangleClock
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.OuterPacket
import Hilbert16.Separation.Pending.ReferenceBackstep
import Hilbert16.Separation.PrecedingTubeAdmissible
/-! # The weighted upgrade with a numerical clock allowance

Source: `03-separation.tex:909–1058,1396–1407`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

open private commonStart_nonneg_upgrade from Hilbert16.CleanRoom.Calculus.NumberRectangleUpgrades

private theorem rate_quotient_le {a b c c' : ℝ} (hab : a ≤ b) (hb : 0 ≤ b) (hc : 0 < c) (hcc : c ≤ c') :
    a / c' / 2 ≤ b / c / 2 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc a / c' ≤ b / c' := div_le_div_of_nonneg_right hab (hc.trans_le hcc).le
    _ ≤ b / c := div_le_div_of_nonneg_left hb hc hcc

/-- Read the raw preceding-fringe estimate on the same readiness gate. -/
theorem exists_bounded_slope_raw_suppression_displayed_clockWithin {G : CoupledFamily A E p ell} (B : CoupledProxyFamily G)
    {v : ℝ} (bounded : ClockedBoundedSuppression G B v) {M : ℝ} (hM : 0 < M) :
    ∃ K c : ℝ, c = bounded.fringeRate M ∧ 0 < K ∧ 0 < c ∧ ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      ∀ i sign (hp : 0 < p.val) z, z ∈ precedingFringeTargets B i sign hp →
        (A.test i).workingAnchor ≤ z.re → far.threshold.Ready (A.test i).path z.re →
        precedingSlope (A.test i).path p hp z.re ≤ M →
        ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
          K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp) z.re) := by
  obtain ⟨K, hK, far, farClock, hbound⟩ := bounded.fringe M hM
  refine ⟨K, bounded.fringeRate M, rfl, hK, bounded.fringeRate_positive M hM, far, farClock, ?_⟩
  intro i sign hp z hz hanchor hready hslope
  rw [← proxyValue_eq_raw_on_precedingFringe B hp hz
    ⟨(sub_le_self _ R.backstep_nonnegative).trans hanchor, far.packet_ready i z.re hready⟩]
  exact hbound i sign hp z hz hanchor hready hslope

/-- The measured large-slope estimate at a prescribed rate and slope
cutoff. Its threshold is along the real ray to the left of the target. -/
def ClockedRectangleSuppression {G : CoupledFamily A E p ell} (B : CoupledProxyFamily G)
    (v c M : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
    ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (z : ℂ) (t : ℝ),
      z ∈ precedingFringeTargets B i sign hp →
      PrecedingTubeAdmissible A p i hp →
      (A.test i).workingAnchor ≤ t → t < z.re →
      (B.narrowing i).geometry.commonStart < t →
      (A.test i).geometry.commonStart + Real.exp (-t) / 32 < t →
      (∀ u, t ≤ u → far.threshold.Ready (A.test i).path u) →
      (A.test i).path.referenceLog (previousLevel p hp) t ≤
        (A.test i).path.referenceLog (previousLevel p hp) z.re - 2 →
      M ≤ precedingSlope (A.test i).path p hp z.re →
      ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
        K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp) z.re)

/-- The bounded-slope and rectangle estimates give one preceding-fringe
bound, with the explicit width of the left ray. -/
theorem preceding_transition_upgrade_of_rectangle_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    {v : ℝ} (bounded : ClockedBoundedSuppression G B v) (controlClock : ClockValuesAtMost Q.far.threshold v)
    {c M : ℝ} (hc : 0 < c) (hM : 0 < M) (rectangle : ClockedRectangleSuppression B v c M)
    (hstart : ∀ i, (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor)
    (hadm : ∀ i (hp : 0 < p.val), PrecedingTubeAdmissible A p i hp)
    {cLog : ℝ} (hcLog : 0 < cLog) (rate : ReferenceRateBelow A cLog) :
    ∃ U : PrecedingTransitionUpgrade G B,
      U.precision = min c (bounded.fringeRate M) ∧ U.anchorMargin ≤ cLog * Real.log 3 + 2 ∧
      ClockValuesAtMost U.far.threshold (v + (cLog * Real.log 3 + 1)) := by
  obtain ⟨K, hK, rectangleFar, rectangleClock, hrectangle⟩ := rectangle
  have hwpos : 0 < cLog * Real.log 3 := mul_pos hcLog (Real.log_pos (by norm_num))
  obtain ⟨K', c', hc'Eq, hK', hc', boundedFar, boundedClock, hbounded⟩ :=
    exists_bounded_slope_raw_suppression_displayed_clockWithin B bounded hM
  by_cases hp : 0 < p.val
  · let far₀ := combineCoupledFarThreshold rectangleFar boundedFar
    obtain ⟨T, forward⟩ := Q.forward_ready hp far₀.threshold far₀.expressions
    let width := cLog * Real.log 3 + 1
    let anchorMargin := width + 1
    have hanchorMargin : 0 ≤ anchorMargin := by dsimp [anchorMargin, width]; linarith
    let far : CoupledFarThreshold G := {
      threshold := ⟨far₀.threshold.comparisons ++ (farAt p far₀.threshold T width).comparisons⟩
      expressions := gate_append far₀.expressions (farAt_gate p far₀.expressions T width)
      packet_ready := fun i u h => far₀.packet_ready i u (ready_append.mp h).1 }
    have cap₀ : ClockValuesAtMost far₀.threshold v := clockValuesAtMost_combine rectangleClock boundedClock
    have rise : v ≤ v + width := by dsimp [width]; linarith
    have farClock : ClockValuesAtMost far.threshold (v + width) :=
      clockValuesAtMost_append_same (cap₀.mono rise) (clockValuesAtMost_farAt cap₀)
    refine ⟨{
      constant := max K K'
      constant_positive := lt_of_lt_of_le hK (le_max_left _ _)
      precision := min c c'
      precision_positive := lt_min hc hc'
      anchorMargin := anchorMargin
      anchorMargin_nonnegative := hanchorMargin
      far := far
      bound := ?_
    }, by show min c c' = _; rw [hc'Eq], by dsimp [anchorMargin, width]; linarith, farClock⟩
    intro i sign hp' z hz hanchor hfarReady
    have ready := (ready_append (H₁ := far₀.threshold) (H₂ := farAt p far₀.threshold T width)).mp hfarReady
    have hthresholds := combineCoupledFarThreshold_ready ready.1
    have hboundedExponent :
        Real.exp (-c' * (A.test i).path.joinCost (previousLevel p hp') z.re) ≤
          Real.exp (-min c c' * (A.test i).path.joinCost (previousLevel p hp') z.re) := by
      apply Real.exp_le_exp.mpr
      have hmin := min_le_right c c'
      have hcost : 0 ≤ (A.test i).path.joinCost (previousLevel p hp') z.re := by
        have hroom := hz.2.1.1.1
        have hrate := (A.test i).geometry.rates_positive sign (previousLevel p hp') z.re hroom
        change 0 ≤ Real.exp ((A.test i).path.referenceLog (previousLevel p hp') z.re) /
          (A.test i).path.rate (previousLevel p hp') z.re
        exact div_nonneg (Real.exp_pos _).le hrate.le
      nlinarith [mul_nonneg (sub_nonneg.mpr hmin) hcost]
    have hrectangleExponent :
        Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp') z.re) ≤
          Real.exp (-min c c' * (A.test i).path.joinCost (previousLevel p hp') z.re) := by
      apply Real.exp_le_exp.mpr
      have hmin := min_le_left c c'
      have hcost : 0 ≤ (A.test i).path.joinCost (previousLevel p hp') z.re := by
        have hroom := hz.2.1.1.1
        have hrate := (A.test i).geometry.rates_positive sign (previousLevel p hp') z.re hroom
        change 0 ≤ Real.exp ((A.test i).path.referenceLog (previousLevel p hp') z.re) /
          (A.test i).path.rate (previousLevel p hp') z.re
        exact div_nonneg (Real.exp_pos _).le hrate.le
      nlinarith [mul_nonneg (sub_nonneg.mpr hmin) hcost]
    by_cases hslope : precedingSlope (A.test i).path p hp' z.re ≤ M
    · have hanchor' : (A.test i).workingAnchor ≤ z.re :=
        (le_add_of_nonneg_right hanchorMargin).trans hanchor
      have hraw := hbounded i sign hp' z hz hanchor' hthresholds.2 hslope
      calc
        _ ≤ K' * Real.exp (-c' * (A.test i).path.joinCost (previousLevel p hp') z.re) := hraw
        _ ≤ K' * Real.exp (-min c c' * (A.test i).path.joinCost (previousLevel p hp') z.re) :=
          mul_le_mul_of_nonneg_left hboundedExponent hK'.le
        _ ≤ max K K' * Real.exp (-min c c' * (A.test i).path.joinCost (previousLevel p hp') z.re) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.exp_nonneg _)
    · have hslope' : M ≤ precedingSlope (A.test i).path p hp' z.re := le_of_not_ge hslope
      let t := z.re - width
      have hleftGap : (A.test i).workingAnchor + 1 ≤ t := by
        dsimp only [t, anchorMargin] at hanchor ⊢
        linarith
      have hleft : (A.test i).workingAnchor ≤ t := by linarith
      have hright : t < z.re := by dsimp [t, width]; linarith
      have hnarrow : (B.narrowing i).geometry.commonStart < t := by linarith [hstart i]
      have hcommonAnchor := (A.test i).commonStart_lt_workingAnchor
      have hcommonT : (A.test i).geometry.commonStart < t := hcommonAnchor.trans_le hleft
      have htaylor : (A.test i).geometry.commonStart + Real.exp (-t) / 32 < t := by
        have hgap : (A.test i).geometry.commonStart + 1 < t := by linarith
        have hcommonNonneg := commonStart_nonneg_upgrade (A.test i).geometry
        have hexp : Real.exp (-t) < 1 := by
          rw [← Real.exp_zero]
          apply Real.exp_lt_exp.mpr
          linarith [hgap, hcommonNonneg]
        have hexp32 : Real.exp (-t) / 32 < 1 := by
          nlinarith
        linarith
      have hpath : (A.test i).path.start < z.re :=
        (A.test i).geometry.path_start.trans_lt (hcommonT.trans hright)
      have hreadyRay : ∀ u, t ≤ u → rectangleFar.threshold.Ready (A.test i).path u := by
        intro u hu
        exact (combineCoupledFarThreshold_ready
          (ready_of_farAt (A := A) forward ready.2 hpath u hu (hcommonT.le.trans hu))).1
      have hlen : t + cLog * Real.log 3 ≤ z.re := by dsimp [t, width]; linarith
      have hlogpos : 1 < (A.test i).path.referenceLog (previousLevel p hp') t :=
        (A.test i).geometry.reference_positive true (previousLevel p hp')
          (previousLevel p hp') t (by rwa [(A.test i).geometry.common_start])
      have hlogGrowth := reference_backstep_of_rate A hcLog rate (previousLevel p hp') 3
        (by norm_num) i t z.re hcommonT hlen
      have hlogSlack : (A.test i).path.referenceLog (previousLevel p hp') t ≤
          (A.test i).path.referenceLog (previousLevel p hp') z.re - 2 := by linarith
      have hraw := hrectangle i sign hp' z t hz (hadm i hp')
        hleft hright hnarrow htaylor hreadyRay hlogSlack hslope'
      calc
        _ ≤ K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp') z.re) := hraw
        _ ≤ K * Real.exp (-min c c' * (A.test i).path.joinCost (previousLevel p hp') z.re) :=
          mul_le_mul_of_nonneg_left hrectangleExponent hK.le
        _ ≤ max K K' * Real.exp (-min c c' * (A.test i).path.joinCost (previousLevel p hp') z.re) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.exp_nonneg _)
  · refine ⟨{
      constant := 1
      constant_positive := by norm_num
      precision := min c c'
      precision_positive := lt_min hc hc'
      anchorMargin := 0
      anchorMargin_nonnegative := le_rfl
      far := Q.far
      bound := ?_
    }, by show min c c' = _; rw [hc'Eq], ?_, controlClock.mono (by linarith)⟩
    swap
    · change (0 : ℝ) ≤ cLog * Real.log 3 + 2
      linarith
    intro i sign hp' z hz hanchor hfarReady
    exact (hp hp').elim

/-- The earlier ray adds its fixed width to the inherited clock. -/
theorem admissible_preceding_transition_upgrade_within_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    {v : ℝ} (bounded : ClockedBoundedSuppression G B v) (central : LargeSlopeCentralSuppression G B)
    (controlClock : ClockValuesAtMost Q.far.threshold v) (proxyClock : ClockValuesAtMost B.far.threshold v)
    (centralClock : ClockValuesAtMost central.far.threshold v) (elow : ℝ) (helow : 0 < elow) (hepslow : ∀ i j, j < p → elow ≤ (A.test i).geometry.epsilon j)
    (hstart : ∀ i, (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor)
    (hadm : ∀ i (hp : 0 < p.val), PrecedingTubeAdmissible A p i hp)
    {cLog : ℝ} (hcLog : 0 < cLog) (rate : ReferenceRateBelow A cLog) :
    ∃ U : PrecedingTransitionUpgrade G B,
      U.precision = upgradeRate m G.sourcePrecision elow central.precision central.slopeThreshold
        bounded.centralRate bounded.fringeRate ∧ U.anchorMargin ≤ cLog * Real.log 3 + 2 ∧
      ClockValuesAtMost U.far.threshold (v + (cLog * Real.log 3 + 1)) := by
  have hwpos : 0 < cLog * Real.log 3 := mul_pos hcLog (Real.log_pos (by norm_num))
  obtain ⟨K, c, M, hcEq, hMEq, hK, hc, hM, rectangleFar, rectangleClock, hrectangleBase, hrectangle⟩ :=
    exists_dependent_admissible_rectangle_suppression_displayed_clockWithin Q B bounded central Q.far
      controlClock proxyClock controlClock centralClock elow helow hepslow
  obtain ⟨K', c', hc'Eq, hK', hc', boundedFar, boundedClock, hbounded⟩ :=
    exists_bounded_slope_raw_suppression_displayed_clockWithin B bounded hM
  by_cases hp : 0 < p.val
  · let far₀ := combineCoupledFarThreshold rectangleFar boundedFar
    obtain ⟨T, forward⟩ := Q.forward_ready hp far₀.threshold far₀.expressions
    let width := cLog * Real.log 3 + 1
    let anchorMargin := width + 1
    have hanchorMargin : 0 ≤ anchorMargin := by dsimp [anchorMargin, width]; linarith
    let far : CoupledFarThreshold G := {
      threshold := ⟨far₀.threshold.comparisons ++ (farAt p far₀.threshold T width).comparisons⟩
      expressions := gate_append far₀.expressions (farAt_gate p far₀.expressions T width)
      packet_ready := fun i u h => far₀.packet_ready i u (ready_append.mp h).1 }
    have cap₀ : ClockValuesAtMost far₀.threshold v := clockValuesAtMost_combine rectangleClock boundedClock
    have rise : v ≤ v + width := by dsimp [width]; linarith
    have farClock : ClockValuesAtMost far.threshold (v + width) :=
      clockValuesAtMost_append_same (cap₀.mono rise) (clockValuesAtMost_farAt cap₀)
    refine ⟨{
      constant := max K K'
      constant_positive := lt_of_lt_of_le hK (le_max_left _ _)
      precision := min c c'
      precision_positive := lt_min hc hc'
      anchorMargin := anchorMargin
      anchorMargin_nonnegative := hanchorMargin
      far := far
      bound := ?_
    }, by show min c c' = _; rw [hcEq, hc'Eq, hMEq] <;> rfl, by dsimp [anchorMargin, width]; linarith, farClock⟩
    intro i sign hp' z hz hanchor hfarReady
    have ready := (ready_append (H₁ := far₀.threshold) (H₂ := farAt p far₀.threshold T width)).mp hfarReady
    have hthresholds := combineCoupledFarThreshold_ready ready.1
    have hboundedExponent :
        Real.exp (-c' * (A.test i).path.joinCost (previousLevel p hp') z.re) ≤
          Real.exp (-min c c' * (A.test i).path.joinCost (previousLevel p hp') z.re) := by
      apply Real.exp_le_exp.mpr
      have hmin := min_le_right c c'
      have hcost : 0 ≤ (A.test i).path.joinCost (previousLevel p hp') z.re := by
        have hroom := hz.2.1.1.1
        have hrate := (A.test i).geometry.rates_positive sign (previousLevel p hp') z.re hroom
        change 0 ≤ Real.exp ((A.test i).path.referenceLog (previousLevel p hp') z.re) /
          (A.test i).path.rate (previousLevel p hp') z.re
        exact div_nonneg (Real.exp_pos _).le hrate.le
      nlinarith [mul_nonneg (sub_nonneg.mpr hmin) hcost]
    have hrectangleExponent :
        Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp') z.re) ≤
          Real.exp (-min c c' * (A.test i).path.joinCost (previousLevel p hp') z.re) := by
      apply Real.exp_le_exp.mpr
      have hmin := min_le_left c c'
      have hcost : 0 ≤ (A.test i).path.joinCost (previousLevel p hp') z.re := by
        have hroom := hz.2.1.1.1
        have hrate := (A.test i).geometry.rates_positive sign (previousLevel p hp') z.re hroom
        change 0 ≤ Real.exp ((A.test i).path.referenceLog (previousLevel p hp') z.re) /
          (A.test i).path.rate (previousLevel p hp') z.re
        exact div_nonneg (Real.exp_pos _).le hrate.le
      nlinarith [mul_nonneg (sub_nonneg.mpr hmin) hcost]
    by_cases hslope : precedingSlope (A.test i).path p hp' z.re ≤ M
    · have hanchor' : (A.test i).workingAnchor ≤ z.re :=
        (le_add_of_nonneg_right hanchorMargin).trans hanchor
      have hraw := hbounded i sign hp' z hz hanchor' hthresholds.2 hslope
      calc
        _ ≤ K' * Real.exp (-c' * (A.test i).path.joinCost (previousLevel p hp') z.re) := hraw
        _ ≤ K' * Real.exp (-min c c' * (A.test i).path.joinCost (previousLevel p hp') z.re) :=
          mul_le_mul_of_nonneg_left hboundedExponent hK'.le
        _ ≤ max K K' * Real.exp (-min c c' * (A.test i).path.joinCost (previousLevel p hp') z.re) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.exp_nonneg _)
    · have hslope' : M ≤ precedingSlope (A.test i).path p hp' z.re := le_of_not_ge hslope
      let t := z.re - width
      have hleftGap : (A.test i).workingAnchor + 1 ≤ t := by
        dsimp only [t, anchorMargin] at hanchor ⊢
        linarith
      have hleft : (A.test i).workingAnchor ≤ t := by linarith
      have hright : t < z.re := by dsimp [t, width]; linarith
      have hnarrow : (B.narrowing i).geometry.commonStart < t := by linarith [hstart i]
      have hcommonAnchor := (A.test i).commonStart_lt_workingAnchor
      have hcommonT : (A.test i).geometry.commonStart < t := hcommonAnchor.trans_le hleft
      have htaylor : (A.test i).geometry.commonStart + Real.exp (-t) / 32 < t := by
        have hgap : (A.test i).geometry.commonStart + 1 < t := by linarith
        have hcommonNonneg := commonStart_nonneg_upgrade (A.test i).geometry
        have hexp : Real.exp (-t) < 1 := by
          rw [← Real.exp_zero]
          apply Real.exp_lt_exp.mpr
          linarith [hgap, hcommonNonneg]
        have hexp32 : Real.exp (-t) / 32 < 1 := by
          nlinarith
        linarith
      have hpath : (A.test i).path.start < z.re :=
        (A.test i).geometry.path_start.trans_lt (hcommonT.trans hright)
      have hreadyRay : ∀ u, t ≤ u → rectangleFar.threshold.Ready (A.test i).path u := by
        intro u hu
        exact (combineCoupledFarThreshold_ready
          (ready_of_farAt (A := A) forward ready.2 hpath u hu (hcommonT.le.trans hu))).1
      have hlen : t + cLog * Real.log 3 ≤ z.re := by dsimp [t, width]; linarith
      have hlogpos : 1 < (A.test i).path.referenceLog (previousLevel p hp') t :=
        (A.test i).geometry.reference_positive true (previousLevel p hp')
          (previousLevel p hp') t (by rwa [(A.test i).geometry.common_start])
      have hlogGrowth := reference_backstep_of_rate A hcLog rate (previousLevel p hp') 3
        (by norm_num) i t z.re hcommonT hlen
      have hlogSlack : (A.test i).path.referenceLog (previousLevel p hp') t ≤
          (A.test i).path.referenceLog (previousLevel p hp') z.re - 2 := by linarith
      have hraw := hrectangle i sign hp' z t hz (hadm i hp')
        hleft hright hnarrow htaylor hreadyRay hlogSlack hslope'
      calc
        _ ≤ K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp') z.re) := hraw
        _ ≤ K * Real.exp (-min c c' * (A.test i).path.joinCost (previousLevel p hp') z.re) :=
          mul_le_mul_of_nonneg_left hrectangleExponent hK.le
        _ ≤ max K K' * Real.exp (-min c c' * (A.test i).path.joinCost (previousLevel p hp') z.re) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.exp_nonneg _)
  · refine ⟨{
      constant := 1
      constant_positive := by norm_num
      precision := min c c'
      precision_positive := lt_min hc hc'
      anchorMargin := 0
      anchorMargin_nonnegative := le_rfl
      far := Q.far
      bound := ?_
    }, by show min c c' = _; rw [hcEq, hc'Eq, hMEq] <;> rfl, ?_, controlClock.mono (by linarith)⟩
    swap
    · change (0 : ℝ) ≤ cLog * Real.log 3 + 2
      linarith
    intro i sign hp' z hz hanchor hfarReady
    exact (hp hp').elim

/-- The weighted precision survives the numerical readiness construction. -/
theorem preceding_upgrade_of_weighted_ge_within_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (X : ExplicitSourceRatios G B) (hXc : X.comparison = sourceRatioComparison B.comparison)
    {v : ℝ} (ratiosClock : ClockValuesAtMost X.far.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v) (controlClock : ClockValuesAtMost Q.far.threshold v)
    (L : CoupledLeftColumns G B growth) (W : WeightedCoupledEstimate G B L)
    (hrule : A.PrecedingFreeRules p)
    (e : ℝ) (he : 0 < e) (heps : ∀ i j, j < p → e ≤ (A.test i).geometry.epsilon j)
    (N L₀ : ℝ) (hN : 0 ≤ N)
    (hspeed : ∀ i (j : Fin m) (hj : j.val + 1 < m) u, (A.test i).geometry.commonStart < u →
      L₀ ≤ (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      L₀ ≤ (A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      ((A.test i).path.rate j u - (A.test i).path.rate ⟨j.val + 1, hj⟩ u) /
          ((A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u) ≤
        N * (A.test i).path.rate ⟨j.val + 1, hj⟩ u)
    (acoef : ℝ) (hacoefpos : 0 < acoef)
    (hacoeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child)
    (σ₀ c₀ ε₀ : ℝ) (hσ₀ : 0 < σ₀) (hσW : σ₀ ≤ W.precision) (hσ : σ₀ ≤ G.sourcePrecision)
    (hc : B.comparison ≤ c₀) (hε : ∑ j, Q.epsilon j ≤ ε₀)
    {cLog : ℝ} (hcLog : 0 < cLog) (rate : ReferenceRateBelow A cLog) :
    ∃ U : PrecedingTransitionUpgrade G B,
      weightedUpgradeRate m σ₀ e c₀ N acoef (∑ r, ∑ l, |F.coefficient r l|) ε₀ ≤ U.precision ∧
      U.anchorMargin ≤ cLog * Real.log 3 + 2 ∧
      ClockValuesAtMost U.far.threshold (v + (cLog * Real.log 3 + 1)) := by
  obtain ⟨bounded, hfr, hcr⟩ := separation_bounded_slope_suppression_explicit_clockWithin G Q B growth X.toRatios L W
    ratiosClock proxyClock controlClock e he heps
  obtain ⟨central, centralClock, hcp, hcs⟩ := separation_large_slope_central_explicit_clockWithin G Q B growth
    X.toRatios L W ratiosClock proxyClock N L₀ hN hspeed
    acoef hacoefpos hacoeff
  have hBc := B.comparison_positive
  have hSall : 0 ≤ ∑ r, ∑ l, |F.coefficient r l| :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hεs : 0 ≤ ∑ j, Q.epsilon j := Finset.sum_nonneg fun j _ => (Q.epsilon_positive j).le
  have hε₀ : 0 ≤ ε₀ := hεs.trans hε
  have hνpos : 0 < min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2 :=
    half_pos (lt_min (largeSlopeSourceFactor_pos (hBc.trans_le hc) (by norm_num) hacoefpos hSall) one_pos)
  have hνle : min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2 ≤
      central.precision := by
    rw [hcp]
    exact div_le_div_of_nonneg_right (min_le_min
      (largeSlopeSourceFactor_anti hN (by norm_num) (by norm_num) hacoefpos.le hSall hBc hc) le_rfl) (by norm_num)
  obtain ⟨U, hU, hmargin, farClock⟩ := admissible_preceding_transition_upgrade_within_clockWithin
    G Q B bounded (central.withPrecision _ hνpos hνle) controlClock proxyClock centralClock
    e he heps (Blueprint.narrowing_commonStart_le_anchor L)
    (fun i hp => ControlledPacketTests.PrecedingFreeRules.admissible hrule i hp) hcLog rate
  refine ⟨U, ?_, hmargin, farClock⟩
  have hs' : (central.withPrecision _ hνpos hνle).slopeThreshold = 1 := hcs
  have hp' : (central.withPrecision _ hνpos hνle).precision =
      min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2 := rfl
  rw [hU, hs', hp']
  unfold weightedUpgradeRate
  have hsrcB : 0 < sourceRatioComparison B.comparison := sourceRatioComparison_pos _
  have hsrc : sourceRatioComparison B.comparison ≤ sourceRatioComparison c₀ := sourceRatioComparison_mono hc
  have hW2 : σ₀ / 2 ≤ W.precision / 2 := div_le_div_of_nonneg_right hσW (by norm_num)
  have hW0 : 0 ≤ W.precision / 2 := (half_pos W.precision_positive).le
  apply upgradeRate_mono hσ₀ hσ he hνpos
  · rw [hcr, ExplicitSourceRatios.toRatios_comparison, hXc]
    have hS := one_le_stoppedSlope m
      (min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2) 1
    have hf := boundedCentralSlopeFactor_anti (by norm_num : (0 : ℝ) < 1 / 4) (zero_le_one.trans hS) hσ₀.le hσ
      hBc hc hεs hε he
    have hf₀ := boundedCentralSlopeFactor_pos (σ := σ₀) (comparison := c₀) (ρ := 1 / 4)
      (M := stoppedSlope m
        (min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2) 1) hσ₀ hε₀ he
    exact rate_quotient_le (mul_le_mul hW2 hf hf₀.le hW0) (mul_nonneg hW0 (hf₀.le.trans hf)) hsrcB hsrc
  · rw [hfr, ExplicitSourceRatios.toRatios_comparison, hXc]
    have hS := one_le_stoppedSlope m
      (min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2) 1
    have hM : 0 ≤ (1 + stoppedSlope m
        (min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2) 1) * Real.exp 1 :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    have hf := boundedSlopeFactor_anti (by norm_num : (0 : ℝ) < 1 / 4) hM hσ₀.le hσ hBc hc hεs hε he
    have hf₀ := boundedSlopeFactor_pos (σ := σ₀) (comparison := c₀) (ρ := 1 / 4)
      (M := (1 + stoppedSlope m
        (min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2) 1) * Real.exp 1)
      hσ₀ hε₀ he
    exact rate_quotient_le (mul_le_mul hW2 hf hf₀.le hW0) (mul_nonneg hW0 (hf₀.le.trans hf)) hsrcB hsrc

#print axioms exists_bounded_slope_raw_suppression_displayed_clockWithin
#print axioms admissible_preceding_transition_upgrade_within_clockWithin
#print axioms preceding_upgrade_of_weighted_ge_within_clockWithin

end Hilbert16.CleanRoom
