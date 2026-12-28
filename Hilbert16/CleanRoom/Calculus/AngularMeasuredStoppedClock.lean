import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMeasuredBoundedRatios
import Hilbert16.CleanRoom.Calculus.AngularMeasuredColumnClock
import Hilbert16.CleanRoom.Calculus.AngularRectangleClockMeasured
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberColumnTransfer
import Hilbert16.CleanRoom.Calculus.NumberStoppedRectangle
import Hilbert16.CleanRoom.Calculus.NumberTubeGeometry
import Hilbert16.CleanRoom.Calculus.TerminalInnerComparisonClock
import Hilbert16.CleanRoom.Calculus.TerminalSlopeSuppressionClock
import Hilbert16.CleanRoom.Calculus.TerminalStoppedRectangleClock
import Hilbert16.CleanRoom.Calculus.TerminalTubeGeometryClock
import Hilbert16.Separation.AdmissibleRectangles
import Hilbert16.Separation.BackwardStops
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.ForwardStops
import Hilbert16.Separation.PrecedingTubeAdmissible
import Hilbert16.Separation.RectangleComponent
import Hilbert16.Separation.RectangleFrontier
import Hilbert16.Separation.StripWeight
/-! # The stopped rectangle with measured sources

The stopped rectangle uses the measured column transfer and the
central estimate at the stopping slope. Its rate depends on the
measured floor and the same two central quantities. Its clock and
slope conditions are preserved. Source: 03-separation.tex:959–1053,1363–1389.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The measured source amplitude, contracted by the central rate at the stopping slope. -/
noncomputable def measuredStoppedRate (σ elow ν r : ℝ) : ℝ :=
  rectangleFactor r (measuredRectangleAmplitude σ elow (1 / 2)) *
    (measuredRectangleAmplitude σ elow (1 / 2) * Real.sinh (rectangleKappa Real.pi ν / 2) *
      Real.cos (rectangleKappa Real.pi ν * (Real.pi + 1 / 2)))

set_option maxHeartbeats 14000000 in
/-- The stopped rectangle inherits the source height and clock estimates. -/
theorem exists_dependent_stopped_measured_rectangle_suppression_clockWithin
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    {v : ℝ} (bounded : ClockedBoundedSuppression G B v) (central : LargeSlopeCentralSuppression G B)
    (base : CoupledFarThreshold G) (clock : ClockValuesAtMost base.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v) (qClock : ClockValuesAtMost Q.far.threshold v)
    (centralClock : ClockValuesAtMost central.far.threshold v) {σ elow : ℝ} (hσ : 0 < σ) (helow : 0 < elow)
    (hepslow : ∀ i j, j < p → elow ≤ (A.test i).geometry.epsilon j)
    (paid : PrecedingJoinSourceFloor G σ) :
    ∃ K c W B₁ μ : ℝ, c = measuredStoppedRate σ elow central.precision (bounded.centralRate μ μ) ∧
      μ = stoppedSlope m central.precision central.slopeThreshold ∧ 0 < K ∧ 0 < c ∧ Real.pi + 1 < W ∧
      2 ≤ B₁ ∧ 0 < μ ∧ 64 * W ≤ μ ∧ ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (z : ℂ) (left right : ℝ),
        z ∈ precedingFringeTargets B i sign hp →
        PrecedingTubeAdmissible A p i hp → z.re ∈ Ioo left right →
        (A.test i).workingAnchor ≤ left →
        (∀ u ∈ Icc left right, (B.narrowing i).geometry.commonStart < u ∧
          far.threshold.Ready (A.test i).path u ∧
          (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
          μ ≤ precedingSlope (A.test i).path p hp u) →
        let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
        (A.test i).path.referenceLog (previousLevel p hp) left ≤ X₀ - 2 →
        (precedingSlope (A.test i).path p hp right = μ ∨
          B₁ * X₀ + 1 ≤ (A.test i).path.referenceLog (previousLevel p hp) right) →
        ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
          K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp) z.re) := by
  obtain ⟨W, κ, θ, B₁, Kt, a, ct, hκEq, hWEq, hθEq, haEq, hW, hκ, hκsmall, _, _, _, hB₁, hKt, ha, hct,
      hctEq, transfer, Mt, transferClock, hMtEq, hMt, hMt64, hbase, htransfer⟩ :=
    exists_dependent_precedingFringe_measured_real_column_transfer_clockWithin Q B central base clock proxyClock qClock centralClock hσ helow hepslow paid
  have hhalfW : (1 : ℝ) / 2 < W := by linarith [Real.pi_pos]
  obtain ⟨geometry, Mg, geometryClock, hMgEq, _, _, htransferReady, hinterval⟩ :=
    exists_bounded_slope_rectangle_weight_payment_displayed_clockWithin Q B bounded transfer transferClock proxyClock hhalfW ha
  obtain ⟨exclusion, Mex, exclusionClock, hMexEq, _, _, _, hexclusion⟩ :=
    exists_preceding_tube_geometry_of_admissible_displayed_clockWithin B Q geometry geometryClock proxyClock (by linarith only [hhalfW])
      (by norm_num : (0 : ℝ) < 1 / 2) hhalfW
  let μ := max Mt (max Mg Mex)
  have hMtμ : Mt ≤ μ := le_max_left _ _
  have hMgμ : Mg ≤ μ := (le_max_left _ _).trans (le_max_right _ _)
  have hMexμ : Mex ≤ μ := (le_max_right _ _).trans (le_max_right _ _)
  have hμ : 0 < μ := hMt.trans_le hMtμ
  obtain ⟨Kb, factor, hfactorEq, hKb, hfactor, hfactorOne, stop, stopClock, hgeometryReady, hpayment⟩ :=
    hinterval μ μ hμ le_rfl
  let far := combineCoupledFarThreshold stop exclusion
  have hstopReady : ∀ i u, far.threshold.Ready (A.test i).path u →
      stop.threshold.Ready (A.test i).path u :=
    fun _ _ h => (combineCoupledFarThreshold_ready h).1
  have hexclusionReady : ∀ i u, far.threshold.Ready (A.test i).path u →
      exclusion.threshold.Ready (A.test i).path u :=
    fun _ _ h => (combineCoupledFarThreshold_ready h).2
  have hreadyTransfer : ∀ i u, far.threshold.Ready (A.test i).path u →
      transfer.threshold.Ready (A.test i).path u :=
    fun i u h => htransferReady i u (hgeometryReady i u (hstopReady i u h))
  let boundary := max 1 Kb
  refine ⟨boundary + Kt, factor * ct, W, B₁, μ,
    by rw [hfactorEq, hctEq, hθEq, haEq, hκEq] <;> rfl,
    by show max Mt (max Mg Mex) = _; rw [hMtEq, hMgEq, hMexEq, hWEq, hκEq] <;> rfl,
    add_pos (zero_lt_one.trans_le (le_max_left _ _)) hKt,
    mul_pos hfactor hct, hW, hB₁, hμ, hMt64.trans hMtμ, far, clockValuesAtMost_combine stopClock exclusionClock,
    fun i u h => hbase i u (hreadyTransfer i u h), ?_⟩
  intro i sign hp z left right hz hdep hcolumn hanchor hguards
  dsimp only
  intro hleftReference hrightExit
  let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
  let amplitude := a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) z.re
  let U := connectedComponentIn
    (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) (z.re : ℂ)
  have hlr : left < right := hcolumn.1.trans hcolumn.2
  have hleft := hguards left ⟨le_rfl, hlr.le⟩
  have hpath : (A.test i).path.start < left :=
    (B.narrowing i).geometry.path_start.trans_lt hleft.1
  have hcolumns : ∀ w ∈ closure U, (w.re = left ∨ w.re = right) →
      ‖B.value i w‖ * Real.exp (stripWeight κ (X₀ - 1) (factor * amplitude)
        (B.logarithm i (previousLevel p hp) w)).re ≤ boundary := by
    intro w hw hequation
    have hclosure : w ∈ closure
        (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) :=
      closure_mono (connectedComponentIn_subset _ _) hw
    obtain ⟨hcol, hproduct, hXleft, hXright, _⟩ :=
      closure_precedingTubeRectangle_bounds B hp hclosure
    rw [closure_Ioo hlr.ne] at hcol
    obtain ⟨hstart, hready, hmargin, hslope⟩ := hguards w.re hcol
    have hrate := (B.narrowing i).geometry.rates_positive true (previousLevel p hp) w.re
      (by rwa [(B.narrowing i).geometry.common_start])
    have hheight := (le_div_iff₀ hrate).mpr hproduct
    have hcoordinates := hexclusion i hp w hdep hstart (hexclusionReady i w.re hready)
      hmargin (hMexμ.trans hslope) hheight
    rcases hequation with hleftEq | hrightEq
    · have hupper := (abs_le.mp hcoordinates.2.1).2
      rw [hleftEq] at hupper
      exfalso
      linarith only [hupper, hXleft, hleftReference]
    · rcases hrightExit with hstop | hreference
      · have hstopSlope : precedingSlope (A.test i).path p hp w.re = μ := by
          rw [hrightEq]
          exact hstop
        have hbound := hpayment i hp left z.re κ w
          ((commonStart_le_narrowing (A.test i).geometry p (B.narrowing i)).trans_lt hleft.1) (hstopReady i left hleft.2.1)
          hcolumn.1.le hcol.1 hκ.le hκsmall hdep (hanchor.trans hcol.1) hstart
          (hstopReady i w.re hready) hmargin (hMgμ.trans hslope)
          hstopSlope.ge hstopSlope.le hheight hXleft
        have hamplitude : (factor * a) * Real.exp X₀ /
            (A.test i).path.rate (previousLevel p hp) z.re = factor * amplitude := by
          dsimp only [amplitude]
          ring
        rw [hamplitude] at hbound
        exact hbound.trans (le_max_right _ _)
      · have hlower := (abs_le.mp hcoordinates.2.1).1
        rw [hrightEq] at hlower
        exfalso
        linarith only [hlower, hXright, hreference]
  have htransferGuards : ∀ u ∈ Icc left right,
      (B.narrowing i).geometry.commonStart < u ∧ transfer.threshold.Ready (A.test i).path u ∧
      (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
      Mt ≤ precedingSlope (A.test i).path p hp u := by
    intro u hu
    obtain ⟨hs, hr, hm, hσ⟩ := hguards u hu
    exact ⟨hs, hreadyTransfer i u hr, hm, hMtμ.trans hσ⟩
  simpa only [neg_mul] using htransfer i sign hp z left right hz hdep hcolumn hanchor htransferGuards
    factor boundary hfactor.le hfactorOne (le_max_left _ _) hcolumns

set_option maxHeartbeats 14000000 in
/-- A fixed comparison window supplies both columns of the measured rectangle. -/
theorem exists_dependent_admissible_measured_rectangle_suppression_clockWithin
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    {v : ℝ} (bounded : ClockedBoundedSuppression G B v) (central : LargeSlopeCentralSuppression G B)
    (base : CoupledFarThreshold G) (clock : ClockValuesAtMost base.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v) (qClock : ClockValuesAtMost Q.far.threshold v)
    (centralClock : ClockValuesAtMost central.far.threshold v) {σ elow : ℝ} (hσ : 0 < σ) (helow : 0 < elow)
    (hepslow : ∀ i j, j < p → elow ≤ (A.test i).geometry.epsilon j)
    (paid : PrecedingJoinSourceFloor G σ) :
    ∃ K c M : ℝ, c = measuredStoppedRate σ elow central.precision
        (bounded.centralRate (stoppedSlope m central.precision central.slopeThreshold)
          (stoppedSlope m central.precision central.slopeThreshold)) ∧
      M = (1 + stoppedSlope m central.precision central.slopeThreshold) * Real.exp 1 ∧ 0 < K ∧ 0 < c ∧ 0 < M ∧ ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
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
          K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp) z.re) := by
  obtain ⟨K, c, W, B₁, μ, hcEq, hμEq, hK, hc, _, hB₁, hμ, _, stop, stopClock, hbase, hsuppression⟩ :=
    exists_dependent_stopped_measured_rectangle_suppression_clockWithin Q B bounded central base clock proxyClock qClock centralClock hσ helow hepslow paid
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨far, farClock, hstop, hfloor⟩ := exists_coupled_threshold_real_floor_clockWithin stop stopClock T
  let M := (1 + μ) * Real.exp 1
  have hM : 0 < M := mul_pos (by linarith only [hμ]) (Real.exp_pos _)
  have hμM : μ < M := by
    have hfactor : 1 + μ ≤ M := by
      dsimp only [M]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)) (by linarith only [hμ] : 0 ≤ 1 + μ)
    linarith only [hfactor]
  refine ⟨K, c, M, by rw [hcEq, hμEq], by show (1 + μ) * Real.exp 1 = _; rw [hμEq], hK, hc, hM, far, farClock, fun i u h => hbase i u (hstop i u h), ?_⟩
  intro i sign hp z t hz hdep hanchor htz hnarrow hmargin hready hslack hslope
  have ht : (A.test i).geometry.commonStart < t := by
    have hpositive := Real.exp_pos (-t)
    linarith only [hmargin, hpositive]
  have ha : (A.test i).geometry.commonStart < z.re := ht.trans htz
  have hpath : (A.test i).path.start < t :=
    (B.narrowing i).geometry.path_start.trans_lt hnarrow
  have htT : T < t := hfloor i t hpath.le (hready t le_rfl)
  have herror : ∀ u ∈ Icc t z.re, (A.test i).geometry.error.value u ≤ 1 / 4 := by
    intro u hu
    exact (A.geometry_error_bound i u ((A.test i).geometry_backstep.ge.trans (ht.le.trans hu.1))).trans (hT u (htT.le.trans hu.1)).le
  have hlarge : (1 + μ) * Real.exp (2 * ((1 : ℝ) / 4) * 2) ≤
      1 + precedingSlope (A.test i).path p hp z.re := by
    norm_num only [show 2 * ((1 : ℝ) / 4) * 2 = 1 by norm_num]
    change (1 + μ) * Real.exp 1 ≤ precedingSlope (A.test i).path p hp z.re at hslope
    linarith only [hslope]
  obtain ⟨left, hleft, hleftReference, hbackward⟩ := exists_backward_preceding_window
    (A.test i).geometry p hp ht htz (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (0 : ℝ) < 2) herror hslack hlarge
  let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
  have hX₀ : 1 < X₀ := (A.test i).geometry.reference_positive true
    (previousLevel p hp) (previousLevel p hp) z.re (by rwa [(A.test i).geometry.common_start])
  have hexit : X₀ < B₁ * X₀ + 1 := by nlinarith only [hB₁, hX₀]
  obtain ⟨right, hright, hforward, hrightExit⟩ := exists_forward_preceding_stop
    (A.test i).geometry p hp ha (hμM.trans_le hslope) hexit
  have hguards : ∀ u ∈ Icc left right, (B.narrowing i).geometry.commonStart < u ∧
      stop.threshold.Ready (A.test i).path u ∧
      (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
      μ ≤ precedingSlope (A.test i).path p hp u := by
    intro u hu
    have htu : t ≤ u := hleft.1.trans hu.1
    refine ⟨hnarrow.trans_le htu, hstop i u (hready u htu),
      reference_taylor_margin_of_le hmargin htu, ?_⟩
    rcases le_total u z.re with hua | hau
    · exact (hbackward u ⟨hu.1, hua⟩).1
    · exact (hforward u ⟨hau, hu.2⟩).1
  have hrightBound : precedingSlope (A.test i).path p hp right = μ ∨
      B₁ * X₀ + 1 ≤ (A.test i).path.referenceLog (previousLevel p hp) right := by
    rcases hrightExit with hstop | hexit
    · exact Or.inl hstop
    · exact Or.inr hexit.ge
  exact hsuppression i sign hp z left right hz hdep ⟨hleft.2, hright⟩
    (hanchor.trans hleft.1) hguards hleftReference.le hrightBound

#print axioms exists_dependent_stopped_measured_rectangle_suppression_clockWithin
#print axioms exists_dependent_admissible_measured_rectangle_suppression_clockWithin

end Hilbert16.CleanRoom
