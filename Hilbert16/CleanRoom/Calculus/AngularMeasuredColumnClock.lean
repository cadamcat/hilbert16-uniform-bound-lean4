import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMeasuredBoundedRatios
import Hilbert16.CleanRoom.Calculus.AngularMeasuredRectanglePayment
import Hilbert16.CleanRoom.Calculus.AngularRectangleClockMeasured
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberColumnTransfer
import Hilbert16.CleanRoom.Calculus.NumberRectangleCosts
import Hilbert16.CleanRoom.Calculus.NumberTubeGeometry
import Hilbert16.CleanRoom.Calculus.TerminalRectangleTransferClock
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.PrecedingTubeAdmissible
import Hilbert16.Separation.RectangleComponent
import Hilbert16.Separation.RectangleFrontier
import Hilbert16.Separation.StripWeight
import Hilbert16.Separation.WeightedHeights
/-! # The measured rectangle on real columns

The strip weight uses the precision of the critical sources. The
variable precisions of individual sources enter the common prefactor
bound and its readiness threshold. The slope cutoff and clock bound
are preserved.
Source: 03-separation.tex:959–1053,1363–1389.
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

set_option maxHeartbeats 14000000 in
/-- The weighted transfer to the actual raw uses each source's measured cost. -/
theorem exists_dependent_precedingFringe_paid_measured_transfer_clockWithin
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v)
    (qClock : ClockValuesAtMost Q.far.threshold v) {W : ℝ} (hW : Real.pi + 1 < W)
    {σ elow : ℝ} (hσ : 0 < σ) (helow : 0 < elow)
    (hepslow : ∀ i j, j < p → elow ≤ (A.test i).geometry.epsilon j)
    (paid : PrecedingJoinSourceFloor G σ) :
    ∃ K a : ℝ, a = measuredRectangleAmplitude σ elow (1 / 2) ∧ 0 < K ∧ 0 < a ∧
      ∃ (far : CoupledFarThreshold G) (M : ℝ), ClockValuesAtMost far.threshold v ∧
      M = paidTransferSlope m W ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (z : ℂ) (left right B₁ : ℝ),
        z ∈ precedingFringeTargets B i sign hp →
        PrecedingTubeAdmissible A p i hp → z.re ∈ Ioo left right → 2 ≤ B₁ →
        (∀ u ∈ Icc left right, (B.narrowing i).geometry.commonStart < u ∧
          far.threshold.Ready (A.test i).path u ∧
          (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
          M ≤ precedingSlope (A.test i).path p hp u) →
        (A.test i).workingAnchor - R.backstep ≤ left →
        let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
        let amplitude := a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) z.re
        let U := connectedComponentIn
          (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) (z.re : ℂ)
        ∀ factor κ θ boundary : ℝ, 0 ≤ factor → factor ≤ 1 →
          0 < κ → κ ≤ 3 / 4 → θ < Real.pi / 2 →
          κ * (Real.pi + 1 / 2) ≤ θ → 0 ≤ boundary →
          (∀ w ∈ closure U,
            (w.re = left ∨ w.re = right ∨
              (B.logarithm i (previousLevel p hp) w).re = X₀ - 1 ∨
              (B.logarithm i (previousLevel p hp) w).re = B₁ * X₀ ∨
              |(B.logarithm i (previousLevel p hp) w).im| = W) →
            ‖B.value i w‖ * Real.exp (stripWeight κ (X₀ - 1) (factor * amplitude)
              (B.logarithm i (previousLevel p hp) w)).re ≤ boundary) →
          ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
            (boundary + K) *
              Real.exp (-(factor * amplitude * Real.sinh (κ / 2) * Real.cos θ)) := by
  have hWpos : 0 < W := by linarith [Real.pi_pos]
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalfW : (1 : ℝ) / 2 < W := by linarith [Real.pi_pos]
  obtain ⟨Kt, hKt, transfer, Mt, transferClock, hMtEq, hMt, hMt64, hbase, htransfer⟩ :=
    exists_dependent_precedingFringe_raw_rectangle_transfer_displayed_clockWithin Q B base clock proxyClock hW
  obtain ⟨a, haEq, ha, far, Mp, farClock, hMpEq, _, _, htransferReady, hpaid⟩ :=
    exists_preceding_rectangle_paid_measured_sources_clockWithin_of_precedingJoinFloor Q B transfer transferClock proxyClock qClock hWpos hhalf hhalfW hσ helow hepslow paid
  let M := max Mt Mp
  refine ⟨Kt * G.commonBound, a, haEq, mul_pos hKt G.commonBound_positive, ha, far, M, farClock,
    by simp only [M, hMtEq, hMpEq, paidTransferSlope],
    hMt.trans_le (le_max_left _ _), hMt64.trans (le_max_left _ _),
    fun i u h => hbase i u (htransferReady i u h), ?_⟩
  intro i sign hp z left right B₁ hz hdep hcolumn hB₁ hguards hwin
  dsimp only
  intro factor κ θ boundary hfactor hfactorOne hκ hκsmall hθ hκθ hboundary hfrontier
  let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
  let amplitude := a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) z.re
  let U := connectedComponentIn
    (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) (z.re : ℂ)
  have hleft := hguards left ⟨le_rfl, (hcolumn.1.trans hcolumn.2).le⟩
  have hpath : (A.test i).path.start < left :=
    (B.narrowing i).geometry.path_start.trans_lt hleft.1
  have hsource : ∀ side w, w ∈ U →
      w ∈ coupledDomain (B.narrowing i).geometry side p →
      ∀ q : Fin (G.packet i side).sourceCount,
        ‖Complex.exp (stripWeight κ (X₀ - 1) (factor * amplitude)
            (B.logarithm i (previousLevel p hp) w)) *
          ((G.packet i side).source q).value w‖ ≤ G.commonBound := by
    intro side w hw hside q
    have hrectangle : w ∈ precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W :=
      connectedComponentIn_subset _ _ hw
    obtain ⟨hstart, hready, hmargin, hslope⟩ :=
      hguards w.re ⟨hrectangle.2.1.1.le, hrectangle.2.1.2.le⟩
    have hpayment := (hpaid i side hp q left z.re κ w
      ((commonStart_le_narrowing (A.test i).geometry p (B.narrowing i)).trans_lt hleft.1) hleft.2.1 hcolumn.1.le
      hrectangle.2.1.1.le hκ.le hκsmall hside hdep hstart hready hmargin
      ((le_max_right _ _).trans hslope) hrectangle.2.2.1.le hrectangle.2.2.2.1.le).1
    apply norm_exp_weight_mul_proxy_source_le_of_local_payment B hside
    intro hactive
    have hcost : 0 ≤ ((G.packet i side).source q).precision / 2 * ((G.packet i side).source q).cost w :=
      mul_nonneg (div_nonneg ((G.packet i side).source q).precision_positive.le (by norm_num))
        (proxy_source_cost_positive B hside hactive).le
    have hlinear : (stripWeight κ (X₀ - 1) (factor * amplitude)
        (B.logarithm i (previousLevel p hp) w)).re =
        factor * (stripWeight κ (X₀ - 1) amplitude
          (B.logarithm i (previousLevel p hp) w)).re := by
      rw [stripWeight_re, stripWeight_re]
      ring
    rw [hlinear]
    exact (mul_le_mul_of_nonneg_left (hpayment hactive) hfactor).trans
      ((mul_le_mul_of_nonneg_right hfactorOne hcost).trans_eq (one_mul _))
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) ⟨sign, hz.1⟩
  have hA : 0 ≤ amplitude := div_nonneg
    (mul_nonneg ha.le (Real.exp_pos _).le) hrate.le
  have htransferGuards : ∀ u ∈ Icc left right,
      (B.narrowing i).geometry.commonStart < u ∧ transfer.threshold.Ready (A.test i).path u ∧
      (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
      Mt ≤ precedingSlope (A.test i).path p hp u := by
    intro u hu
    obtain ⟨hs, hr, hm, hσ⟩ := hguards u hu
    exact ⟨hs, htransferReady i u hr, hm, (le_max_left _ _).trans hσ⟩
  exact htransfer i sign hp z left right B₁ hz hdep hcolumn hB₁ htransferGuards hwin
    κ (factor * amplitude) θ G.commonBound boundary hκ (mul_nonneg hfactor hA)
    hθ hκθ G.commonBound_positive.le
    hboundary hsource hfrontier

set_option maxHeartbeats 14000000 in
/-- The real-column estimate uses the same fixed amplitude for the entire family. -/
theorem exists_dependent_precedingFringe_measured_real_column_transfer_clockWithin
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (central : LargeSlopeCentralSuppression G B) (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v)
    (qClock : ClockValuesAtMost Q.far.threshold v)
    (centralClock : ClockValuesAtMost central.far.threshold v)
    {σ elow : ℝ} (hσ : 0 < σ) (helow : 0 < elow)
    (hepslow : ∀ i j, j < p → elow ≤ (A.test i).geometry.epsilon j)
    (paid : PrecedingJoinSourceFloor G σ) :
    ∃ W κ θ B₁ K a c : ℝ, κ = rectangleKappa Real.pi central.precision ∧ W = Real.pi / (2 * κ) ∧
      θ = κ * (Real.pi + 1 / 2) ∧ a = measuredRectangleAmplitude σ elow (1 / 2) ∧
      Real.pi + 1 < W ∧ 0 < κ ∧ κ ≤ 3 / 4 ∧ κ * W = Real.pi / 2 ∧
      0 ≤ θ ∧ θ < Real.pi / 2 ∧ 2 ≤ B₁ ∧ 0 < K ∧ 0 < a ∧ 0 < c ∧
      c = a * Real.sinh (κ / 2) * Real.cos θ ∧
      ∃ (far : CoupledFarThreshold G) (M : ℝ), ClockValuesAtMost far.threshold v ∧
      M = columnTransferSlope m W central.slopeThreshold ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (z : ℂ) (left right : ℝ),
        z ∈ precedingFringeTargets B i sign hp →
        PrecedingTubeAdmissible A p i hp → z.re ∈ Ioo left right →
        (A.test i).workingAnchor ≤ left →
        (∀ u ∈ Icc left right, (B.narrowing i).geometry.commonStart < u ∧
          far.threshold.Ready (A.test i).path u ∧
          (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
          M ≤ precedingSlope (A.test i).path p hp u) →
        let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
        let amplitude := a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) z.re
        let U := connectedComponentIn
          (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) (z.re : ℂ)
        ∀ factor boundary : ℝ, 0 ≤ factor → factor ≤ 1 → 1 ≤ boundary →
          (∀ w ∈ closure U, (w.re = left ∨ w.re = right) →
            ‖B.value i w‖ * Real.exp (stripWeight κ (X₀ - 1) (factor * amplitude)
              (B.logarithm i (previousLevel p hp) w)).re ≤ boundary) →
          ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
            (boundary + K) * Real.exp
              (-(factor * c * (A.test i).path.joinCost (previousLevel p hp) z.re)) := by
  obtain ⟨W, κ, θ, B₁, hκEq, hWEq, hW, hκ, hκsmall, _, hκW, hθdef, hθnonneg, hθ, hB₁, hgap⟩ :=
    exists_rectangle_weight_parameters_displayed Real.pi_pos central.precision_positive
  have hhalfW : (1 : ℝ) / 2 < W := by linarith [Real.pi_pos]
  obtain ⟨K, a, haEq, hK, ha, transfer, Mt, transferClock, hMtEq, hMt, hMt64, hbase, htransfer⟩ :=
    exists_dependent_precedingFringe_paid_measured_transfer_clockWithin Q B base clock proxyClock qClock hW hσ helow hepslow paid
  obtain ⟨edges, Me, T, edgesClock, hMeEq, _, _, hT, htransferReady, hedge⟩ :=
    exists_proxy_coordinate_edge_weighted_bound_displayed_clockWithin Q B central transfer transferClock proxyClock centralClock hhalfW hκ.le ha.le
      (by linarith only [hB₁]) hκW hgap
  let far := enlargeCoupledFarThresholdClockFree edges T
  let M := max Mt Me
  let c := a * Real.sinh (κ / 2) * Real.cos θ
  have hc : 0 < c := mul_pos (mul_pos ha (Real.sinh_pos_iff.mpr
    (div_pos hκ (by norm_num))))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩)
  refine ⟨W, κ, θ, B₁, K, a, c, hκEq, hWEq, hθdef, haEq, hW, hκ, hκsmall, hκW, hθnonneg, hθ, hB₁,
    hK, ha, hc, rfl, far, M, edgesClock.enlargeClockFree _, by simp only [M, hMtEq, hMeEq, columnTransferSlope], hMt.trans_le (le_max_left _ _),
    hMt64.trans (le_max_left _ _),
    fun i u h => hbase i u (htransferReady i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i sign hp z left right hz hdep hcolumn hanchor hguards
  dsimp only
  intro factor boundary hfactor hfactorOne hboundary hcolumns
  let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
  let amplitude := a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) z.re
  let U := connectedComponentIn
    (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) (z.re : ℂ)
  have hlr : left < right := hcolumn.1.trans hcolumn.2
  have htarget := hguards z.re ⟨hcolumn.1.le, hcolumn.2.le⟩
  have hX₀ : T ≤ X₀ := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (previousLevel p hp)
    have h := enlargeClockFree_level htarget.2.1 he (by rw [hexpr]; trivial)
    rwa [hexpr] at h
  have hrate₀ : 1 ≤ (A.test i).path.rate (previousLevel p hp) z.re := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons (previousLevel p hp)
    have h := enlargeClockFree_level htarget.2.1 he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    exact hT.trans h
  have htransferGuards : ∀ u ∈ Icc left right,
      (B.narrowing i).geometry.commonStart < u ∧ transfer.threshold.Ready (A.test i).path u ∧
      (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
      Mt ≤ precedingSlope (A.test i).path p hp u := by
    intro u hu
    obtain ⟨hs, hr, hm, hσ⟩ := hguards u hu
    exact ⟨hs, htransferReady i u (raiseComparisonThreshold_ready_base hr), hm,
      (le_max_left _ _).trans hσ⟩
  have hfrontier : ∀ w ∈ closure U,
      (w.re = left ∨ w.re = right ∨
        (B.logarithm i (previousLevel p hp) w).re = X₀ - 1 ∨
        (B.logarithm i (previousLevel p hp) w).re = B₁ * X₀ ∨
        |(B.logarithm i (previousLevel p hp) w).im| = W) →
      ‖B.value i w‖ * Real.exp (stripWeight κ (X₀ - 1) (factor * amplitude)
        (B.logarithm i (previousLevel p hp) w)).re ≤ boundary := by
    intro w hw hequation
    rcases hequation with hleft | hright | hcoordinate
    · exact hcolumns w hw (Or.inl hleft)
    · exact hcolumns w hw (Or.inr hright)
    · have hclosure : w ∈ closure
          (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) :=
        closure_mono (connectedComponentIn_subset _ _) hw
      obtain ⟨hcol, hproduct, _⟩ := closure_precedingTubeRectangle_bounds B hp hclosure
      rw [closure_Ioo hlr.ne] at hcol
      obtain ⟨hstart, hready, hmargin, hslope⟩ := hguards w.re hcol
      have hrate := (B.narrowing i).geometry.rates_positive true (previousLevel p hp) w.re
        (by rwa [(B.narrowing i).geometry.common_start])
      have hheight := (le_div_iff₀ hrate).mpr hproduct
      have hcoeff : factor * a ≤ a :=
        (mul_le_mul_of_nonneg_right hfactorOne ha.le).trans_eq (one_mul _)
      have hbound := hedge i hp w X₀ ((A.test i).path.rate (previousLevel p hp) z.re)
        (factor * a) hdep (hanchor.trans hcol.1) hstart
        (raiseComparisonThreshold_ready_base hready) hmargin
        ((le_max_right _ _).trans hslope) hheight hX₀ hrate₀
        (mul_nonneg hfactor ha.le) hcoeff hcoordinate
      have hamplitude : (factor * a) * Real.exp X₀ /
          (A.test i).path.rate (previousLevel p hp) z.re = factor * amplitude := by
        dsimp only [amplitude]
        ring
      rw [hamplitude] at hbound
      exact hbound.trans hboundary
  have hbound := htransfer i sign hp z left right B₁ hz hdep hcolumn hB₁ htransferGuards
    ((sub_le_self _ R.backstep_nonnegative).trans hanchor)
    factor κ θ boundary hfactor hfactorOne hκ hκsmall hθ hθdef.symm.le
    (zero_le_one.trans hboundary) hfrontier
  have hexponent : factor * amplitude * Real.sinh (κ / 2) * Real.cos θ =
      factor * c * (A.test i).path.joinCost (previousLevel p hp) z.re := by
    dsimp only [amplitude, c, X₀, FreePath.joinCost, FreePath.scale]
    ring
  rw [hexponent] at hbound
  exact hbound

#print axioms exists_dependent_precedingFringe_paid_measured_transfer_clockWithin
#print axioms exists_dependent_precedingFringe_measured_real_column_transfer_clockWithin

end Hilbert16.CleanRoom
