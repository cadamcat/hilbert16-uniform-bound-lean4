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
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberColumnTransfer
import Hilbert16.CleanRoom.Calculus.NumberRectangleCosts
import Hilbert16.CleanRoom.Calculus.NumberRectangleTransfer
import Hilbert16.CleanRoom.Calculus.NumberTubeGeometry
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.TerminalCutoffClock
import Hilbert16.CleanRoom.Calculus.TerminalInnerComparisonClock
import Hilbert16.CleanRoom.Calculus.TerminalRectangleCostsClock
import Hilbert16.CleanRoom.Calculus.TerminalTubeGeometryClock
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CoupledSlices
import Hilbert16.Separation.FiniteRectangles
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.FreeScaleTaylor
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.OuterPacket
import Hilbert16.Separation.PrecedingTubeAdmissible
import Hilbert16.Separation.RectangleComponent
import Hilbert16.Separation.RectangleEdges
import Hilbert16.Separation.RectangleFrontier
import Hilbert16.Separation.RectanglePayment
import Hilbert16.Separation.SlackTransfer
import Hilbert16.Separation.StripWeight
import Hilbert16.Separation.WeightedHeights
/-! # Rectangle and column transfer with bounded clocks

Source: `03-separation.tex:959–1058,1335–1427`. -/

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
/-- The rectangular transfer retains the common clock bound. -/
theorem exists_dependent_preceding_rectangle_closure_frontier_displayed_clockWithin (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), ClockValuesAtMost far.threshold v ∧
      M = admissibleTubeSlope m W ε ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (columns : Set ℝ) (X₀ B₁ : ℝ),
        IsOpen columns → PrecedingTubeAdmissible A p i hp →
        (∀ u ∈ closure columns, (B.narrowing i).geometry.commonStart < u ∧
          far.threshold.Ready (A.test i).path u ∧
          (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
          M ≤ precedingSlope (A.test i).path p hp u) →
        (closure (precedingTubeRectangle B i hp columns X₀ B₁ W) ⊆ centralCoupledTargets B i) ∧
        (∀ z ∈ closure (precedingTubeRectangle B i hp columns X₀ B₁ W),
          |z.im| < 2 * W / (A.test i).path.rate (previousLevel p hp) z.re) ∧
        ∀ a z, z ∈ frontier
          (connectedComponentIn (precedingTubeRectangle B i hp columns X₀ B₁ W) a) →
          z.re ∈ frontier columns ∨
            (B.logarithm i (previousLevel p hp) z).re = X₀ - 1 ∨
            (B.logarithm i (previousLevel p hp) z).re = B₁ * X₀ ∨
            |(B.logarithm i (previousLevel p hp) z).im| = W := by
  obtain ⟨far, M, farClock, hMEq, hM, hM64, hbase, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible_displayed_clockWithin B Q base clock proxyClock hW hε hεW
  refine ⟨far, M, farClock, hMEq, hM, hM64, hbase, ?_⟩
  intro i hp columns X₀ B₁ hcolumns hdep hguards
  have hclosed : ∀ z ∈ closure (precedingTubeRectangle B i hp columns X₀ B₁ W),
      z ∈ centralCoupledTargets B i ∧
      |z.im| < 2 * W / (A.test i).path.rate (previousLevel p hp) z.re := by
    intro z hz
    obtain ⟨hcol, hproduct, _, _, hphase⟩ := closure_precedingTubeRectangle_bounds B hp hz
    obtain ⟨hstart, hready, hmargin, hslope⟩ := hguards z.re hcol
    have hrate := (B.narrowing i).geometry.rates_positive true (previousLevel p hp) z.re
      (by rwa [(B.narrowing i).geometry.common_start])
    have hheight := (le_div_iff₀ hrate).mpr hproduct
    have h := hgeometry i hp z hdep hstart hready hmargin hslope hheight
    refine ⟨h.2.2.2.1, ?_⟩
    by_contra hnot
    have heq := le_antisymm hheight (le_of_not_gt hnot)
    exact (not_lt_of_ge hphase) (h.2.2.2.2 heq)
  refine ⟨fun z hz => (hclosed z hz).1, fun z hz => (hclosed z hz).2, ?_⟩
  intro a z hz
  exact frontier_precedingTubeRectangle_component_edges B hp hcolumns
    (fun w hw => (hclosed w hw).1.1) (fun w hw => (hclosed w hw).2) a hz

set_option maxHeartbeats 14000000 in
/-- The rectangular transfer retains the common clock bound. -/
theorem exists_dependent_finite_rectangle_geometry_displayed_clockWithin (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), ClockValuesAtMost far.threshold v ∧
      M = admissibleTubeSlope m W ε ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (left right X₀ B₁ : ℝ), left < right →
        PrecedingTubeAdmissible A p i hp →
        (∀ u ∈ Icc left right, (B.narrowing i).geometry.commonStart < u ∧
          far.threshold.Ready (A.test i).path u ∧
          (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
          M ≤ precedingSlope (A.test i).path p hp u) →
        IsOpen (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) ∧
        Bornology.IsBounded (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) ∧
        (closure (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) ⊆
          centralCoupledTargets B i) ∧
        (∀ z ∈ closure (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W),
          |z.im| < 2 * W / (A.test i).path.rate (previousLevel p hp) z.re) ∧
        ∀ a : ℂ,
          IsOpen (connectedComponentIn
            (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) a) ∧
          IsCompact (closure (connectedComponentIn
            (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) a)) ∧
          ∀ z, z ∈ frontier (connectedComponentIn
            (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) a) →
            z.re = left ∨ z.re = right ∨
              (B.logarithm i (previousLevel p hp) z).re = X₀ - 1 ∨
              (B.logarithm i (previousLevel p hp) z).re = B₁ * X₀ ∨
              |(B.logarithm i (previousLevel p hp) z).im| = W := by
  obtain ⟨far, M, farClock, hMEq, hM, hM64, hbase, hgeometry⟩ :=
    exists_dependent_preceding_rectangle_closure_frontier_displayed_clockWithin B Q base clock proxyClock hW hε hεW
  refine ⟨far, M, farClock, hMEq, hM, hM64, hbase, ?_⟩
  intro i hp left right X₀ B₁ hlr hdep hguards
  have h := hgeometry i hp (Ioo left right) X₀ B₁ isOpen_Ioo hdep
    (fun u hu => hguards u (by rwa [closure_Ioo hlr.ne] at hu))
  have hopen : IsOpen (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) :=
    isOpen_precedingTubeRectangle B i hp isOpen_Ioo X₀ B₁ W
  refine ⟨hopen, isBounded_precedingTubeRectangle B i hp left right X₀ B₁ W,
    h.1, h.2.1, ?_⟩
  intro a
  refine ⟨hopen.connectedComponentIn,
    isCompact_closure_precedingTubeRectangle_component B i hp left right X₀ B₁ W a, ?_⟩
  intro z hz
  rcases h.2.2 a z hz with hcolumn | hedge
  · simp only [frontier_Ioo hlr, mem_insert_iff, mem_singleton_iff] at hcolumn
    rcases hcolumn with hleft | hright
    · exact Or.inl hleft
    · exact Or.inr (Or.inl hright)
  · exact Or.inr (Or.inr hedge)

set_option maxHeartbeats 14000000 in
/-- The rectangular transfer retains the common clock bound. -/
theorem exists_dependent_finite_rectangle_slack_transfer_displayed_clockWithin (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ K : ℝ, 0 < K ∧ ∃ (far : CoupledFarThreshold G) (M : ℝ), ClockValuesAtMost far.threshold v ∧
      M = admissibleTubeSlope m W ε ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (left right X₀ B₁ : ℝ) (a : ℂ), left < right →
        PrecedingTubeAdmissible A p i hp →
        (∀ u ∈ Icc left right, (B.narrowing i).geometry.commonStart < u ∧
          far.threshold.Ready (A.test i).path u ∧
          (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
          M ≤ precedingSlope (A.test i).path p hp u) →
        (A.test i).workingAnchor - R.backstep ≤ left →
        let U := connectedComponentIn
          (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) a
        ∀ κ amplitude θ δ sourceBound boundary : ℝ,
          0 < κ → 0 ≤ amplitude → θ < Real.pi / 2 → 0 < δ →
          0 ≤ sourceBound → 0 ≤ boundary →
          (∀ sign z, z ∈ U → z ∈ coupledDomain (B.narrowing i).geometry sign p →
            ∀ q : Fin (G.packet i sign).sourceCount,
              ‖Complex.exp (stripWeight κ (X₀ - 1) amplitude
                  (B.logarithm i (previousLevel p hp) z)) *
                ((G.packet i sign).source q).value z‖ ≤ sourceBound) →
          (∀ z ∈ closure U,
            (z.re = left ∨ z.re = right ∨
              (B.logarithm i (previousLevel p hp) z).re = X₀ - 1 ∨
              (B.logarithm i (previousLevel p hp) z).re = B₁ * X₀ ∨
              |(B.logarithm i (previousLevel p hp) z).im| = W) →
            ‖B.value i z‖ * Real.exp (stripWeight κ (X₀ - 1) amplitude
              (B.logarithm i (previousLevel p hp) z)).re ≤ boundary) →
          ∀ z ∈ closure U, X₀ - 1 + δ ≤ (B.logarithm i (previousLevel p hp) z).re →
            |κ * (B.logarithm i (previousLevel p hp) z).im| ≤ θ →
            ‖B.value i z‖ ≤ (boundary + K * sourceBound) *
              Real.exp (-(amplitude * Real.sinh (κ * δ) * Real.cos θ)) := by
  obtain ⟨K, hK, htransfer⟩ := exists_bounded_proxy_rectangle_slack_transfer Q B
  obtain ⟨far, M, farClock, hMEq, hM, hM64, hbase, hgeometry⟩ :=
    exists_dependent_finite_rectangle_geometry_displayed_clockWithin B Q (combineCoupledFarThreshold base B.far)
      (clockValuesAtMost_combine clock proxyClock) proxyClock hW hε hεW
  refine ⟨K, hK, far, M, farClock, hMEq, hM, hM64,
    fun i u h => (combineCoupledFarThreshold_ready (hbase i u h)).1, ?_⟩
  intro i hp left right X₀ B₁ a hlr hdep hguards hwin
  dsimp only
  intro κ amplitude θ δ sourceBound boundary hκ hA hθ hδ hsourceBound hboundary
    hsource hfrontier z hz hx hy
  have hgeometryData := hgeometry i hp left right X₀ B₁ hlr hdep hguards
  obtain ⟨hopen, hcompact, hedges⟩ := hgeometryData.2.2.2.2 a
  let U := connectedComponentIn (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) a
  have hdomain : U ⊆ B.domain i := fun w hw => (connectedComponentIn_subset _ a hw).1
  have hadmit : U ⊆ B.domain i ∩ {w : ℂ | (A.test i).workingAnchor - R.backstep < w.re} :=
    fun w hw => ⟨hdomain hw, hwin.trans_lt (connectedComponentIn_subset _ a hw).2.1.1⟩
  have hre : closure U ⊆ Complex.re ⁻¹' Icc left right :=
    closure_minimal (fun w hw => Ioo_subset_Icc_self (connectedComponentIn_subset _ a hw).2.1)
      (isClosed_Icc.preimage Complex.continuous_re)
  have hcready : ∀ w ∈ closure U, B.far.threshold.Ready (A.test i).path w.re := fun w hw =>
    (combineCoupledFarThreshold_ready (hbase i w.re (hguards w.re (hre hw)).2.1)).2
  have hbounded : Bornology.IsBounded U := hcompact.isBounded.subset subset_closure
  exact htransfer i U (B.logarithm i (previousLevel p hp)) κ (X₀ - 1) amplitude θ δ
    sourceBound boundary hopen hbounded hadmit hcready
    (diffContOnCl_proxy_preceding_logarithm B i hp hdomain)
    hκ hA hθ hδ hsourceBound hboundary hsource
    (fun w hw => hfrontier w (frontier_subset_closure hw) (hedges w hw)) z hz hx hy

set_option maxHeartbeats 14000000 in
/-- The rectangular transfer retains the common clock bound. -/
theorem exists_dependent_precedingFringe_rectangle_component_displayed_clockWithin (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v) {W : ℝ}
    (hW : Real.pi + 1 < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), ClockValuesAtMost far.threshold v ∧
      M = admissibleTubeSlope m W (1 / 2) ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (z : ℂ)
        (columns : Set ℝ) (B₁ : ℝ),
        z ∈ precedingFringeTargets B i sign hp →
        PrecedingTubeAdmissible A p i hp → z.re ∈ columns → 2 ≤ B₁ →
        far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        (segment ℝ (z.re : ℂ) z ⊆
          precedingTubeRectangle B i hp columns
            ((A.test i).path.referenceLog (previousLevel p hp) z.re) B₁ W) ∧
        (segment ℝ (z.re : ℂ) z ⊆ centralCoupledTargets B i) ∧
        z ∈ connectedComponentIn
          (precedingTubeRectangle B i hp columns
            ((A.test i).path.referenceLog (previousLevel p hp) z.re) B₁ W) (z.re : ℂ) := by
  have hWpos : 0 < W := by linarith [Real.pi_pos]
  obtain ⟨errFar, errClock, herrBase, herr⟩ := exists_coupled_threshold_error_and_height_clockWithin base clock
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨geometry, M, geometryClock, hMEq, hM, hM64, hbase, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible_displayed_clockWithin B Q errFar errClock proxyClock hWpos
      (by norm_num : (0 : ℝ) < 1 / 2) (by linarith [Real.pi_pos] : (1 : ℝ) / 2 < W)
  let far := enlargeCoupledFarThresholdClockFree geometry 1
  refine ⟨far, M, geometryClock.enlargeClockFree _, hMEq, hM, hM64,
    fun i u h => herrBase i u (hbase i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i sign hp z columns B₁ hz hdep hcolumn hB₁ hready hmargin hslope
  have hdom : z ∈ B.domain i := ⟨sign, hz.1⟩
  have hstart : (B.narrowing i).geometry.commonStart < z.re := by
    obtain ⟨j, _, hband, _⟩ := hz.1
    simpa only [(B.narrowing i).geometry.common_start] using hband.1
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) hdom
  have hcommon : (A.test i).geometry.commonStart < z.re :=
    (A.test i).geometry.commonStart_lt_of_mem_coupledDomain ((B.narrowing i).coupled_subset sign hz.1)
  have herrz := (herr i z.re (hbase i z.re (raiseComparisonThreshold_ready_base hready)) hcommon).1
  have hheight : |z.im| * (A.test i).path.rate (previousLevel p hp) z.re ≤ Real.pi :=
    (Hilbert16.CleanRoom.AngularGeometry.abs_im_mul_rate_lt_pi (A.test i).geometry hz.2.1 hz.2.2 herrz).le
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (previousLevel p hp)
  have hX₀ := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
  rw [hexpr] at hX₀
  change 1 ≤ (A.test i).path.referenceLog (previousLevel p hp) z.re at hX₀
  have hsegmentGeometry : ∀ w ∈ segment ℝ (z.re : ℂ) z,
      w ∈ B.domain i ∧
      |(B.logarithm i (previousLevel p hp) w).re -
        (A.test i).path.referenceLog (previousLevel p hp) z.re| ≤ 1 / 2 ∧
      |(B.logarithm i (previousLevel p hp) w).im -
        w.im * (A.test i).path.rate (previousLevel p hp) z.re| ≤ 1 / 2 ∧
      w ∈ centralCoupledTargets B i := by
    intro w hw
    obtain ⟨hre, him⟩ := vertical_segment_bounds hw
    have hscaled := (mul_le_mul_of_nonneg_right him hrate.le).trans hheight
    have hwtube : |w.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) w.re := by
      rw [hre]
      apply (le_div_iff₀ hrate).mpr
      linarith only [hscaled, hW, Real.pi_pos]
    have h := hgeometry i hp w hdep (by rwa [hre])
      (by rw [hre]; exact raiseComparisonThreshold_ready_base hready)
      (by rwa [hre]) (by rwa [hre]) hwtube
    rw [hre] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hsegment := vertical_segment_subset_precedingTubeRectangle_of_height B hp hcolumn hX₀ hB₁
    Real.pi_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
    (by linarith only [hW] : Real.pi + (1 : ℝ) / 2 < W) hrate hheight
    (fun w hw => ⟨(hsegmentGeometry w hw).1, (hsegmentGeometry w hw).2.1,
      (hsegmentGeometry w hw).2.2.1⟩)
  exact ⟨hsegment, fun w hw => (hsegmentGeometry w hw).2.2.2,
    mem_precedingTubeRectangle_component_of_segment B hp hsegment⟩

set_option maxHeartbeats 14000000 in
/-- The rectangular transfer retains the common clock bound. -/
theorem exists_dependent_precedingFringe_raw_rectangle_transfer_displayed_clockWithin
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v) {W : ℝ} (hW : Real.pi + 1 < W) :
    ∃ K : ℝ, 0 < K ∧ ∃ (far : CoupledFarThreshold G) (M : ℝ), ClockValuesAtMost far.threshold v ∧
      M = admissibleTubeSlope m W (1 / 2) ∧ 0 < M ∧ 64 * W ≤ M ∧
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
        let U := connectedComponentIn
          (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) (z.re : ℂ)
        ∀ κ amplitude θ sourceBound boundary : ℝ,
          0 < κ → 0 ≤ amplitude → θ < Real.pi / 2 →
          κ * (Real.pi + 1 / 2) ≤ θ → 0 ≤ sourceBound → 0 ≤ boundary →
          (∀ side w, w ∈ U → w ∈ coupledDomain (B.narrowing i).geometry side p →
            ∀ q : Fin (G.packet i side).sourceCount,
              ‖Complex.exp (stripWeight κ (X₀ - 1) amplitude
                  (B.logarithm i (previousLevel p hp) w)) *
                ((G.packet i side).source q).value w‖ ≤ sourceBound) →
          (∀ w ∈ closure U,
            (w.re = left ∨ w.re = right ∨
              (B.logarithm i (previousLevel p hp) w).re = X₀ - 1 ∨
              (B.logarithm i (previousLevel p hp) w).re = B₁ * X₀ ∨
              |(B.logarithm i (previousLevel p hp) w).im| = W) →
            ‖B.value i w‖ * Real.exp (stripWeight κ (X₀ - 1) amplitude
              (B.logarithm i (previousLevel p hp) w)).re ≤ boundary) →
          ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
            (boundary + K * sourceBound) *
              Real.exp (-(amplitude * Real.sinh (κ / 2) * Real.cos θ)) := by
  have hWpos : 0 < W := by linarith [Real.pi_pos]
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalfW : (1 : ℝ) / 2 < W := by linarith [Real.pi_pos]
  obtain ⟨errFar, errClock, herrBase, herr⟩ := exists_coupled_threshold_error_and_height_clockWithin base clock hhalf
  obtain ⟨K, hK, transfer, Mt, transferClock, hMtEq, hMt, hMt64, hbase, htransfer⟩ :=
    exists_dependent_finite_rectangle_slack_transfer_displayed_clockWithin Q B errFar errClock proxyClock hWpos hhalf hhalfW
  obtain ⟨component, Mc, componentClock, hMcEq, _, _, htransferReady, hcomponent⟩ :=
    exists_dependent_precedingFringe_rectangle_component_displayed_clockWithin B Q transfer transferClock proxyClock hW
  obtain ⟨far, Mg, farClock, hMgEq, _, _, hcomponentReady, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible_displayed_clockWithin B Q component componentClock proxyClock hWpos hhalf hhalfW
  let M : ℝ := max Mt (max Mc Mg)
  have hMtM : Mt ≤ M := le_max_left _ _
  have hMcM : Mc ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMgM : Mg ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, hK, far, M, farClock, by simp only [M, hMtEq, hMcEq, hMgEq, max_self], hMt.trans_le hMtM,
    hMt64.trans hMtM, fun i u h => herrBase i u (hbase i u (htransferReady i u (hcomponentReady i u h))), ?_⟩
  intro i sign hp z left right B₁ hz hdep hcolumn hB₁ hguards hwin
  dsimp only
  intro κ amplitude θ sourceBound boundary hκ hA hθ hκθ hsourceBound hboundary hsource hfrontier
  let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
  let U := connectedComponentIn
    (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) (z.re : ℂ)
  obtain ⟨hstart, hready, hmargin, hslope⟩ := hguards z.re ⟨hcolumn.1.le, hcolumn.2.le⟩
  have hmem : z ∈ U :=
    (hcomponent i sign hp z (Ioo left right) B₁ hz hdep hcolumn hB₁
      (hcomponentReady i z.re hready) hmargin (hMcM.trans hslope)).2.2
  have hdom : z ∈ B.domain i := ⟨sign, hz.1⟩
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) hdom
  have hcommon : (A.test i).geometry.commonStart < z.re :=
    (A.test i).geometry.commonStart_lt_of_mem_coupledDomain ((B.narrowing i).coupled_subset sign hz.1)
  have herrz :=
    (herr i z.re (hbase i z.re (htransferReady i z.re (hcomponentReady i z.re hready))) hcommon).1
  have hscaled : |z.im| * (A.test i).path.rate (previousLevel p hp) z.re ≤ Real.pi :=
    (Hilbert16.CleanRoom.AngularGeometry.abs_im_mul_rate_lt_pi (A.test i).geometry hz.2.1 hz.2.2 herrz).le
  have hheight : |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re := by
    apply (le_div_iff₀ hrate).mpr
    linarith only [hscaled, hW, Real.pi_pos]
  have hcoordinates := hgeometry i hp z hdep hstart hready hmargin (hMgM.trans hslope) hheight
  have hx : X₀ - 1 + (1 : ℝ) / 2 ≤ (B.logarithm i (previousLevel p hp) z).re := by
    have hreal := (abs_le.mp hcoordinates.2.1).1
    dsimp only [X₀]
    linarith only [hreal]
  have htriangle := abs_add_le
    ((B.logarithm i (previousLevel p hp) z).im -
      z.im * (A.test i).path.rate (previousLevel p hp) z.re)
    (z.im * (A.test i).path.rate (previousLevel p hp) z.re)
  rw [sub_add_cancel, abs_mul, abs_of_pos hrate] at htriangle
  have hphase : |(B.logarithm i (previousLevel p hp) z).im| ≤ Real.pi + 1 / 2 := by
    linarith only [htriangle, hcoordinates.2.2.1, hscaled]
  have hy : |κ * (B.logarithm i (previousLevel p hp) z).im| ≤ θ := by
    rw [abs_mul, abs_of_pos hκ]
    exact (mul_le_mul_of_nonneg_left hphase hκ.le).trans hκθ
  have htransferGuards : ∀ u ∈ Icc left right,
      (B.narrowing i).geometry.commonStart < u ∧ transfer.threshold.Ready (A.test i).path u ∧
      (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
      Mt ≤ precedingSlope (A.test i).path p hp u := by
    intro u hu
    obtain ⟨hs, hr, hm, hσ⟩ := hguards u hu
    exact ⟨hs, htransferReady i u (hcomponentReady i u hr), hm, hMtM.trans hσ⟩
  have hbound := htransfer i hp left right X₀ B₁ (z.re : ℂ) (hcolumn.1.trans hcolumn.2)
    hdep htransferGuards hwin κ amplitude θ ((1 : ℝ) / 2) sourceBound boundary
    hκ hA hθ hhalf hsourceBound hboundary hsource hfrontier z (subset_closure hmem) hx hy
  rw [proxyValue_eq_raw_on_precedingFringe B hp hz
      ⟨hwin.trans hcolumn.1.le, far.packet_ready i z.re hready⟩,
    show κ * ((1 : ℝ) / 2) = κ / 2 by ring] at hbound
  exact hbound

set_option maxHeartbeats 14000000 in
/-- The rectangular transfer retains the common clock bound. -/
theorem exists_proxy_coordinate_edge_weighted_bound_displayed_clockWithin
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (central : LargeSlopeCentralSuppression G B) (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v)
    (centralClock : ClockValuesAtMost central.far.threshold v)
    {W κ a B₁ : ℝ} (hW : (1 : ℝ) / 2 < W) (hκ : 0 ≤ κ) (ha : 0 ≤ a)
    (hB₁ : 1 ≤ B₁) (hκW : κ * W = Real.pi / 2)
    (hgap : 1 + κ * (B₁ - 1) < central.precision * B₁) :
    ∃ (far : CoupledFarThreshold G) (M T : ℝ), ClockValuesAtMost far.threshold v ∧
      M = max (admissibleTubeSlope m W (1 / 2)) central.slopeThreshold ∧ 0 < M ∧ 64 * W ≤ M ∧ 1 ≤ T ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (z : ℂ) (X₀ rate₀ a' : ℝ),
        PrecedingTubeAdmissible A p i hp →
        (A.test i).workingAnchor ≤ z.re →
        (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        T ≤ X₀ → 1 ≤ rate₀ → 0 ≤ a' → a' ≤ a →
        ((B.logarithm i (previousLevel p hp) z).re = X₀ - 1 ∨
          (B.logarithm i (previousLevel p hp) z).re = B₁ * X₀ ∨
          |(B.logarithm i (previousLevel p hp) z).im| = W) →
        ‖B.value i z‖ * Real.exp (stripWeight κ (X₀ - 1)
          (a' * Real.exp X₀ / rate₀) (B.logarithm i (previousLevel p hp) z)).re ≤ 1 := by
  obtain ⟨T, hT, hright⟩ := exists_full_right_edge_weight_bound hκ central.precision_positive
    ha hB₁ hgap ((1 : ℝ) / 2)
  let combined := combineCoupledFarThreshold base central.far
  obtain ⟨far, Mg, farClock, hMgEq, hMg, hMg64, hcombined, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible_displayed_clockWithin B Q combined (clockValuesAtMost_combine clock centralClock) proxyClock (by linarith only [hW])
      (by norm_num : (0 : ℝ) < 1 / 2) hW
  let M := max Mg central.slopeThreshold
  refine ⟨far, M, T, farClock, by simp only [M, hMgEq], hMg.trans_le (le_max_left _ _), hMg64.trans (le_max_left _ _), hT,
    fun i u h => (combineCoupledFarThreshold_ready (hcombined i u h)).1, ?_⟩
  intro i hp z X₀ rate₀ a' hdep hanchor hstart hready hmargin hslope hheight
    hX₀ hrate₀ ha' ha'a hedge
  have hcoordinates := hgeometry i hp z hdep hstart hready hmargin
    ((le_max_left _ _).trans hslope) hheight
  have hcentralReady := (combineCoupledFarThreshold_ready (hcombined i z.re hready)).2
  have hbound := central.bound i hp z hcoordinates.2.2.2.1 hanchor hcentralReady
    ((le_max_right _ _).trans hslope)
  apply norm_mul_exp_le_one_of_weight_le hbound
  rcases hedge with hleft | hfull | hhorizontal
  · rw [stripWeight_re_left κ (X₀ - 1) (a' * Real.exp X₀ / rate₀) hleft]
    exact (Real.exp_pos _).le
  · exact hright X₀ rate₀ _ a' _ hX₀ hrate₀ ha' ha'a hfull hcoordinates.2.1
  · have hphase : |κ * (B.logarithm i (previousLevel p hp) z).im| = Real.pi / 2 := by
      rw [abs_mul, abs_of_nonneg hκ, hhorizontal, hκW]
    rw [stripWeight_re_horizontal (X₀ - 1) (a' * Real.exp X₀ / rate₀) hphase]
    exact (Real.exp_pos _).le

set_option maxHeartbeats 14000000 in
/-- The rectangular transfer retains the common clock bound. -/
theorem exists_dependent_precedingFringe_paid_rectangle_transfer_displayed_clockWithin
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v)
    (qClock : ClockValuesAtMost Q.far.threshold v) {W : ℝ} (hW : Real.pi + 1 < W)
    (elow : ℝ) (helow : 0 < elow) (hepslow : ∀ i j, j < p → elow ≤ (A.test i).geometry.epsilon j) :
    ∃ K a : ℝ, a = rectangleAmplitude G.sourcePrecision elow (1 / 2) ∧ 0 < K ∧ 0 < a ∧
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
    exists_preceding_rectangle_paid_sources_displayed_clockWithin Q B transfer transferClock proxyClock qClock hWpos hhalf hhalfW elow helow hepslow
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
    apply norm_exp_weight_mul_proxy_source_le_commonBound B hside
    intro hactive
    have hcost : 0 ≤ G.sourcePrecision / 2 * ((G.packet i side).source q).cost w :=
      mul_nonneg (div_nonneg G.sourcePrecision_positive.le (by norm_num))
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
/-- The rectangular transfer retains the common clock bound. -/
theorem exists_dependent_precedingFringe_real_column_transfer_displayed_clockWithin
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (central : LargeSlopeCentralSuppression G B) (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v)
    (qClock : ClockValuesAtMost Q.far.threshold v)
    (centralClock : ClockValuesAtMost central.far.threshold v)
    (elow : ℝ) (helow : 0 < elow) (hepslow : ∀ i j, j < p → elow ≤ (A.test i).geometry.epsilon j) :
    ∃ W κ θ B₁ K a c : ℝ, κ = rectangleKappa Real.pi central.precision ∧ W = Real.pi / (2 * κ) ∧
      θ = κ * (Real.pi + 1 / 2) ∧ a = rectangleAmplitude G.sourcePrecision elow (1 / 2) ∧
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
    exists_dependent_precedingFringe_paid_rectangle_transfer_displayed_clockWithin Q B base clock proxyClock qClock hW elow helow hepslow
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

#print axioms exists_dependent_preceding_rectangle_closure_frontier_displayed_clockWithin
#print axioms exists_dependent_finite_rectangle_geometry_displayed_clockWithin
#print axioms exists_dependent_finite_rectangle_slack_transfer_displayed_clockWithin
#print axioms exists_dependent_precedingFringe_rectangle_component_displayed_clockWithin
#print axioms exists_dependent_precedingFringe_raw_rectangle_transfer_displayed_clockWithin
#print axioms exists_proxy_coordinate_edge_weighted_bound_displayed_clockWithin
#print axioms exists_dependent_precedingFringe_paid_rectangle_transfer_displayed_clockWithin
#print axioms exists_dependent_precedingFringe_real_column_transfer_displayed_clockWithin

end Hilbert16.CleanRoom
