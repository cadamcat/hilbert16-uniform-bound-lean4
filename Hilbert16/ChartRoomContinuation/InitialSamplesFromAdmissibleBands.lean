import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.InitialAdmissibleChartGeometry
import Hilbert16.ChartRoomContinuation.InitialAdmissibleIncidentPacketTests
import Hilbert16.ChartRoomContinuation.InitialFamilyAdmissibleBands
import Hilbert16.ChartRoomContinuation.InitialFamilyChartAuxiliaryEstimates
import Hilbert16.ChartRoomContinuation.InitialOrdinarySelection
import Hilbert16.ChartRoomContinuation.InitialSampleBackgroundBounds
import Hilbert16.ChartRoomContinuation.InitialSamplePathAtCut
import Hilbert16.ChartRoomContinuation.InitialSampleSelectionFromAdmissibleGeometry
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputReady
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputRooms
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartCap
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
/-! # The initial chart samples in their retained angular bands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.FlagPaths Hilbert16.TerminalAtlas
  Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates
open scoped Topology

set_option maxHeartbeats 1300000 in
/-- Construct the selected chart family and its actual band evaluations
at the prescribed samples. The numerical floors and common errors are
chosen before the samples.
Source: `03-separation.tex:91–112,142–147` and `04-calculus.tex:46–77,223–241,663–817`. -/
theorem initialSamples_from_admissible_bands : InitialSamples := by
  intro m
  cases m with
  | zero =>
    intro n k F b C hm
    omega
  | succ m =>
    intro n k F b C hm E
    dsimp only
    intro R Q ready ι A Ev rooms H atoms _coherence μ
    let D := initialChartRetainedData C (Nat.succ_pos m) E
    let W := (D.plan R).working
    let U := (D.plan Q).working
    let N := W.jetOrder + W.taylorOrder
    let lower := max D.coherenceOrder 1
    let J := sourceAuxiliaryTrialRequest H W.ordinary lower W.jetOrder
      ((Nat.add_le_add (le_refl _) (by decide : 6 ≤ 10)).trans
        (initialChartRetainedInputReady_two_height_order D ready))
    have refines := initialChartRetainedInputReady_working D ready
    have outputOrder : N ≤ U.jetOrder + U.taylorOrder :=
      Nat.add_le_add refines.2.2.2.2.2.2.2.2.1 refines.2.2.2.2.2.2.2.2.2.1
    have two : 2 ≤ U.jetOrder + U.taylorOrder := by
      have order := initialChartRetainedInputReady_two_height_order D ready
      change max D.coherenceOrder 1 + 10 ≤ U.taylorOrder at order
      omega
    have order (i : ι) : max 2 N ≤ (A.test i).geometry.jetOrder :=
      (max_le two outputOrder).trans (A.test i).geometry_order
    have half (i : ι) (j : Fin (m + 1)) : (A.test i).geometry.epsilon j ≤ 1 / 2 :=
      ((A.test i).join_epsilon_guard j).trans
        (((D.plan Q).refines.2.2.2.2.2.1 j).trans (ready.2.2.1 j))
    let cap := max 32 A.commonBound
    obtain ⟨B, p, rateCap, baseError, estimates⟩ :=
      initialFamily_selected_chart_auxiliary_estimates_exists E A rooms N order
    obtain ⟨M, bgCap, background⟩ := initialSelectedChart_realBackgroundBound_exists E 0
    obtain ⟨logFloor, bandFloor, geometryError, bands⟩ :=
      initialFamily_admissible_chart_bands_exists E A rooms
        (fun i => (le_max_left _ _).trans (order i)) half M B bgCap.le rateCap p N
        (show A.commonBound ≤ cap from le_max_right _ _) baseError
    obtain ⟨estimateFloor, estimatesAt⟩ := estimates (max 11 logFloor)
    obtain ⟨smallFloor, small⟩ := eventually_atTop.mp
      (geometryError.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)))
    let floor := max estimateFloor (max bandFloor smallFloor)
    refine initialSampleSelection_of_admissible_geometry E R Q ready A Ev rooms H atoms μ
      floor cap (le_max_left _ _) geometryError (p + 1) ⟨[]⟩ (by simp) ?_
    dsimp only
    intro S I selected points anchors _ready late data
    let cut (i : ι) := (points i).re - W.backstep
    have column (i : ι) : cut i < (points i).re := sub_lt_self _ W.backstep_positive
    have oldCut (i : ι) : (A.test i).workingAnchor - U.backstep ≤ cut i :=
      sub_le_sub (anchors i) refines.2.2.2.2.2.2.2.2.2.2.1
    have path (i : ι) : Nonempty (InitialChartSamplePath E (A.test i) (points i) (selected i).test (cut i)) :=
      initialSelectedChartPath_at_cut E R A i (rooms.1 i) (show J.room = W.ordinary from rfl) (selected i)
        (show 1 ≤ J.lowerOrder from le_max_right _ _) (points i) (data i).1 (cut i) (oldCut i) (column i)
        (fun a ha => by
          rw [(data i).1]
          exact (data i).2.2.2 a (ha.trans (le_max_right _ _)))
    let P (i : ι) := (path i).some
    have capRange : W.ordinary.larger ⊆ initialChartClosedCap E := subset_closure.trans
      (initialChartFittedPlan_closure_cap C E (Nat.succ_pos m) C.free_open Set.Subset.rfl R)
    have range (i : ι) : MapsTo (selected i).test.value (interpolationStrip 1) (initialChartClosedCap E) :=
      fun z hz => capRange ((selected i).ordinary_range z hz)
    have bg (i : ι) (l : Fin (m + 1)) (u : ℝ) (hu : cut i < u) :
        |(P i).path.referenceBackground u l| ≤ M ∧
          |deriv (fun v => (P i).path.referenceBackground v l) u| ≤ M := by
      have jets := background (selected i).test (P i).path (selected i).domain (range i)
        (fun v _ => (P i).reference v)
      have past : (P i).path.start < u := by linarith only [(P i).start, hu]
      exact ⟨by simpa only [iteratedDeriv_zero] using jets l 0 u (by omega) past,
        by simpa only [iteratedDeriv_one] using jets l 1 u (by omega) past⟩
    choose estimates direct constant power errors ratio logs gaps using fun i =>
      estimatesAt i (selected i).test (points i) (cut i) (P i)
        ((le_max_left _ _).trans (late i)) (oldCut i) (selected i).domain (range i)
    intro i
    obtain ⟨G, pathEq, startEq, errorEq, constantEq, polylogEq, orderEq⟩ :=
      bands points (fun i => (selected i).test) cut P estimates
        (fun i => (le_max_left _ _).trans ((le_max_right _ _).trans (late i))) column oldCut
        (fun i => (selected i).domain) range direct constant power errors ratio
        (fun i l v hv => (le_max_right _ _).trans (logs i l v hv))
        (fun i l a v hv la => (le_max_right _ _).trans (gaps i l a v hv la)) bg i
    refine ⟨G, {
      anchor := by rw [pathEq]; exact (P i).anchor
      cut := startEq
      jet_order := orderEq.ge
      entire := by rw [pathEq]; exact (P i).entire
      reference := by rw [pathEq]; exact fun v _ => (P i).reference v
      error_eq := errorEq
      polylog_bound := polylogEq.le
      free_rules := by rw [pathEq]; exact (P i).free_rules
      free_reference := by rw [pathEq]; exact (P i).free_reference
      error_small := ?_
      rate_large := ?_
      log_order := ?_ }⟩
    · intro u hu
      rw [errorEq]
      have h := (le_max_right _ _).trans ((le_max_right _ _).trans (late i))
      exact (small u (h.trans ((startEq ▸ hu).le))).le
    · intro l u hu
      have past : cut i < u := startEq ▸ hu
      rw [pathEq]
      have ref := (le_max_left _ _).trans (logs i l u past)
      have bound := ((estimates i).first_bounds l u past).1
      linarith only [ref, bound]
    · intro l a la
      rw [pathEq]
      have gap := (le_max_left _ _).trans (gaps i l a (points i).re (column i) la)
      linarith only [gap]

#print axioms initialSamples_from_admissible_bands

end Hilbert16.FramePolynomial.ChartRoomAssembly
