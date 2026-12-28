import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.InnerBox
import Hilbert16.MixedLayers.Weighted.Pending.ControlledBackgroundDrift
import Hilbert16.MixedLayers.Weighted.Pending.PlanChartControlled
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.BackgroundJetsBounded
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Separation.CutoffLeading
import Hilbert16.Separation.RealAnchors
/-!
# Plan controls, overlay chart tests and constant monotonicity for weighted column certificates
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Replace the Taylor order, backstep, safe-interval length and entering-collar window of a base request
with those of an output request `O`, leaving all finite demands untouched. -/
def weightedColumnRequest (R O : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    taylorOrder := O.taylorOrder
    safeIntervalLength := O.safeIntervalLength
    safeIntervalLength_positive := O.safeIntervalLength_positive
    collarWindowConstant := O.collarWindowConstant
    collarWindowConstant_positive := O.collarWindowConstant_positive
    backstep := O.backstep
    backstep_positive := O.backstep_positive }

/-- Changing the Taylor order, backstep, safe-interval length and collar-window constant in the input
request changes only those fields in the working request of `X.plan`. -/
theorem MixedWeightedChart.plan_columnControls_working (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (R O : PacketRequest m n k b) :
    (X.plan array (weightedColumnRequest R O)).working =
      { (X.plan array R).working with
        taylorOrder := O.taylorOrder
        safeIntervalLength := O.safeIntervalLength
        safeIntervalLength_positive := O.safeIntervalLength_positive
        collarWindowConstant := O.collarWindowConstant
        collarWindowConstant_positive := O.collarWindowConstant_positive
        backstep := O.backstep
        backstep_positive := O.backstep_positive } :=
  rfl

/-- Changing the column controls in the input request leaves the plan's comparison list unchanged. -/
theorem MixedWeightedChart.plan_columnControls_comparisons (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (R O : PacketRequest m n k b) :
    (X.plan array (weightedColumnRequest R O)).comparisons = (X.plan array R).comparisons :=
  rfl

/-- When `(X.plan array R).working` refines `O`, the replanned working request refines the frame
overlay `(X.plan array R).working.frameOverlay O` and shares its Taylor order. -/
theorem MixedWeightedChart.plan_columnControls_refines (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R O : PacketRequest m n k b}
    (hO : (X.plan array R).working.Refines O) :
    (X.plan array (weightedColumnRequest R O)).working.Refines
      ((X.plan array R).working.frameOverlay O) := by
  rw [X.plan_columnControls_working array R O]
  rcases hO with ⟨_, hjoins, _, _, hside, heps, _, _, hjet, _, _, hsmall, hlarge⟩
  exact ⟨Subset.rfl, hjoins, Subset.rfl, fun _ h => h, hside, heps,
    fun _ h => h, Subset.rfl, hjet, le_rfl, le_rfl, hsmall, hlarge⟩

/-- Side-weight and ordinary-room inclusions for the frame overlay `(X.plan array R).working.frameOverlay O`. -/
theorem MixedWeightedChart.overlay_room_controls (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R O : PacketRequest m n k b}
    (hO : (X.plan array R).working.Refines O) :
    2 + X.extraWeight ≤ ((X.plan array R).working.frameOverlay O).minimumSideWeight ∧
      ((X.plan array R).working.frameOverlay O).ordinary.larger ⊆
        X.planRoom array
          (raisePlanJetOrder
            (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R).toPlannedPacketRequest 2).working ∧
      ((X.plan array R).working.frameOverlay O).ordinary.larger ⊆ X.boxRoom ∧
      ((X.plan array R).working.frameOverlay O).ordinary.larger ⊆ X.extension.domain := by
  have hsideW : (X.plan array R).working.minimumSideWeight ≤ O.minimumSideWeight :=
    hO.2.2.2.2.1
  have hlarge : O.ordinary.larger ⊆ (X.plan array R).working.ordinary.larger :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  let P₀ := raisePlanJetOrder
    (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R).toPlannedPacketRequest 2
  have hplanSub : (X.plan array R).working.ordinary.larger ⊆ X.planRoom array P₀.working :=
    fitPlanRoom_inside P₀ (X.planRoom array P₀.working)
      (X.isOpen_planRoom array P₀.working) (X.germ_mem_planRoom array P₀.working)
  have hoverPlan : ((X.plan array R).working.frameOverlay O).ordinary.larger ⊆
      X.planRoom array P₀.working :=
    hlarge.trans hplanSub
  have hoverBox : ((X.plan array R).working.frameOverlay O).ordinary.larger ⊆ X.boxRoom :=
    fun z hz => (hoverPlan hz).1
  refine ⟨(X.extra_sideWeight array R).trans hsideW, hoverPlan, hoverBox, ?_⟩
  intro z hz
  exact (X.boxRoom_sub (hoverBox hz)).1.1.1.1

/-- Chart background independent jets are uniformly bounded on the larger ordinary room of the
frame overlay. -/
theorem MixedWeightedChart.overlay_background_bounded (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R O : PacketRequest m n k b}
    (hO : (X.plan array R).working.Refines O) :
    ∃ M : ℝ, ∀ l, ∀ w ∈ ((X.plan array R).working.frameOverlay O).derivatives,
      ∀ x : ComplexSpace (n + k),
        complexOrdinaryPart x ∈ ((X.plan array R).working.frameOverlay O).ordinary.larger →
          ‖complexIndependentJet w (fun y => X.extension.background (complexOrdinaryPart y) l) x‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_background_jets_bound X.baseExtension X.radius_pos
    (fun z hz => (X.ball_inside (Metric.ball_subset_ball (by linarith [X.radius_pos]) hz)).1.1.1)
    ((X.plan array R).working.frameOverlay O).derivatives
  have hoverBox := (X.overlay_room_controls array hO).2.2.1
  refine ⟨M, fun l w hw x hx => hM l w hw x ?_⟩
  exact (X.boxRoom_sub (hoverBox hx)).2

/-- Every member of a controlled family weakened to the frame overlay is a `ChartControlledTest`
on `X.boxRoom` once chart packet evaluations are supplied. -/
theorem MixedWeightedChart.overlay_chartControlled_of_evaluation (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R O : PacketRequest m n k b}
    (hO : (X.plan array R).working.Refines O) {ι : Type}
    (T : ControlledPacketTests F b O ι)
    (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i)) :
    ∃ (M : ℝ) (pw : ℕ) (εm : VanishingModulus), ∀ i,
      ChartControlledTest X.extension X.boxRoom M pw εm
        ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) := by
  let Tf := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  have hoverBox := (X.overlay_room_controls array hO).2.2.1
  have hjet : 2 ≤ ((X.plan array R).working.frameOverlay O).jetOrder :=
    (X.plan_jetOrder array R).trans hO.2.2.2.2.2.2.2.2.1
  let εm : VanishingModulus := Tf.geometry_error
  let pw := max Tf.polylogBound Tf.bufferBound
  obtain ⟨C₀, hC₀⟩ := Tf.ordinary_room_drift
  let M := max (3 * Tf.commonBound) C₀
  refine ⟨M, pw, εm, fun i => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro sign j z hz
    exact hoverBox ((Tf.test i).room_ordinary_range hz).2
  · exact chartBackground_of_evaluation (X.jet array) X.nodes_pos (Ev i)
  · intro sign j z hz _ _ hheight l
    exact (controlled_background_imaginary_slope Tf i sign j z hz hheight l).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg z.im))
  · intro j a' ha₀ ha₂ u hu hdomain
    exact (Tf.ordinary_jet_bound i j a' (ha₂.trans hjet) u hdomain
      ((Tf.test i).cut_lt_of_commonStart_lt hu).le).trans (by
        dsimp [M]; nlinarith [Tf.commonBound_positive, le_max_left (3 * Tf.commonBound) C₀])
  · intro l u hu
    exact (Hilbert16.Separation.abs_deriv_referenceBackground_le (A := Tf) i l hu).trans (by
      dsimp [M]; nlinarith [Tf.commonBound_positive, le_max_left (3 * Tf.commonBound) C₀])
  · intro sign j z hz hheight l
    rw [← chartBackground_of_evaluation (X.jet array) X.nodes_pos (Ev i) sign j z hz l]
    exact (controlled_background_drift Tf i sign j z hz ((Tf.test i).cut_le_re_of_mem_room hz) hheight l).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg z.im))
  · exact Tf.free_rules i
  · exact (Tf.geometry_bound i).trans (by
      dsimp [M]; nlinarith [Tf.commonBound_positive, le_max_left (3 * Tf.commonBound) C₀])
  · exact (Tf.buffer_bound i).trans (le_max_right _ _)
  · exact (Tf.polylog_bound i).trans (le_max_left _ _)
  · intro u hu
    exact Tf.geometry_error_bound i u (by rw [← (Tf.test i).geometry_backstep]; exact hu)
  · intro u l hu
    have hjet₀ := Hilbert16.Separation.controlled_background_reference_jet_bound
      Tf i true l l (a := 0) (by omega) hu
    have href := Tf.background_reference i true l l u
    have hbound : |(Tf.test i).path.referenceBackground u l| ≤ Tf.commonBound := by
      simpa [realJet, href] using hjet₀
    exact hbound.trans (by
      dsimp [M]; nlinarith [Tf.commonBound_positive, le_max_left (3 * Tf.commonBound) C₀])
  · intro sign j z hz hheight
    exact (hC₀ i sign j z hz
      (lt_of_eq_of_lt (Tf.test i).geometry_backstep.symm
        ((Tf.test i).geometry.commonStart_lt_of_mem_room hz)).le hheight).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg z.im))

private theorem enteringExceptional_nonneg {P : FreePath F} (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional FreePath.exceptional
  split_ifs with hj
  · cases h : P.uncappedAnchor ⟨j.val - 1, by omega⟩ with
    | none => norm_num
    | some x =>
      have hx := P.uncapped_positive ⟨j.val - 1, by omega⟩ x h
      exact Real.log_nonneg (by linarith)
  · exact le_rfl

/-- Raise the uniform constant of `DifferentiatedPacketBounds` monotonically while preserving its
threshold, normalization evaluations, source decompositions and cutoff-only provenance. -/
def differentiatedPacketBounds_raiseConstant {Tag : Type}
    {core : PacketCore Tag F n b} {R' : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R' ι}
    {E : ∀ i, PacketEvaluation core (T.test i)}
    (D₀ : DifferentiatedPacketBounds T E) (K' : ℝ) (hK : D₀.constant ≤ K')
    (hscale : ∀ i sign (j : Fin m) z,
      z ∈ ((T.test i).geometry.room sign j).belowSide →
      D₀.threshold.Ready (T.test i).path z.re →
        0 ≤ (((T.test i).geometry.determination sign j).scale j z).re)
    (hscaleEnt : ∀ i sign (j : Fin m) (hj : 0 < j.val) z,
      z ∈ ((T.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
      z ∈ ((T.test i).geometry.room sign j).domain →
      D₀.threshold.Ready (T.test i).path z.re →
        0 ≤ (((T.test i).geometry.determination sign j).scale j z).re) :
    DifferentiatedPacketBounds T E :=
  let U : UniformPacketBounds T E := {
    D₀.toUniformPacketBounds with
    constant := K'
    constant_positive := lt_of_lt_of_le D₀.constant_positive hK
    raw_growth := fun i sign j α w hw z hz =>
      (D₀.raw_growth i sign j α w hw z hz).trans
        (add_le_add (mul_le_mul_of_nonneg_right hK (hscale i sign j z hz.1.1 hz.1.2.2))
          (mul_le_mul_of_nonneg_right hK (enteringExceptional_nonneg j)))
    side_growth := fun i sign j α w hw z hz hd =>
      (D₀.side_growth i sign j α w hw z hz hd).trans
        (mul_le_mul_of_nonneg_right hK
          (hscale i sign j z (BandRoom.fringe_subset_belowSide _ hz.1) hz.2.2))
    background_raw_growth := fun i sign j α l hlab w hw z hz hr hd =>
      (D₀.background_raw_growth i sign j α l hlab w hw z hz hr hd).trans
        (add_le_add (mul_le_mul_of_nonneg_right hK (hscale i sign j z hz hr.2))
          (mul_le_mul_of_nonneg_right hK (enteringExceptional_nonneg j)))
    background_raw_side := fun i sign j α l hlab w hw z hz hr hd =>
      (D₀.background_raw_side i sign j α l hlab w hw z hz hr hd).trans
        (mul_le_mul_of_nonneg_right hK
          (hscale i sign j z (BandRoom.fringe_subset_belowSide _ hz) hr.2))
    safe_columns := fun i a' ha hready => by
      obtain ⟨u, hu, hs⟩ := D₀.safe_columns i a' ha hready
      refine ⟨u, hu, ?_⟩
      exact {
        growth := fun sign j α w hw z hz hzu hr hd =>
          (hs.growth sign j α w hw z hz hzu hr hd).trans
            (mul_le_mul_of_nonneg_right hK (hscale i sign j z hz hr.2))
        entering := fun sign j hj α hent w hw z hcol hdom hr hd hwin =>
          (hs.entering sign j hj α hent w hw z hcol hdom hr hd hwin).trans
            (mul_le_mul_of_nonneg_right hK (hscaleEnt i sign j hj z hcol hdom hr.2))
        background_growth := fun sign j α l hlab w hw z hz hzu hr hd =>
          (hs.background_growth sign j α l hlab w hw z hz hzu hr hd).trans
            (mul_le_mul_of_nonneg_right hK (hscale i sign j z hz hr.2))
        background_entering := fun sign j hj α l hlab hent w hw z hcol hdom hr hd hwin =>
          (hs.background_entering sign j hj α l hlab hent w hw z hcol hdom hr hd hwin).trans
            (mul_le_mul_of_nonneg_right hK (hscaleEnt i sign j hj z hcol hdom hr.2)) }
    transition := fun t ht => {
      (D₀.transition t ht) with
      estimate := fun i w hw z hz =>
        ((D₀.transition t ht).estimate i w hw z hz).trans
          (mul_le_mul_of_nonneg_right hK (Real.exp_nonneg _)) }
    background_join := fun i sign j hj l z hz hr =>
      (D₀.background_join i sign j hj l z hz hr).trans
        (mul_le_mul_of_nonneg_right hK (Real.exp_nonneg _))
    background_fringe := fun i sign j hj l z hz hr =>
      (D₀.background_fringe i sign j hj l z hz hr).trans
        (mul_le_mul_of_nonneg_right hK (Real.exp_nonneg _))
    source_prefactor := fun i sign j a' ha w hw dir q =>
      (D₀.source_prefactor i sign j a' ha w hw dir q).trans hK }
  let lossData : FixedSourceLossData T E U := {
    normalization := D₀.normalization
    joinWeight := D₀.fixedSourceLossData.joinWeight
    joinWeight_nonnegative := D₀.fixedSourceLossData.joinWeight_nonnegative
    joinReserve := D₀.fixedSourceLossData.joinReserve
    joinReserve_positive := D₀.fixedSourceLossData.joinReserve_positive
    joinReserve_lt_one := D₀.fixedSourceLossData.joinReserve_lt_one
    join_precision_room := fun s j hj =>
      D₀.fixedSourceLossData.join_precision_room
        ⟨s.member, s.sign, s.band, s.atom, s.requested, s.word, s.word_requested, s.direction, s.index⟩ j hj }
  { toUniformPacketBounds := U
    fixedSourceLossData := lossData
    sourceLossEvent := fun eps heps => by
      obtain ⟨c₀, H₀, hH₀, hlev⟩ := D₀.sourceLossEvent eps heps
      refine ⟨c₀, H₀, hH₀, fun c H hc hH => ?_⟩
      obtain ⟨hc0, hnum⟩ := hlev c H hc hH
      refine ⟨hc0, fun hbase => ?_⟩
      have N := hnum hbase
      let toOrig (s : PacketSourceIndex U) : PacketSourceIndex D₀.toUniformPacketBounds :=
        ⟨s.member, s.sign, s.band, s.atom, s.requested, s.word, s.word_requested, s.direction, s.index⟩
      exact {
        cost_large := fun s => N.cost_large (toOrig s)
        cutoff_raw_loss := fun s => N.cutoff_raw_loss (toOrig s)
        cutoff_background_raw_loss := fun s => N.cutoff_background_raw_loss (toOrig s)
        cutoff_background_loss := fun s => N.cutoff_background_loss (toOrig s)
        cutoff_rule_loss := fun s => N.cutoff_rule_loss (toOrig s)
        cutoff_normalization_loss := fun s => N.cutoff_normalization_loss (toOrig s)
        cutoff_scale_loss := fun s => N.cutoff_scale_loss (toOrig s)
        join_normalization_loss := fun s => N.join_normalization_loss (toOrig s)
        later_join_normalization_loss := fun s => N.later_join_normalization_loss (toOrig s)
        join_factor_loss := fun s => N.join_factor_loss (toOrig s) }
    background_transition := fun l sign j t ht hm => {
      (D₀.background_transition l sign j t ht hm) with
      estimate := fun i w hw z hz =>
        ((D₀.background_transition l sign j t ht hm).estimate i w hw z hz).trans
          (mul_le_mul_of_nonneg_right hK (Real.exp_nonneg _)) }
    background_label_transition := fun l sign j α t ht hα hlab => {
      (D₀.background_label_transition l sign j α t ht hα hlab) with
      estimate := fun i w hw z hz =>
        ((D₀.background_label_transition l sign j α t ht hα hlab).estimate i w hw z hz).trans
          (mul_le_mul_of_nonneg_right hK (Real.exp_nonneg _)) }
    differentiated_background_join := fun i sign j hj l w hw z hz hr =>
      (D₀.differentiated_background_join i sign j hj l w hw z hz hr).trans
        (mul_le_mul_of_nonneg_right hK (Real.exp_nonneg _)) }

end Hilbert16.MixedLayers
