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
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.ChartRoomSelectionFromAdmissibleGeometry
import Hilbert16.ChartRoomContinuation.ChartTrialCompactRange
import Hilbert16.ChartRoomContinuation.CohortFamilyAdmissibleBands
import Hilbert16.ChartRoomContinuation.CohortFamilyChartAuxiliaryEstimates
import Hilbert16.ChartRoomContinuation.CohortRealBackgroundBounds
import Hilbert16.ChartRoomContinuation.CohortSamplePathAtCut
import Hilbert16.ChartRoomContinuation.InitialAdmissibleChartGeometry
import Hilbert16.ChartRoomContinuation.InitialAdmissibleIncidentPacketTests
import Hilbert16.ChartRoomContinuation.InitialOrdinarySelection
import Hilbert16.ChartRoomContinuation.InitialSamplePathAtCut
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputReady
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
/-! # The selected rooms of a chart frame -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- Select the actual output geometry for the frame. The tested ordinary
range and free logarithm region suffice for its full sample evaluation.
Source: `04-calculus.tex:90–173,223–241,695–817`. -/
def FrameSampleRoomsAt
    {a m n k : ℕ} {Kr : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
    {model : PrimitiveCertificate Kr} {C : RealFlagCoordinates F n b}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
    {V : Set (Space k)} (P : ChartFramePacket A word E V) : Prop :=
  (∀ (R : PacketRequest m n k b) (ι : Type)
    (T : ControlledPacketTests F b (P.data.plan R).working ι),
    P.data.familyRooms R ι T ↔ ∀ i, ChartTestRooms E (T.test i)) →
  (∀ sign α, let g := P.core.raw sign α
    ∀ (tag : FlagLift F) (r : g.Representative), ∃ rep : g.Representative,
      g.tag rep = tag ∧ g.domain rep = g.domain r ∧ g.value rep = g.value r) →
  ∀ (R Q : PacketRequest m n k b), initialChartRetainedInputReady P.data R Q → ∀ (ι : Type)
    (T : ControlledPacketTests F b (P.data.plan Q).working ι)
    (Ev : ∀ i, PacketEvaluation P.core (T.test i)),
    (∀ i, ChartFrameBackgroundEvaluation E P.regular (Ev i)) →
    T.Covers (P.data.plan Q).comparisons → FixedChartRooms E T.test →
    OrdinaryTaylorControl T (P.data.plan Q).working.taylorOrder →
    ∀ atoms : List (PacketAtom P.core), P.data.coherenceOrder ≤ (P.data.plan R).working.jetOrder →
    ∀ μ : VanishingModulus, SampleSelection (R := R) T Ev atoms μ fun K points =>
      ∃ B : ControlledPacketTests F b (P.data.plan R).working ι,
        SelectedRooms E T B points K ∧
        (∀ i sign j z, z ∈ ((B.test i).geometry.room sign j).domain →
          (B.test i).ordinary.value z ∈ E.domain) ∧
        ∀ i sign j z, z ∈ ((B.test i).geometry.room sign j).domain →
          ChartLogRegion (B.test i).path j z

/-- The selected rooms also carry the input plan's geometric order, the
input side weight and angles, and the angular-height bound for later tests on the same path.
Source: `02-flags.tex:581–630` and `04-calculus.tex:46–77,751–817`. -/
def FrameSampleRoomsAtWithInputControls
    {a m n k : ℕ} {Kr : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
    {model : PrimitiveCertificate Kr} {C : RealFlagCoordinates F n b}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
    {V : Set (Space k)} (P : ChartFramePacket A word E V) : Prop :=
  (∀ (R : PacketRequest m n k b) (ι : Type)
    (T : ControlledPacketTests F b (P.data.plan R).working ι),
    P.data.familyRooms R ι T ↔ ∀ i, ChartTestRooms E (T.test i)) →
  (∀ sign α, let g := P.core.raw sign α
    ∀ (tag : FlagLift F) (r : g.Representative), ∃ rep : g.Representative,
      g.tag rep = tag ∧ g.domain rep = g.domain r ∧ g.value rep = g.value r) →
  ∀ (R Q : PacketRequest m n k b), initialChartRetainedInputReady P.data R Q → ∀ (ι : Type)
    (T : ControlledPacketTests F b (P.data.plan Q).working ι)
    (Ev : ∀ i, PacketEvaluation P.core (T.test i)),
    (∀ i, ChartFrameBackgroundEvaluation E P.regular (Ev i)) →
    T.Covers (P.data.plan Q).comparisons → FixedChartRooms E T.test →
    OrdinaryTaylorControl T (P.data.plan Q).working.taylorOrder →
    ∀ atoms : List (PacketAtom P.core), P.data.coherenceOrder ≤ (P.data.plan R).working.jetOrder →
    ∀ μ : VanishingModulus, SampleSelection (R := R) T Ev atoms μ fun K points =>
      ∃ B : ControlledPacketTests F b (P.data.plan R).working ι,
        SelectedRooms E T B points K ∧
        (∀ i sign j z, z ∈ ((B.test i).geometry.room sign j).domain →
          (B.test i).ordinary.value z ∈ E.domain) ∧
        (∀ i sign j z, z ∈ ((B.test i).geometry.room sign j).domain →
          ChartLogRegion (B.test i).path j z) ∧
        ∀ i, (B.test i).geometry.sideWeight = (T.test i).geometry.sideWeight ∧
          (B.test i).geometry.epsilon = (T.test i).geometry.epsilon ∧
          (P.data.plan Q).working.jetOrder + (P.data.plan Q).working.taylorOrder ≤ (B.test i).geometry.jetOrder ∧
          ∀ sign j z, z ∈ ((B.test i).geometry.room sign j).domain → |z.im| ≤ 2 / (B.test i).path.rate j z.re

set_option maxHeartbeats 1300000 in
/-- One compact range of the actual working ordinary room gives the comparison
constants, sample threshold, and the controlled family on the selected frame.
Source: `03-separation.tex:91–112,142–147` and `04-calculus.tex:46–77,695–817`. -/
theorem frameSampleRoomsAtWithInputControls_of_admissible_bands
    {a m n k : ℕ} {Kr : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
    {model : PrimitiveCertificate Kr} {C : RealFlagCoordinates F n b}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
    {V : Set (Space k)} (P : ChartFramePacket A word E V) : FrameSampleRoomsAtWithInputControls P := by
  cases m with
  | zero => exact Fin.elim0 P.core.firstBand
  | succ m =>
    intro _admission _copies R Q ready ι T Ev _background _covers rooms H atoms _coherence μ
    let D := P.data
    let W := (D.plan R).working
    let U := (D.plan Q).working
    have realInside (t : Space n) (ht : complexify t ∈ W.ordinary.larger) :
        t ∈ Metric.ball b E.radius := by
      simpa only [P.ordinaryDomain_frame] using D.ordinary_room R t ht
    obtain ⟨range⟩ := chartInterpolationRange_exists E W.ordinary realInside
    let N := U.jetOrder + U.taylorOrder
    let lower := max D.coherenceOrder 1
    let J := sourceAuxiliaryTrialRequest H W.ordinary lower W.jetOrder
      ((Nat.add_le_add (le_refl _) (by decide : 6 ≤ 10)).trans
        (initialChartRetainedInputReady_two_height_order D ready))
    have refines := initialChartRetainedInputReady_working D ready
    have outputOrder : W.jetOrder + W.taylorOrder ≤ N :=
      Nat.add_le_add refines.2.2.2.2.2.2.2.2.1 refines.2.2.2.2.2.2.2.2.2.1
    have two : 2 ≤ U.jetOrder + U.taylorOrder := by
      have order := initialChartRetainedInputReady_two_height_order D ready
      change max D.coherenceOrder 1 + 10 ≤ U.taylorOrder at order
      omega
    have order (i : ι) : max 2 N ≤ (T.test i).geometry.jetOrder :=
      (max_le two le_rfl).trans (T.test i).geometry_order
    have half (i : ι) (j : Fin (m + 1)) : (T.test i).geometry.epsilon j ≤ 1 / 2 :=
      ((T.test i).join_epsilon_guard j).trans
        (((D.plan Q).refines.2.2.2.2.2.1 j).trans (ready.2.2.1 j))
    let cap := max 32 T.commonBound
    obtain ⟨B, p, rateCap, baseError, estimates⟩ :=
      selected_chart_auxiliary_estimates_of_compact_range E T rooms range.compact range.chart N order
    obtain ⟨M, bgCap, background⟩ := selectedChart_realBackgroundBound_of_compact_range E range.compact range.chart 0
    obtain ⟨logFloor, bandFloor, geometryError, bands⟩ :=
      chartFamily_admissible_chart_bands_exists E T rooms range.compact range.chart
        (fun i => (le_max_left _ _).trans (order i)) half M B bgCap.le rateCap p N
        (show T.commonBound ≤ cap from le_max_right _ _) baseError
    obtain ⟨estimateFloor, estimatesAt⟩ := estimates (max 11 logFloor)
    obtain ⟨smallFloor, small⟩ := eventually_atTop.mp
      (geometryError.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)))
    let floor := max estimateFloor (max bandFloor smallFloor)
    refine chartRoomSelection_with_inputControls_of_admissible_geometry E D R Q ready (P.comparisons R) range T Ev rooms H atoms μ
      floor cap (le_max_left _ _) geometryError (p + 1) ⟨[]⟩ (by simp) N ?_
    dsimp only
    intro S I selected points anchors _ready late data maps
    let cut (i : ι) := (points i).re - W.backstep
    have column (i : ι) : cut i < (points i).re := sub_lt_self _ W.backstep_positive
    have oldCut (i : ι) : (T.test i).workingAnchor - U.backstep ≤ cut i :=
      sub_le_sub (anchors i) refines.2.2.2.2.2.2.2.2.2.2.1
    have path (i : ι) : Nonempty (InitialChartSamplePath E (T.test i) (points i) (selected i).test (cut i)) :=
      selectedChartPath_at_cut E T i (rooms.1 i) realInside (selected i)
        (show 1 ≤ J.lowerOrder from le_max_right _ _) (points i) (data i).1 (cut i) (oldCut i) (column i)
        (fun a ha => by
          rw [(data i).1]
          exact (data i).2.2.2 a (ha.trans (le_max_right _ _)))
    let selectedPath (i : ι) := (path i).some
    have bg (i : ι) (l : Fin (m + 1)) (u : ℝ) (hu : cut i < u) :
        |(selectedPath i).path.referenceBackground u l| ≤ M ∧
          |deriv (fun v => (selectedPath i).path.referenceBackground v l) u| ≤ M := by
      have jets := background (selected i).test (selectedPath i).path (selected i).domain (maps i)
        (fun v _ => (selectedPath i).reference v)
      have past : (selectedPath i).path.start < u := by linarith only [(selectedPath i).start, hu]
      exact ⟨by simpa only [iteratedDeriv_zero] using jets l 0 u (by omega) past,
        by simpa only [iteratedDeriv_one] using jets l 1 u (by omega) past⟩
    choose estimates direct constant power errors ratio logs gaps using fun i =>
      estimatesAt i (selected i).test (points i) (cut i) (selectedPath i)
        ((le_max_left _ _).trans (late i)) (oldCut i) (selected i).domain (maps i)
    intro i
    obtain ⟨G, pathEq, startEq, errorEq, constantEq, polylogEq, orderEq⟩ :=
      bands points (fun i => (selected i).test) cut selectedPath estimates
        (fun i => (le_max_left _ _).trans ((le_max_right _ _).trans (late i))) column oldCut
        (fun i => (selected i).domain) maps direct constant power errors ratio
        (fun i l v hv => (le_max_right _ _).trans (logs i l v hv))
        (fun i l a v hv la => (le_max_right _ _).trans (gaps i l a v hv la)) bg i
    refine ⟨G, {
      anchor := by rw [pathEq]; exact (selectedPath i).anchor
      cut := startEq
      jet_order := outputOrder.trans orderEq.ge
      entire := by rw [pathEq]; exact (selectedPath i).entire
      reference := by rw [pathEq]; exact fun v _ => (selectedPath i).reference v
      error_eq := errorEq
      polylog_bound := polylogEq.le
      free_rules := by rw [pathEq]; exact (selectedPath i).free_rules
      free_reference := by rw [pathEq]; exact (selectedPath i).free_reference
      error_small := ?_
      rate_large := ?_
      log_order := ?_ }, orderEq.ge⟩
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

/-- The selected rooms, chart preimages and logarithms of the sample family. -/
theorem frameSampleRoomsAt_of_admissible_bands
    {a m n k : ℕ} {Kr : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
    {model : PrimitiveCertificate Kr} {C : RealFlagCoordinates F n b}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
    {V : Set (Space k)} (P : ChartFramePacket A word E V) : FrameSampleRoomsAt P := by
  intro admission copies R Q ready ι T Ev background cover rooms taylor atoms order μ
  obtain ⟨K, H, available, family⟩ := frameSampleRoomsAtWithInputControls_of_admissible_bands P
    admission copies R Q ready ι T Ev background cover rooms taylor atoms order μ
  refine ⟨K, H, available, ?_⟩
  intro points anchors jets numerical tested incident nonreal angular inside
  obtain ⟨B, selected, range, logs, _⟩ :=
    family points anchors jets numerical tested incident nonreal angular inside
  exact ⟨B, selected, range, logs⟩

#print axioms frameSampleRoomsAt_of_admissible_bands
#print axioms frameSampleRoomsAtWithInputControls_of_admissible_bands

end Hilbert16.FramePolynomial.ChartRoomAssembly
