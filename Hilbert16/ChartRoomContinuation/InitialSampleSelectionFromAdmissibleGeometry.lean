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
import Hilbert16.ChartRoomContinuation.InitialAdmissibleChartBandPacketTest
import Hilbert16.ChartRoomContinuation.InitialAdmissibleChartGeometry
import Hilbert16.ChartRoomContinuation.InitialAdmissibleIncidentPacketTests
import Hilbert16.ChartRoomContinuation.InitialOrdinarySelection
import Hilbert16.ChartRoomContinuation.InitialSelectedControlledFamily
import Hilbert16.ChartRoomContinuation.InitialSelectedSampleEvaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputReady
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputRooms
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
/-! # Initial sample selection from controlled chart geometries -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.TerminalAtlas
  Hilbert16.InversePackets.DatumEstimates
open scoped Topology

set_option maxHeartbeats 1300000 in
/-- Prepared geometries on the actual selected interpolants give the initial
sample family. All ordinary and geometry bounds and the numerical threshold
are fixed before the samples. The same tests and evaluations carry the
incident rooms and the retained atom germs.
Source: `03-separation.tex:91–112,142–147` and `04-calculus.tex:46–77,223–241,663–817`. -/
theorem initialSampleSelection_of_admissible_geometry
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    (R Q : PacketRequest (m + 1) n k b)
    (ready : initialChartRetainedInputReady (initialChartRetainedData C (Nat.succ_pos m) E) R Q)
    {ι : Type}
    (A : ControlledPacketTests F b ((initialChartRetainedData C (Nat.succ_pos m) E).plan Q).working ι)
    (Ev : ∀ i, PacketEvaluation
      (initialChartCore C (Nat.succ_pos m) E C.freeDomain C.free_open Set.Subset.rfl) (A.test i))
    (rooms : FixedChartRooms E A.test)
    (H : OrdinaryTaylorControl A ((initialChartRetainedData C (Nat.succ_pos m) E).plan Q).working.taylorOrder)
    (atoms : List (PacketAtom (initialChartCore C (Nat.succ_pos m) E C.freeDomain C.free_open Set.Subset.rfl)))
    (μ : VanishingModulus)
    (floor cap : ℝ) (capLarge : 32 ≤ cap) (error : VanishingModulus) (polylog : ℕ)
    (geometryThreshold : RateThreshold (m + 1))
    (thresholdKinds : ∀ e ∈ geometryThreshold.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (supply :
      let D := initialChartRetainedData C (Nat.succ_pos m) E
      let W := (D.plan R).working
      let J := sourceAuxiliaryTrialRequest H W.ordinary (max D.coherenceOrder 1) W.jetOrder
        ((Nat.add_le_add (le_refl _) (by decide : 6 ≤ 10)).trans
          (initialChartRetainedInputReady_two_height_order D ready))
      ∀ (S : OrdinaryInterpolationScheme J) (I : OrdinaryInterpolationFamilyInput S ι)
        (selected : ∀ i, LowerJetInterpolant J (I.datum i) S.scale (I.bumpScale i) S.constant)
        (points : ι → ℂ),
        (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
        (∀ i, geometryThreshold.Ready (A.test i).path (points i).re) →
        (∀ i, floor ≤ (points i).re - W.backstep) →
        (∀ i, (I.datum i).anchor = (points i).re ∧ (I.datum i).height = (points i).im ∧
          (I.datum i).target = (A.test i).ordinary.value (points i) ∧
          ∀ a, a ≤ max D.coherenceOrder 1 →
            (I.datum i).jet a = (A.test i).ordinary.sourceJet a (points i).re) →
        ∀ i, ∃ G : InitialAdmissibleChartGeometry E (A.test i) (points i) (selected i).test cap,
          G.Controls W.backstep (W.jetOrder + W.taylorOrder) polylog error) :
    let D := initialChartRetainedData C (Nat.succ_pos m) E
    SampleSelection (D := D) (Q := Q) (R := R) A Ev atoms μ fun K points =>
      ∃ (B : ControlledPacketTests F b (D.plan R).working ι)
        (Fv : ∀ i, PacketEvaluation
          (initialChartCore C (Nat.succ_pos m) E C.freeDomain C.free_open Set.Subset.rfl) (B.test i)),
        SelectedRooms (D := D) (Q := Q) (R := R) E A B points K ∧
        SampleAtoms (D := D) (Q := Q) (R := R) Ev Fv atoms points ∧
        ∀ i, (Fv i).lift = fun _ j => flagBandLift (B.test i).path j := by
  let D := initialChartRetainedData C (Nat.succ_pos m) E
  let W := (D.plan R).working
  let lower := max D.coherenceOrder 1
  have order := initialChartRetainedInputReady_two_height_order D ready
  let J := sourceAuxiliaryTrialRequest H W.ordinary lower W.jetOrder
    ((Nat.add_le_add (le_refl _) (by decide : 6 ≤ 10)).trans order)
  have refines := initialChartRetainedInputReady_working D ready
  have half (i : ι) (j : Fin (m + 1)) : (A.test i).geometry.epsilon j ≤ 1 / 2 :=
    ((A.test i).join_epsilon_guard j).trans
      (((D.plan Q).refines.2.2.2.2.2.1 j).trans (ready.2.2.1 j))
  obtain ⟨S, ω, selectThreshold, range, compact, inside, _, selectKinds, select⟩ :=
    initialChartTrial_admissible_incident_packet_tests E A rooms H R refines lower order μ floor error polylog half capLarge
  obtain ⟨K, complete⟩ :=
    initialSelectedControlledFamily_exists E A (R := W) S ω (show W.jetOrder ≤ J.derivativeOrder from le_rfl)
      (show J.width = 1 from rfl) compact inside cap error polylog 6
  let threshold : RateThreshold (m + 1) := ⟨selectThreshold.comparisons ++ geometryThreshold.comparisons⟩
  have kinds (e : RateExpression (m + 1) × ℝ) (he : e ∈ threshold.comparisons) :
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    rcases List.mem_append.mp he with left | right
    · exact selectKinds e left
    · exact thresholdKinds e right
  refine ⟨K, threshold, kinds, ?_⟩
  intro points anchors jets numerical _ oldAtoms nonreal oldRooms realRoom
  have selectReady (i : ι) : selectThreshold.Ready (A.test i).path (points i).re :=
    fun e he => numerical i e (List.mem_append_left _ he)
  have geomReady (i : ι) : geometryThreshold.Ready (A.test i).path (points i).re :=
    fun e he => numerical i e (List.mem_append_right _ he)
  obtain ⟨I, selected, small, late, datum, maps, packet⟩ :=
    select points anchors jets selectReady nonreal oldRooms realRoom
  choose G controls using supply S I selected points anchors geomReady late datum
  obtain ⟨anchor, start, box, fixed, angles, half', bands, interpolated, jetEq, input, _, constraints, _⟩ :=
    packet G controls
  let next (i : ι) : PacketTest F n b W :=
    initialAdmissibleChartBandPacketTest (G i).geometry (G i).determination
      (G i).geometryWeight (G i).angle refines (anchor i) (controls i).cut (controls i).jet_order (start i) (box i)
  have chartRooms (i : ι) : ChartTestRooms E (next i) := fixed.1 i
  have matching (i : ι) :
      (next i).ordinary.value = (selected i).test.value ∧
        (next i).ordinary.real_reference = (selected i).test.real_reference ∧
        (next i).ordinary.domain = (selected i).test.domain ∧ (next i).ordinary.halfWidth = J.width :=
    ⟨rfl, rfl, rfl, (selected i).width⟩
  have cuts (i : ι) : (A.test i).workingAnchor - (D.plan Q).working.backstep ≤
      (next i).workingAnchor - W.backstep :=
    sub_le_sub (anchors i) refines.2.2.2.2.2.2.2.2.2.2.1
  have shape (i : ι) : (next i).geometry.constant ≤ cap ∧ (next i).geometry.error = error ∧
      (next i).geometry.polylogPower ≤ polylog ∧ (next i).geometry.bufferPower ≤ 6 :=
    ⟨(G i).capBound, (controls i).error_eq, (controls i).polylog_bound, (G i).buffer_six⟩
  obtain ⟨B, tests, bound, smallJets, geomError, polylogBound, bufferBound, atAnchor⟩ :=
    complete I small selected next matching chartRooms maps (fun i => (controls i).reference)
      (fun i => (controls i).free_rules) (fun i => (controls i).anchor) (fun i => (controls i).free_reference)
      cuts shape (fun i => (controls i).error_small) (fun i => (controls i).rate_large)
      (fun i => (controls i).log_order)
  have chart : W.ordinary.larger ⊆ E.domain :=
    initialChartFittedPlan_chart C E (Nat.succ_pos m) C.free_open Set.Subset.rfl R
  let Core := initialChartCore C (Nat.succ_pos m) E C.freeDomain C.free_open Set.Subset.rfl
  have evaluation (i : ι) : ∃ evaluation : PacketEvaluation Core (B.test i),
      evaluation.lift = (fun _ j => flagBandLift (B.test i).path j) ∧
      ∀ a : PacketAtom Core, (points i) ∈ a.domain (Ev i) →
        (points i) ∈ a.domain evaluation ∧
        ∀ (r : RepresentativeAt a.function ((a.evaluation (Ev i)).lift) ((A.test i).input (points i)))
          (s : RepresentativeAt a.function ((a.evaluation evaluation).lift) ((B.test i).input (points i))),
          a.function.value r.representative =ᶠ[𝓝 ((A.test i).input (points i))]
            a.function.value s.representative := by
    rw [congrFun tests i]
    exact initialSelectedSample_evaluation E (Nat.succ_pos m) (next i) chart (chartRooms i)
      (controls i).free_rules (G i).determination (controls i).error_small (controls i).rate_large
      (oldRooms i) (bands i) (input i).symm (congrFun (G i).freeLog.symm (points i)) (Ev i)
  choose Fv lifts accepted using evaluation
  have covers : B.Covers (D.plan R).comparisons := by
    change ∀ e ∈ ([] : List (RateExpression (m + 1))), _
    simp
  have selectedRooms : SelectedRooms (D := D) (Q := Q) (R := R) E A B points K := {
    covers := covers
    rooms := by simpa only [tests] using fixed
    angles := by simpa only [tests] using angles
    half := fun i j => by rw [congrFun tests i]; exact half' i j
    bands := fun i sign j h => by rw [congrFun tests i]; exact bands i sign j h
    interpolated := by simpa only [tests] using interpolated
    freeLog := fun i => by rw [congrFun tests i]; exact (G i).freeLog
    jets := fun i => by
      rw [congrFun tests i]
      obtain ⟨freeEq, valueEq, lowerJets⟩ := jetEq i
      exact ⟨freeEq, valueEq, fun a ha => lowerJets a (ha.trans (le_max_left _ _))⟩
    input := by simpa only [tests] using input
    anchor := fun i => by rw [congrFun tests i]; exact le_rfl
    ready := fun i => by
      have column : (B.test i).workingAnchor = (points i).re := by
        rw [congrFun tests i]; exact rfl
      rw [← column]
      exact atAnchor i
    common_bound := bound.le
    small_jets := fun L u => by rw [smallJets]
    geometry_error := fun u => by rw [geomError]
    polylog_bound := fun i => by rw [← polylogBound]; exact B.polylog_bound i
    buffer_bound := fun i => by rw [← bufferBound]; exact B.buffer_bound i
    zero := fun i => by rw [congrFun tests i]; exact (constraints i).1
    affine := fun i => by rw [congrFun tests i]; exact (constraints i).2 }
  exact ⟨B, Fv, selectedRooms,
    ⟨fun i a ha => (accepted i a (oldAtoms i a ha)).1,
      fun i a ha => (accepted i a (oldAtoms i a ha)).2⟩, lifts⟩

#print axioms initialSampleSelection_of_admissible_geometry

end Hilbert16.FramePolynomial.ChartRoomAssembly
