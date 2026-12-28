import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.InterpolationTests
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.InitialAdmissibleChartBandPacketTest
import Hilbert16.ChartRoomContinuation.InitialAdmissibleChartGeometry
import Hilbert16.ChartRoomContinuation.InitialFamilyIncidentAdmissible
import Hilbert16.ChartRoomContinuation.InitialOrdinaryAffineFields
import Hilbert16.ChartRoomContinuation.InitialOrdinarySelection
import Hilbert16.ChartRoomContinuation.InitialPastHalfOriginalSide
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputRooms
import Hilbert16.TerminalAtlas.InitialChartCore
/-! # The incident rooms of selected chart packet tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.LocalElimination
  Hilbert16.InversePackets.DatumEstimates

/-- The retained path data, orders and forward bounds of a chart geometry
at a selected column. Source: `02-flags.tex:288–364` and `04-calculus.tex:46–77,751–817`. -/
structure InitialAdmissibleChartGeometry.Controls
    {m n k N : ℕ} {F : FlagSignature (m + 1) k} {b : Space n}
    {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    {R : PacketRequest (m + 1) n k b} {T : PacketTest F n b R} {z : ℂ}
    {ordinary : OrdinaryTest n b N} {cap : ℝ} (G : InitialAdmissibleChartGeometry E T z ordinary cap)
    (backstep : ℝ) (order polylog : ℕ) (error : VanishingModulus) : Prop where
  anchor : G.path.anchor = T.path.anchor
  cut : G.geometry.commonStart = z.re - backstep
  jet_order : order ≤ G.geometry.jetOrder
  entire : G.path.domain = Set.univ
  reference : ∀ u, G.path.start < u → ∀ j,
    (G.path.referenceBackground u j : ℂ) = E.background (ordinary.value u) j
  error_eq : G.geometry.error = error
  polylog_bound : G.geometry.polylogPower ≤ polylog
  free_rules : FollowsFreeRules G.path
  free_reference : ∀ l u, T.workingAnchor - R.backstep ≤ u →
    G.path.referenceLog (F.freeNode l) u = T.path.referenceLog (F.freeNode l) u ∧
    G.path.rate (F.freeNode l) u = T.path.rate (F.freeNode l) u
  error_small : ∀ u, G.geometry.commonStart < u → G.geometry.error.value u ≤ 1 / 100
  rate_large : ∀ j u, G.geometry.commonStart < u → 4 < G.path.rate j u
  log_order : ∀ j l, j < l → G.path.referenceLog l z.re ≤ G.path.referenceLog j z.re

/-- Choose the interpolation scheme and sample threshold before the points.
Given the prepared band geometry for the selected interpolants, the
resulting packet tests retain all incident rooms and the identifying data.
Source `03-separation.tex:91–112,142–147` and `04-calculus.tex:695–817`. -/
theorem initialChartTrial_admissible_incident_packet_tests
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R₀ : PacketRequest (m + 1) n k b} {ι : Type}
    (A : ControlledPacketTests F b R₀ ι) (rooms : FixedChartRooms E A.test)
    (H : OrdinaryTaylorControl A R₀.taylorOrder) (R : PacketRequest (m + 1) n k b)
    (refines : ((initialChartRetainedData C (Nat.succ_pos m) E).plan R).working.Refines R₀)
    (lower : ℕ) (order : lower + 10 ≤ R₀.taylorOrder) (μ : VanishingModulus)
    (geometryFloor : ℝ) (geometryError : VanishingModulus) (polylog : ℕ)
    (half : ∀ i j, (A.test i).geometry.epsilon j ≤ 1 / 2) {cap : ℝ} (capLarge : 32 ≤ cap) :
    let D := initialChartRetainedData C (Nat.succ_pos m) E
    let W := (D.plan R).working
    let Q := sourceAuxiliaryTrialRequest H W.ordinary lower W.jetOrder (by omega)
    ∃ (S : OrdinaryInterpolationScheme Q) (ω : VanishingModulus) (threshold : RateThreshold (m + 1))
      (compactRange : Set (ComplexSpace n)),
      IsCompact compactRange ∧ compactRange ⊆ E.domain ∧ compactRange ⊆ W.ordinary.larger ∧
      (∀ e ∈ threshold.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ points : ι → ℂ,
        (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
        (∀ i j a, 0 < a → a ≤ R₀.taylorOrder →
          ‖realJet a (fun u => ((A.test i).ordinary.real_reference u j : ℂ)) (points i).re‖ ≤ μ.value (points i).re) →
        (∀ i, threshold.Ready (A.test i).path (points i).re) →
        (∀ i, (points i).im ≠ 0) →
        (∀ i, ∃ sign j, points i ∈ ((A.test i).geometry.room sign j).domain) →
        (∀ i, (fun j => ((A.test i).ordinary.real_reference (points i).re j : ℂ)) ∈ W.ordinary.smaller) →
        ∃ (I : OrdinaryInterpolationFamilyInput S ι) (selected : ∀ i,
            LowerJetInterpolant Q (I.datum i) S.scale (I.bumpScale i) S.constant),
          I.small = ω ∧ (∀ i, geometryFloor ≤ (points i).re - W.backstep) ∧
          (∀ i, (I.datum i).anchor = (points i).re ∧ (I.datum i).height = (points i).im ∧
            (I.datum i).target = (A.test i).ordinary.value (points i) ∧
            ∀ a, a ≤ lower → (I.datum i).jet a = (A.test i).ordinary.sourceJet a (points i).re) ∧
          (∀ i, Set.MapsTo (selected i).test.value (interpolationStrip 1) compactRange) ∧
          (∀ (G : ∀ i, InitialAdmissibleChartGeometry E (A.test i) (points i) (selected i).test cap)
            (controls : ∀ i, (G i).Controls W.backstep (W.jetOrder + W.taylorOrder) polylog geometryError),
            ∃ (anchor : ∀ i, (G i).path.anchor ≤ (points i).re)
              (start : ∀ i, (selected i).test.start ≤ (points i).re - W.backstep)
              (inside : ∀ i, Set.MapsTo (selected i).test.value (selected i).test.domain W.ordinary.larger),
              let next (i : ι) := initialAdmissibleChartBandPacketTest (G i).geometry (G i).determination
                (G i).geometryWeight (G i).angle refines (anchor i)
                (controls i).cut (controls i).jet_order (start i) (inside i)
              FixedChartRooms E next ∧ ChartJoinAngles A.test next ∧
              (∀ i j, (next i).geometry.epsilon j ≤ 1 / 2) ∧
              (∀ i sign j, points i ∈ ((A.test i).geometry.room sign j).domain →
                points i ∈ ((next i).geometry.room sign j).domain) ∧
              (∀ i, Nonempty (InterpolatedMember E (next i))) ∧
              (∀ i, TestsJetEquivalent lower (A.test i) (next i) (points i)) ∧
              (∀ i, (next i).input (points i) = (A.test i).input (points i)) ∧
              (∀ i, (next i).ordinary = (selected i).test) ∧
              (∀ i, (∀ j : Fin n, (∀ z, (A.test i).ordinary.value z j = 0) →
                (∀ z, (next i).ordinary.value z j = 0) ∧ (∀ u, (next i).ordinary.real_reference u j = 0)) ∧
                ∀ (p : ℕ) (M : Fin p → Fin n → ℝ),
                  (∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) →
                  (∀ z, OrdinaryConstraint b M ((next i).ordinary.value z)) ∧
                  ∀ u, OrdinaryConstraint b M (fun j => ((next i).ordinary.real_reference u j : ℂ))) ∧
              ∀ i, (next i).workingAnchor = (points i).re ∧ (next i).geometry.constant ≤ cap ∧
                (next i).geometry.error = geometryError ∧ (next i).geometry.polylogPower ≤ polylog ∧
                (next i).geometry.bufferPower ≤ 6) := by
  let D := initialChartRetainedData C (Nat.succ_pos m) E
  let W := (D.plan R).working
  let Q := sourceAuxiliaryTrialRequest H W.ordinary lower W.jetOrder (by omega)
  obtain ⟨S, ω, threshold, range, compact, chart, larger, shapes, select⟩ :=
    initialChartTrial_incident_admissible_power E A rooms H R lower W.jetOrder order μ
      (geometryFloor + W.backstep) half capLarge
  refine ⟨S, ω, threshold, range, compact, chart, larger, shapes, ?_⟩
  intro points anchors jets ready nonreal inRooms realRoom
  obtain ⟨I, selected, small, late, datum, _, _, rows, maps, retained⟩ :=
    select points anchors jets ready nonreal inRooms realRoom
  refine ⟨I, selected, small, fun i => (le_sub_iff_add_le).mpr (late i), datum, maps, ?_⟩
  intro G controls
  have anchor (i : ι) : (G i).path.anchor ≤ (points i).re := by
    rw [(controls i).anchor]
    exact (A.test i).working_anchor_after_tuning.trans (anchors i)
  have ordinaryStart (i : ι) : (selected i).test.start ≤ (points i).re - W.backstep := by
    rw [(selected i).start, (datum i).1]
    exact sub_le_sub_left refines.2.2.2.2.2.2.2.2.2.2.1 _
  have box (i : ι) : Set.MapsTo (selected i).test.value (selected i).test.domain W.ordinary.larger := by
    rw [(selected i).domain]
    exact fun _ h => larger (maps i h)
  let next (i : ι) : PacketTest F n b W :=
    initialAdmissibleChartBandPacketTest (G i).geometry (G i).determination (G i).geometryWeight (G i).angle
      refines (anchor i) (controls i).cut (controls i).jet_order (ordinaryStart i) (box i)
  have nextRooms (i : ι) : ChartTestRooms E (next i) :=
    initialAdmissibleChartBandPacketTest_chart_rooms (G i).geometry (G i).determination
      (G i).geometryWeight (G i).angle refines (anchor i) (controls i).cut (controls i).jet_order
      (ordinaryStart i) (box i) (G i).buffer_admissible
      (fun sign j u hu => ⟨((G i).upperShape sign j u hu).1.le, ((G i).upperShape sign j u hu).2.le⟩)
      (fun sign u hu => ((G i).rootLower sign u hu).ge)
  obtain ⟨w, epsilon, fixed⟩ := rooms.2
  have fixedNext : FixedChartRooms E next :=
    ⟨nextRooms, w, epsilon, fun i => ⟨(G i).geometryWeight.trans (fixed i).1,
      fun j => ((G i).angle j).symm.trans ((fixed i).2 j)⟩⟩
  have point (i : ι) : interpolationPoint (I.datum i) = points i := by
    rw [interpolationPoint, (datum i).1, (datum i).2.1]
    apply Complex.ext <;> simp
  have value (i : ι) : (selected i).test.value (points i) = (A.test i).ordinary.value (points i) :=
    ((congrArg (selected i).test.value (point i)).symm.trans (selected i).target).trans (datum i).2.2.1
  refine ⟨anchor, ordinaryStart, box, fixedNext, fun i j _ => ((G i).angle j).symm,
    fun i j => ((G i).angle j).symm.trans_le (half i j),
    fun i => retained i (G i), ?_, ?_, ?_, fun _ => rfl, ?_, ?_⟩
  · intro i
    exact ⟨{
      request := Q
      scheme := S
      sample := I.datum i
      bump := I.bumpScale i
      bump_positive := I.bump_positive i
      bump_le := I.bump_le i
      formula := selected i
      strip_width := rfl
      entire := (controls i).entire
      value := rfl
      reference := (controls i).reference
      range := range
      compact := compact
      chart := chart
      maps := maps i
      determination := (G i).determination }⟩
  · intro i
    refine ⟨(G i).freeLog.symm, (value i).symm, ?_⟩
    intro a ha j
    change realJet a (fun u => ((A.test i).ordinary.real_reference u j : ℂ)) (points i).re =
      realJet a (fun u => ((selected i).test.real_reference u j : ℂ)) (points i).re
    calc
      _ = ((A.test i).ordinary.sourceJet a (points i).re j : ℂ) :=
        ((A.test i).ordinary.sourceJet_complex a (points i).re j).symm
      _ = ((I.datum i).jet a j : ℂ) := by rw [(datum i).2.2.2 a ha]
      _ = realJet a (fun u => ((selected i).test.real_reference u j : ℂ)) (I.datum i).anchor :=
        ((selected i).lower_jets a ha j).symm
      _ = _ := by rw [(datum i).1]
  · intro i
    change Fin.append ((selected i).test.value (points i))
        (fun j => Complex.exp ((G i).path.freeLog (points i) j)) = (A.test i).input (points i)
    simp only [value i, (G i).freeLog, PacketTest.input]
  · intro i
    have realDomain (u : ℝ) : (u : ℂ) ∈ (selected i).test.domain := by
      rw [(selected i).domain]
      change |(u : ℂ).im| < 1
      simp
    exact initialSelectedOrdinary_affine_and_zero A i (selected i).test realDomain (rows i)
  · exact fun i => ⟨rfl, (G i).capBound, (controls i).error_eq, (controls i).polylog_bound,
      (G i).buffer_six⟩

#print axioms initialChartTrial_admissible_incident_packet_tests

end Hilbert16.FramePolynomial.ChartRoomAssembly
