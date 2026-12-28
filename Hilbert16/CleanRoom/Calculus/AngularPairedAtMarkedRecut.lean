import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMarkedRayRecut
import Hilbert16.CleanRoom.Calculus.AngularReanchorFamily
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CertifiedValueAt
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.FixedCutLabelValues
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowFixedPairedLabels
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRootRead
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftReference
import Hilbert16.CleanRoom.Tools.JointLawWindowReferenceService
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.SuccessorFamilies
/-! # Paired negative label reads through recut marked seeds

The seed family is reanchored a fixed distance behind the chosen
columns and stays on the same marked input. Source:
03-separation.tex:91–112,1236–1297,1335–1427;
04-calculus.tex:42–77,504–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- Paired label estimates below a chosen ceiling for the request.
The marked seed supplies the cut of the response. -/
abbrev PreparedPairedLabelValuesBelowMarked (V : ServedChart C) (U : Set (ComplexSpace n))
    (jets : ℕ) (sideFloor cutLead : ℝ) (ceiling : Fin m → ℝ)
    (sign : Bool) (p : Fin m) (label : PacketLabel m) (angle weight power rate : ℝ) : Prop :=
  ∀ (W : PacketRequest m n k b), jets ≤ W.jetOrder → jets ≤ W.taylorOrder →
    sideFloor ≤ W.minimumSideWeight → (∀ j, W.maximumJoinEpsilon j ≤ ceiling j) → W.ordinary.larger ⊆ U →
  ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (marks : ι → Bool → Fin m → Tag)
    (controls : FamilyControls m), A.WithinWindowControls controls →
    (∀ i, (A.test i).geometry.sidePower ≤ V.power) →
    ∀ seed : ∀ i, PacketFlagEvaluation C (A.test i), (∀ i, (seed i).lift = marks i) →
    (∀ i, marks i = V.mark (A.test i).path.freeLog) →
  ∀ {W' : PacketRequest m n k b} (B : ControlledPacketTests F b W' ι) (E : ∀ i, PacketEvaluation C (B.test i)),
    (∀ i, (A.test i).SameInputs (B.test i)) → (∀ i, marks i = (E i).lift) →
    (∀ i, ((B.test i).geometry.room sign p).domain ⊆ ((A.test i).geometry.room sign p).domain) →
    (∀ i u, ((B.test i).geometry.room sign p).start < u → ((A.test i).geometry.room sign p).start < u →
      ((B.test i).geometry.room sign p).side u = ((A.test i).geometry.room sign p).side u) →
    ∀ H₀ : RateThreshold m, (∀ i, (B.test i).admittedRegion H₀ sign p .fringe ⊆
      (E i).domain sign label) →
      ∃ q : ℕ, LabelValueDecayInnerPastPowerFrom B E sign p label
        angle weight power rate ((q : ℝ) + 1) (leafThreshold H₀ q)
        (fun i => (A.test i).workingAnchor - W.backstep) cutLead

/-- The chosen service supplies the paired value estimate at a fixed
lead and on the given marked inputs. Source: 03-separation.tex:91–112,
1236–1287,1335–1427; 04-calculus.tex:42–77,504–532,795–817. -/
theorem exists_fixedPairedLabelValues_of_localSampler
    (V : ServedChart C) (D : PacketData C) {near : Set (ComplexSpace n)}
    (neighbourhood : RealNeighbourhood V.chart near) (regime : PacketRegimeWitness C)
    (R work : PacketRequest m n k b) (roomWithin : R.ordinary.larger ⊆ near)
    {depth : RayDepth V.chart} {serviceJets pointOrder : ℕ} {side oldLead Dfix : ℝ}
    (nonneg : 0 ≤ oldLead)
    (served : WindowServesRoomsAt V.chart V.mark V.order V.power near depth serviceJets R side oldLead)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (points : ∀ {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
        {carried : V.Carries A} {s : ℝ} {s0 : 0 < s}, WindowLiftReference depth A carried s0 →
      W.ordinary.larger ⊆ R.ordinary.smaller → side ≤ W.minimumSideWeight →
      (∀ j, 4 * W.maximumJoinEpsilon j ≤ R.maximumJoinEpsilon j) →
      pointOrder ≤ W.jetOrder → pointOrder ≤ W.taylorOrder → (∀ i, (A.test i).geometry.bufferPower ≤ 8) →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - W.backstep)) →
      ∀ marks : ι → Bool → Fin m → Tag, (∀ i, marks i = V.mark (A.test i).path.freeLog) →
      CofinalWindowSeedsWithControls D.pathSupply D.uniform_forward_anchors.rateConstant V near growth
        A marks work (s + Dfix) side (D.uniform_forward_anchors.certified work))
    (sign : Bool) (p : Fin m) (ell : Space m) (c : ℝ) (hp : p.val + 1 < m)
    (lead angle weight power rate : ℝ) (powerLower : 2 ≤ power)
    (ceiling : Fin m → ℝ)
    (ceilingFits : ∀ j, ceiling j ≤ R.maximumJoinEpsilon j / 4)
    (selected : ∀ S : ControlledHistoryFamily D work,
      D.uniform_forward_anchors.certified work S →
      WindowTrackedFamily V near growth S.family S.evaluation →
      S.Exact → ClockValuesAtMost S.family.threshold 0 →
      PreparedWindowSeedControls V near S.family side →
      Nonempty (WorkingLabelRead S p ell c hp lead angle weight power rate)) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (sideFloor cutLead : ℝ),
      IsOpen U ∧ complexify b ∈ U ∧ weight ≤ sideFloor ∧ 0 ≤ cutLead ∧
      PreparedPairedLabelValuesBelowMarked V U jets sideFloor cutLead ceiling sign p
        (PacketLabel.child p (prefixCoefficients ell p) c) angle weight power rate := by
  obtain ⟨depthOrder, s, s0, _, reference⟩ :=
    exists_windowLiftReference_atService neighbourhood regime R roomWithin (minimum := 0)
      nonneg served backgrounds
  let distance := max 0 (s + Dfix + 2 * max (work.backstep + lead) 0) + 1
  let cutLead := distance + 2
  have distance0 : 0 < distance := by
    dsimp only [distance]
    linarith [le_max_left 0 (s + Dfix + 2 * max (work.backstep + lead) 0)]
  refine ⟨R.ordinary.smaller, max depthOrder pointOrder, max side weight, cutLead,
    R.ordinary.smaller_open, R.ordinary.contains_germ, le_max_right _ _, by dsimp [cutLead]; linarith, ?_⟩
  intro W jet taylor weightPaid angles roomFit ι A marks controls admitted powerPaid seed picked marked W' B E same lifts domains sides H₀ covers
  have sidePaid : side ≤ W.minimumSideWeight := (le_max_left _ _).trans weightPaid
  obtain ⟨G, common, recuts⟩ := exists_markedRecutsBeforeColumns V V.background.symm V.logarithm.symm
    neighbourhood (roomFit.trans ((subset_closure.trans R.ordinary.closure_inside).trans roomWithin))
    regime seed (fun i => (picked i).trans (marked i)) controls admitted powerPaid distance distance0
  let Seed (S : ControlledHistoryFamily D work) : Prop :=
    D.uniform_forward_anchors.certified work S ∧ WindowTrackedFamily V near growth S.family S.evaluation ∧
      S.Exact ∧ ClockValuesAtMost S.family.threshold 0 ∧ PreparedWindowSeedControls V near S.family side
  refine labelValueDecayInnerPastPowerFrom_of_fixed_workingCut Seed B E H₀ sign p ell c hp
    (fun i => (A.test i).workingAnchor - W.backstep) cutLead lead angle weight power rate powerLower
    ?_ (fun S h => selected S h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) covers
  intro i z room height under past ready
  have roomSeed (q : ℕ) : z q ∈ ((A.test (i q)).geometry.room sign p).domain :=
    domains (i q) (room q)
  have sideSeed (q : ℕ) : signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign p).side (z q).re := by
    rw [← sides (i q) (z q).re (room q).1 (roomSeed q).1]
    exact under q
  have readySeed (H' : RateThreshold m) (levels : ∀ e ∈ H'.comparisons, RateGapExpression e.1) :
      ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re := by
    filter_upwards [ready H' levels] with q late
    have logs := (same (i q)).2.1
    refine ready_of_logs_rates_at (fun e he => (levels e he).clockFree)
      (fun l => congrFun (congrFun logs.symm l) (z q).re) (fun l => ?_) late
    unfold FreePath.rate
    rw [logs]
  have recutRoom (q : ℕ) : (A.test (i q)).geometry.commonStart + distance + 2 ≤ (z q).re := by
    rw [(A.test (i q)).geometry_backstep]
    have paid := past q
    dsimp only [cutLead] at paid
    linarith
  obtain ⟨N, later, carried, bounded⟩ := recuts i z recutRoom (readySeed G common)
  let A₁ := (A.reindex (fun q => i (q + N))).reanchor
    (fun q => (z (q + N)).re - distance + W.backstep) later
  obtain ⟨K₁, within₁⟩ := bounded
  have angular : A₁.InAngularRooms := ⟨K₁.angles, within₁.hard.side, within₁.hard.rooms⟩
  obtain ⟨ref⟩ := reference A₁ (V.carrier_carries.mp carried)
    ((le_max_left _ _).trans jet) ((le_max_left _ _).trans taylor) roomFit angular within₁.explicit within₁.floor
  obtain ⟨buffer, samples⟩ := points ref roomFit sidePaid
    (fun j => by linarith [(angles j).trans (ceilingFits j)])
    ((le_max_right _ _).trans jet) ((le_max_right _ _).trans taylor) within₁.buffers within₁.explicit
    (fun q => marks (i (q + N))) (fun q => marked (i (q + N)))
  have room₁ (q : ℕ) : z (q + N) ∈ ((A₁.test q).geometry.room sign p).domain := by
    change z (q + N) ∈ (((A.test (i (q + N))).reanchor
      ((z (q + N)).re - distance + W.backstep) (later q)).geometry.room sign p).domain
    rw [PacketTest.reanchor_domain]
    exact ⟨roomSeed (q + N), by dsimp; linarith⟩
  have cutoff (l : ℕ) : ∀ᶠ q in atTop,
      (A₁.test q).workingAnchor - W.backstep + (s + Dfix + 2 * max (work.backstep + lead) 0) ≤ (z (q + N)).re :=
    Eventually.of_forall fun q => by
      change (z (q + N)).re - distance + W.backstep - W.backstep +
        (s + Dfix + 2 * max (work.backstep + lead) 0) ≤ (z (q + N)).re
      dsimp only [distance]
      linarith [le_max_right 0 (s + Dfix + 2 * max (work.backstep + lead) 0)]
  have ready₁ (H : RateThreshold m) (rates : ∀ e ∈ H.comparisons, RateGapExpression e.1) :
      ∀ᶠ q in atTop, H.Ready (A₁.test q).path (z (q + N)).re :=
    (tendsto_add_atTop_nat N).eventually (readySeed H rates)
  obtain ⟨ψ, S, mono, exactS, clock, tracked, geometry, within, behind, read, certified⟩ :=
    samples (fun _ => work.backstep + lead) sign p id (fun q => z (q + N)) room₁
      (fun q => height (q + N)) (fun q => sideSeed (q + N)) cutoff ready₁
  refine ⟨fun q => ψ q + N, S, fun a b hab => Nat.add_lt_add_right (mono hab) N,
    ⟨certified, tracked, exactS, clockValuesAtMost_of_clockFree clock 0, geometry⟩, ⟨buffer, within⟩,
    fun q => by simpa only using (show (S.family.test q).workingAnchor + lead ≤ (z (ψ q + N)).re from by
      have atCut := behind q
      linarith), ?_⟩
  exact fun q => (read q).valueClauses.of_same_inputs (same (i (ψ q + N))) (lifts (i (ψ q + N)))

/-- The chosen service supplies the paired value estimate at a fixed
lead and on the given marked inputs. Source: 03-separation.tex:91–112,
1236–1287,1335–1427; 04-calculus.tex:42–77,504–532,795–817. -/
theorem _root_.Hilbert16.CleanRoom.Cleanup.PreparedWindowWordFrame.exists_fixedPairedLabelValues_atService_of_marks
    (P : PreparedWindowWordFrame C growth) (a : P.answers.Answer)
    (roomWithin : (P.answers.admission a).ordinary.larger ⊆ P.near)
    (orderTen : 10 ≤ (P.answers.admission a).taylorOrder)
    {depth : RayDepth P.chart.chart} {serviceJets : ℕ} {side oldLead : ℝ}
    (nonneg : 0 ≤ oldLead)
    (served : WindowServesRoomsAt P.chart.chart P.chart.mark P.chart.order P.chart.power P.near
      depth serviceJets (P.answers.admission a) side oldLead)
    (sign : Bool) (p : Fin m) (ell : Space m) (c : ℝ) (hp : p.val + 1 < m)
    (lead angle weight power rate : ℝ) (powerLower : 2 ≤ power)
    (ceiling : Fin m → ℝ)
    (ceilingFits : ∀ j, ceiling j ≤ (P.answers.admission a).maximumJoinEpsilon j / 4)
    (selected : ∀ S : ControlledHistoryFamily P.datum (P.answers.working a),
      P.datum.uniform_forward_anchors.certified (P.answers.working a) S →
      WindowTrackedFamily P.chart P.near growth S.family S.evaluation →
      S.Exact → ClockValuesAtMost S.family.threshold 0 →
      PreparedWindowSeedControls P.chart P.near S.family side →
      Nonempty (WorkingLabelRead S p ell c hp lead angle weight power rate)) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (sideFloor cutLead : ℝ),
      IsOpen U ∧ complexify b ∈ U ∧ weight ≤ sideFloor ∧ 0 ≤ cutLead ∧
      PreparedPairedLabelValuesBelowMarked P.chart U jets sideFloor cutLead ceiling sign p
        (PacketLabel.child p (prefixCoefficients ell p) c) angle weight power rate := by
  obtain ⟨pointOrder, Dfix, points⟩ :=
    cofinalWindowSeedsWithControls_of_preparedRealPool P.answers P.first P.paid P.joins P.service P.regime P.within P.below
      a served nonneg P.backgrounds roomWithin P.service.neighbourhood orderTen P.planEq P.supplyEq P.rateEq
  refine exists_fixedPairedLabelValues_of_localSampler P.chart P.datum P.service.neighbourhood P.regime
    (P.answers.admission a) (P.answers.working a) roomWithin nonneg served P.backgrounds
    (Dfix := Dfix) (pointOrder := pointOrder) ?_ sign p ell c hp lead angle weight power rate powerLower
    ceiling ceilingFits selected
  intro W ι A carried s s0 reference fit weight angles jet taylor buffer explicit marks lifts
  exact (points reference fit weight angles jet taylor buffer explicit marks lifts).withRecord
    (fun S tracked => (P.certify _ _).mpr ⟨a, rfl, tracked⟩)

#print axioms exists_fixedPairedLabelValues_of_localSampler
#print axioms PreparedWindowWordFrame.exists_fixedPairedLabelValues_atService_of_marks

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
