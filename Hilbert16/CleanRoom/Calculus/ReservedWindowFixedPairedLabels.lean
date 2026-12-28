import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CertifiedValueAt
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.FixedCutLabelValues
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRootRead
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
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
/-! # Fixed-cut label values on the prepared word frame -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- Paired label estimates below a chosen ceiling for the request.
The marked seed supplies the cut of the response. -/
abbrev PreparedPairedLabelValuesBelow (V : ServedChart C) (U : Set (ComplexSpace n))
    (jets : ℕ) (sideFloor cutLead : ℝ) (ceiling : Fin m → ℝ)
    (sign : Bool) (p : Fin m) (label : PacketLabel m) (angle weight power rate : ℝ) : Prop :=
  ∀ (W : PacketRequest m n k b), jets ≤ W.jetOrder → jets ≤ W.taylorOrder →
    sideFloor ≤ W.minimumSideWeight → (∀ j, W.maximumJoinEpsilon j ≤ ceiling j) → W.ordinary.larger ⊆ U →
  ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (marks : ι → Bool → Fin m → Tag)
    (controls : FamilyControls m), A.WithinWindowControls controls → V.carrier.Carries A →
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
theorem _root_.Hilbert16.CleanRoom.Cleanup.PreparedWindowWordFrame.exists_fixedPairedLabelValues_atService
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
      PreparedPairedLabelValuesBelow P.chart U jets sideFloor cutLead ceiling sign p
        (PacketLabel.child p (prefixCoefficients ell p) c) angle weight power rate := by
  let R := P.answers.admission a
  let work := P.answers.working a
  obtain ⟨depthOrder, s, s0, _, reference⟩ :=
    exists_windowLiftReference_atService P.service.neighbourhood P.regime R roomWithin (minimum := 0)
      nonneg served P.backgrounds
  obtain ⟨pointOrder, Dfix, points⟩ :=
    cofinalWindowSeedsWithControls_of_preparedRealPool P.answers P.first P.paid P.joins P.service P.regime P.within P.below
      a served nonneg P.backgrounds roomWithin P.service.neighbourhood orderTen
      P.planEq P.supplyEq P.rateEq
  let cutLead := max 0 (s + Dfix + 2 * max (work.backstep + lead) 0)
  refine ⟨R.ordinary.smaller, max depthOrder pointOrder, max side weight, cutLead,
    R.ordinary.smaller_open, R.ordinary.contains_germ, le_max_right _ _, le_max_left _ _, ?_⟩
  intro W jet taylor weightPaid angles roomFit ι A marks controls admitted carried marked W' B E same lifts domains sides H₀ covers
  have sidePaid : side ≤ W.minimumSideWeight := (le_max_left _ _).trans weightPaid
  have angular : A.InAngularRooms := ⟨controls.angles, admitted.hard.side, admitted.hard.rooms⟩
  obtain ⟨ref⟩ := reference A (P.chart.carrier_carries.mp carried)
    ((le_max_left _ _).trans jet) ((le_max_left _ _).trans taylor) roomFit angular admitted.explicit admitted.floor
  obtain ⟨buffer, samples⟩ := points ref roomFit sidePaid
    (fun j => by linarith [(angles j).trans (ceilingFits j)])
    ((le_max_right _ _).trans jet) ((le_max_right _ _).trans taylor) admitted.buffers admitted.explicit marks marked
  let Seed (S : ControlledHistoryFamily P.datum work) : Prop :=
    P.datum.uniform_forward_anchors.certified work S ∧
      WindowTrackedFamily P.chart P.near growth S.family S.evaluation ∧
      S.Exact ∧ ClockValuesAtMost S.family.threshold 0 ∧ PreparedWindowSeedControls P.chart P.near S.family side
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
  have cutoff (l : ℕ) : ∀ᶠ q in atTop,
      (A.test (i q)).workingAnchor - W.backstep + (s + Dfix + 2 * max (work.backstep + lead) 0) ≤ (z q).re :=
    Eventually.of_forall fun q => by
      have head : s + Dfix + 2 * max (work.backstep + lead) 0 ≤ cutLead := le_max_right _ _
      linarith only [head, past q]
  obtain ⟨ψ, S, mono, exactS, clock, tracked, geometry, within, behind, read, _⟩ :=
    samples (fun _ => work.backstep + lead) sign p i z roomSeed height sideSeed cutoff readySeed
  have certified : P.datum.uniform_forward_anchors.certified work S :=
    (P.certify _ _).mpr ⟨a, rfl, tracked⟩
  exact ⟨ψ, S, mono, ⟨certified, tracked, exactS, clockValuesAtMost_of_clockFree clock 0, geometry⟩,
    ⟨buffer, within⟩, fun q => by linarith only [behind q],
    fun q => (read q).valueClauses.of_same_inputs (same (i (ψ q))) (lifts (i (ψ q)))⟩

/-- The prepared first answer serves its selected donor at the fixed lead.
Its real trial service chooses the exterior cut distance and ordinary
room before the paired tests. The label is measured at their unchanged
inputs and lifts. Source: `03-separation.tex:91–112,1236–1287,1335–1427`;
`04-calculus.tex:42–77,417–429,504–532,795–817`. -/
theorem _root_.Hilbert16.CleanRoom.Cleanup.PreparedWindowWordFrame.exists_fixedPairedLabelValues_atAnswer
    (P : PreparedWindowWordFrame C growth) (a : P.answers.Answer)
    (roomWithin : (P.answers.admission a).ordinary.larger ⊆ P.near)
    (orderTen : 10 ≤ (P.answers.admission a).taylorOrder)
    (sign : Bool) (p : Fin m) (ell : Space m) (c : ℝ) (hp : p.val + 1 < m)
    (lead weight : ℝ → ℝ) (angle power rate : ℝ) (powerLower : 2 ≤ power)
    (ceiling : Fin m → ℝ)
    (ceilingFits : ∀ j, ceiling j ≤ (P.answers.admission a).maximumJoinEpsilon j / 4)
    (selected : ∀ serviceSide (S : ControlledHistoryFamily P.datum (P.answers.working a)),
      P.datum.uniform_forward_anchors.certified (P.answers.working a) S →
      WindowTrackedFamily P.chart P.near growth S.family S.evaluation →
      S.Exact → ClockValuesAtMost S.family.threshold 0 →
      PreparedWindowSeedControls P.chart P.near S.family serviceSide →
      Nonempty (WorkingLabelRead S p ell c hp (lead serviceSide) angle (weight serviceSide) power rate)) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (serviceSide sideFloor cutLead : ℝ),
      IsOpen U ∧ complexify b ∈ U ∧ weight serviceSide ≤ sideFloor ∧ 0 ≤ cutLead ∧
      PreparedPairedLabelValuesBelow P.chart U jets sideFloor cutLead ceiling sign p
        (PacketLabel.child p (prefixCoefficients ell p) c) angle (weight serviceSide) power rate := by
  obtain ⟨T, jet, taylor, capped⟩ := P.below a
  obtain ⟨_, _, oldLead, nonneg, atClass⟩ := P.window T (P.answers.admission a) jet taylor capped
  obtain ⟨side, served⟩ := atClass (P.answers.admission a) (PacketRequest.SameBeforeCeiling.refl _) (fun _ => le_rfl)
  obtain ⟨U, jets, sideFloor, cutLead, opened, centre, sideLe, lead0, read⟩ :=
    P.exists_fixedPairedLabelValues_atService a roomWithin orderTen nonneg served sign p ell c hp
      (lead side) angle (weight side) power rate powerLower ceiling ceilingFits (selected side)
  exact ⟨U, jets, side, sideFloor, cutLead, opened, centre, sideLe, lead0, read⟩

/-- The selected first answer is admitted in the frame and supplies a
fitted strip at its working request. -/
theorem _root_.Hilbert16.CleanRoom.Cleanup.PreparedWindowWordFrame.exists_fixedPairedLabelValues_withControls
    (P : PreparedWindowWordFrame C growth) (Q : PacketRequest m n k b)
    (sign : Bool) (p : Fin m) (ell : Space m) (c : ℝ) (hp : p.val + 1 < m)
    (lead weight : ℝ → ℝ) (angle power rate : ℝ) (powerLower : 2 ≤ power)
    (ceiling : Fin m → ℝ)
    (ceilingFits : ∀ j, ceiling j ≤ (P.answers.admission (P.first Q)).maximumJoinEpsilon j / 4)
    (selected : ∀ serviceSide (S : ControlledHistoryFamily P.datum (P.answers.working (P.first Q))),
      P.datum.uniform_forward_anchors.certified (P.answers.working (P.first Q)) S →
      WindowTrackedFamily P.chart P.near growth S.family S.evaluation →
      S.Exact → ClockValuesAtMost S.family.threshold 0 →
      PreparedWindowSeedControls P.chart P.near S.family serviceSide →
      Nonempty (WorkingLabelRead S p ell c hp (lead serviceSide) angle (weight serviceSide) power rate)) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (serviceSide sideFloor cutLead : ℝ),
      IsOpen U ∧ complexify b ∈ U ∧ weight serviceSide ≤ sideFloor ∧ 0 ≤ cutLead ∧
      PreparedPairedLabelValuesBelow P.chart U jets sideFloor cutLead ceiling sign p
        (PacketLabel.child p (prefixCoefficients ell p) c) angle (weight serviceSide) power rate :=
  P.exists_fixedPairedLabelValues_atAnswer (P.first Q) (P.within Q) (P.orderTen Q) sign p ell c hp
    lead weight angle power rate powerLower ceiling ceilingFits selected

/-- A donor independent of the trial geometry gives the prescribed
fixed label estimate. -/
theorem _root_.Hilbert16.CleanRoom.Cleanup.PreparedWindowWordFrame.exists_fixedPairedLabelValues_below
    (P : PreparedWindowWordFrame C growth) (Q : PacketRequest m n k b)
    (sign : Bool) (p : Fin m) (ell : Space m) (c : ℝ) (hp : p.val + 1 < m)
    (lead angle weight power rate : ℝ) (powerLower : 2 ≤ power)
    (ceiling : Fin m → ℝ)
    (ceilingFits : ∀ j, ceiling j ≤ (P.answers.admission (P.first Q)).maximumJoinEpsilon j / 4)
    (selected : ∀ S : ControlledHistoryFamily P.datum (P.answers.working (P.first Q)),
      P.datum.uniform_forward_anchors.certified (P.answers.working (P.first Q)) S →
      WindowTrackedFamily P.chart P.near growth S.family S.evaluation →
      S.Exact → ClockValuesAtMost S.family.threshold 0 →
      Nonempty (WorkingLabelRead S p ell c hp lead angle weight power rate)) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (sideFloor cutLead : ℝ),
      IsOpen U ∧ complexify b ∈ U ∧ weight ≤ sideFloor ∧ 0 ≤ cutLead ∧
      PreparedPairedLabelValuesBelow P.chart U jets sideFloor cutLead ceiling sign p
        (PacketLabel.child p (prefixCoefficients ell p) c) angle weight power rate := by
  obtain ⟨U, J, _, sideFloor, cutLead, opened, centre, side, past, reads⟩ :=
    P.exists_fixedPairedLabelValues_withControls Q sign p ell c hp (fun _ => lead) (fun _ => weight) angle power rate
      powerLower ceiling ceilingFits (fun _ S certified tracked exactS clock _ => selected S certified tracked exactS clock)
  exact ⟨U, J, sideFloor, cutLead, opened, centre, side, past, reads⟩

/-- At its native admission the frame supplies a positive ceiling. -/
theorem _root_.Hilbert16.CleanRoom.Cleanup.PreparedWindowWordFrame.exists_fixedPairedLabelValues
    (P : PreparedWindowWordFrame C growth) (Q : PacketRequest m n k b)
    (sign : Bool) (p : Fin m) (ell : Space m) (c : ℝ) (hp : p.val + 1 < m)
    (lead angle weight power rate : ℝ) (powerLower : 2 ≤ power)
    (selected : ∀ S : ControlledHistoryFamily P.datum (P.answers.working (P.first Q)),
      P.datum.uniform_forward_anchors.certified (P.answers.working (P.first Q)) S →
      WindowTrackedFamily P.chart P.near growth S.family S.evaluation →
      S.Exact → ClockValuesAtMost S.family.threshold 0 →
      Nonempty (WorkingLabelRead S p ell c hp lead angle weight power rate)) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (sideFloor cutLead : ℝ) (ceiling : Fin m → ℝ),
      IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceiling j) ∧ weight ≤ sideFloor ∧ 0 ≤ cutLead ∧
      PreparedPairedLabelValuesBelow P.chart U jets sideFloor cutLead ceiling sign p
        (PacketLabel.child p (prefixCoefficients ell p) c) angle weight power rate := by
  let ceiling (j : Fin m) := (P.answers.admission (P.first Q)).maximumJoinEpsilon j / 4
  obtain ⟨U, jets, sideFloor, cutLead, opened, centre, side, past, reads⟩ :=
    P.exists_fixedPairedLabelValues_below Q sign p ell c hp lead angle weight power rate powerLower
      ceiling (fun _ => le_rfl) selected
  exact ⟨U, jets, sideFloor, cutLead, ceiling, opened, centre,
    fun j => div_pos ((P.answers.admission (P.first Q)).maximumJoinEpsilon_positive j) four_pos,
    side, past, reads⟩

#print axioms PreparedWindowWordFrame.exists_fixedPairedLabelValues_atAnswer
#print axioms PreparedWindowWordFrame.exists_fixedPairedLabelValues_atService
#print axioms PreparedWindowWordFrame.exists_fixedPairedLabelValues_withControls
#print axioms PreparedWindowWordFrame.exists_fixedPairedLabelValues_below
#print axioms PreparedWindowWordFrame.exists_fixedPairedLabelValues

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
