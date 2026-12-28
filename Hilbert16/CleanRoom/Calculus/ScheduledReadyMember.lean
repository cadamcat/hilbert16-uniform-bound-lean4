import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledReadySelection
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawFiniteNativeReady
import Hilbert16.CleanRoom.Tools.PreparedMemberContinuation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.RequestUnion
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The retained-angle preparation passes to a native member

The common demand pays the selected member's earlier reference and the
native input together. At each held join the former keeps the requested
angle and the latter halves it, so their union pays the half angle.
Source: `03-separation.tex:91–112,142–147,191–205`;
`04-calculus.tex:34–77,223–241,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {ctx : PacketData C} {D : PacketData Out}
  {S : RoomComplexPathSupply Out D} {paths : RoomComplexPathSupply C ctx}

private def admittingDemand (D : PacketData Out) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  let U := (D.plan R).working.familyAdmission (D.familyReserve R) (D.familyReserve_nonnegative R)
  { U with jetOrder := max U.jetOrder D.coherenceOrder }

private theorem admittingDemand_same {R R' : PacketRequest m n k b}
    (h : (D.plan R).working.SameBeforeCeiling (D.plan R').working) :
    (admittingDemand D R).SameBeforeCeiling (admittingDemand D R') :=
  ⟨h.labels, h.retainedJoins, h.domainUses, h.derivatives, h.transitions, h.normalizations,
    congrArg (fun x => max x D.coherenceOrder) h.jetOrder, h.taylorOrder,
    h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant, h.ordinary, h.ordinaryDomainRequirements⟩

private theorem admittingDemand_ready (native : PacketRequest m n k b → PacketRequest m n k b)
    (joins : ∀ R, (native R).retainedJoins = R.retainedJoins)
    (R Q : PacketRequest m n k b) (ready : paths.ready (native R) Q) :
    PreparedComplexReady D paths native R (appendFiniteDemand (admittingDemand D R) [Q]) := by
  let W := (D.plan R).working
  let U := W.familyAdmission (D.familyReserve R) (D.familyReserve_nonnegative R)
  let A := admittingDemand D R
  let P := appendFiniteDemand A [Q]
  have paid : PaysFiniteRequest U A :=
    ⟨⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h,
      subset_rfl, le_max_left _ _, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩,
      fun _ h => h, le_rfl, le_rfl⟩
  have fit : PaysFiniteRequest R U :=
    ⟨(D.plan R).refines.trans (W.refines_familyAdmission (D.familyReserve_nonnegative R)),
      (D.plan R).buffer_requests, (D.plan R).safe_interval, (D.plan R).collar_window⟩
  obtain ⟨left, members⟩ := appendFiniteDemand_pays A [Q]
  have right := members Q (List.mem_singleton_self Q)
  have old := (paths.ready_input_joins _ Q ready).trans (joins R)
  have first : A.retainedJoins = R.retainedJoins := D.availability.initial_joins R
  have kept : P.retainedJoins = R.retainedJoins := by
    refine (appendFiniteDemand_retainedJoins [Q] (fun W member => ?_)).trans first
    rw [List.mem_singleton.mp member, old, first]
  exact ⟨fit.trans (paid.trans left), kept, paid.trans left,
    (le_max_right U.jetOrder D.coherenceOrder).trans left.refines.exceptAngles.jet,
    paths.ready_enlarge _ Q P ready right.refines (kept.trans old.symm) right.buffers right.safe right.collar⟩

set_option maxHeartbeats 2500000 in
theorem scheduledHalfInputs_of_context (plans : ScheduledPlanClasses D) (parent : ScheduledHalfInputs paths)
    (native : PacketRequest m n k b → PacketRequest m n k b)
    (joins : ∀ R, (native R).retainedJoins = R.retainedJoins)
    (angles : ∀ R, (native R).maximumJoinEpsilon = (D.plan R).working.maximumJoinEpsilon)
    (classes : ∀ R Q, R.SameBeforeCeiling Q → (native R).SameBeforeCeiling (native Q))
    (ready : ∀ R Q, PreparedComplexReady D paths native R Q → S.ready R Q) :
    ScheduledHalfInputs S := by
  intro R
  obtain ⟨reserve, cap, pos, select⟩ := plans R
  obtain ⟨model, small, small0, prepare⟩ := parent (native R)
  refine ⟨appendFiniteDemand (admittingDemand D R) [model], fun j => min (cap j) (small j),
    fun j => lt_min (pos j) (small0 j), fun U same below => ?_⟩
  obtain ⟨shape, _, exactAngle⟩ := select U same
  have paid (j : Fin m) (hj : j ∈ U.retainedJoins) : (D.plan U).working.maximumJoinEpsilon j = U.maximumJoinEpsilon j :=
    exactAngle j hj ((below j hj).trans (min_le_left _ _))
  obtain ⟨Q, hQ, atModel, _, half⟩ := prepare (native U) (classes R U same) (fun j hj => by
    have old : j ∈ U.retainedJoins := joins U ▸ hj
    rw [angles, paid j old]
    exact (below j old).trans (min_le_right _ _))
  let ask := appendFiniteDemand (admittingDemand D U) [Q]
  have valid : PreparedComplexReady D paths native U ask := admittingDemand_ready native joins U Q hQ
  refine ⟨ask, ready U ask valid, appendFiniteDemand_sameBeforeCeiling (admittingDemand_same shape)
    (.cons atModel .nil), valid.1.refines, fun j held => ?_⟩
  change min (Q.maximumJoinEpsilon j) ((D.plan U).working.maximumJoinEpsilon j) = _
  rw [half j ((joins U).symm ▸ held), angles, paid j held, min_eq_left]
  linarith [U.maximumJoinEpsilon_positive j]

#print axioms scheduledHalfInputs_of_context

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
