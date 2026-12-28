import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawAdditionalSampleHistories
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawNativeLaterDemand
import Hilbert16.CleanRoom.Tools.JointLawWeakenedHistoryDemand
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomBounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.OneRateLayers.PathSupply.Continuation
/-! # Continued availability of an already paid weaker test -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {plan : ∀ R, PlannedPacketRequest C R}
  {V : PacketAvailability C plan}

/-- A weaker bounded state of an actual native history. Its visible
request keeps the same inventory of retained joins.
Sources: 03-separation.tex:91–112,142–147,191–205,1211–1287;
04-calculus.tex:34–77,95–158. -/
structure WeakenedPacketHistory (V : PacketAvailability C plan) where
  native : V.History
  visible : PacketRequest m n k b
  paid : PaysFiniteRequest visible (V.state native).request
  joins : (V.state native).request.retainedJoins = visible.retainedJoins

namespace WeakenedPacketHistory

variable (h : WeakenedPacketHistory V)

def state : PacketPathState C :=
  let old := V.state h.native
  ⟨h.visible, fullRoomWeakenFamily old.family h.paid.refines old.family.commonBound le_rfl,
    fullRoomWeakenEvaluation old.family h.paid.refines old.family.commonBound le_rfl old.evaluation,
    fullRoomWeakenBounds old.family h.paid.refines old.family.commonBound le_rfl old.evaluation old.bounds
      h.paid.safe h.paid.collar⟩

/-- Continue the actual native history, then expose its reached
inventory with the original visible ceilings at the held joins.
Sources: 03-separation.tex:106–112,142–147,191–205,1107–1115;
04-calculus.tex:34–77. -/
theorem continuation {R : PacketRequest m n k b} (later : LaterRequestExtension h.visible R)
    (kept : HeldDemandsKept h.visible R) :
    ∃ J : WeakenedPacketHistory V, PathContinuationBase h.state R J.state ∧
      (∀ sign j, j ∈ h.visible.retainedJoins → j.val + 1 < m →
        ∀ z ∈ ((J.state.family.test ()).geometry.room sign j).collar,
          ((h.state.family.test ()).geometry.room sign j).start < z.re →
          z ∈ ((h.state.family.test ()).geometry.room sign j).collar) ∧
      R.collarWindowConstant ≤ J.state.request.collarWindowConstant := by
  classical
  let old := V.state h.native
  let demand := nativeLaterDemand old.request R
  obtain ⟨extend, indices⟩ := nativeLaterDemand_extension h.paid.refines h.joins later
  have nativeHeld : HeldDemandsKept old.request demand := by
    refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro held
      change R.derivatives ∪ old.request.derivatives ⊆ old.request.derivatives
      have visibleJoin : h.visible.retainedJoins.Nonempty := h.joins ▸ held
      exact Finset.union_subset ((kept.words visibleJoin).trans h.paid.refines.2.2.1) Finset.Subset.rfl
    · intro j held x listed touches
      rcases Finset.mem_union.mp listed with added | native
      · exact h.paid.refines.1 (kept.items.labels j (h.joins ▸ held) x added touches)
      · exact native
    · intro j held u used touches
      rcases List.mem_append.mp used with added | native
      · exact h.paid.refines.2.2.2.1 u (kept.items.uses j (h.joins ▸ held) u added touches)
      · exact native
    · intro j held r listed
      rcases Finset.mem_union.mp listed with added | native
      · exact (kept.items.normalizations j (h.joins ▸ held) r added).imp
          (fun old => h.paid.refines.2.2.2.2.2.2.2.1 old) id
      · exact Or.inl native
    · intro j held t listed touches fresh
      have added := (List.mem_append.mp listed).resolve_right fresh
      exact h.paid.refines.1 (kept.items.transitions j (h.joins ▸ held) t added touches
        (fun old => fresh (h.paid.refines.2.2.2.2.2.2.1 t old)))
    · intro j held t listed earlier
      rcases List.mem_append.mp listed with added | native
      · exact h.paid.refines.2.2.2.2.2.2.1 t
          (kept.items.earlierTransitions j (h.joins ▸ held) t added earlier)
      · exact native
    · intro j held
      obtain ⟨labels, uses, transitions⟩ := kept.entries j (h.joins ▸ held)
      refine ⟨?_, ?_, ?_⟩
      · intro x listed fresh deeper
        exact h.paid.refines.1 (labels x ((Finset.mem_union.mp listed).resolve_right fresh)
          (fun old => fresh (h.paid.refines.1 old)) deeper)
      · intro u used fresh owned later
        exact (uses u ((List.mem_append.mp used).resolve_right fresh)
          (fun old => fresh (h.paid.refines.2.2.2.1 u old)) owned later).imp_right
            (fun old => h.paid.refines.1 old)
      · intro t listed fresh deeper
        exact h.paid.refines.1 (transitions t ((List.mem_append.mp listed).resolve_right fresh)
          (fun old => fresh (h.paid.refines.2.2.2.2.2.2.1 t old)) deeper)
  let next := V.next h.native demand extend nativeHeld
  let reached := V.state next
  let visible := weakenedHistoryDemand old.request h.visible R reached.request
  have asked := (nativeLaterDemand_pays old.request R).2
  obtain ⟨pays, after, requested⟩ := weakenedHistoryDemand_pays h.paid h.joins later
    (V.compatible h.native demand extend nativeHeld) (asked.refines.trans (V.requested h.native demand extend nativeHeld))
  let J : WeakenedPacketHistory V := ⟨next, visible, pays, rfl⟩
  have projected : J.state.request.retainedJoins = R.retainedJoins :=
    (V.extension_joins h.native demand extend nativeHeld).trans indices
  have path : SamePacketPath (h.state.family.test ()) (J.state.family.test ()) :=
    SamePacketPath.weaken h.paid.refines J.paid.refines (V.same_path h.native demand extend nativeHeld)
  have oldStart (sign : Bool) (j : Fin m) :
      ((old.family.test ()).geometry.room sign j).start ≤ ((h.state.family.test ()).geometry.room sign j).start := by
    rw [(old.family.test ()).geometry.common_start, (h.state.family.test ()).geometry.common_start]
    exact (old.family.test ()).commonStart_le_weakenCut h.paid.refines
  have newStart (sign : Bool) (j : Fin m) :
      ((reached.family.test ()).geometry.room sign j).start = ((J.state.family.test ()).geometry.room sign j).start := by
    have same := (reached.family.test ()).weaken_room_of_backstep J.paid.refines rfl sign j
    exact (congrArg BandRoom.start same).symm
  refine ⟨J, ⟨requested, after, projected, path, V.anchor h.native demand extend nativeHeld,
    V.lifts h.native demand extend nativeHeld, ?_⟩, ?_, asked.collar.trans (V.collar_window h.native demand extend nativeHeld)⟩
  · intro sign j held
    have joined := V.joins h.native demand extend nativeHeld sign j (h.joins.symm ▸ held)
    exact ⟨joined.1, fun u newLate oldLate =>
      joined.2 u ((newStart sign j).trans_lt newLate) ((oldStart sign j).trans_lt oldLate)⟩
  · intro sign j held adjacent z present late
    have narrow : z ∈ ((reached.family.test ()).geometry.room sign j).collar :=
      (reached.family.test ()).weaken_collar_subset J.paid.refines present
    have retained := V.join_collars h.native demand extend nativeHeld sign j (h.joins.symm ▸ held) adjacent z narrow
      ((oldStart sign j).trans_lt late)
    let T := old.family.test ()
    change z ∈ ((T.geometry.restrictStart (T.workingAnchor - h.visible.backstep)
      (T.commonStart_le_weakenCut h.paid.refines)).room sign j).collar
    rw [AngularGeometry.restrictStart_collar]
    exact ⟨retained, late⟩

theorem statesContinue :
    PacketAvailability.ContinuesStates (fun state => ∃ h : WeakenedPacketHistory V, h.state = state) := by
  intro state member R later words
  obtain ⟨h, rfl⟩ := member
  obtain ⟨J, base, collar, window⟩ := h.continuation later words
  exact ⟨J.state, ⟨J, rfl⟩, base, collar, window⟩

end WeakenedPacketHistory

#print axioms WeakenedPacketHistory.continuation
#print axioms WeakenedPacketHistory.statesContinue

end Hilbert16.CleanRoom.JointGrowth
