import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledDirectAims
import Hilbert16.CleanRoom.Calculus.ScheduledDirectPhase
import Hilbert16.CleanRoom.Calculus.ScheduledItemContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedLater
import Hilbert16.CleanRoom.Calculus.TrackedReceding
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawLaterBands
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.RequestRooms.AngularRooms
/-! # The native state of a scheduled scalar

When the items permit continuation, read the phase at the next
admission, on the same receding path. The earlier intervals still
give the marked contours and the collar inclusions at held joins.
Source: `02-flags.tex:288–364,581–634`; `03-separation.tex:91–147,191–205,1211–1287`;
`04-calculus.tex:34–77,95–158,223–241,704–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply Hilbert16.CleanRoom.Series
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}

/-- A reached history stores the literal reading and its bounds at the selected answer. -/
structure DirectWindowState (near : Set (ComplexSpace n)) (P : ScheduledScalarData V.carrier C growth) where
  answer : P.Answer
  family : ControlledPacketTests F b (P.working answer) Unit
  evaluation : ∀ i, PacketEvaluation C (family.test i)
  bounds : DifferentiatedPacketBounds family evaluation
  held : TrackedMembers V near growth family evaluation

namespace DirectWindowState

variable {P : ScheduledScalarData V.carrier C growth}

def state (h : DirectWindowState near P) : PacketPathState C :=
  ⟨P.working h.answer, h.family, h.evaluation, h.bounds⟩

def ofCohort {a : P.Answer} {rate : ℝ} (Q : ScheduledWindowCohort P near a rate) (q : ℕ) :
    DirectWindowState near P :=
  ⟨a, _, _, Q.bounds.reindex (fun _ : Unit => q), (Q.tracked.member q).members⟩

theorem state_ofCohort {a : P.Answer} {rate : ℝ} (Q : ScheduledWindowCohort P near a rate) (q : ℕ) :
    (ofCohort Q q).state = Q.state q := rfl

variable {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}

set_option maxHeartbeats 3200000 in
/-- A later finite request first chooses the later answer. The test continues on its own path in the later rooms, and the
answer gives the estimates. The retained joins keep their angles and contours, with thinner collars. Every answer is
served: its orders lie below a bound and its angles below the ceiling of the service at that bound.
Source: `02-flags.tex:288–364,581–634`; `03-separation.tex:91–112,142–172,187–205,1107–1115,1211–1287`;
`04-calculus.tex:34–77,95–158,223–241`. -/
theorem continues (select : P.ItemContinuation) (S : RoomService V near) (anchors : PacketRegimeWitness C₀) (h : DirectWindowState near P)
    (served : ∀ a, S.Below (P.admission a)) (Q : PacketRequest m n k b) (later : LaterRequestExtension h.state.request Q)
    (items : HeldItemsCovered h.state.request Q) (entries : HeldEntryPrefixes h.state.request Q) :
    ∃ reached : DirectWindowState near P, PathContinuationBase h.state Q reached.state ∧
      (∀ sign j, j ∈ h.state.request.retainedJoins → j.val + 1 < m →
        ((reached.state.family.test ()).geometry.room sign j).collar ⊆
          ((h.state.family.test ()).geometry.room sign j).collar) ∧
      Q.collarWindowConstant ≤ reached.state.request.collarWindowConstant := by
  let R := P.working h.answer
  let Q' := withPhase Q (R.backstep + 1)
  obtain ⟨a, paid, extension, joins, _⟩ := select h.answer Q' (withPhase_later _ later)
    ⟨items.labels, items.uses, items.normalizations, items.transitions, items.earlierTransitions⟩ entries
  let W := P.admission a
  let readFit := refines_replyReference (P.working a) (P.reserve_nonnegative a)
  obtain ⟨bound, jetW, taylorW, belowW⟩ := served a
  have word : [] ∈ (P.working a).derivatives := paid.refines.2.2.1 (Finset.mem_insert_self _ _)
  have shorter : R.backstep < W.backstep :=
    (lt_add_one _).trans_le (((le_max_right _ _).trans paid.refines.2.2.2.2.2.2.2.2.2.2.1).trans
      (le_add_of_nonneg_right (P.reserve_nonnegative a)))
  obtain ⟨O, box, T⟩ := h.held.strips
  obtain ⟨p, low, high, power⟩ := h.held.power
  obtain ⟨late, explicit⟩ := h.held.explicit ()
  obtain ⟨wait, A, E, nonneg, TA, angularA, forward, starts⟩ :=
    T.exists_receding explicit h.held.angular fun i => (h.evaluation i).flag
  obtain ⟨u₀, values⟩ := T.values_return W.ordinary.larger_open (W.ordinary.closure_inside (subset_closure W.ordinary.contains_germ))
  obtain ⟨powerB, delay, B, seed, lowB, belowP, L, _⟩ := TA.later_with_phase S anchors forward angularA E
    (fun q => by rw [(starts q).1, (starts q).2.path]; exact h.held.lifts ()) low high
    (fun q => by rw [(starts q).2.sidePower, power ()]) (joins := R.retainedJoins) shorter
    (fun q j here => by
      rw [(starts q).2.epsilon]
      exact ((h.family.test ()).join_epsilon_guard j).trans (extension.2.1 j here))
    bound jetW taylorW belowW (P.horizontalPhase a word) (ControlFit.of_refines W.refines_refl) Subset.rfl
    (enter := u₀ - (h.family.test ()).geometry.commonStart)
    (fun q sign j z here after => by
      rw [(starts q).2.domains sign j] at here
      refine values sign j z here.1 ?_
      rw [(starts q).2.start] at after
      linarith [(q.cast_nonneg : (0 : ℝ) ≤ q)]) 0
  let T' := L.tracked
  have strip : ∃ U box, WindowTrackedPath V near B U box :=
    ⟨_, _, ⟨T'.whole, T'.references, T'.compact, T'.inside, T'.range,
      (T'.slow.slowAbout _).later T'.started, T'.ordinary, T'.started⟩, T'.explicit⟩
  obtain ⟨U, K, tracked⟩ := strip
  obtain ⟨Y, bounds, held, _⟩ := P.trackedReply a tracked L.angular L.taylor lowB (belowP.le.trans high)
    L.side_power (fun q => weakenFlag (seed q) readFit) (fun q => (L.tests.lifts q).trans (by
      change (E q).lift = V.mark (B.test q).path.freeLog
      rw [(starts q).1, L.path q, (starts q).2.path]
      exact h.held.lifts ()))
  let reached : DirectWindowState near P :=
    ⟨a, _, _, bounds.reindex (fun _ : Unit => 0), (held.member 0).members⟩
  have first := (starts 0).2
  have test : reached.family.test () = (B.test 0).weaken readFit := rfl
  have path : SamePacketPath (h.family.test ()) (reached.family.test ()) := by
    rw [test]
    change SamePacketPath (h.family.test ()) (B.test 0)
    have start : SamePacketPath (h.family.test ()) (A.test 0) := by
      unfold SamePacketPath
      rw [first.path, first.ordinary]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := start
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := L.tests.path 0
    exact ⟨a1.trans c1, a2.trans c2, a3.trans c3, a4.trans c4, a5.trans c5, a6.trans c6⟩
  refine ⟨reached, ⟨(withPhase_refines Q _).trans paid.refines, extension, joins, path, ?_, ?_, fun sign j here => ⟨?_, ?_⟩⟩,
    fun sign j here _ => ?_, paid.collar⟩
  · change (h.family.test ()).workingAnchor ≤ (reached.family.test ()).workingAnchor
    rw [test]
    refine le_trans ?_ (L.anchor 0)
    rw [first.anchor]
    exact le_add_of_nonneg_right (add_nonneg nonneg (Nat.cast_nonneg 0))
  · change (reached.evaluation ()).lift = (h.evaluation ()).lift
    rw [reached.held.lifts (), h.held.lifts (), test]
    change V.mark (B.test 0).path.freeLog = V.mark (h.family.test ()).path.freeLog
    rw [L.path 0, first.path]
  · change (reached.family.test ()).geometry.epsilon j = (h.family.test ()).geometry.epsilon j
    rw [test]
    change (B.test 0).geometry.epsilon j = (h.family.test ()).geometry.epsilon j
    rw [L.tests.angles 0 j here, first.epsilon]
  · intro u past _
    change ((reached.family.test ()).geometry.room sign j).start < u at past
    change ((reached.family.test ()).geometry.room sign j).good u = ((h.family.test ()).geometry.room sign j).good u
    rw [test] at past ⊢
    have laterCut : (B.test 0).geometry.commonStart ≤ ((B.test 0).weaken readFit).geometry.commonStart :=
      (B.test 0).commonStart_le_weakenCut readFit
    have after : (B.test 0).geometry.commonStart < u :=
      laterCut.trans_lt ((((B.test 0).weaken readFit).geometry.common_start sign j).symm.trans_lt past)
    change ((B.test 0).geometry.room sign j).good u = ((h.family.test ()).geometry.room sign j).good u
    rw [L.tests.contours 0 sign j here u after, (first.rooms sign j).2.1]
  · change ((reached.family.test ()).geometry.room sign j).collar ⊆ ((h.family.test ()).geometry.room sign j).collar
    rw [test]
    intro z hz
    have point : z ∈ ((B.test 0).geometry.room sign j).collar :=
      ⟨(B.test 0).weaken_domain_subset readFit hz.1, hz.2⟩
    have old := L.collars 0 sign j here point
    rw [first.collars sign j] at old
    exact old.1


#print axioms state_ofCohort
#print axioms continues

end DirectWindowState

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
