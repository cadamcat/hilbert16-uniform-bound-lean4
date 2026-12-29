import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.CleanRoom.Calculus.CarriedOnInputs
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.CleanRoom.Tools.JointLawAdmittedMarkedHistories
import Hilbert16.CleanRoom.Tools.PreparedNativeSampleAdmission
import Hilbert16.CleanRoom.Tools.PreparedNativeSampleReading
import Hilbert16.CleanRoom.Calculus.ReplyKeepsJoins
import Hilbert16.CleanRoom.Tools.JointLawEvaluationAtSample
import Hilbert16.CleanRoom.Tools.JointLawRealAxisTests
/-! # The prepared complex continuation of selected member data -/

set_option maxHeartbeats 4000000
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem admits_of_same_tests (D : PacketData C) (R : PacketRequest m n k b) {ι : Type}
    {A B : ControlledPacketTests F b (D.plan R).working ι} (admitted : D.Admits R A)
    (same : A.test = B.test) : D.Admits R B := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ControlledPacketTests.InAngularRooms at *
    rw [← same]
    exact admitted.1
  · have carried := admitted.2.1
    refine ⟨fun i => congrFun same i ▸ carried.tuned i,
      fun i => congrFun same i ▸ carried.side_power i,
      fun i => congrFun same i ▸ carried.references i, ?_⟩
    have taylor := carried.taylor
    unfold OrdinaryTaylorControl at taylor ⊢
    rwa [same] at taylor
  · obtain ⟨nonnegative, ⟨earlier⟩⟩ := admitted.2.2
    exact ⟨nonnegative, ⟨⟨earlier.reference, earlier.admitted,
      fun i => (congrFun same i).symm.trans (earlier.reads i)⟩⟩⟩

/-- A room service can retain the earlier admission on the actual working tests. -/
def SupplyRooms.ofAdmissions (D : PacketData C)
    (room : ∀ R ι (A : ControlledPacketTests F b (D.plan R).working ι), D.Admits R A → D.familyRooms R ι A) :
    SupplyRooms C D where
  holds R ι tests := ∃ A : ControlledPacketTests F b (D.plan R).working ι, A.test = tests ∧ D.Admits R A
  family_of R ι A := fun ⟨_, same, earlier⟩ => room R ι A (admits_of_same_tests D R earlier same)
  selected_angular _ _ A earlier _ := ⟨A, rfl, earlier⟩

end Hilbert16.InversePackets.DatumEstimates
namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial
open scoped Topology
open private polynomialStateOnContext_of_heq from Hilbert16.CleanRoom.Tools.JointLawPolynomialLinkedAnchors
open private state_read from Hilbert16.CleanRoom.Tools.JointLawCarriedStates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}
  {data : PacketData C}

namespace PreparedAnsweredSetup

variable {Ctx : PacketData C} {P : PreparedScalarAnswers Ctx.carrier Out growth} (S : PreparedAnsweredSetup Ctx P)

variable (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases)
  {order : ℕ} (level : order = Ctx.coherenceOrder) (coherence : PacketCoherence Out order S.plan)

end PreparedAnsweredSetup
end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.ExponentialMonomial
open Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {data : PacketData C}
  {R Q : PacketRequest m n k b} {ι : Type}

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {Ctx : PacketData C}
  (data : PacketData Out) (V : RoomComplexPathSupply C Ctx)
  (nativeOutput : PacketRequest m n k b → PacketRequest m n k b)

/-- Readiness remembers both the output admission and the finite native
input selected before the family. -/
def PreparedComplexReady (R Q : PacketRequest m n k b) : Prop :=
  PaysFiniteRequest R Q ∧ Q.retainedJoins = R.retainedJoins ∧
  PaysFiniteRequest ((data.plan R).working.familyAdmission (data.familyReserve R) (data.familyReserve_nonnegative R)) Q ∧
  data.coherenceOrder ≤ Q.jetOrder ∧ V.ready (nativeOutput R) Q

/-- Choose a ready input before any family. The selected output admission,
identifying order, and earlier native request are paid together. -/
theorem preparedComplexReady_exists (joins : ∀ R, (nativeOutput R).retainedJoins = R.retainedJoins)
    (R : PacketRequest m n k b) : ∃ Q, PreparedComplexReady data V nativeOutput R Q := by
  let P := data.plan R
  let admitted := P.working.familyAdmission (data.familyReserve R) (data.familyReserve_nonnegative R)
  let base : PacketRequest m n k b := { admitted with jetOrder := max admitted.jetOrder data.coherenceOrder }
  have admitsFit : admitted.Refines base :=
    ⟨Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
      fun _ h => h, Set.Subset.rfl, le_max_left _ _, le_rfl, le_rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h⟩
  have fit : P.working.Refines admitted := P.working.refines_familyAdmission (data.familyReserve_nonnegative R)
  obtain ⟨q, ready⟩ := V.ready_exists (nativeOutput R)
  have qJoins := (V.ready_input_joins _ q ready).trans (joins R)
  have baseJoins : base.retainedJoins = R.retainedJoins := data.availability.initial_joins R
  let Q := appendFiniteDemand base [q]
  obtain ⟨basePays, members⟩ := appendFiniteDemand_pays base [q]
  have nativePays := members q (List.mem_singleton_self q)
  have kept : Q.retainedJoins = R.retainedJoins := by
    refine (appendFiniteDemand_retainedJoins [q] (fun W member => ?_)).trans baseJoins
    rw [List.mem_singleton.mp member, qJoins, baseJoins]
  have native := V.ready_enlarge (nativeOutput R) q Q ready nativePays.refines (kept.trans qJoins.symm)
    nativePays.buffers nativePays.safe nativePays.collar
  refine ⟨Q, ?_, kept, ?_, ?_, native⟩
  · exact (show PaysFiniteRequest R base from
      ⟨P.refines.trans (fit.trans admitsFit), P.buffer_requests, P.safe_interval, P.collar_window⟩).trans basePays
  · exact (show PaysFiniteRequest admitted base from ⟨admitsFit, fun _ h => h, le_rfl, le_rfl⟩).trans basePays
  · exact (le_max_right admitted.jetOrder data.coherenceOrder).trans basePays.refines.2.2.2.2.2.2.2.2.1

/-- Enlarging the ready input keeps every paid field and the actual native request. -/
theorem preparedComplexReady_enlarge {R Q L : PacketRequest m n k b}
    (ready : PreparedComplexReady data V nativeOutput R Q) (pays : PaysFiniteRequest Q L)
    (joins : L.retainedJoins = Q.retainedJoins) : PreparedComplexReady data V nativeOutput R L :=
  ⟨ready.1.trans pays, joins.trans ready.2.1, ready.2.2.1.trans pays,
    ready.2.2.2.1.trans pays.refines.2.2.2.2.2.2.2.2.1,
    V.ready_enlarge (nativeOutput R) Q L ready.2.2.2.2 pays.refines joins pays.buffers pays.safe pays.collar⟩

/-- The selected request pays the output's working controls and its reserve. -/
theorem preparedComplexReady_spec {R Q : PacketRequest m n k b}
    (ready : PreparedComplexReady data V nativeOutput R Q) :
    R.Refines (data.plan Q).working ∧ (data.plan Q).working.retainedJoins = R.retainedJoins ∧
    (∀ p, p ∈ R.angularBufferPowers → p ∈ (data.plan Q).working.angularBufferPowers) ∧
    (data.plan Q).working.safeIntervalLength ≤ R.safeIntervalLength ∧
    R.collarWindowConstant ≤ (data.plan Q).working.collarWindowConstant ∧
    data.coherenceOrder ≤ (data.plan Q).working.jetOrder ∧ PlannedOutputControls data R Q ∧
    ((data.plan R).working.familyAdmission (data.familyReserve R) (data.familyReserve_nonnegative R)).Refines
      (data.plan Q).working := by
  obtain ⟨paid, joins, admission, order, _⟩ := ready
  let P := data.plan Q
  have backstep := admission.refines.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨paid.refines.trans P.refines, (data.availability.initial_joins Q).trans joins,
    fun p hp => P.buffer_requests p (paid.buffers p hp), P.safe_interval.trans paid.safe,
    paid.collar.trans P.collar_window, order.trans P.refines.2.2.2.2.2.2.2.2.1, ?_,
    admission.refines.trans P.refines⟩
  exact ⟨admission.refines.2.2.2.2.1, admission.refines.2.2.2.2.2.1, admission.buffers,
    admission.safe, admission.collar, admission.refines.2.2.2.2.2.2.2.2.1,
    admission.refines.2.2.2.2.2.2.2.2.2.1, (le_add_of_nonneg_right (data.familyReserve_nonnegative R)).trans backstep⟩

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth} (S : PreparedAnsweredSetup Ctx P)
  (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases)
  {order : ℕ} (coherence : PacketCoherence Out order S.plan) (V : RoomComplexPathSupply C Ctx)

variable {V}

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth} (S : PreparedAnsweredSetup Ctx P)
  (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases)
  {order : ℕ} (coherence : PacketCoherence Out order S.plan) (V : RoomComplexPathSupply C Ctx)

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {Ctx : PacketData C} {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 16000000 in
/-- The fixed room of the plan may be narrowed while admitting the same
earlier family and retaining the literal response. -/
theorem reservedLiteralReply_inOrdinaryRoom (P₀ : PlannedPacketRequest Out R)
    (O : OrdinaryRoom n b) (small : O.smaller ⊆ P₀.working.ordinary.smaller)
    (large : O.larger ⊆ P₀.working.ordinary.larger)
    (extra : ℝ) (positive : 0 ≤ extra)
    (shape : ∀ S T, S.SameGrowthShape T → growth S = growth T)
    (reply : ∀ (ι : Type)
      (B : ControlledPacketTests F b (replyReferenceRequest P₀.working extra positive) ι),
      B.InAngularRooms → Ctx.carrier.Carries B →
      let A := B.weaken (refines_replyReference P₀.working positive) rfl
      ∀ seed : ∀ i, PacketFlagEvaluation Out (A.test i),
        ∃ V : FlagPacketResponse A seed, V.family = A ∧ PlannedCuts P₀ V ∧ V.KeepsJoins ∧
          (∀ L, L.Refines P₀.working → PacketLabelGrowth V.family V.evaluation L (growth L)) ∧
          ∃ H, CommonFar A H ∧ ResponseAtTargets V H ∧ ResponseSourceLosses V) :
    let plan := planInOrdinaryRoom P₀ O small large
    ∀ (ι : Type) (B : ControlledPacketTests F b (replyReferenceRequest plan.working extra positive) ι),
      B.InAngularRooms → Ctx.carrier.Carries B →
      let A := B.weaken (refines_replyReference plan.working positive) rfl
      ∀ seed : ∀ i, PacketFlagEvaluation Out (A.test i),
        ∃ V : FlagPacketResponse A seed, V.family = A ∧ PlannedCuts plan V ∧ V.KeepsJoins ∧
          (∀ L, L.Refines plan.working → PacketLabelGrowth V.family V.evaluation L (growth L)) ∧
          ∃ H, CommonFar A H ∧ ResponseAtTargets V H ∧ ResponseSourceLosses V := by
  dsimp only
  intro ι B angular carried seed
  let plan := planInOrdinaryRoom P₀ O small large
  let A := B.weaken (refines_replyReference plan.working positive) rfl
  let range := PacketFamilyOrdinaryRange.of_box_subset B P₀.working.ordinary large
  let wide : ControlledPacketTests F b (replyReferenceRequest P₀.working extra positive) ι :=
    packetFamilyOnOrdinaryRoom B P₀.working.ordinary range
  let readWide := wide.weaken (refines_replyReference P₀.working positive) rfl
  let flags (i : ι) : PacketFlagEvaluation Out (readWide.test i) := { seed i with }
  have held : Ctx.carrier.Carries wide := ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  obtain ⟨answer, family, cuts, keeps, grows, H, far, targets, losses⟩ := reply ι wide angular held flags
  let fitRange : PacketFamilyOrdinaryRange readWide O := familyOwnRoomRange A
  let transported : FlagPacketResponse A seed := responseOnOrdinaryRoomWithJoins fitRange P₀.working.retainedJoins
    (fun _ h => h) answer
  have literal : transported.family = A := by
    change packetFamilyOnOrdinaryRoomWithJoins answer.family O P₀.working.retainedJoins (fitRange.on_response answer) = A
    have rebox (B' : ControlledPacketTests F b P₀.working ι) (same : B' = readWide)
        (room : PacketFamilyOrdinaryRange B' O) :
        packetFamilyOnOrdinaryRoomWithJoins B' O P₀.working.retainedJoins room = A := by
      subst B'
      rfl
    exact rebox _ family _
  refine ⟨transported, literal, cuts, ⟨fun i j => keeps.1 i j, fun i sign j u hf hA => keeps.2 i sign j u hf hA⟩, ?_, H, far,
    responseOnOrdinaryRoomWithJoins_forward fitRange P₀.working.retainedJoins (fun _ h => h) answer targets losses⟩
  intro L held
  let original := L.withRoom P₀.working.ordinary
  have supported : original.Refines P₀.working := held.onOrdinaryRoom P₀.working.ordinary
  have same : original.SameGrowthShape L := ⟨rfl, rfl, rfl, rfl⟩
  have measured := PacketLabelGrowth.of_sameShape same.symm ((shape original L same) ▸ grows original supported)
  exact labelGrowthOnOrdinaryRoomWithJoins (fitRange.on_response answer) P₀.working.retainedJoins measured

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- A longer earlier cut pays any shorter reserve at the same working request. -/
theorem replyReferenceRequest_mono (W : PacketRequest m n k b) {small large : ℝ}
    (nonnegative : 0 ≤ small) (enough : small ≤ large) :
    (replyReferenceRequest W small nonnegative).Refines (replyReferenceRequest W large (nonnegative.trans enough)) :=
  ⟨Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
    fun _ h => h, Set.Subset.rfl, le_rfl, le_rfl,
    by change W.backstep + small ≤ W.backstep + large; linarith,
    Set.Subset.rfl, Set.Subset.rfl, fun _ h => h⟩

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Ctx : PacketData C}

variable (S : PreparedListAnswers V L G)
  (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (carrier : Ctx.carrier = V.carrier)
  (carried : CarriedHistories Ctx Ctx.availability) (select : ∀ R, CommonPreparedAnswer S R)

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth} (S : PreparedAnsweredSetup Ctx P)

/-- A native sample offer reads the same retained marks after identifying
its literal test family. -/
def _root_.Hilbert16.CleanRoom.JointGrowth.NativeSampleAtAnchor.onFamily
    {V : RoomComplexPathSupply C Ctx} {q W : PacketRequest m n k b} {ι : Type}
    {A B : ControlledPacketTests F b W ι} {flags : ∀ i, PacketFlagEvaluation C (A.test i)}
    (offer : NativeSampleAtAnchor V q A flags) (same : A = B)
    (flags' : ∀ i, PacketFlagEvaluation C (B.test i))
    (marks : ∀ i sign j, (flags' i).lift sign j = (flags i).lift sign j) : NativeSampleAtAnchor V q B flags' := by
  cases same
  exact offer.onSameMarks (fun i => funext fun sign => funext fun j => marks i sign j)

variable (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases)
  {order : ℕ} (coherence : PacketCoherence Out order S.plan) {V : RoomComplexPathSupply C Ctx}

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.RateFamilyPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth} (S : PreparedAnsweredSetup Ctx P)
  (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases)
  {order : ℕ} (coherence : PacketCoherence Out order S.plan) {V : RoomComplexPathSupply C Ctx}

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth
open Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Ctx : PacketData C}

variable (S : PreparedListAnswers V L G)
  (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (carrier : Ctx.carrier = V.carrier)
  (carried : CarriedHistories Ctx Ctx.availability)

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
