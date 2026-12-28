import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.SourceResponses
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargeReply
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargedList
import Hilbert16.CleanRoom.Calculus.AngularPreparedListPrecision
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.RequestRooms.AngularRooms
/-! # Cutoff sources of the chosen scalar reply

The original source decomposition of a finite list has only cutoff
mechanisms. Its scalar restriction carries this property on the same
reply as its numerical and forward estimates. Source:
`03-separation.tex:174–205`; `04-calculus.tex:95–127,407–429`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.RateFamilyPreparation Hilbert16.CleanRoom.RateFamily
open private originalIndex from Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {ι : Type}
  {V : ServedChart C} {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}

/-- The scalar's original cutoff terms and its fixed rates belong to one answer. -/
def ScalarReplyWithCutoffs {W : PacketRequest m n k b}
    (A : ControlledPacketTests F b W ι) (cuts : WorkingCuts Out W)
    (seed : ∀ i, PacketFlagEvaluation Out (A.test i))
    (growth : PacketRequest m n k b → ℝ) (source join : ℝ) : Prop :=
  ∃ O : FlagPacketResponse A seed,
    (source ≤ O.bounds.sourcePrecision ∧ join ≤ O.bounds.joinPrecision) ∧
    (∀ q : PacketSourceIndex O.bounds.toUniformPacketBounds, q.term.mechanism.joinIndex = none) ∧
    O.family = A ∧
    PlannedCuts (cuts.plan (R := W) ⟨W.refines_refl, fun _ h => h, le_rfl, le_rfl⟩) O ∧
    (∀ Q, Q.Refines W → PacketLabelGrowth O.family O.evaluation Q (growth Q)) ∧
    ∃ far, CommonFar A far ∧ ResponseAtTargets O far ∧ ResponseSourceLosses O

/-- Select the scalar of the actual list with its original cutoff terms. -/
theorem ListReplyWithPrecision.memberWithCutoffs {W : ListRequest m n k v b} {A : ControlledPacketTests F b W.controls ι}
    {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))} {sourceLow joinLow : Fin v → ℝ}
    (reply : ListReplyWithPrecision W A L cuts seed G Good sourceLow joinLow) (e : Fin v) :
    ScalarReplyWithCutoffs (W := W.member e) (A.withItems (W.items e)) (cuts e) (seed e) (G e)
      (sourceLow e) (joinLow e) := by
  obtain ⟨J, precision, lift, cutoff, chosen, background, grows, far, common, ready, _⟩ := reply
  let source := sourceResponseOfBounds (J.bounds e)
  let O : FlagPacketResponse (A.withItems (W.items e)) (seed e) :=
    { source with
      cutoff_overlap := cutoff e
      lifts := fun i sign j => congrFun (congrFun (lift e i) sign) j }
  refine ⟨O, precision e, J.cutoff_sources e, rfl, ⟨chosen e, background e⟩, grows e, far, common, fun i z target => ⟨fun after sign j => ?_, ?_⟩,
    J.own_losses e⟩
  · exact lt_of_eq_of_lt ((((A.withItems (W.items e)).test i).geometry.common_start sign j).trans
      ((A.withItems (W.items e)).test i).geometry_backstep) after
  · exact J.bounds_ready e i z.re (ready i z target)


variable {W : PacketRequest m n k b} {O : OrdinaryRoom n b}
  {growth : PacketRequest m n k b → ℝ}

theorem ScalarReplyWithCutoffs.onOrdinaryRoom {A : ControlledPacketTests F b W ι} {cuts : WorkingCuts Out W}
    {seed : ∀ i, PacketFlagEvaluation Out (A.test i)} (shape : ∀ P Q, P.SameGrowthShape Q → growth P = growth Q)
    (range : PacketFamilyOrdinaryRange A O) {source join : ℝ}
    (reply : ScalarReplyWithCutoffs A cuts seed growth source join) :
    ScalarReplyWithCutoffs (W := W.withRoom O) (packetFamilyOnOrdinaryRoom A O range) (cuts.onRoom O)
      (fun i => flagOnOrdinaryRoom A O range i (seed i)) growth source join := by
  obtain ⟨answer, precision, cutoffs, family, planned, grows, far, common, targets, losses⟩ := reply
  have receipts := responseOnOrdinaryRoom_forward range answer targets losses
  have onCutoffs : ∀ q : PacketSourceIndex (responseOnOrdinaryRoom range answer).bounds.toUniformPacketBounds,
      q.term.mechanism.joinIndex = none := by
    intro q
    exact cutoffs (originalIndex (range.on_response answer) W.retainedJoins W
      (fun i => (answer.family.test i).join_epsilon_guard) q)
  refine ⟨responseOnOrdinaryRoom range answer, precision, onCutoffs, ?_, planned, fun Q held => ?_, far, common, receipts.1, receipts.2⟩
  · have moved (B : ControlledPacketTests F b W ι) (eq : B = A) (r : PacketFamilyOrdinaryRange B O) :
        packetFamilyOnOrdinaryRoom B O r = packetFamilyOnOrdinaryRoom A O range := by
      subst eq
      rfl
    exact moved _ family _
  · have supported : (Q.withRoom W.ordinary).Refines W := held.onOrdinaryRoom W.ordinary
    have same : (Q.withRoom W.ordinary).SameGrowthShape Q := ⟨rfl, rfl, rfl, rfl⟩
    exact labelGrowthOnOrdinaryRoom (range.on_response answer)
      (PacketLabelGrowth.of_sameShape same.symm ((shape _ Q same) ▸ grows _ supported))

/-- Each controlled family of this answer sees the chosen cutoff decomposition. -/
def PreparedScalarAnswers.PreciseAtWithCutoffs {carrier : FamilyCarrier C}
    (P : PreparedScalarAnswers carrier Out growth) (a : P.Answer)
    (ε : Fin m → ℝ) (source join : ℝ) : Prop :=
  ∀ (ι : Type) (B : ControlledPacketTests F b (P.admission a) ι),
    B.InAngularRooms → carrier.Carries B → (∀ i, (B.test i).geometry.epsilon = ε) →
  ∀ seed : ∀ i, PacketFlagEvaluation Out ((P.reading a B).test i),
    ScalarReplyWithCutoffs (P.reading a B) (P.cuts a) seed growth source join

/-- Project the precise cutoff reply at the fitted member's exact admission. -/
theorem PreparedListAnswers.scalar_preciseAtWithCutoffs (S : PreparedListAnswers V L G)
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (e : Fin v)
    (a : (S.scalar shape (X := V.carrier) rfl e).Answer)
    {ε : Fin m → ℝ} {source join : Fin v → ℝ}
    (precision : S.PreciseAt a.val.1 ε source join) :
    PreparedScalarAnswers.PreciseAtWithCutoffs (S.scalar shape (X := V.carrier) rfl e) a ε (source e) (join e) := by
  rcases a with ⟨⟨a, O⟩, on, _, large⟩
  intro ι B angular carried angles
  intro seed
  let controls := (S.working a).controls
  let W := (S.working a).member e
  let A := B.weaken (refines_replyReference (W.withRoom O) (S.reserve_nonnegative a)) rfl
  let within := PacketFamilyOrdinaryRange.of_box_subset B controls.ordinary large
  let full := packetFamilyOnOrdinaryRoom B controls.ordinary within
  let wide : ControlledPacketTests F b (S.admission a) ι := full.withItems controls
  have held : V.carrier.Carries wide :=
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  have single : S.On a (range fun _ : Fin 1 => e) :=
    S.on_subset a _ _ (range_subset_iff.mpr fun _ => mem_singleton e) on
  let readWide := (wide.weaken (refines_replyReference controls (S.reserve_nonnegative a)) rfl).withItems W
  let flags (i : ι) : PacketFlagEvaluation (L e).core (readWide.test i) := { seed i with }
  have fixed (i : ι) : (wide.test i).geometry.epsilon = ε := angles i
  have reply := ListReplyWithPrecision.memberWithCutoffs
    (precision (fun _ : Fin 1 => e) single ι wide angular held fixed
      (fun _ => flags) (fun _ _ _ => rfl) 1 one_pos) 0
  have back : PacketFamilyOrdinaryRange readWide O := PacketFamilyOrdinaryRange.of_box_subset A O Subset.rfl
  exact reply.onOrdinaryRoom (shape e) back

/-- Every prepared answer supplies its original cutoff terms at the
chosen working angles. No positive lower bound is used for the overall
source precision of the reply. -/
theorem PreparedListAnswers.scalar_cutoffs (S : PreparedListAnswers V L G)
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (e : Fin v)
    (a : (S.scalar shape (X := V.carrier) rfl e).Answer) (ε : Fin m → ℝ) :
    PreparedScalarAnswers.PreciseAtWithCutoffs (S.scalar shape (X := V.carrier) rfl e) a ε 0 0 := by
  apply S.scalar_preciseAtWithCutoffs shape e a (source := fun _ => 0) (join := fun _ => 0)
  intro w index on ι family rooms carried _
  dsimp only
  intro seed lifts δ positive
  obtain ⟨J, replies⟩ := S.reply a.val.1 index on ι family rooms carried seed lifts δ positive
  exact ⟨J, fun e => ⟨(J.bounds e).sourcePrecision_positive.le, (J.bounds e).joinPrecision_positive.le⟩, replies⟩

variable {near box : Set (ComplexSpace n)}

/-- Reading the selected scalar on the tracked admission keeps the cutoff
witness on the very bounds used on the rate family. -/
theorem WindowTrackedPath.exists_evaluation_atAdmission_withCutoffs
    (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer)
    {B : ControlledPacketTests F b (P.admission a) ι} {O : StripTests n b ι}
    (T : WindowTrackedPath V near B O box) (angular : B.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl B (P.admission a).taylorOrder))
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    (power : ∀ i, (B.test i).geometry.sidePower = p)
    (seed : ∀ i, PacketFlagEvaluation C ((P.reading a B).test i))
    (lifts : ∀ i, (seed i).lift = V.mark (B.test i).path.freeLog)
    {ε : Fin m → ℝ} (angles : ∀ i, (B.test i).geometry.epsilon = ε)
    {source join : ℝ} (precision : P.PreciseAtWithCutoffs a ε source join) :
    let A := P.reading a B
    ∃ (E : ∀ i, PacketEvaluation C (A.test i)) (D : DifferentiatedPacketBounds (rateFamily A) E),
      WindowTrackedFamily V near growth A E ∧
        (∀ i, (E i).lift = (seed i).lift) ∧
        (∀ L, L.Refines (P.working a) → PacketLabelGrowth (rateFamily A) E L (growth L)) ∧
        CommonFar A D.threshold ∧ source ≤ D.sourcePrecision ∧ join ≤ D.joinPrecision ∧
          (∀ q : PacketSourceIndex D.toUniformPacketBounds, q.term.mechanism.joinIndex = none) := by
  refine WindowTrackedPath.exists_evaluation_atAdmission_withSourceProperty P a T angular taylor low high power seed lifts angles
    (fun D => ∀ q : PacketSourceIndex D.toUniformPacketBounds, q.term.mechanism.joinIndex = none) ?_
  intro B' rooms carried fixed seed'
  obtain ⟨Y, bounds, cutoffs, family, _, labels, _, _, _, _⟩ := precision ι B' rooms carried fixed seed'
  exact ⟨Y, bounds, cutoffs, family, labels⟩

#print axioms WindowTrackedPath.exists_evaluation_atAdmission_withCutoffs
#print axioms ListReplyWithPrecision.memberWithCutoffs
#print axioms ScalarReplyWithCutoffs.onOrdinaryRoom
#print axioms PreparedListAnswers.scalar_preciseAtWithCutoffs
#print axioms PreparedListAnswers.scalar_cutoffs

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
