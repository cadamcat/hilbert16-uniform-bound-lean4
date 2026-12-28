import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularCappedScalarCutoffs
import Hilbert16.CleanRoom.Calculus.AngularScheduledMarkedAssembly
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.RequestRooms.AngularRooms
/-! # Cutoff replies at the selected scheduled answers

The finite schedule has already selected every occurrence. The
calculation on those occurrences uses their own cuts and literal
admissions. New choices remain with the list selectors.
Source: `03-separation.tex:132–147,191–205,1335–1354`;
`04-calculus.tex:34–77,223–241,407–432,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.RateFamilyPreparation Hilbert16.CleanRoom.RateFamily

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ}
  {V : ServedChart C} {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}

/-- The recorded part of a scalar answer. Each response includes
the cutoff source decomposition of the same estimates. -/
structure ScheduledScalarData (carrier : FamilyCarrier C) (Out : PacketCore Tag F n b)
    (growth : PacketRequest m n k b → ℝ) where
  Answer : Type
  working : Answer → PacketRequest m n k b
  cuts : ∀ a, WorkingCuts Out (working a)
  ordinary : ∀ a (t : Space n), (fun j => (t j : ℂ)) ∈ (working a).ordinary.larger → t ∈ Out.ordinaryDomain
  background : ∀ a, BackgroundRoomFits Out (PacketRequest.empty (working a).ordinary) (working a)
  reserve : Answer → ℝ
  reserve_nonnegative : ∀ a, 0 ≤ reserve a
  reply : ∀ a (ι : Type)
    (B : ControlledPacketTests F b (replyReferenceRequest (working a) (reserve a) (reserve_nonnegative a)) ι),
    B.InAngularRooms → carrier.Carries B →
    let A := B.weaken (refines_replyReference (working a) (reserve_nonnegative a)) rfl
    ∀ seed : ∀ i, PacketFlagEvaluation Out (A.test i), ScalarReplyWithCutoffs A (cuts a) seed growth 0 0

abbrev ScheduledScalarData.admission (P : ScheduledScalarData carrier Out growth) (a : P.Answer) :=
  replyReferenceRequest (P.working a) (P.reserve a) (P.reserve_nonnegative a)

abbrev ScheduledScalarData.reading (P : ScheduledScalarData carrier Out growth) (a : P.Answer) {ι : Type}
    (B : ControlledPacketTests F b (P.admission a) ι) :=
  B.weaken (refines_replyReference (P.working a) (P.reserve_nonnegative a)) rfl

def ScheduledScalarData.PreciseAtWithCutoffs (P : ScheduledScalarData carrier Out growth)
    (a : P.Answer) (ε : Fin m → ℝ) (source join : ℝ) : Prop :=
  ∀ (ι : Type) (B : ControlledPacketTests F b (P.admission a) ι),
    B.InAngularRooms → carrier.Carries B → (∀ i, (B.test i).geometry.epsilon = ε) →
  ∀ seed : ∀ i, PacketFlagEvaluation Out ((P.reading a B).test i),
    ScalarReplyWithCutoffs (P.reading a B) (P.cuts a) seed growth source join

theorem ScheduledScalarData.cutoffs (P : ScheduledScalarData carrier Out growth)
    (a : P.Answer) (ε : Fin m → ℝ) : P.PreciseAtWithCutoffs a ε 0 0 :=
  fun ι B rooms carried _ => P.reply a ι B rooms carried

/-- Select the scalar of a literal list answer and restrict its ordinary
room, keeping the reserve and source terms of that same answer. -/
def PreparedListAnswerData.scheduledScalar (S : PreparedListAnswerData V L G)
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (e : Fin v) :
    ScheduledScalarData V.carrier (L e).core (G e) where
  Answer := { p : S.Answer × OrdinaryRoom n b // S.On p.1 {e} ∧ p.2.smaller ⊆ (S.working p.1).controls.ordinary.smaller ∧
    p.2.larger ⊆ (S.working p.1).controls.ordinary.larger }
  working p := ((S.working p.1.1).member e).withRoom p.1.2
  cuts p := (S.cuts p.1.1 e p.2.1).onRoom p.1.2
  ordinary p t here := S.ordinary p.1.1 e p.2.1 t (p.2.2.2 here)
  background p := BackgroundRoomFits.demands (S.fits p.1.1 e p.2.1).2.1 (closure_mono p.2.2.2)
    (fun _ h => h) (fun _ h => h)
  reserve p := S.reserve p.1.1
  reserve_nonnegative p := S.reserve_nonnegative p.1.1
  reply := by
    rintro ⟨⟨a, O⟩, on, _, large⟩ ι B angular carried
    dsimp only
    intro seed
    let controls := (S.working a).controls
    let W := (S.working a).member e
    let A := B.weaken (refines_replyReference (W.withRoom O) (S.reserve_nonnegative a)) rfl
    let within := PacketFamilyOrdinaryRange.of_box_subset B controls.ordinary large
    let full := packetFamilyOnOrdinaryRoom B controls.ordinary within
    let wide : ControlledPacketTests F b
        (replyReferenceRequest controls (S.reserve a) (S.reserve_nonnegative a)) ι := full.withItems controls
    have held : V.carrier.Carries wide :=
      ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
    let index := fun _ : Fin 1 => e
    have single : S.On a (range index) :=
      S.on_subset a _ _ (range_subset_iff.mpr fun _ => mem_singleton e) on
    let readWide := (wide.weaken (refines_replyReference controls (S.reserve_nonnegative a)) rfl).withItems W
    let flags (i : ι) : PacketFlagEvaluation (L e).core (readWide.test i) := { seed i with }
    obtain ⟨J, replies⟩ := S.reply a index single ι wide angular held
      (fun _ => flags) (fun _ _ _ => rfl) 1 one_pos
    have paid : ListReplyWithPrecision ((S.working a).select index)
        (wide.weaken (refines_replyReference controls (S.reserve_nonnegative a)) rfl) (fun i => L (index i))
        (fun i => S.cuts a (index i) (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self i)) single))
        (fun _ => flags) (fun i => G (index i)) (fun _ => (S.good a).sets 1) (fun _ => 0) (fun _ => 0) :=
      ⟨J, fun i => ⟨(J.bounds i).sourcePrecision_positive.le, (J.bounds i).joinPrecision_positive.le⟩, replies⟩
    have back : PacketFamilyOrdinaryRange readWide O := PacketFamilyOrdinaryRange.of_box_subset A O Subset.rfl
    have reply := ListReplyWithPrecision.memberWithCutoffs paid 0
    exact ScalarReplyWithCutoffs.onOrdinaryRoom (shape e) back reply

/-- The prepared answers only read the room, backgrounds and side power
of the carrier, so a change of the core carrying them preserves the reply. -/
def ScheduledScalarData.withCarrier {X : FamilyCarrier C} (P : ScheduledScalarData X Out growth)
    (Y : FamilyCarrier Out) (room : Y.room = X.room) (background : Y.background = X.background)
    (power : Y.sidePower = X.sidePower) : ScheduledScalarData Y Out growth where
  Answer := P.Answer
  working := P.working
  cuts := P.cuts
  ordinary := P.ordinary
  background := P.background
  reserve := P.reserve
  reserve_nonnegative := P.reserve_nonnegative
  reply a ι B rooms carries seed := P.reply a ι B rooms (by
    change CarriedFamily X.room X.background X.sidePower B
    rw [← room, ← background, ← power]
    exact carries) seed

/-- The selected scalar reply can keep its own reserve and cuts when
its whole continuation is viewed below a smaller ceiling. -/
private theorem scheduled_cutoffs_after_capping (P : ScheduledScalarData carrier Out growth)
    (shape : ∀ R Q, R.SameGrowthShape Q → growth R = growth Q)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (a : P.Answer) (ε : Fin m → ℝ) (paid : P.PreciseAtWithCutoffs a ε 0 0)
    {ι : Type}
    (B : ControlledPacketTests F b
      (replyReferenceRequest ((P.working a).lowerAngles cap positive) (P.reserve a) (P.reserve_nonnegative a)) ι)
    (angular : B.InAngularRooms) (carried : carrier.Carries B)
    (angles : ∀ i, (B.test i).geometry.epsilon = ε)
    (seed : ∀ i, PacketFlagEvaluation Out ((B.weaken
      (refines_replyReference ((P.working a).lowerAngles cap positive) (P.reserve_nonnegative a)) rfl).test i)) :
    ScalarReplyWithCutoffs (B.weaken
      (refines_replyReference ((P.working a).lowerAngles cap positive) (P.reserve_nonnegative a)) rfl)
      (WorkingCuts.onAngleCeiling (P.cuts a) ((P.working a).lowerAngles cap positive)) seed growth 0 0 := by
  let R := P.working a
  let Q := R.lowerAngles cap positive
  let original := P.admission a
  let U : ControlledPacketTests F b original ι :=
    packetFamilyOnOrdinaryRoomWithGeometry B R.ordinary R.retainedJoins original
      (PacketFamilyOrdinaryRange.of_box_subset B R.ordinary Subset.rfl)
      (fun i j => ((B.test i).join_epsilon_guard j).trans (min_le_left _ _))
  have inAngles : U.InAngularRooms := by
    obtain ⟨params, guard, rooms⟩ := angular
    exact ⟨params, guard, rooms⟩
  have within : carrier.Carries U := ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  let flags (i : ι) : PacketFlagEvaluation Out ((P.reading a U).test i) := { seed i with }
  have cutoff := paid ι U inAngles within angles flags
  have capOK : PacketFamilyJoinCeilings (P.reading a U) Q := by
    intro i j
    exact (B.test i).join_epsilon_guard j
  exact cutoff.onAngleCeiling shape Q capOK

/-- Cap the scalar answers at a common known ceiling, preserving the
actual list choice and all its reserved working cuts. -/
def ScheduledScalarData.withAngularCap (P : ScheduledScalarData carrier Out growth)
    (shape : ∀ R Q, R.SameGrowthShape Q → growth R = growth Q)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :
    ScheduledScalarData carrier Out growth where
  Answer := P.Answer
  working a := (P.working a).lowerAngles cap positive
  cuts a := WorkingCuts.onAngleCeiling (P.cuts a) ((P.working a).lowerAngles cap positive)
  ordinary a := P.ordinary a
  background a := BackgroundRoomFits.demands (P.background a) Subset.rfl (fun _ h => h) (fun _ h => h)
  reserve := P.reserve
  reserve_nonnegative := P.reserve_nonnegative
  reply a ι B angular carried seed := by
    obtain ⟨parameters, guard, controls⟩ := angular
    exact scheduled_cutoffs_after_capping P shape cap positive
      a parameters.epsilon (P.cutoffs a parameters.epsilon) B ⟨parameters, guard, controls⟩ carried
      (fun i => funext (controls i).1) seed

#print axioms PreparedListAnswerData.scheduledScalar
#print axioms ScheduledScalarData.withCarrier
#print axioms ScheduledScalarData.withAngularCap

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
