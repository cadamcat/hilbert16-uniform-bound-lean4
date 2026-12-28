import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Reserved scalar replies -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}
  {V : ServedChart C} {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}

structure PreparedScalarAnswers (chart : FamilyCarrier C) (Out : PacketCore Tag F n b)
    (growth : PacketRequest m n k b → ℝ) where
  Answer : Type
  working : Answer → PacketRequest m n k b
  cuts : ∀ a, WorkingCuts Out (working a)
  ordinary : ∀ a (t : Space n), (fun j => (t j : ℂ)) ∈ (working a).ordinary.larger → t ∈ Out.ordinaryDomain
  /-- The room of an answer fits the background coefficients of all its items.
  Source: `03-separation.tex:91–98`; `04-calculus.tex:46–57,141–158`. -/
  background : ∀ a, BackgroundRoomFits Out (PacketRequest.empty (working a).ordinary) (working a)
  later : ∀ a R, LaterRequestExtension (working a) R → ∃ a', PaysFiniteRequest R (working a') ∧
    LaterRequestExtension (working a) (working a') ∧ (working a').retainedJoins = R.retainedJoins ∧
    (OrdinaryRoomFits Out ((working a).withRoom R.ordinary) R →
      R.ordinary.larger ⊆ (working a').ordinary.larger ∧
      OrdinaryRoomFits Out ((working a).withRoom R.ordinary) (working a'))
  reserve : Answer → ℝ
  reserve_nonnegative : ∀ a, 0 ≤ reserve a
  reply : ∀ a (ι : Type)
    (B : ControlledPacketTests F b (replyReferenceRequest (working a) (reserve a) (reserve_nonnegative a)) ι),
    B.InAngularRooms → chart.Carries B →
    let A := B.weaken (refines_replyReference (working a) (reserve_nonnegative a)) rfl
    ∀ seed : ∀ i, PacketFlagEvaluation Out (A.test i), ScalarReply A (cuts a) seed growth

/-- The later answers pay the background coefficients of every later request whose room fits its labels.
Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:46–57,141–158`. -/
theorem PreparedScalarAnswers.later_background {chart : FamilyCarrier C} {growth : PacketRequest m n k b → ℝ}
    (P : PreparedScalarAnswers chart Out growth) (a : P.Answer) {Q : PacketRequest m n k b}
    (later : LaterRequestExtension (P.working a) Q)
    (fit : OrdinaryRoomFits Out ((P.working a).withRoom Q.ordinary) Q) :
    BackgroundRoomFits Out ((P.working a).withRoom Q.ordinary) Q := by
  obtain ⟨a', paid, _, _, fitted⟩ := P.later a Q later
  exact backgroundRoomFits_of_answer (P.background a') paid.refines (fitted fit).1

/-- The selected scalar and all its earlier demands serve at reserve zero. -/
def scalarAnswers_zero {chart : FamilyCarrier C} {growth : PacketRequest m n k b → ℝ}
    (S : ScalarAnswers chart Out growth) : PreparedScalarAnswers chart Out growth where
  Answer := S.Answer
  working := S.working
  cuts := S.cuts
  ordinary := S.ordinary
  background := S.background
  later := S.later
  reserve _ := 0
  reserve_nonnegative _ := le_rfl
  reply a ι reference angular carried seed := by
    let fit := refines_replyReference (S.working a) (reserve := 0) le_rfl
    let A := reference.weaken fit rfl
    exact S.reply a ι A
      (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular)
      (CarriedFamily.weaken carried fit (fun _ => rfl)) seed

variable {chart : FamilyCarrier C} {growth : PacketRequest m n k b → ℝ}
  (P : PreparedScalarAnswers chart Out growth)

abbrev PreparedScalarAnswers.admission (a : P.Answer) : PacketRequest m n k b :=
  replyReferenceRequest (P.working a) (P.reserve a) (P.reserve_nonnegative a)

abbrev PreparedScalarAnswers.reading (a : P.Answer) {ι : Type}
    (B : ControlledPacketTests F b (P.admission a) ι) :=
  B.weaken (refines_replyReference (P.working a) (P.reserve_nonnegative a)) rfl

#print axioms scalarAnswers_zero

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
