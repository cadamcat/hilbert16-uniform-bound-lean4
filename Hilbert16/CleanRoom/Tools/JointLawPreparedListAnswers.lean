import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendRequests
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Reserved replies of finite lists -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}
  {V : ServedChart C} {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}

structure PreparedListAnswers (V : ServedChart C) (L : Fin v → FrameAtom C)
    (G : Fin v → PacketRequest m n k b → ℝ) where
  Answer : Type
  working : Answer → ListRequest m n k v b
  On : Answer → Set (Fin v) → Prop
  on_subset : ∀ a P P', P' ⊆ P → On a P → On a P'
  cuts : ∀ a e, On a {e} → WorkingCuts (L e).core ((working a).member e)
  /-- The truncations of every answer keep the children of the canonical ones. -/
  cuts_canonical : ∀ a e (on : On a {e}) t ht, ((cuts a e on).truncation t ht).terms =
    (sourcePrefixTruncation (L e).core.tree t.sign t.band t.prefixValues t.budget).terms
  ordinary : ∀ a e, On a {e} → ∀ t : Space n, (fun j => (t j : ℂ)) ∈ (working a).controls.ordinary.larger →
    t ∈ (L e).core.ordinaryDomain
  fits : ∀ a e, On a {e} → OrdinaryRoomFits (L e).core (PacketRequest.empty (working a).controls.ordinary)
    { (working a).member e with ordinaryDomainRequirements := [] } ∧
    BackgroundRoomFits (L e).core (PacketRequest.empty (working a).controls.ordinary) ((working a).member e) ∧
    RoomInRequirements ((working a).member e)
  initial : ∀ R : PacketRequest m n k b, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
    ∀ Rw : PacketRequest m n k b, R.SameItems Rw → ∃ room : Set (ComplexSpace n), IsOpen room ∧
    Hilbert16.Blueprint.complexify b ∈ room ∧ ∃ bound : ℕ, ∃ W₀ : PacketRequest m n k b,
      ∀ R', Rw.SameBeforeCeiling R' → (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ a W, On a univ ∧ (∀ e, (working a).member e = W) ∧ LaterRequestExtension R' W ∧
          W.retainedJoins = R'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧ W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧
          W₀.SameBeforeCeiling W
  later : ∀ a P (R : ListRequest m n k v b), P.Nonempty → On a P →
    (∀ e ∈ P, LaterRequestExtension ((working a).member e) (R.member e)) → ∃ a', On a' P ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) ((working a').member e) ∧
        LaterRequestExtension ((working a).member e) ((working a').member e)) ∧
      (working a').controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits (L e).core (((working a).member e).withRoom R.controls.ordinary) (R.member e)) →
        R.controls.ordinary.larger ⊆ (working a').controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits (L e).core (((working a).member e).withRoom R.controls.ordinary)
          ((working a').member e))
  /-- The later answers of an answer without retained joins: for the items of a later request and a bound of its
  orders, one bound of the orders of the answers of the later requests with these items (the items of their members)
  and these selected joins, and with orders at most the bound; their rooms are free. Constants may depend on the finite
  request; before a join the orders of the later requests are not kept, so the answers bound them through those of
  the requests and their items.
  Source: `03-separation.tex:91–112,132–147,191–204`; `04-calculus.tex:34–77,494–537`. -/
  later_bounded : ∀ a P, P.Nonempty → On a P → (working a).controls.retainedJoins = ∅ →
    ∀ (R₀ : ListRequest m n k v b) (T : ℕ), ∃ bound : ℕ,
    ∀ R : ListRequest m n k v b, R.controls.retainedJoins = R₀.controls.retainedJoins →
      (∀ e ∈ P, R.items e = R₀.items e) → R.controls.jetOrder ≤ T → R.controls.taylorOrder ≤ T →
      (∀ e ∈ P, LaterRequestExtension ((working a).member e) (R.member e)) → ∃ a', On a' P ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) ((working a').member e) ∧
        LaterRequestExtension ((working a).member e) ((working a').member e)) ∧
      (working a').controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits (L e).core (((working a).member e).withRoom R.controls.ordinary) (R.member e)) →
        R.controls.ordinary.larger ⊆ (working a').controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits (L e).core (((working a).member e).withRoom R.controls.ordinary)
          ((working a').member e)) ∧
      (working a').controls.jetOrder ≤ bound ∧ (working a').controls.taylorOrder ≤ bound
  /-- The good real inputs of every answer, carried by finitely many sweeps of the chart. -/
  good : Answer → GoodSweeps V.chart
  reserve : Answer → ℝ
  reserve_nonnegative : ∀ a, 0 ≤ reserve a
  reply : ∀ a {u : ℕ} (index : Fin (u + 1) → Fin v) (on : On a (range index)) (ι : Type)
    (reference : ControlledPacketTests F b (replyReferenceRequest (working a).controls (reserve a)
      (reserve_nonnegative a)) ι),
    reference.InAngularRooms → V.carrier.Carries reference →
    let A := reference.weaken (refines_replyReference (working a).controls (reserve_nonnegative a)) rfl
    ∀ seed : ∀ e i, PacketFlagEvaluation (L (index e)).core ((A.withItems ((working a).items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ListReply ((working a).select index) A (fun e => L (index e))
        (fun e => cuts a (index e) (on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
        (fun e => G (index e)) (fun _ => (good a).sets δ)

/-- Existing answers admit reserve zero and still read evaluation seeds
at their working controls. -/
def ListAnswers.withPreparedReply (S : ListAnswers V L G) : PreparedListAnswers V L G where
  Answer := S.Answer
  working := S.working
  On := S.On
  on_subset := S.on_subset
  cuts := S.cuts
  cuts_canonical := S.cuts_canonical
  ordinary := S.ordinary
  fits := S.fits
  initial := S.initial
  later := S.later
  later_bounded := S.later_bounded
  good := S.good
  reserve _ := 0
  reserve_nonnegative _ := le_rfl
  reply a _ index on ι reference angular carried seed lifts δ positive := by
    let fit := refines_replyReference (S.working a).controls (reserve := 0) le_rfl
    let A := reference.weaken fit rfl
    exact S.reply a index on ι A
      (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular)
      (CarriedFamily.weaken carried fit (fun _ => rfl)) seed lifts δ positive

abbrev PreparedListAnswers.admission {V : ServedChart C} {Y : Fin v → FrameAtom C}
    {G : Fin v → PacketRequest m n k b → ℝ} (S : PreparedListAnswers V Y G) (a : S.Answer) :=
  replyReferenceRequest (S.working a).controls (S.reserve a) (S.reserve_nonnegative a)

/-- The selected answer reads a refinement of its admission at the literal working cut. -/
theorem PreparedListAnswers.reply_on_admission (S : PreparedListAnswers V L G) (a : S.Answer)
    {u : ℕ} (index : Fin (u + 1) → Fin v) (on : S.On a (range index))
    (B : ControlledPacketTests F b W ι) (fit : (S.admission a).Refines W)
    (order : (S.admission a).taylorOrder = W.taylorOrder)
    (angular : B.InAngularRooms) (carried : V.carrier.Carries B) :
    let A := B.weaken ((refines_replyReference (S.working a).controls (S.reserve_nonnegative a)).trans fit) order
    ∀ (seed : ∀ e i, PacketFlagEvaluation (L (index e)).core ((A.withItems ((S.working a).items (index e))).test i)),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
        ListReply ((S.working a).select index) A (fun e => L (index e))
          (fun e => S.cuts a (index e) (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
          (fun e => G (index e)) (fun _ => (S.good a).sets δ) := by
  have reply := S.reply a index on ι (B.weaken fit order)
    (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular)
    (CarriedFamily.weaken carried fit (fun _ => rfl))
  dsimp only at reply
  rw [family_weaken_trans B (refines_replyReference (S.working a).controls (S.reserve_nonnegative a)) fit rfl order] at reply
  exact reply

#print axioms PreparedListAnswers.reply_on_admission
#print axioms ListAnswers.withPreparedReply

/-- The common answer and ordinary room chosen for the datum plans of one request. -/
structure PreparedListJointPlan (S : PreparedListAnswers V L G) (D : ∀ e, PacketData (L e).core)
    (R : PacketRequest m n k b) where
  answer : S.Answer
  common : PacketRequest m n k b
  room : OrdinaryRoom n b
  on : S.On answer univ
  same : ∀ e, (S.working answer).member e = common
  small : room.smaller ⊆ common.ordinary.smaller
  large : room.larger ⊆ common.ordinary.larger
  pays : PaysFiniteRequest R common
  datum_working : ∀ e, ((D e).plan R).working = common.withRoom room

namespace PreparedListJointPlan

variable {S : PreparedListAnswers V L G} {D : ∀ e, PacketData (L e).core}

abbrev working (P : PreparedListJointPlan S D R) : PacketRequest m n k b := P.common.withRoom P.room

theorem datum_fit (P : PreparedListJointPlan S D R) (e : Fin v) : ((D e).plan R).working.Refines P.working := by
  rw [P.datum_working e]
  exact PacketRequest.refines_refl _

end PreparedListJointPlan

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
