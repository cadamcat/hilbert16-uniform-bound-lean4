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
import Hilbert16.CleanRoom.Calculus.PreparedInitialReserveClass
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # Prepared list answers for a finite derivative schedule -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- The prepared answers and their literal cuts, working requests, and
marked replies on a served chart. -/
structure PreparedListAnswerData (V : ServedChart C) (L : Fin v → FrameAtom C)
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

variable (A : PreparedListAnswerData V L G)

/-- A finite initial request announces its derivative words and orders
before this class fixes a ceiling. The numerical choice keeps the
selected working class and its reserve bound.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:34–77,505–534`. -/
structure ScheduledInitialClass (R : PacketRequest m n k b) where
  ceiling : Fin m → ℝ
  ceiling_positive : ∀ j, 0 < ceiling j
  room : Set (ComplexSpace n)
  room_open : IsOpen room
  room_contains : complexify b ∈ room
  orderBound : ℕ
  model : PacketRequest m n k b
  reserveBound : ℝ
  reserve_nonnegative : 0 ≤ reserveBound
  select : ∀ Q, R.SameBeforeCeiling Q → (∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ ceiling j) →
    ∃ a W, A.On a univ ∧ (∀ e, (A.working a).member e = W) ∧ LaterRequestExtension Q W ∧
      W.retainedJoins = Q.retainedJoins ∧ room ⊆ W.ordinary.larger ∧
      W.jetOrder ≤ orderBound ∧ W.taylorOrder ≤ orderBound ∧ model.SameBeforeCeiling W ∧ A.reserve a ≤ reserveBound

/-- The selected answer of a later request pays every requested
occurrence and keeps the ordinary room when the new scalar and
background coefficients fit there. -/
def LaterAnswerSelected (a : A.Answer) (part : Set (Fin v)) (R : ListRequest m n k v b)
    (next : A.Answer) : Prop :=
  A.On next part ∧
    (∀ e ∈ part, PaysFiniteRequest (R.member e) ((A.working next).member e) ∧
      LaterRequestExtension ((A.working a).member e) ((A.working next).member e)) ∧
    (A.working next).controls.retainedJoins = R.controls.retainedJoins ∧
    ((∀ e ∈ part, OrdinaryRoomFits (L e).core (((A.working a).member e).withRoom R.controls.ordinary)
      (R.member e)) →
      (∀ e ∈ part, BackgroundRoomFits (L e).core (((A.working a).member e).withRoom R.controls.ordinary)
        (R.member e)) →
      R.controls.ordinary.larger ⊆ (A.working next).controls.ordinary.larger ∧
      ∀ e ∈ part, OrdinaryRoomFits (L e).core (((A.working a).member e).withRoom R.controls.ordinary)
        ((A.working next).member e))

/-- A fixed finite request selects its working class before its angles.
A continuation keeps the announced words and the demands of each held domain. With no retained
join the template of a bounded continuation fixes all newly asked words.
Source: `03-separation.tex:133–147,191–205`;
`04-calculus.tex:34–77,227–231,505–534`. -/
structure ScheduledPreparedListAnswers (V : ServedChart C) (L : Fin v → FrameAtom C)
    (G : Fin v → PacketRequest m n k b → ℝ) extends PreparedListAnswerData V L G where
  initial : ∀ R, Nonempty (ScheduledInitialClass toPreparedListAnswerData R)
  later : ∀ a part (R : ListRequest m n k v b), part.Nonempty → On a part →
    (∀ e ∈ part, LaterRequestExtension ((working a).member e) (R.member e)) →
    (∀ e ∈ part, HeldDemandsKept ((working a).member e) (R.member e)) →
    ∃ next, LaterAnswerSelected toPreparedListAnswerData a part R next
  later_bounded : ∀ a part, part.Nonempty → On a part → (working a).controls.retainedJoins = ∅ →
    ∀ (R₀ : ListRequest m n k v b) (T : ℕ), ∃ bound : ℕ,
    ∀ R : ListRequest m n k v b, R.controls.retainedJoins = R₀.controls.retainedJoins →
      (∀ e ∈ part, R.items e = R₀.items e) → R.controls.jetOrder ≤ T → R.controls.taylorOrder ≤ T →
      (∀ e ∈ part, LaterRequestExtension ((working a).member e) (R.member e)) →
      ∃ next, LaterAnswerSelected toPreparedListAnswerData a part R next ∧
        (working next).controls.jetOrder ≤ bound ∧ (working next).controls.taylorOrder ≤ bound

/-- The existing prepared evaluation and its cuts determine exactly the
same working answers when read with a finite derivative schedule. -/
def PreparedListAnswers.answerData (S : PreparedListAnswers V L G) : PreparedListAnswerData V L G where
  Answer := S.Answer
  working := S.working
  On := S.On
  on_subset := S.on_subset
  cuts := S.cuts
  cuts_canonical := S.cuts_canonical
  ordinary := S.ordinary
  fits := S.fits
  good := S.good
  reserve := S.reserve
  reserve_nonnegative := S.reserve_nonnegative
  reply := S.reply

/-- Restrict the continuations of a list whose initial working answers
have a uniform reserve bound at each finite class. -/
def PreparedListAnswers.schedule (S : PreparedListAnswers V L G)
    (initial : S.InitialClassesWithReserveBound) : ScheduledPreparedListAnswers V L G where
  toPreparedListAnswerData := S.answerData
  initial R := by
    obtain ⟨ceiling, positive, atWords⟩ := initial R
    obtain ⟨room, bound, model, reserve, opened, centre, select⟩ :=
      atWords R (PacketRequest.SameItems.refl R)
    refine ⟨⟨ceiling, positive, room, opened, centre, bound, model, max reserve 0, le_max_right _ _, ?_⟩⟩
    intro Q same below
    obtain ⟨a, W, on, common, advances, joins, fits, jets, taylor, cls, paid⟩ := select Q same below
    exact ⟨a, W, on, common, advances, joins, fits, jets, taylor, cls, paid.trans (le_max_left _ _)⟩
  later a part R some on advance _ := by
    obtain ⟨next, onNext, paid, nextJoins, covered⟩ := S.later a part R some on advance
    exact ⟨next, onNext, paid, nextJoins, fun fits _ => covered fits⟩
  later_bounded a part some on joinless R₀ T := by
    obtain ⟨bound, select⟩ := S.later_bounded a part some on joinless R₀ T
    refine ⟨bound, fun R joins items jet taylor advance => ?_⟩
    obtain ⟨next, onNext, paid, nextJoins, covered, nextJet, nextTaylor⟩ :=
      select R joins items jet taylor advance
    exact ⟨next, ⟨onNext, paid, nextJoins, fun fits _ => covered fits⟩, nextJet, nextTaylor⟩

/-- The word inventory of the initial request is paid at every occurrence
of the selected answer, with precisely the selected held angles. -/
theorem ScheduledInitialClass.select_withWords {R Q : PacketRequest m n k b}
    (cls : ScheduledInitialClass A R) (same : R.SameBeforeCeiling Q)
    (below : ∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ cls.ceiling j) :
    ∃ a W, A.On a univ ∧ (∀ e, (A.working a).member e = W) ∧ PaysFiniteRequest Q W ∧
      W.retainedJoins = Q.retainedJoins ∧ (∀ j ∈ Q.retainedJoins, W.maximumJoinEpsilon j = Q.maximumJoinEpsilon j) ∧
      R.derivatives ⊆ W.derivatives ∧ cls.room ⊆ W.ordinary.larger ∧
      W.jetOrder ≤ cls.orderBound ∧ W.taylorOrder ≤ cls.orderBound ∧
      cls.model.SameBeforeCeiling W ∧ A.reserve a ≤ cls.reserveBound := by
  obtain ⟨a, W, on, common, advance, joins, covered, jet, taylor, model, reserve⟩ := cls.select Q same below
  have pay := pays_of_later advance
  refine ⟨a, W, on, common, pay, joins, fun j held => ?_, ?_, covered, jet, taylor, model, reserve⟩
  · exact le_antisymm (pay.refines.2.2.2.2.2.1 j) (advance.2.1 j held)
  · rw [← same.derivatives]
    exact pay.refines.2.2.1

#print axioms PreparedListAnswers.schedule
#print axioms ScheduledInitialClass.select_withWords

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
