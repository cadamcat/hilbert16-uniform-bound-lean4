import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRestrictionPrecision
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SelectedAnswerPrecision
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleReply
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.RequestRooms.AngularRooms
/-! # The rates of an independent member and the old occurrences

An independent member supplies its own measured bounds at the
fitted working request. The old occurrences retain their precision
when they read fewer demands at the same family and controls.
Source: 03-separation.tex:91–112,132–205; 04-calculus.tex:42–77,223–241,407–429.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {ι : Type} {V : ServedChart C} {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}

/-- The independent member's usual reply with lower bounds on both rates. -/
def OwnPlans.ReplyAtPrecision (own : OwnPlans V Z g) (O J : PacketRequest m n k b)
    (source join : ℝ) : Prop :=
  ∀ (closed : ClosedDemands Z.core J),
    (∃ R₀, J = (own.plan R₀).lowerAngles O.maximumJoinEpsilon O.maximumJoinEpsilon_positive) →
    LaterRequestExtension J (O.withItems J) → FitsAll Z.core O.ordinary J → closure O.ordinary.larger ⊆ own.box →
    ∀ {u : ℕ} {ι : Type} (A : ControlledPacketTests F b O ι), A.InAngularRooms → V.carrier.Carries A →
    CommonFar A A.threshold →
    ∀ seed : ∀ (e : Fin (u + 1)) i, PacketFlagEvaluation Z.core ((A.withItems J).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) →
    ∃ (E : ∀ i, PacketEvaluation Z.core ((A.withItems J).test i))
      (D : DifferentiatedPacketBounds (A.withItems J) E),
      source ≤ D.sourcePrecision ∧ join ≤ D.joinPrecision ∧
      (∀ e i, (E i).lift = (seed e i).lift) ∧
      (∀ e i c word z, z ∈ (E i).cutoffDomain c → z ∈ (seed e i).cutoffDomain c →
        ((E i).cutoff c).jet word z = ((seed e i).cutoff c).jet word z) ∧
      (∀ t ht, (D.transition t ht).truncation = (closed.cuts (O := O)).truncation t ht) ∧
      (∀ l sign j t ht matchAt, (D.background_transition l sign j t ht matchAt).truncation =
        (closed.cuts (O := O)).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ Q, Q.Refines (O.withItems J) → PacketLabelGrowth (A.withItems J) E Q (g Q)) ∧
      (∀ d ∈ D.threshold.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧
      (∀ src : PacketSourceIndex D.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
      NumericalChartFrameCrossControl (A.withItems J) D ∧
      ∀ i u, (A.test i).geometry.commonStart < u → D.threshold.Ready (A.test i).path u →
        SafeColumn (E i) D.threshold D.constant u

/-- An independent member can choose its two positive rates on its fitted plan. -/
def OwnPlans.PreciseReplies (own : OwnPlans V Z g) : Prop :=
  ∀ O J : PacketRequest m n k b, (∃ R₀, J = (own.plan R₀).lowerAngles O.maximumJoinEpsilon O.maximumJoinEpsilon_positive) →
    ∃ source join : ℝ, 0 < source ∧ 0 < join ∧ own.ReplyAtPrecision O J source join

/-- Assemble the exact list reply with the rates of its chosen members. -/
theorem replyOfMembersWithin_with_precision {N : ℕ} {W : ListRequest m n k (N + 1) b} {A : ControlledPacketTests F b W.controls ι}
    {L : Fin (N + 1) → FrameAtom C} {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {G : Fin (N + 1) → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
    {u : ℕ} {items : Fin u → PacketRequest m n k b} {L' : Fin u → FrameAtom C}
    (B : OwnEstimates (⟨W.controls, items⟩ : ListRequest m n k u b) A L') (rates : CommonFar A A.threshold)
    {width : ℝ} (columns : ∃ far : RateThreshold m, CommonFar A far ∧ ∀ p i (u : ℝ), (A.test i).geometry.commonStart < u →
      ForwardTarget A far i u → GoodWindows (A.test i) W.controls.collarWindowConstant
        (Icc (u - width) (u + width))
        (packetRealSourcePath (A.test i)) (Good (seed 0 i).lift) u →
      SafeColumn (B.evaluation p i) (B.bounds p).threshold (B.bounds p).constant u)
    (M : ∀ e, ListMember B B.threshold (L e) (W.items e) (G e))
    (lift : ∀ e i, ((M e).evaluation i).lift = (seed e i).lift)
    (agree : ∀ e i, CutoffSeedAgreement ((M e).evaluation i) (seed e i))
    (trunc : ∀ e t ht, ((M e).bounds.transition t ht).truncation = (cuts e).truncation t ht)
    (back : ∀ e l sign j t ht matchAt, ((M e).bounds.background_transition l sign j t ht matchAt).truncation =
      (cuts e).backgroundTruncation l sign j t ht matchAt)
    {source join : Fin (N + 1) → ℝ}
    (precision : ∀ e, source e ≤ (M e).bounds.sourcePrecision ∧ join e ≤ (M e).bounds.joinPrecision) :
    ∃ J : OwnEstimates W A L,
      (∀ e, source e ≤ (J.bounds e).sourcePrecision ∧ join e ≤ (J.bounds e).joinPrecision) ∧
      ListReplyWithinAt W A L cuts seed G Good width J := by
  have common : CommonFar A B.threshold := fun d hd => by
    obtain ⟨t, ht, same⟩ := B.threshold_expressions d hd
    exact same ▸ rates t ht
  obtain ⟨far, farRates, grows⟩ := columns
  refine ⟨listEstimates (B := B) common B.threshold_expressions (fun _ _ h => h) M rates, precision, lift, agree, trunc, back,
    fun e => (M e).growth, ⟨far.comparisons ++ B.threshold.comparisons⟩, farRates.append common,
    fun i z target d hd => target.2.2 d (List.mem_append_right _ hd), fun e i u after target good => ?_⟩
  have before : ForwardTarget A far i u := ⟨target.1, target.2.1, fun d hd => target.2.2 d (List.mem_append_left _ hd)⟩
  refine (M e).column i u fun p => grows p i u after before ?_
  rw [lifts 0 e i]
  exact good

theorem replyOfMembers_with_precision {N : ℕ} {W : ListRequest m n k (N + 1) b} {A : ControlledPacketTests F b W.controls ι}
    {L : Fin (N + 1) → FrameAtom C} {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {G : Fin (N + 1) → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
    {u : ℕ} {items : Fin u → PacketRequest m n k b} {L' : Fin u → FrameAtom C}
    (B : OwnEstimates (⟨W.controls, items⟩ : ListRequest m n k u b) A L') (rates : CommonFar A A.threshold)
    (columns : ∃ far : RateThreshold m, CommonFar A far ∧ ∀ p i (u : ℝ), (A.test i).geometry.commonStart < u →
      ForwardTarget A far i u → GoodWindows (A.test i) W.controls.collarWindowConstant
        (Icc (u - W.controls.safeIntervalLength) (u + W.controls.safeIntervalLength))
        (packetRealSourcePath (A.test i)) (Good (seed 0 i).lift) u →
      SafeColumn (B.evaluation p i) (B.bounds p).threshold (B.bounds p).constant u)
    (M : ∀ e, ListMember B B.threshold (L e) (W.items e) (G e))
    (lift : ∀ e i, ((M e).evaluation i).lift = (seed e i).lift)
    (agree : ∀ e i, CutoffSeedAgreement ((M e).evaluation i) (seed e i))
    (trunc : ∀ e t ht, ((M e).bounds.transition t ht).truncation = (cuts e).truncation t ht)
    (back : ∀ e l sign j t ht matchAt, ((M e).bounds.background_transition l sign j t ht matchAt).truncation =
      (cuts e).backgroundTruncation l sign j t ht matchAt)
    {source join : Fin (N + 1) → ℝ}
    (precision : ∀ e, source e ≤ (M e).bounds.sourcePrecision ∧ join e ≤ (M e).bounds.joinPrecision) :
    ListReplyWithPrecision W A L cuts seed G Good source join := by
  exact replyOfMembersWithin_with_precision lifts B rates (width := W.controls.safeIntervalLength)
    columns M lift agree trunc back precision

namespace OwnPlanRequests

variable {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {S : ListAnswers V Y G}

/-- Use the independent rate for the appended occurrence and the old rate for an old member. -/
def ownOccurrenceRate (old : Fin v → ℝ) (own : ℝ) : Option (Fin v) → ℝ
  | none => own
  | some e => old e

set_option maxHeartbeats 1600000 in
/-- Each occurrence retains both rates at its own demanded labels. -/
theorem occurrence_atPrecision (a : S.Answer) (source join : Fin v → ℝ) (sourceZ joinZ : ℝ) {A : ControlledPacketTests F b (S.working a).controls ι}
    {u : ℕ} {items : Fin u → PacketRequest m n k b} {L : Fin u → FrameAtom C}
    (B : OwnEstimates (⟨(S.working a).controls, items⟩ : ListRequest m n k u b) A L) (x₀ : Fin v)
    (J : PacketRequest m n k b) (q : Option (Fin v)) (R : PacketRequest m n k b) (paid : Paid S a R q)
    (single : ∀ x, q = some x → S.On a {x}) (atZ : q = none → R = J)
    (E : ∀ i, PacketFlagEvaluation (extendedList Y Z q).core ((A.withItems R).test i))
    (w : WorkingCuts (extendedList Y Z q).core ((S.working a).controls.withItems R)) (chosen : Cuts (Z := Z) S a R q w)
    (old : ∀ h : q.isSome = true, ∃ M : ListMember B B.threshold (Y (q.getD x₀)) ((S.working a).items (q.getD x₀))
      (G (q.getD x₀)),
      (source (q.getD x₀) ≤ M.bounds.sourcePrecision ∧ join (q.getD x₀) ≤ M.bounds.joinPrecision) ∧
      (∀ i, (M.evaluation i).lift = (E i).lift) ∧
      (∀ i, CutoffSeedAgreement (M.evaluation i) (oldSeed x₀ q h (E i))) ∧
      ∀ on : S.On a {q.getD x₀}, (∀ t ht, (M.bounds.transition t ht).truncation = (S.cuts a _ on).truncation t ht) ∧
        ∀ l sign j t ht matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
          (S.cuts a _ on).backgroundTruncation l sign j t ht matchAt)
    (zed : ∀ h : q = none, ∃ M : ListMember B B.threshold Z J g,
      (sourceZ ≤ M.bounds.sourcePrecision ∧ joinZ ≤ M.bounds.joinPrecision) ∧ (∀ i, (M.evaluation i).lift = (E i).lift) ∧
      (∀ i, CutoffSeedAgreement (M.evaluation i) (zedSeed q h (E i))) ∧
      ∀ closed : ClosedDemands Z.core J, (∀ t ht, (M.bounds.transition t ht).truncation =
          (closed.cuts (O := (S.working a).controls)).truncation t ht) ∧
        ∀ l sign j t ht matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
          (closed.cuts (O := (S.working a).controls)).backgroundTruncation l sign j t ht matchAt) :
    ∃ M : ListMember B B.threshold (extendedList Y Z q) R (extendedGrowth G g q),
      (ownOccurrenceRate source sourceZ q ≤ M.bounds.sourcePrecision ∧
        ownOccurrenceRate join joinZ q ≤ M.bounds.joinPrecision) ∧
      (∀ i, (M.evaluation i).lift = (E i).lift) ∧ (∀ i, CutoffSeedAgreement (M.evaluation i) (E i)) ∧
      (∀ t ht, (M.bounds.transition t ht).truncation = w.truncation t ht) ∧
      ∀ l sign j t ht matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
        w.backgroundTruncation l sign j t ht matchAt := by
  rcases q with _ | x
  · obtain rfl := atZ rfl
    obtain ⟨closed, rfl⟩ := chosen
    obtain ⟨M, precision, lift, agree, cuts⟩ := zed rfl
    exact ⟨M, precision, lift, agree, (cuts closed).1, (cuts closed).2⟩
  · obtain ⟨M₀, precision, lift, agree, cuts⟩ := old rfl
    obtain ⟨M, read, sourceEq, joinEq⟩ := M₀.restrict_with_precision (S' := R) paid
    have preserves : source x ≤ M.bounds.sourcePrecision ∧ join x ≤ M.bounds.joinPrecision := by
      rw [sourceEq, joinEq]
      exact precision
    have keep : ∀ t ∈ R.transitions, t ∈ ((S.working a).items x).transitions := paid.2.2.2.2.2.2.1
    have on := single x rfl
    have trunc := chosen on
    refine ⟨M, preserves, fun i => (read.lift i).trans (lift i), fun i d word z here there => ?_,
      fun t ht => (read.transition t (keep t ht) ht).trans (((cuts on).1 t (keep t ht)).trans
        (trunc.1 t ht (keep t ht)).symm),
      fun l sign j t ht matchAt => (read.background l sign j t (keep t ht) ht matchAt).trans
        (((cuts on).2 l sign j t (keep t ht) matchAt).trans (trunc.2 l sign j t ht (keep t ht) matchAt).symm)⟩
    rw [read.cutoff i d word z]
    exact agree i d word z (read.cutoffDomain i d ▸ here) there

variable (S)

set_option maxHeartbeats 1600000 in
/-- Read the old occurrences of the extended list with their original rates. -/
theorem oldPartWithin_atPrecision (a : S.Answer) {N : ℕ} (pick : Fin (N + 1) → Option (Fin v))
    (items : Fin (N + 1) → PacketRequest m n k b) (on : S.On a {x | ∃ e, pick e = some x})
    (A : ControlledPacketTests F b (S.working a).controls ι)
    (seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (pick e)).core ((A.withItems (items e)).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift) (old : ∃ e x, pick e = some x)
    {source join : Fin v → ℝ} (δ width : ℝ)
    (read : ∀ (index : Fin (N + 1) → Fin v) (on : S.On a (range index))
      (flags : ∀ e i, PacketFlagEvaluation (Y (index e)).core ((A.withItems ((S.working a).items (index e))).test i)),
      (∀ e e' i, (flags e i).lift = (flags e' i).lift) →
      ∃ B : OwnEstimates ((S.working a).select index) A (fun e => Y (index e)),
        (∀ e, source (index e) ≤ (B.bounds e).sourcePrecision ∧ join (index e) ≤ (B.bounds e).joinPrecision) ∧
        ListReplyWithinAt ((S.working a).select index) A (fun e => Y (index e))
          (fun e => S.cuts a (index e) (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on))
          flags (fun e => G (index e)) (fun _ => (S.good a).sets δ) width B) :
    ∃ (x₀ : Fin v) (B : OwnEstimates ((S.working a).select fun e => (pick e).getD x₀) A fun e => Y ((pick e).getD x₀)),
      (∀ e, source ((pick e).getD x₀) ≤ (B.bounds e).sourcePrecision ∧
        join ((pick e).getD x₀) ≤ (B.bounds e).joinPrecision) ∧
      (∀ e i, (B.evaluation e i).lift = (seed 0 i).lift) ∧
      (∀ e (h : (pick e).isSome = true) i, CutoffSeedAgreement (B.evaluation e i) (oldSeed x₀ (pick e) h (seed e i))) ∧
      (∀ e (on : S.On a {(pick e).getD x₀}) t ht,
        ((B.bounds e).transition t ht).truncation = (S.cuts a _ on).truncation t ht) ∧
      (∀ e (on : S.On a {(pick e).getD x₀}) l sign j t ht matchAt,
        ((B.bounds e).background_transition l sign j t ht matchAt).truncation =
          (S.cuts a _ on).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ e Q, Q.Refines ((S.working a).member ((pick e).getD x₀)) →
        PacketLabelGrowth (A.withItems ((S.working a).items ((pick e).getD x₀))) (B.evaluation e) Q
          (G ((pick e).getD x₀) Q)) ∧
      ∃ far : RateThreshold m, CommonFar A far ∧ ∀ e i (u : ℝ), (A.test i).geometry.commonStart < u →
        ForwardTarget A far i u → GoodWindows (A.test i) (S.working a).controls.collarWindowConstant
          (Icc (u - width) (u + width))
          (packetRealSourcePath (A.test i)) ((S.good a).sets δ) u →
        SafeColumn (B.evaluation e i) (B.bounds e).threshold (B.bounds e).constant u := by
  classical
  obtain ⟨e₁, x₁, at₁⟩ := old
  have h₁ : (pick e₁).isSome = true := by rw [at₁]; rfl
  let x₀ : Fin v := (pick e₁).getD x₁
  let E₁ (e : Fin (N + 1)) (i : ι) : PacketFlagEvaluation (Y x₀).core ((A.withItems (items e)).test i) :=
    flagWithItems (S := items e₁) (oldSeed x₁ (pick e₁) h₁ (seed e₁ i))
  let index (e : Fin (N + 1)) : Fin v := (pick e).getD x₀
  let flags (e : Fin (N + 1)) (i : ι) :
      PacketFlagEvaluation (Y (index e)).core ((A.withItems ((S.working a).items (index e))).test i) :=
    flagWithItems (S := items e) (oldFlag x₀ (pick e) (seed e i) (E₁ e i))
  have flagLift (e : Fin (N + 1)) (i : ι) : (flags e i).lift = (seed 0 i).lift :=
    oldFlag_lift x₀ (pick e) (seed e i) (E₁ e i) (lifts e 0 i)
      ((oldSeed_lift x₁ (pick e₁) h₁ (seed e₁ i)).trans (lifts e₁ 0 i))
  have used : S.On a (range index) := by
    refine S.on_subset a _ _ ?_ on
    rintro _ ⟨e, rfl⟩
    show (pick e).getD x₀ ∈ {x | ∃ e, pick e = some x}
    cases h : pick e with
    | none =>
      refine ⟨e₁, ?_⟩
      show pick e₁ = some ((pick e₁).getD x₁)
      rw [at₁]
      rfl
    | some x => exact ⟨e, h⟩
  obtain ⟨B, precisionB, liftB, cutoffB, truncB, backB, growthB, far, farRates, -, columnsB⟩ :=
    read index used flags (fun e e' i => (flagLift e i).trans (flagLift e' i).symm)
  refine ⟨x₀, B, precisionB, fun e i => (liftB e i).trans (flagLift e i), fun e h i => ?_, fun e _ => truncB e,
    fun e _ => backB e, growthB, far, farRates, fun e i u after target good => columnsB e i u after target good⟩
  have agree : CutoffSeedAgreement (B.evaluation e i) (oldFlag x₀ (pick e) (seed e i) (E₁ e i)) := cutoffB e i
  rwa [oldFlag_eq x₀ (pick e) h] at agree

theorem oldPart_atPrecision (a : S.Answer) {N : ℕ} (pick : Fin (N + 1) → Option (Fin v))
    (items : Fin (N + 1) → PacketRequest m n k b) (on : S.On a {x | ∃ e, pick e = some x})
    (A : ControlledPacketTests F b (S.working a).controls ι)
    (seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (pick e)).core ((A.withItems (items e)).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift) (old : ∃ e x, pick e = some x)
    {source join : Fin v → ℝ} (read : S.ReplyWithPrecisionOn a A source join) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (x₀ : Fin v) (B : OwnEstimates ((S.working a).select fun e => (pick e).getD x₀) A fun e => Y ((pick e).getD x₀)),
      (∀ e, source ((pick e).getD x₀) ≤ (B.bounds e).sourcePrecision ∧
        join ((pick e).getD x₀) ≤ (B.bounds e).joinPrecision) ∧
      (∀ e i, (B.evaluation e i).lift = (seed 0 i).lift) ∧
      (∀ e (h : (pick e).isSome = true) i, CutoffSeedAgreement (B.evaluation e i) (oldSeed x₀ (pick e) h (seed e i))) ∧
      (∀ e (on : S.On a {(pick e).getD x₀}) t ht,
        ((B.bounds e).transition t ht).truncation = (S.cuts a _ on).truncation t ht) ∧
      (∀ e (on : S.On a {(pick e).getD x₀}) l sign j t ht matchAt,
        ((B.bounds e).background_transition l sign j t ht matchAt).truncation =
          (S.cuts a _ on).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ e Q, Q.Refines ((S.working a).member ((pick e).getD x₀)) →
        PacketLabelGrowth (A.withItems ((S.working a).items ((pick e).getD x₀))) (B.evaluation e) Q
          (G ((pick e).getD x₀) Q)) ∧
      ∃ far : RateThreshold m, CommonFar A far ∧ ∀ e i (u : ℝ), (A.test i).geometry.commonStart < u →
        ForwardTarget A far i u → GoodWindows (A.test i) (S.working a).controls.collarWindowConstant
          (Icc (u - (S.working a).controls.safeIntervalLength) (u + (S.working a).controls.safeIntervalLength))
          (packetRealSourcePath (A.test i)) ((S.good a).sets δ) u →
        SafeColumn (B.evaluation e i) (B.bounds e).threshold (B.bounds e).constant u := by
  exact oldPartWithin_atPrecision S a pick items on A seed lifts old (source := source) (join := join)
    δ (S.working a).controls.safeIntervalLength (fun index on flags lifts => read index on flags lifts δ hδ)

end OwnPlanRequests

#print axioms replyOfMembersWithin_with_precision
#print axioms OwnPlanRequests.oldPartWithin_atPrecision

#print axioms replyOfMembers_with_precision
#print axioms OwnPlanRequests.occurrence_atPrecision
#print axioms OwnPlanRequests.oldPart_atPrecision

end Hilbert16.CleanRoom.JointGrowth
