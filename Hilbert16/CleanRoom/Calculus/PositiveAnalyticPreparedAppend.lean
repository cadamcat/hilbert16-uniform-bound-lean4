import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.AngularListPrecision
import Hilbert16.CleanRoom.Calculus.AngularRestrictionPrecision
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCommonControls
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLeaves
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReply
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOccurrenceCuts
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSelectedOccurrence
import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleReply
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawListRuleReply
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
import Hilbert16.Retest.FormalArray
/-! # Analytic append on prepared list answers -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem replyReference_mono (W : PacketRequest m n k b) {old larger : ℝ}
    (old0 : 0 ≤ old) (larger0 : 0 ≤ larger) (enough : old ≤ larger) :
    (replyReferenceRequest W old old0).Refines (replyReferenceRequest W larger larger0) :=
  ⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
    fun _ h => h, Finset.Subset.rfl, le_rfl, le_rfl, add_le_add_right enough _,
    Subset.rfl, Subset.rfl, fun _ h => h⟩

variable {V : ServedChart C} {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}

/-- When every band of the initial request is selected, one contour
below the service ceiling works at every choice of words and orders
with the same items. The working initial answer uses exactly that
contour.
Source: `03-separation.tex:91–112,142–147,191–205` and
`04-calculus.tex:34–77`. -/
theorem PreparedListAnswers.initial_allJoins_atFixedAngles (S : PreparedListAnswers V L G)
    (R : PacketRequest m n k b) (all : R.retainedJoins = Finset.univ)
    (service : Fin m → ℝ) (servicePositive : ∀ j, 0 < service j) :
    ∃ (angle : Fin m → ℝ) (positive : ∀ j, 0 < angle j), (∀ j, angle j ≤ service j) ∧
      ∀ Rw : PacketRequest m n k b, R.SameItems Rw →
        let ask : PacketRequest m n k b :=
          { Rw with maximumJoinEpsilon := angle, maximumJoinEpsilon_positive := positive }
        ∃ (A : S.Answer) (W : PacketRequest m n k b) (room : Set (ComplexSpace n)) (bound : ℕ),
          S.On A univ ∧ (∀ e, (S.working A).member e = W) ∧ LaterRequestExtension ask W ∧
          W.retainedJoins = Finset.univ ∧ W.maximumJoinEpsilon = angle ∧
          IsOpen room ∧ Blueprint.complexify b ∈ room ∧ room ⊆ W.ordinary.larger ∧
          W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound := by
  obtain ⟨ceiling, ceilingPositive, atWords⟩ := S.initial R
  let angle j := min (service j) (ceiling j)
  have positive (j : Fin m) : 0 < angle j := lt_min (servicePositive j) (ceilingPositive j)
  refine ⟨angle, positive, fun j => min_le_left _ _, ?_⟩
  intro Rw items ask
  obtain ⟨room, opened, center, bound, _, atAngles⟩ := atWords Rw items
  have same : Rw.SameBeforeCeiling ask :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have allAsked : ask.retainedJoins = Finset.univ := items.retainedJoins.trans all
  obtain ⟨A, W, on, members, later, joins, fits, jets, taylor, _⟩ :=
    atAngles ask same (fun j _ => min_le_right _ _)
  have angles : W.maximumJoinEpsilon = angle := by
    funext j
    have held : j ∈ ask.retainedJoins := allAsked.symm ▸ Finset.mem_univ j
    exact le_antisymm (later.1.2.2.2.2.2.1 j) (later.2.1 j held)
  exact ⟨A, W, room, bound, on, members, later, joins.trans allAsked, angles, opened, center,
    fits, jets, taylor⟩

#print axioms PreparedListAnswers.initial_allJoins_atFixedAngles

/-- The selected later answer and its finite payment and fitted room. -/
abbrev PreparedListAnswers.LaterSelection (S : PreparedListAnswers V L G)
    (a : S.Answer) (P : Set (Fin v)) (R : ListRequest m n k v b) : Prop :=
  ∃ a', S.On a' P ∧
    (∀ e ∈ P, PaysFiniteRequest (R.member e) ((S.working a').member e) ∧
      LaterRequestExtension ((S.working a).member e) ((S.working a').member e)) ∧
    (S.working a').controls.retainedJoins = R.controls.retainedJoins ∧
    ((∀ e ∈ P, OrdinaryRoomFits (L e).core (((S.working a).member e).withRoom R.controls.ordinary) (R.member e)) →
      R.controls.ordinary.larger ⊆ (S.working a').controls.ordinary.larger ∧
      ∀ e ∈ P, OrdinaryRoomFits (L e).core (((S.working a).member e).withRoom R.controls.ordinary)
        ((S.working a').member e))

/-- Continue the answered list at the same joins for arbitrary finite words.
Source: `03-separation.tex:91–112,142–147,1211–1218`; `04-calculus.tex:34–40,417–429`. -/
def PreparedListAnswers.LaterForAllWords (S : PreparedListAnswers V L G) : Prop :=
  ∀ a P (R : ListRequest m n k v b), P.Nonempty → S.On a P →
    (∀ e ∈ P, LaterRequestExtension ((S.working a).member e) (R.member e)) →
    S.LaterSelection a P R

theorem PreparedListAnswers.later_forAllWords (S : PreparedListAnswers V L G) :
    S.LaterForAllWords :=
  S.later

/-- An answer can read a larger reserve by cutting down to its own
admitted reference first. Both cuts yield the same working family.
Source: `04-calculus.tex:40–77,795–855`. -/
theorem PreparedListAnswers.replyAtLargerReserve (S : PreparedListAnswers V L G)
    (a : S.Answer) {u : ℕ} (index : Fin (u + 1) → Fin v) (on : S.On a (range index))
    {ι : Type} {reserve : ℝ} (positiveReserve : 0 ≤ reserve) (enough : S.reserve a ≤ reserve)
    (reference : ControlledPacketTests F b (replyReferenceRequest (S.working a).controls reserve positiveReserve) ι)
    (angular : reference.InAngularRooms) (carried : V.carrier.Carries reference) :
    let A := reference.weaken (refines_replyReference (S.working a).controls positiveReserve) rfl
    ∀ seed : ∀ e i, PacketFlagEvaluation (L (index e)).core ((A.withItems ((S.working a).items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ListReply ((S.working a).select index) A (fun e => L (index e))
        (fun e => S.cuts a (index e) (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
        (fun e => G (index e)) (fun _ => (S.good a).sets δ) := by
  let fit := replyReference_mono (S.working a).controls (S.reserve_nonnegative a) positiveReserve enough
  let old := reference.weaken fit rfl
  have latter (i : ι) : (reference.test i).workingAnchor - ((S.working a).controls.backstep + reserve) ≤
      (old.test i).workingAnchor - ((S.working a).controls.backstep + S.reserve a) :=
    sub_le_sub_left (add_le_add_right enough _) _
  exact S.reply a index on ι old
    (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular)
    ⟨fun i => (carried.tuned i).mono (latter i), carried.side_power,
      fun i t ht => carried.references i t ((latter i).trans_lt ht),
      carried.taylor.map (weakenTaylor fit rfl)⟩

#print axioms PreparedListAnswers.replyAtLargerReserve

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial
open Hilbert16.CleanRoom.RateFamilyPreparation
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ e, ZeroCoefficientData (T.core e)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {G : Fin v → PacketRequest m n k b → ℝ}
  (c₀ : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)
  (free : rm.free = C.freeDomain)

local notation "op" => (fun o : Option (Fin s) => Option.elim o c₀ input)
local notation "newAtom" => analyticAtom H rm free
local notation "newGrowth" => analyticListGrowth H op G

/-- An output occurrence reads all its operands. An old occurrence reads
its own estimates, at the same choice of its cutoff determinations. -/
def appendOperand (q : Option (Fin v)) (o : Option (Fin s)) : Fin v := q.elim (op o) id

variable (S : PreparedListAnswers V Y G)

def appendOccurrencePaidAt (W : ListRequest m n k v b) (R : PacketRequest m n k b) : Option (Fin v) → Prop
  | none => ∀ o, (memberRequest T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) R).Refines (W.member (op o))
  | some x => (W.controls.withItems R).Refines (W.member x)

def appendOccurrencePaid (a : S.Answer) (R : PacketRequest m n k b) : Option (Fin v) → Prop :=
  appendOccurrencePaidAt c₀ input H (S.working a) R

def appendOccurrenceCutsAt (W : ListRequest m n k v b) {On : Fin v → Prop}
    (cuts : ∀ x, On x → WorkingCuts (Y x).core (W.member x)) (R : PacketRequest m n k b) :
    ∀ q, WorkingCuts (extendedList Y newAtom q).core (W.controls.withItems R) → Prop
  | some x, c => ∀ h : On x, (∀ t ht ht', c.truncation t ht = (cuts x h).truncation t ht') ∧
      ∀ l sign j t ht ht' matchAt, c.backgroundTruncation l sign j t ht matchAt =
        (cuts x h).backgroundTruncation l sign j t ht' matchAt
  | none, c =>
      (∀ t ht, c.truncation t ht =
        sourcePrefixTruncation (core H rm).tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ h : On c₀, ∀ l sign j t ht ht' matchAt, c.backgroundTruncation l sign j t ht matchAt =
        moveCut (sameAtlas (Y c₀) newAtom) ((cuts c₀ h).backgroundTruncation l sign j t ht' matchAt)

def appendOccurrenceCuts (a : S.Answer) (R : PacketRequest m n k b) :
    ∀ q, WorkingCuts (extendedList Y newAtom q).core ((S.working a).controls.withItems R) → Prop :=
  appendOccurrenceCutsAt c₀ H rm free (S.working a) (S.cuts a) R

def appendOccurrenceReply {u : ℕ} {W : ListRequest m n k u b} {ι : Type}
    (A : ControlledPacketTests F b W.controls ι) (R : PacketRequest m n k b) :
    ∀ q, (∀ i, PacketFlagEvaluation (extendedList Y newAtom q).core ((A.withItems R).test i)) → Prop
  | some _, _ => True
  | none, E => ∃ src : ∀ o i, PacketFlagEvaluation (Y (op o)).core ((A.withItems R).test i),
      (∀ o i, (src o i).lift = (E i).lift) ∧
      AnalyticReplyAt c₀ input (memberRequest T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H)) Y G newAtom newGrowth A R E src

private theorem preparedMovedCut_congr {W : ListRequest m n k v b} {On : Fin v → Prop}
    (cuts : ∀ x, On x → WorkingCuts (Y x).core (W.member x)) {x y : Fin v} (h : x = y)
    (hx : On x) (hy : On y) (l : Fin m) (sign : Bool) (j : Fin m)
    (t : TransitionRequest m) (tx : t ∈ (W.member x).transitions)
    (ty : t ∈ (W.member y).transitions) (matchAt : t.Matches sign j 0) :
    moveCut (sameAtlas (Y x) newAtom) ((cuts x hx).backgroundTruncation l sign j t tx matchAt) =
      moveCut (sameAtlas (Y y) newAtom) ((cuts y hy).backgroundTruncation l sign j t ty matchAt) := by
  subst h
  rfl

set_option maxHeartbeats 1600000 in
/-- Each occurrence is assembled from the joint reply at the exact
operand occurrences. The canonical and inherited background cuts
are the cuts fixed by the appended answer. -/
theorem appendOccurrenceAt (W : ListRequest m n k v b) {On : Fin v → Prop}
    (cuts : ∀ x, On x → WorkingCuts (Y x).core (W.member x))
    (canonical : ∀ x (on : On x) t ht, ((cuts x on).truncation t ht).terms =
      (sourcePrefixTruncation (Y x).core.tree t.sign t.band t.prefixValues t.budget).terms)
    (fits : ∀ x, On x → FitsAll (Y x).core W.controls.ordinary (W.member x))
    (q : Option (Fin v)) (R : PacketRequest m n k b)
    (paid : appendOccurrencePaidAt c₀ input H W R q)
    {u : ℕ} (index : Fin (u + 1) → Fin v) {ι : Type} (A : ControlledPacketTests F b W.controls ι)
    (rates : CommonFar A A.threshold)
    (E : ∀ i, PacketFlagEvaluation (extendedList Y newAtom q).core ((A.withItems R).test i))
    (reply : appendOccurrenceReply (Y := Y) (G := G) c₀ input H rm free (W := W.select index) A R q E)
    (w : WorkingCuts (extendedList Y newAtom q).core (W.controls.withItems R))
    (chosen : appendOccurrenceCutsAt c₀ H rm free W cuts R q w) :
    ∃ src : ∀ o i, PacketFlagEvaluation (Y (appendOperand c₀ input q o)).core ((A.withItems R).test i),
      (∀ o i, (src o i).lift = (E i).lift) ∧
      ∀ (B : OwnEstimates (W.select index) A fun x => Y (index x)) (place : Option (Fin s) → Fin (u + 1))
        (at_o : ∀ o, index (place o) = appendOperand c₀ input q o) (single : ∀ x, On (index x)),
        (∀ x i, (B.evaluation x i).lift = (E i).lift) →
        (∀ x Q, Q.Refines (W.member (index x)) →
          PacketLabelGrowth (A.withItems (W.items (index x))) (B.evaluation x) Q (G (index x) Q)) →
        (∀ x t ht, ((B.bounds x).transition t ht).truncation = (cuts (index x) (single x)).truncation t ht) →
        (∀ x l sign j t ht matchAt, ((B.bounds x).background_transition l sign j t ht matchAt).truncation =
          (cuts (index x) (single x)).backgroundTruncation l sign j t ht matchAt) →
        (∀ o i, CutoffSeedAgreement (evaluationCastCore (congrArg (fun x => (Y x).core) (at_o o)) (B.evaluation (place o) i))
          (src o i)) →
        ∃ (cut : RateThreshold m) (M : ListMember B cut (extendedList Y newAtom q) R (extendedGrowth G newGrowth q)),
          (∀ r : ℝ, 0 < r → r ≤ 1 → (∀ o, r ≤ (B.bounds (place o)).sourcePrecision) →
            r / 2 ≤ M.bounds.sourcePrecision) ∧
          CommonFar A cut ∧ (∀ d ∈ cut.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧
          (∀ i, (M.evaluation i).lift = (E i).lift) ∧ (∀ i, CutoffSeedAgreement (M.evaluation i) (E i)) ∧
          (∀ t ht, (M.bounds.transition t ht).truncation = w.truncation t ht) ∧
          ∀ l sign j t ht matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
            w.backgroundTruncation l sign j t ht matchAt := by
  classical
  rcases q with _ | x
  · obtain ⟨src, lifts, answer⟩ := reply
    refine ⟨src, lifts, fun B place at_o single liftB growthB truncB backB agree => ?_⟩
    obtain ⟨cut, M, lower, cutRates, names, liftM, cutoffM, main, back⟩ := answer (fun x => Y (index x)) B place
      (fun o => congrArg Y (at_o o)) rates (fun x y i => (liftB x i).trans (liftB y i).symm) (liftB (place none))
      (fun x => G (index x)) growthB (fun o => congrArg G (at_o o))
      (fun o => by
        change (memberRequest T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) R).Refines (W.member (index (place o)))
        rw [show index (place o) = op o from at_o o]
        exact paid o)
      (fun o i => agree o i) (fun o t ht => by rw [truncB]; exact canonical _ (single (place o)) t _)
      (fun x => (fits (index x) (single x)).1)
    refine ⟨cut, M, lower, cutRates, names, liftM, cutoffM, fun t ht => (main t ht).trans (chosen.1 t ht).symm,
      fun l sign j t ht matchAt => ?_⟩
    have atFrame : index (place none) = c₀ := at_o none
    have onFrame : On c₀ := by
      have use := single (place none)
      rwa [atFrame] at use
    have inFrame : t ∈ (W.member c₀).transitions :=
      (refines_iff.mp ((memberRequest_pays T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) R).refines.trans (paid none))).2.transitions t ht
    have inPlace : t ∈ (W.member (index (place none))).transitions := by
      rw [atFrame]
      exact inFrame
    rw [back l sign j t ht inPlace matchAt, backB (place none) l sign j t inPlace matchAt,
      chosen.2 onFrame l sign j t ht inFrame matchAt]
    exact preparedMovedCut_congr H rm free cuts atFrame (single (place none)) onFrame l sign j t inPlace inFrame matchAt
  · refine ⟨fun _ => E, fun _ _ => rfl, fun B place at_o single liftB growthB truncB backB agree => ?_⟩
    have at_x : index (place none) = x := at_o none
    subst x
    let own := ListMember.own B (cut := B.threshold) (fun _ _ h => h) (place none) (growthB (place none))
    obtain ⟨M, read, source, _⟩ := own.restrict_with_precision (S' := R) paid
    have keep : ∀ t ∈ R.transitions, t ∈ (W.items (index (place none))).transitions :=
      paid.2.2.2.2.2.2.1
    have trunc := chosen (single (place none))
    refine ⟨B.threshold, M, fun r pos _ lower =>
      (half_lt_self pos).le.trans ((lower none).trans_eq source.symm), fun d hd => ?_, B.threshold_expressions, fun i => (read.lift i).trans (liftB _ i), fun i => ?_,
      fun t ht => (read.transition t (keep t ht) ht).trans ((truncB _ t (keep t ht)).trans (trunc.1 t ht (keep t ht)).symm),
      fun l sign j t ht matchAt => (read.background l sign j t (keep t ht) ht matchAt).trans
        ((backB _ l sign j t (keep t ht) matchAt).trans (trunc.2 l sign j t ht (keep t ht) matchAt).symm)⟩
    · obtain ⟨t, ht, same⟩ := B.threshold_expressions d hd
      exact same ▸ rates t ht
    · intro d word z here there
      rw [read.cutoff i d word z]
      exact agree none i d word z (read.cutoffDomain i d ▸ here) there


/-- Assemble an occurrence using the answers of the selected list. -/
theorem appendOccurrence (a : S.Answer) (q : Option (Fin v)) (R : PacketRequest m n k b)
    (paid : appendOccurrencePaid c₀ input H S a R q)
    {u : ℕ} (index : Fin (u + 1) → Fin v) {ι : Type} (A : ControlledPacketTests F b (S.working a).controls ι)
    (rates : CommonFar A A.threshold)
    (E : ∀ i, PacketFlagEvaluation (extendedList Y newAtom q).core ((A.withItems R).test i))
    (reply : appendOccurrenceReply (Y := Y) (G := G) c₀ input H rm free (W := (S.working a).select index) A R q E)
    (w : WorkingCuts (extendedList Y newAtom q).core ((S.working a).controls.withItems R))
    (chosen : appendOccurrenceCuts c₀ H rm free S a R q w) :
    ∃ src : ∀ o i, PacketFlagEvaluation (Y (appendOperand c₀ input q o)).core ((A.withItems R).test i),
      (∀ o i, (src o i).lift = (E i).lift) ∧
      ∀ (B : OwnEstimates ((S.working a).select index) A fun x => Y (index x)) (place : Option (Fin s) → Fin (u + 1))
        (at_o : ∀ o, index (place o) = appendOperand c₀ input q o) (single : ∀ x, S.On a {index x}),
        (∀ x i, (B.evaluation x i).lift = (E i).lift) →
        (∀ x Q, Q.Refines ((S.working a).member (index x)) →
          PacketLabelGrowth (A.withItems ((S.working a).items (index x))) (B.evaluation x) Q (G (index x) Q)) →
        (∀ x t ht, ((B.bounds x).transition t ht).truncation = (S.cuts a (index x) (single x)).truncation t ht) →
        (∀ x l sign j t ht matchAt, ((B.bounds x).background_transition l sign j t ht matchAt).truncation =
          (S.cuts a (index x) (single x)).backgroundTruncation l sign j t ht matchAt) →
        (∀ o i, CutoffSeedAgreement (evaluationCastCore (congrArg (fun x => (Y x).core) (at_o o)) (B.evaluation (place o) i))
          (src o i)) →
        ∃ (cut : RateThreshold m) (M : ListMember B cut (extendedList Y newAtom q) R (extendedGrowth G newGrowth q)),
          (∀ r : ℝ, 0 < r → r ≤ 1 → (∀ o, r ≤ (B.bounds (place o)).sourcePrecision) →
            r / 2 ≤ M.bounds.sourcePrecision) ∧
          CommonFar A cut ∧ (∀ d ∈ cut.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧
          (∀ i, (M.evaluation i).lift = (E i).lift) ∧ (∀ i, CutoffSeedAgreement (M.evaluation i) (E i)) ∧
          (∀ t ht, (M.bounds.transition t ht).truncation = w.truncation t ht) ∧
          ∀ l sign j t ht matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
            w.backgroundTruncation l sign j t ht matchAt :=
  appendOccurrenceAt c₀ input H rm free (S.working a) (S.cuts a) (S.cuts_canonical a)
    (fun x hx => (S.fits a x hx).1) q R paid index A rates E reply w chosen

#print axioms appendOccurrenceAt
#print axioms appendOccurrence

set_option maxHeartbeats 1600000 in
/-- Assemble the appended list on one literal reading family. A column
certified by the operand replies on the chosen good-window width
is safe for the appended output.
Source: `03-separation.tex:91–112,142–205` and `04-calculus.tex:40–77,407–429`. -/
theorem appendReplyWithinAt_of_rates (W : ListRequest m n k v b) {On : Set (Fin v) → Prop}
    (on_subset : ∀ P P', P' ⊆ P → On P → On P')
    (oldCuts : ∀ x, On {x} → WorkingCuts (Y x).core (W.member x))
    (canonical : ∀ x (on : On {x}) t ht, ((oldCuts x on).truncation t ht).terms =
      (sourcePrefixTruncation (Y x).core.tree t.sign t.band t.prefixValues t.budget).terms)
    (fits : ∀ x, On {x} → FitsAll (Y x).core W.controls.ordinary (W.member x))
    {N : ℕ} (pick : Fin (N + 1) → Option (Fin v)) (items : Fin (N + 1) → PacketRequest m n k b)
    (paid : ∀ e, appendOccurrencePaidAt c₀ input H W (items e) (pick e))
    (on : On {x | ∃ e o, appendOperand c₀ input (pick e) o = x})
    {ι : Type} (A : ControlledPacketTests F b W.controls ι)
    (rates : CommonFar A A.threshold)
    (seed : ∀ e i, PacketFlagEvaluation (extendedList Y newAtom (pick e)).core ((A.withItems (items e)).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
    (replies : ∀ {u : ℕ} (index : Fin (u + 1) → Fin v) e,
      appendOccurrenceReply (Y := Y) (G := G) c₀ input H rm free (W := W.select index)
        A (items e) (pick e) (seed e))
    (cuts : ∀ e, WorkingCuts (extendedList Y newAtom (pick e)).core (W.controls.withItems (items e)))
    (chosen : ∀ e, appendOccurrenceCutsAt c₀ H rm free W oldCuts (items e) (pick e) (cuts e))
    (good : Option (Fin m) → Set (Space (n + k))) {width : ℝ} (floor : ℝ)
    (oldReply : ∀ {u : ℕ} (index : Fin (u + 1) → Fin v) (used : On (range index))
      (active : range index ⊆ {x | ∃ e o, appendOperand c₀ input (pick e) o = x})
      (flags : ∀ x i, PacketFlagEvaluation (Y (index x)).core ((A.withItems (W.items (index x))).test i)),
      (∀ x y i, (flags x i).lift = (flags y i).lift) →
        ∃ B : OwnEstimates (W.select index) A (fun x => Y (index x)),
          (∀ e, floor ≤ (B.bounds e).sourcePrecision) ∧
          ListReplyWithinAt (W.select index) A (fun x => Y (index x))
          (fun x => oldCuts (index x) (on_subset _ _ (singleton_subset_iff.mpr (mem_range_self x)) used))
          flags (fun x => G (index x)) (fun _ => good) width B) :
    ∃ J : OwnEstimates (⟨W.controls, items⟩ : ListRequest m n k (N + 1) b) A (fun e => extendedList Y newAtom (pick e)),
      (∀ e, min floor 1 / 2 ≤ (J.bounds e).sourcePrecision) ∧
      ListReplyWithinAt (⟨W.controls, items⟩ : ListRequest m n k (N + 1) b) A (fun e => extendedList Y newAtom (pick e))
      cuts seed (fun e => extendedGrowth G newGrowth (pick e)) (fun _ => good) width J := by
  classical
  obtain ⟨u, ⟨enc⟩⟩ : ∃ u, Nonempty (Fin (N + 1) × Option (Fin s) ≃ Fin (u + 1)) := by
    obtain ⟨u, card⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := Fin (N + 1) × Option (Fin s)))
    exact ⟨u, ⟨Fintype.equivFinOfCardEq card⟩⟩
  let member (c : Fin (N + 1) × Option (Fin s)) : Fin v := appendOperand c₀ input (pick c.1) c.2
  let index (x : Fin (u + 1)) : Fin v := member (enc.symm x)
  choose src srcLift answer using fun e =>
    appendOccurrenceAt c₀ input H rm free W oldCuts canonical fits (pick e) (items e) (paid e) index A rates (seed e)
      (replies index e) (cuts e) (chosen e)
  let flags (x : Fin (u + 1)) (i : ι) :
      PacketFlagEvaluation (Y (index x)).core ((A.withItems (W.items (index x))).test i) :=
    flagWithItems (S := items (enc.symm x).1) (src (enc.symm x).1 (enc.symm x).2 i)
  have place (c) : index (enc c) = member c := congrArg member (enc.symm_apply_apply c)
  have used : On (range index) := on_subset _ _
    (by rintro _ ⟨x, rfl⟩; exact ⟨(enc.symm x).1, (enc.symm x).2, rfl⟩) on
  have flagLift (e x i) : (flags x i).lift = (seed e i).lift := (srcLift _ _ i).trans (lifts _ e i)
  obtain ⟨B, rateB, liftB, cutoffB, truncB, backB, growthB, far, farRates, farReady, columnsB⟩ :=
    oldReply index used
      (by rintro _ ⟨x, rfl⟩; exact ⟨(enc.symm x).1, (enc.symm x).2, rfl⟩) flags (fun x y i => (flagLift 0 x i).trans (flagLift 0 y i).symm)
  have agree (e o i) : CutoffSeedAgreement
      (evaluationCastCore (congrArg (fun x => (Y x).core) (place (e, o))) (B.evaluation (enc (e, o)) i)) (src e o i) := by
    have old := cutoffB (enc (e, o)) i
    have moved (d : Fin (N + 1) × Option (Fin s)) (at_d : d = (e, o)) (E : PacketEvaluation (Y (member d)).core
        ((A.withItems (W.items (member d))).test i)) (h : (Y (member d)).core = (Y (member (e, o))).core)
        (old : CutoffSeedAgreement E (flagWithItems (S' := W.items (member d)) (S := items d.1)
          (src d.1 d.2 i))) :
        CutoffSeedAgreement (evaluationCastCore h E) (src e o i) := by
      subst at_d
      exact old
    exact moved _ (enc.symm_apply_apply (e, o)) _ _ old
  choose cut M lower cutRates names memberLift memberCutoff memberCuts memberBackground using fun e =>
    answer e B (fun o => enc (e, o)) (fun o => place (e, o))
      (fun x => on_subset _ _ (singleton_subset_iff.mpr (mem_range_self x)) used)
      (fun x i => by rw [liftB]; exact flagLift e x i) growthB truncB backB fun o i => agree e o i
  let cuts' := (List.finRange (N + 1)).flatMap fun e => (cut e).comparisons
  let top : RateThreshold m := ⟨B.threshold.comparisons ++ cuts'⟩
  have topBase (i : ι) (w : ℝ) (h : top.Ready (A.test i).path w) : B.threshold.Ready (A.test i).path w :=
    fun d hd => h d (List.mem_append_left _ hd)
  have topCut (e : Fin (N + 1)) (i : ι) (w : ℝ) (h : top.Ready (A.test i).path w) : (cut e).Ready (A.test i).path w :=
    fun d hd => h d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, hd⟩))
  have topNames : ∀ d ∈ top.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1 := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact B.threshold_expressions d hd
    · obtain ⟨e, _, hd⟩ := List.mem_flatMap.mp hd
      exact names e d hd
  have topRates : CommonFar A top := by
    intro d hd
    obtain ⟨t, ht, same⟩ := topNames d hd
    exact same ▸ rates t ht
  let raised (e : Fin (N + 1)) : ListMember B top (extendedList Y newAtom (pick e)) (items e) (extendedGrowth G newGrowth (pick e)) :=
    (M e).raise (topCut e)
  let J : OwnEstimates (⟨W.controls, items⟩ : ListRequest m n k (N + 1) b) A
      fun e => extendedList Y newAtom (pick e) := listEstimates (B := B) topRates topNames topBase raised rates
  have rate (e) : min floor 1 / 2 ≤ (M e).bounds.sourcePrecision := by
    by_cases pos : 0 < floor
    · exact lower e _ (lt_min pos one_pos) (min_le_right _ _)
        (fun o => (min_le_left _ _).trans (rateB (enc (e, o))))
    · exact (div_nonpos_of_nonpos_of_nonneg ((min_le_left _ _).trans (le_of_not_gt pos))
        (by norm_num : (0 : ℝ) ≤ 2)).trans (M e).bounds.sourcePrecision_positive.le
  refine ⟨J, rate, memberLift, memberCutoff, memberCuts, memberBackground, fun e => (M e).growth,
    ⟨far.comparisons ++ top.comparisons⟩, farRates.append topRates,
    fun i z target d hd => target.2.2 d (List.mem_append_right _ hd), fun e i u after target good => ?_⟩
  have before : ForwardTarget A far i u := ⟨target.1, target.2.1, fun d hd => target.2.2 d (List.mem_append_left _ hd)⟩
  exact (raised e).column i u fun x => columnsB x i u after before good

set_option maxHeartbeats 1600000 in
/-- Assemble the appended list on one literal reading family. The old
reply is read at the selected working request for exactly the repeated
operand occurrences used in the assembly.
Source: `03-separation.tex:91–112,142–205` and `04-calculus.tex:40–77,407–429`. -/
theorem appendReplyAt_of_rates (W : ListRequest m n k v b) {On : Set (Fin v) → Prop}
    (on_subset : ∀ P P', P' ⊆ P → On P → On P')
    (oldCuts : ∀ x, On {x} → WorkingCuts (Y x).core (W.member x))
    (canonical : ∀ x (on : On {x}) t ht, ((oldCuts x on).truncation t ht).terms =
      (sourcePrefixTruncation (Y x).core.tree t.sign t.band t.prefixValues t.budget).terms)
    (fits : ∀ x, On {x} → FitsAll (Y x).core W.controls.ordinary (W.member x))
    {N : ℕ} (pick : Fin (N + 1) → Option (Fin v)) (items : Fin (N + 1) → PacketRequest m n k b)
    (paid : ∀ e, appendOccurrencePaidAt c₀ input H W (items e) (pick e))
    (on : On {x | ∃ e o, appendOperand c₀ input (pick e) o = x})
    {ι : Type} (A : ControlledPacketTests F b W.controls ι)
    (rates : CommonFar A A.threshold)
    (seed : ∀ e i, PacketFlagEvaluation (extendedList Y newAtom (pick e)).core ((A.withItems (items e)).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
    (replies : ∀ {u : ℕ} (index : Fin (u + 1) → Fin v) e,
      appendOccurrenceReply (Y := Y) (G := G) c₀ input H rm free (W := W.select index)
        A (items e) (pick e) (seed e))
    (cuts : ∀ e, WorkingCuts (extendedList Y newAtom (pick e)).core (W.controls.withItems (items e)))
    (chosen : ∀ e, appendOccurrenceCutsAt c₀ H rm free W oldCuts (items e) (pick e) (cuts e))
    (good : Option (Fin m) → Set (Space (n + k)))
    (oldReply : ∀ {u : ℕ} (index : Fin (u + 1) → Fin v) (used : On (range index))
      (flags : ∀ x i, PacketFlagEvaluation (Y (index x)).core ((A.withItems (W.items (index x))).test i)),
      (∀ x y i, (flags x i).lift = (flags y i).lift) →
        ListReply (W.select index) A (fun x => Y (index x))
          (fun x => oldCuts (index x) (on_subset _ _ (singleton_subset_iff.mpr (mem_range_self x)) used))
          flags (fun x => G (index x)) (fun _ => good)) :
    ListReply (⟨W.controls, items⟩ : ListRequest m n k (N + 1) b) A (fun e => extendedList Y newAtom (pick e))
      cuts seed (fun e => extendedGrowth G newGrowth (pick e)) (fun _ => good) := by
  obtain ⟨J, _, read⟩ := appendReplyWithinAt_of_rates c₀ input H rm free W on_subset oldCuts canonical fits pick items paid on
    A rates seed lifts replies cuts chosen good (width := W.controls.safeIntervalLength) 0 (by
      intro u index used _ flags aligned
      obtain ⟨B, read⟩ := oldReply index used flags aligned
      exact ⟨B, fun e => (B.bounds e).sourcePrecision_positive.le, read⟩)
  exact ⟨J, read⟩

set_option maxHeartbeats 1600000 in
/-- One joint reply on the literal reading cut, including arbitrary repetitions
of the analytic output and of old members.
Source: `03-separation.tex:91–112,142–205` and `04-calculus.tex:40–77,407–429`. -/
theorem appendPreparedReply_of_rates (a : S.Answer) {N : ℕ} (pick : Fin (N + 1) → Option (Fin v))
    (items : Fin (N + 1) → PacketRequest m n k b)
    (paid : ∀ e, appendOccurrencePaid c₀ input H S a (items e) (pick e))
    (on : S.On a {x | ∃ e o, appendOperand c₀ input (pick e) o = x}) {ι : Type} {reserve : ℝ}
    (reserve0 : 0 ≤ reserve) (enough : S.reserve a ≤ reserve)
    (reference : ControlledPacketTests F b (replyReferenceRequest (S.working a).controls reserve reserve0) ι)
    (angular : reference.InAngularRooms) (carried : V.carrier.Carries reference) :
    let A := reference.weaken (refines_replyReference (S.working a).controls reserve0) rfl
    ∀ (rates : CommonFar A A.threshold)
      (seed : ∀ e i, PacketFlagEvaluation (extendedList Y newAtom (pick e)).core ((A.withItems (items e)).test i))
      (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
      (replies : ∀ {u : ℕ} (index : Fin (u + 1) → Fin v) e,
        appendOccurrenceReply (Y := Y) (G := G) c₀ input H rm free (W := (S.working a).select index)
          A (items e) (pick e) (seed e))
      (cuts : ∀ e, WorkingCuts (extendedList Y newAtom (pick e)).core ((S.working a).controls.withItems (items e)))
      (chosen : ∀ e, appendOccurrenceCuts c₀ H rm free S a (items e) (pick e) (cuts e))
      (δ : ℝ), 0 < δ →
    ListReply (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b) A (fun e => extendedList Y newAtom (pick e))
      cuts seed (fun e => extendedGrowth G newGrowth (pick e)) fun _ => (S.good a).sets δ := by
  dsimp only
  intro rates seed lifts replies cuts chosen δ hδ
  exact appendReplyAt_of_rates c₀ input H rm free (S.working a) (S.on_subset a) (S.cuts a)
    (S.cuts_canonical a) (fun x hx => (S.fits a x hx).1) pick items paid on
    (reference.weaken (refines_replyReference (S.working a).controls reserve0) rfl)
    rates seed lifts replies cuts chosen ((S.good a).sets δ)
    (fun index used flags agree => S.replyAtLargerReserve a index used reserve0 enough reference angular carried flags agree δ hδ)

#print axioms appendReplyWithinAt_of_rates
#print axioms appendReplyAt_of_rates
#print axioms appendPreparedReply_of_rates

end Hilbert16.CleanRoom.PositiveAnalytic
namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.RateFamilyPreparation
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ e, ZeroCoefficientData (T.core e)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {G : Fin v → PacketRequest m n k b → ℝ}
  (c₀ : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)
  (free : rm.free = C.freeDomain)

local notation "op" => (fun o : Option (Fin s) => Option.elim o c₀ input)
local notation "newAtom" => analyticAtom H rm free
local notation "newGrowth" => analyticListGrowth H op G

/-- At the selected working controls the reserved room reads the analytic
operand windows and cleaned steps after the prescribed longer start.
Source: `04-calculus.tex:40–77,494–537,540–605,795–855`. -/
def PreparedAnalyticOccurrenceFit (O R : PacketRequest m n k b) (reserve : ℝ) (reserve0 : 0 ≤ reserve) : Prop :=
  (analyticSideWeight H rm op G R ≤ O.minimumSideWeight) ∧
  ∃ U : Set (ComplexSpace n), O.ordinary.larger ⊆ U ∧ AnalyticOperandReadsOnReference V H O R U reserve reserve0

/-- The selected probe schedule and the output's growth bound can be
paid by the same working request. The room guard is read at the
actual selected working controls.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,299–304,407–429`. -/
theorem exists_settled_analyticOccurrenceFit (O R : PacketRequest m n k b)
    {U : Set (ComplexSpace n)} {reserve : ℝ} {reserve0 : 0 ≤ reserve} {slack : ℝ}
    (schedule : ∃ settled : PacketRequest m n k b,
      O.SameBeforeCeiling settled ∧ LaterRequestExtension O settled ∧ settled.backstep = O.backstep ∧
      ∀ W : PacketRequest m n k b, ControlsIn settled W → W.backstep ≤ O.backstep + slack →
        AnalyticOperandReadsOnReference V H W R U reserve reserve0) :
    ∃ demand : PacketRequest m n k b,
      O.SameBeforeCeiling demand ∧ LaterRequestExtension O demand ∧ demand.backstep = O.backstep ∧
      ∀ W : PacketRequest m n k b, ControlsIn demand W → W.backstep ≤ O.backstep + slack →
        W.ordinary.larger ⊆ U →
        PreparedAnalyticOccurrenceFit (V := V) (G := G) c₀ input H rm W R reserve reserve0 := by
  obtain ⟨settled, same, later, backstep, read⟩ := schedule
  let weight := analyticSideWeight H rm op G R
  let demand := settled.raiseSideWeight weight
  have raised : settled.Refines demand := (settled.growthExtension_raiseSideWeight weight).refines
  have shape : settled.SameBeforeCeiling demand :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨demand, same.trans shape, ⟨later.1.trans raised, later.2⟩, backstep, ?_⟩
  intro W paid back room
  have side : weight ≤ demand.minimumSideWeight := le_max_right _ _
  exact ⟨side.trans paid.side, U, room, read W ((refines_iff.mp raised).1.trans paid) back⟩

#print axioms exists_settled_analyticOccurrenceFit

/-- The native probes of finitely many analytic occurrences can use one
settled request at the selected working cut. The common request keeps
the selected joins, ordinary room, and jet and Taylor orders.
Source: `03-separation.tex:91–147` and `04-calculus.tex:34–77,299–304,494–537`. -/
theorem exists_common_settled_analyticOccurrenceFits {Key : Type} (keys : Finset Key)
    (O : PacketRequest m n k b) (R : Key → PacketRequest m n k b)
    {U : Set (ComplexSpace n)} {reserve : ℝ} (reserve0 : 0 ≤ reserve)
    (room : O.ordinary.larger ⊆ U)
    (schedule : ∀ i ∈ keys, ∃ settled : PacketRequest m n k b,
      O.SameBeforeCeiling settled ∧ LaterRequestExtension O settled ∧ settled.backstep = O.backstep ∧
      ∀ W : PacketRequest m n k b, ControlsIn settled W → W.backstep ≤ O.backstep →
        AnalyticOperandReadsOnReference V H W (R i) U reserve reserve0) :
    ∃ common : PacketRequest m n k b,
      O.SameBeforeCeiling common ∧ LaterRequestExtension O common ∧ common.backstep = O.backstep ∧
      ∀ i ∈ keys, PreparedAnalyticOccurrenceFit (V := V) (G := G) c₀ input H rm common (R i) reserve reserve0 := by
  classical
  have localFits (i : keys) := exists_settled_analyticOccurrenceFit c₀ input H rm
    (V := V) (G := G) O (R i.val) (slack := 0) (by simpa only [add_zero] using schedule i.val i.property)
  choose demand same later backstep fit using localFits
  obtain ⟨common, shape, extension, back, pays⟩ :=
    exists_common_settledControls Finset.univ O demand (fun i _ => same i) (fun i _ => later i)
      (fun i _ => backstep i)
  have inside : common.ordinary.larger ⊆ U := ((refines_iff.mp extension.1).1.larger).trans room
  exact ⟨common, shape, extension, back, fun i hi =>
    fit ⟨i, hi⟩ common (pays ⟨i, hi⟩ (Finset.mem_univ _)) (by rw [back, add_zero]) inside⟩

#print axioms exists_common_settled_analyticOccurrenceFits

/-- A longer admitted reference supplies the occurrence at its working
cut. The old occurrences use the same cut and their existing seeds. -/
theorem appendOccurrenceReply_of_reference (isContext : (Y c₀).core = C)
    (isInput : ∀ e, (Y (input e)).core = T.core e)
    (marks : ∀ e, TerminalMarksFree (T.core e).toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((T.core e).backgroundAtlas l))
    (positive : ∀ e, (T.core e).tree.array.IsPositive)
    {u : ℕ} {W : ListRequest m n k u b} {ι : Type} {reserve needed : ℝ}
    (reserve0 : 0 ≤ reserve) (needed0 : 0 ≤ needed) (enough : needed ≤ reserve)
    (reference : ControlledPacketTests F b (replyReferenceRequest W.controls reserve reserve0) ι)
    (angular : reference.InAngularRooms) (carried : V.carrier.Carries reference)
    (R : PacketRequest m n k b) (q : Option (Fin v))
    (scheduled : q = none → PreparedAnalyticOccurrenceFit (V := V) (G := G) c₀ input H rm W.controls R needed needed0) :
    let A := reference.weaken (refines_replyReference W.controls reserve0) rfl
    ∀ E : ∀ i, PacketFlagEvaluation (extendedList Y newAtom q).core ((A.withItems R).test i),
      appendOccurrenceReply (Y := Y) (G := G) c₀ input H rm free (W := W) A R q E := by
  dsimp only
  intro E
  cases q with
  | some _ => exact trivial
  | none =>
    obtain ⟨side, U, inside, reads⟩ := scheduled rfl
    let fit := replyReference_mono W.controls needed0 reserve0 enough
    let earlier := reference.weaken fit rfl
    have latter (i : ι) : (reference.test i).workingAnchor - (W.controls.backstep + reserve) ≤
        (earlier.test i).workingAnchor - (W.controls.backstep + needed) :=
      sub_le_sub_left (add_le_add_right enough _) _
    exact analyticReplyAt_of_longerFamily V c₀ input H rm free G isContext isInput R (W := W)
      reads earlier (refines_replyReference W.controls needed0) inside
      (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular)
      ⟨fun i => (carried.tuned i).mono (latter i), carried.side_power,
        fun i t ht => carried.references i t ((latter i).trans_lt ht),
        carried.taylor.map (weakenTaylor fit rfl)⟩ side marks backgrounds positive E

set_option maxHeartbeats 1600000 in
/-- The selected old answer serves all occurrences of the enlarged list on
the literal restriction of the given longer family. Rates and gaps suffice
for the auxiliary list reply. Its final bounds are on the original tests.
Source: `03-separation.tex:91–112,142–205` and `04-calculus.tex:40–77,407–429,494–605`. -/
theorem appendReplyWithinFromAdmissionAt_withFloor (W : ListRequest m n k v b) {On : Set (Fin v) → Prop}
    (on_subset : ∀ P P', P' ⊆ P → On P → On P')
    (oldCuts : ∀ x, On {x} → WorkingCuts (Y x).core (W.member x))
    (canonical : ∀ x (on : On {x}) t ht, ((oldCuts x on).truncation t ht).terms =
      (sourcePrefixTruncation (Y x).core.tree t.sign t.band t.prefixValues t.budget).terms)
    (fits : ∀ x, On {x} → FitsAll (Y x).core W.controls.ordinary (W.member x))
    (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
    (marks : ∀ e, TerminalMarksFree (T.core e).toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((T.core e).backgroundAtlas l))
    (positive : ∀ e, (T.core e).tree.array.IsPositive)
    {N : ℕ} (pick : Fin (N + 1) → Option (Fin v)) (items : Fin (N + 1) → PacketRequest m n k b)
    (paid : ∀ e, appendOccurrencePaidAt c₀ input H W (items e) (pick e))
    (on : On {x | ∃ e o, appendOperand c₀ input (pick e) o = x}) {ι : Type} {reserve needed : ℝ}
    (reserve0 : 0 ≤ reserve) (needed0 : 0 ≤ needed) (enoughNew : needed ≤ reserve)
    (scheduled : ∀ e, pick e = none →
      PreparedAnalyticOccurrenceFit (V := V) (G := G) c₀ input H rm W.controls (items e) needed needed0)
    (reference : ControlledPacketTests F b (replyReferenceRequest W.controls reserve reserve0) ι)
    (angular : reference.InAngularRooms) (carried : V.carrier.Carries reference)
    (good : ℝ → Option (Fin m) → Set (Space (n + k))) {width : ℝ} (floor : ℝ)
    (oldReply : ∀ {u : ℕ} (index : Fin (u + 1) → Fin v) (used : On (range index))
      (active : range index ⊆ {x | ∃ e o, appendOperand c₀ input (pick e) o = x})
      (admitted : ControlledPacketTests F b (replyReferenceRequest W.controls reserve reserve0) ι),
      admitted.InAngularRooms → V.carrier.Carries admitted →
      let reading := admitted.weaken (refines_replyReference W.controls reserve0) rfl
      ∀ flags : ∀ x i, PacketFlagEvaluation (Y (index x)).core ((reading.withItems (W.items (index x))).test i),
        (∀ x y i, (flags x i).lift = (flags y i).lift) → ∀ δ : ℝ, 0 < δ →
        ∃ B : OwnEstimates (W.select index) reading (fun x => Y (index x)),
          (∀ e, floor ≤ (B.bounds e).sourcePrecision) ∧
          ListReplyWithinAt (W.select index) reading (fun x => Y (index x))
          (fun x => oldCuts (index x) (on_subset _ _ (singleton_subset_iff.mpr (mem_range_self x)) used))
          flags (fun x => G (index x)) (fun _ => good δ) width B) :
    let A := reference.weaken (refines_replyReference W.controls reserve0) rfl
    ∀ (seed : ∀ e i, PacketFlagEvaluation (extendedList Y newAtom (pick e)).core ((A.withItems (items e)).test i))
      (_lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
      (cuts : ∀ e, WorkingCuts (extendedList Y newAtom (pick e)).core (W.controls.withItems (items e)))
      (_chosen : ∀ e, appendOccurrenceCutsAt c₀ H rm free W oldCuts (items e) (pick e) (cuts e))
      (δ : ℝ), 0 < δ →
    ∃ J : OwnEstimates (⟨W.controls, items⟩ : ListRequest m n k (N + 1) b) A (fun e => extendedList Y newAtom (pick e)),
      (∀ e, min floor 1 / 2 ≤ (J.bounds e).sourcePrecision) ∧
      ListReplyWithinAt (⟨W.controls, items⟩ : ListRequest m n k (N + 1) b) A (fun e => extendedList Y newAtom (pick e))
      cuts seed (fun e => extendedGrowth G newGrowth (pick e)) (fun _ => good δ) width J := by
  dsimp only
  intro seed lifts cuts chosen δ hδ
  let short := refines_replyReference W.controls reserve0
  let A := reference.weaken short rfl
  let H₀ : RateThreshold m := ⟨[]⟩
  let growRef : OrdinaryRoomGrowth reference.test H₀ :=
    ordinaryRoomGrowth_nil_of_first_vertical reference (firstVerticalComparison_of_derivativeTaylor reference)
  let growA : OrdinaryRoomGrowth A.test H₀ :=
    ordinaryRoomGrowth_nil_of_first_vertical A (firstVerticalComparison_of_derivativeTaylor A)
  let numerical := rateGapInput reference H₀ CommonFar.nil growRef
  have numericalCarried : V.carrier.Carries numerical :=
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  have rates := rateGapInput_rates reference CommonFar.nil growRef
  have replyOnNumerical := appendReplyWithinAt_of_rates c₀ input H rm free W on_subset oldCuts canonical fits pick items paid on
    (numerical.weaken short rfl) rates seed lifts
    (fun index e => appendOccurrenceReply_of_reference c₀ input H rm free isContext isInput marks backgrounds positive
      (W := W.select index) reserve0 needed0 enoughNew numerical angular numericalCarried (items e)
      (pick e) (scheduled e) (seed e)) cuts chosen (good δ)
    (width := width) floor (fun index used active flags agrees => oldReply index used active numerical angular numericalCarried flags agrees δ hδ)
  obtain ⟨J, lower, within⟩ := replyOnNumerical
  exact ⟨namedEstimates (W := (⟨W.controls, items⟩ : ListRequest m n k (N + 1) b))
    (A := A) (G := H₀) (rates := CommonFar.nil) (growth := growA) J, lower,
    ListReplyWithinAt.of_rates (W := (⟨W.controls, items⟩ : ListRequest m n k (N + 1) b))
    (A := A) (H := H₀) (rates := CommonFar.nil) (growth := growA) within⟩

#print axioms appendReplyWithinFromAdmissionAt_withFloor

set_option maxHeartbeats 1600000 in
theorem appendReplyWithinFromAdmissionAt (W : ListRequest m n k v b) {On : Set (Fin v) → Prop}
    (on_subset : ∀ P P', P' ⊆ P → On P → On P')
    (oldCuts : ∀ x, On {x} → WorkingCuts (Y x).core (W.member x))
    (canonical : ∀ x (on : On {x}) t ht, ((oldCuts x on).truncation t ht).terms =
      (sourcePrefixTruncation (Y x).core.tree t.sign t.band t.prefixValues t.budget).terms)
    (fits : ∀ x, On {x} → FitsAll (Y x).core W.controls.ordinary (W.member x))
    (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
    (marks : ∀ e, TerminalMarksFree (T.core e).toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((T.core e).backgroundAtlas l))
    (positive : ∀ e, (T.core e).tree.array.IsPositive)
    {N : ℕ} (pick : Fin (N + 1) → Option (Fin v)) (items : Fin (N + 1) → PacketRequest m n k b)
    (paid : ∀ e, appendOccurrencePaidAt c₀ input H W (items e) (pick e))
    (on : On {x | ∃ e o, appendOperand c₀ input (pick e) o = x}) {ι : Type} {reserve needed : ℝ}
    (reserve0 : 0 ≤ reserve) (needed0 : 0 ≤ needed) (enoughNew : needed ≤ reserve)
    (scheduled : ∀ e, pick e = none →
      PreparedAnalyticOccurrenceFit (V := V) (G := G) c₀ input H rm W.controls (items e) needed needed0)
    (reference : ControlledPacketTests F b (replyReferenceRequest W.controls reserve reserve0) ι)
    (angular : reference.InAngularRooms) (carried : V.carrier.Carries reference)
    (good : ℝ → Option (Fin m) → Set (Space (n + k))) {width : ℝ}
    (oldReply : ∀ {u : ℕ} (index : Fin (u + 1) → Fin v) (used : On (range index))
      (admitted : ControlledPacketTests F b (replyReferenceRequest W.controls reserve reserve0) ι),
      admitted.InAngularRooms → V.carrier.Carries admitted →
      let reading := admitted.weaken (refines_replyReference W.controls reserve0) rfl
      ∀ flags : ∀ x i, PacketFlagEvaluation (Y (index x)).core ((reading.withItems (W.items (index x))).test i),
        (∀ x y i, (flags x i).lift = (flags y i).lift) → ∀ δ : ℝ, 0 < δ →
        ListReplyWithin (W.select index) reading (fun x => Y (index x))
          (fun x => oldCuts (index x) (on_subset _ _ (singleton_subset_iff.mpr (mem_range_self x)) used))
          flags (fun x => G (index x)) (fun _ => good δ) width) :
    let A := reference.weaken (refines_replyReference W.controls reserve0) rfl
    ∀ (seed : ∀ e i, PacketFlagEvaluation (extendedList Y newAtom (pick e)).core ((A.withItems (items e)).test i))
      (_lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
      (cuts : ∀ e, WorkingCuts (extendedList Y newAtom (pick e)).core (W.controls.withItems (items e)))
      (_chosen : ∀ e, appendOccurrenceCutsAt c₀ H rm free W oldCuts (items e) (pick e) (cuts e))
      (δ : ℝ), 0 < δ →
    ListReplyWithin (⟨W.controls, items⟩ : ListRequest m n k (N + 1) b) A (fun e => extendedList Y newAtom (pick e))
      cuts seed (fun e => extendedGrowth G newGrowth (pick e)) (fun _ => good δ) width := by
  intro A seed lifts cuts chosen δ hδ
  obtain ⟨J, _, read⟩ := appendReplyWithinFromAdmissionAt_withFloor c₀ input H rm free W
    on_subset oldCuts canonical fits isContext isInput marks backgrounds positive pick items paid on
    reserve0 needed0 enoughNew scheduled reference angular carried good (width := width) 0 (by
      intro u index used _ admitted rooms carriage reading flags agreed tolerance pos
      obtain ⟨B, read⟩ := oldReply index used admitted rooms carriage flags agreed tolerance pos
      exact ⟨B, fun e => (B.bounds e).sourcePrecision_positive.le, read⟩)
    seed lifts cuts chosen δ hδ
  exact ⟨J, read⟩

set_option maxHeartbeats 1600000 in
/-- The selected old answer serves all occurrences of the enlarged list on
the literal restriction of the given longer family. Rates and gaps suffice
for the auxiliary list reply. Its final bounds are on the original tests.
Source: `03-separation.tex:91–112,142–205` and `04-calculus.tex:40–77,407–429,494–605`. -/
theorem appendReplyFromAdmissionAt (W : ListRequest m n k v b) {On : Set (Fin v) → Prop}
    (on_subset : ∀ P P', P' ⊆ P → On P → On P')
    (oldCuts : ∀ x, On {x} → WorkingCuts (Y x).core (W.member x))
    (canonical : ∀ x (on : On {x}) t ht, ((oldCuts x on).truncation t ht).terms =
      (sourcePrefixTruncation (Y x).core.tree t.sign t.band t.prefixValues t.budget).terms)
    (fits : ∀ x, On {x} → FitsAll (Y x).core W.controls.ordinary (W.member x))
    (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
    (marks : ∀ e, TerminalMarksFree (T.core e).toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((T.core e).backgroundAtlas l))
    (positive : ∀ e, (T.core e).tree.array.IsPositive)
    {N : ℕ} (pick : Fin (N + 1) → Option (Fin v)) (items : Fin (N + 1) → PacketRequest m n k b)
    (paid : ∀ e, appendOccurrencePaidAt c₀ input H W (items e) (pick e))
    (on : On {x | ∃ e o, appendOperand c₀ input (pick e) o = x}) {ι : Type} {reserve needed : ℝ}
    (reserve0 : 0 ≤ reserve) (needed0 : 0 ≤ needed) (enoughNew : needed ≤ reserve)
    (scheduled : ∀ e, pick e = none →
      PreparedAnalyticOccurrenceFit (V := V) (G := G) c₀ input H rm W.controls (items e) needed needed0)
    (reference : ControlledPacketTests F b (replyReferenceRequest W.controls reserve reserve0) ι)
    (angular : reference.InAngularRooms) (carried : V.carrier.Carries reference)
    (good : ℝ → Option (Fin m) → Set (Space (n + k)))
    (oldReply : ∀ {u : ℕ} (index : Fin (u + 1) → Fin v) (used : On (range index))
      (admitted : ControlledPacketTests F b (replyReferenceRequest W.controls reserve reserve0) ι),
      admitted.InAngularRooms → V.carrier.Carries admitted →
      let reading := admitted.weaken (refines_replyReference W.controls reserve0) rfl
      ∀ flags : ∀ x i, PacketFlagEvaluation (Y (index x)).core ((reading.withItems (W.items (index x))).test i),
        (∀ x y i, (flags x i).lift = (flags y i).lift) → ∀ δ : ℝ, 0 < δ →
        ListReply (W.select index) reading (fun x => Y (index x))
          (fun x => oldCuts (index x) (on_subset _ _ (singleton_subset_iff.mpr (mem_range_self x)) used))
          flags (fun x => G (index x)) (fun _ => good δ)) :
    let A := reference.weaken (refines_replyReference W.controls reserve0) rfl
    ∀ (seed : ∀ e i, PacketFlagEvaluation (extendedList Y newAtom (pick e)).core ((A.withItems (items e)).test i))
      (_lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
      (cuts : ∀ e, WorkingCuts (extendedList Y newAtom (pick e)).core (W.controls.withItems (items e)))
      (_chosen : ∀ e, appendOccurrenceCutsAt c₀ H rm free W oldCuts (items e) (pick e) (cuts e))
      (δ : ℝ), 0 < δ →
    ListReply (⟨W.controls, items⟩ : ListRequest m n k (N + 1) b) A (fun e => extendedList Y newAtom (pick e))
      cuts seed (fun e => extendedGrowth G newGrowth (pick e)) fun _ => good δ :=
  appendReplyWithinFromAdmissionAt c₀ input H rm free W on_subset oldCuts canonical fits
    isContext isInput marks backgrounds positive pick items paid on reserve0 needed0 enoughNew scheduled
    reference angular carried good (width := W.controls.safeIntervalLength) oldReply

/-- Assemble the appended reply from the original answer’s admitted family. -/
theorem appendPreparedReply (S : PreparedListAnswers V Y G) (a : S.Answer)
    (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
    (marks : ∀ e, TerminalMarksFree (T.core e).toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((T.core e).backgroundAtlas l))
    (positive : ∀ e, (T.core e).tree.array.IsPositive)
    {N : ℕ} (pick : Fin (N + 1) → Option (Fin v)) (items : Fin (N + 1) → PacketRequest m n k b)
    (paid : ∀ e, appendOccurrencePaid c₀ input H S a (items e) (pick e))
    (on : S.On a {x | ∃ e o, appendOperand c₀ input (pick e) o = x}) {ι : Type} {reserve needed : ℝ}
    (reserve0 : 0 ≤ reserve) (enoughOld : S.reserve a ≤ reserve) (needed0 : 0 ≤ needed) (enoughNew : needed ≤ reserve)
    (scheduled : ∀ e, pick e = none →
      PreparedAnalyticOccurrenceFit (V := V) (G := G) c₀ input H rm (S.working a).controls (items e) needed needed0)
    (reference : ControlledPacketTests F b (replyReferenceRequest (S.working a).controls reserve reserve0) ι)
    (angular : reference.InAngularRooms) (carried : V.carrier.Carries reference) :
    let A := reference.weaken (refines_replyReference (S.working a).controls reserve0) rfl
    ∀ (seed : ∀ e i, PacketFlagEvaluation (extendedList Y newAtom (pick e)).core ((A.withItems (items e)).test i))
      (_lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
      (cuts : ∀ e, WorkingCuts (extendedList Y newAtom (pick e)).core ((S.working a).controls.withItems (items e)))
      (_chosen : ∀ e, appendOccurrenceCuts c₀ H rm free S a (items e) (pick e) (cuts e))
      (δ : ℝ), 0 < δ →
    ListReply (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b) A (fun e => extendedList Y newAtom (pick e))
      cuts seed (fun e => extendedGrowth G newGrowth (pick e)) fun _ => (S.good a).sets δ :=
  appendReplyFromAdmissionAt c₀ input H rm free (S.working a) (S.on_subset a) (S.cuts a) (S.cuts_canonical a)
    (fun x hx => (S.fits a x hx).1) isContext isInput marks backgrounds positive pick items paid on
    reserve0 needed0 enoughNew scheduled reference angular carried (S.good a).sets
    (fun index used admitted rooms carriage =>
      S.replyAtLargerReserve a index used reserve0 enoughOld admitted rooms carriage)

#print axioms appendReplyWithinFromAdmissionAt
#print axioms appendReplyFromAdmissionAt
#print axioms appendOccurrenceReply_of_reference
#print axioms appendPreparedReply

end Hilbert16.CleanRoom.PositiveAnalytic
namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ e, ZeroCoefficientData (T.core e)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {G : Fin v → PacketRequest m n k b → ℝ}
  (c₀ : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)
  (free : rm.free = C.freeDomain)

local notation "op" => (fun o : Option (Fin s) => Option.elim o c₀ input)
local notation "newAtom" => analyticAtom H rm free
local notation "newGrowth" => analyticListGrowth H op G

/-- An answer of the extended list keeps the selected old answer, the finite
items of its members, and the reserve for the analytic operation. -/
structure PreparedAppendAnswer (S : PreparedListAnswers V Y G) (w : ℕ) where
  inner : S.Answer
  items : Fin w → PacketRequest m n k b
  analyticReserve : ℝ
  analyticReserve_nonnegative : 0 ≤ analyticReserve

variable (S : PreparedListAnswers V Y G) (DS : PreparedListAnswerData V Y G)
  (place : Fin w → Option (Fin v))

def PreparedAppendAnswer.working (A : PreparedAppendAnswer S w) : ListRequest m n k w b :=
  ⟨(S.working A.inner).controls, A.items⟩

/-- The selected old answer supplies those operand occurrences which the
requested part of the list reads. -/
def appendReads (P : Set (Fin w)) : Set (Fin v) :=
  {x | ∃ e ∈ P, ∃ o, appendOperand c₀ input (place e) o = x}

/-- Later requests for an analytic occurrence pay its closed output
items on every operand. Retained old members keep their own items.
Source: `03-separation.tex:91–112,132–147,191–205`;
`04-calculus.tex:245–313,494–537`. -/
def preparedAppendAsked (R : PacketRequest m n k b) : Option (Fin v) → PacketRequest m n k b
  | none => memberRequest T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) ((analyticClosure H rm).next R)
  | some _ => R

private theorem preparedAppendAsked_joined
    {I R X : PacketRequest m n k b} {joins : Finset (Fin m)} (d : LaterDemands joins I R) :
    ∀ q : Option (Fin v), DemandsIn I X →
      (q = none → DemandsIn (memberRequest T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) I) X) →
      (∀ r ∈ (preparedAppendAsked H rm R q).normalizations, r ∉ X.normalizations →
        ∀ j ∈ joins, ∀ l, l ≤ j → r.exponent l = 0) ∧
      ∀ t ∈ (preparedAppendAsked H rm R q).transitions, t.band ∈ joins → t ∈ X.transitions
  | some _, own, _ => ⟨fun r h fresh => d.new_normalizations r h fun old => fresh (own.normalizations old),
      fun t h held => own.transitions t (d.joined t h held)⟩
  | none, own, old => by
    refine ⟨fun r h fresh => ?_, fun t ht held => ?_⟩
    · have hR : r ∈ R.normalizations := h
      exact d.new_normalizations r hR fun hI => fresh (own.normalizations hI)
    · have mem : t ∈ (memberRequest T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) ((analyticClosure H rm).next R)).transitions := ht
      obtain ⟨u, hu, band, keep⟩ :=
        memberRequest_transitions T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) ((analyticClosure H rm).next R) I t mem
      exact (old rfl).transitions t (keep (d.joined u hu (band ▸ held)))

open Classical in
private def preparedAppendReaders (P : Set (Fin w)) (x : Fin v) : List (Fin w) :=
  (List.finRange w).filter fun e => decide (e ∈ P ∧ ∃ o, appendOperand c₀ input (place e) o = x)

private theorem mem_preparedAppendReaders {P : Set (Fin w)} {x : Fin v} {e : Fin w} :
    e ∈ preparedAppendReaders c₀ input place P x ↔ e ∈ P ∧ ∃ o, appendOperand c₀ input (place e) o = x := by
  classical
  simp only [preparedAppendReaders, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

/-- Each old answer receives the finite union of the demands of the
occurrences that read it, retaining its earlier demands. -/
def preparedAppendGather (a : DS.Answer) (P : Set (Fin w))
    (R : ListRequest m n k w b) (controls : PacketRequest m n k b) : ListRequest m n k v b :=
  ⟨controls, fun x => gatherDemands ((DS.working a).items x)
    (fun e => preparedAppendAsked H rm (R.member e) (place e))
    (preparedAppendReaders c₀ input place P x)⟩

/-- The gathered finite items depend on the items of the occurrences
and their retained joins. In particular the ordinary room and the
numerical orders do not change the gathered items.
Source: `03-separation.tex:91–112,142–147,191–205` and
`04-calculus.tex:34–77,245–313`. -/
theorem preparedAppendGather_items (a : DS.Answer) (P : Set (Fin w))
    (R₀ R : ListRequest m n k w b) (base controls : PacketRequest m n k b)
    (joins : R.controls.retainedJoins = R₀.controls.retainedJoins)
    (items : ∀ e ∈ P, R.items e = R₀.items e) (x : Fin v) :
    (preparedAppendGather c₀ input H rm DS place a P R controls).items x =
      (preparedAppendGather c₀ input H rm DS place a P R₀ base).items x := by
  apply gatherDemands_congr
  intro e he X
  have here := (mem_preparedAppendReaders c₀ input place |>.mp he).1
  have same : (R₀.member e).SameListItems (R.member e) := by
    rw [ListRequest.member, ListRequest.member, items e here]
    exact PacketRequest.withItems_sameListItems joins
  have words : (R.member e).derivatives = (R₀.member e).derivatives := by
    change (R.items e).derivatives = (R₀.items e).derivatives
    rw [items e here]
  cases q : place e with
  | none =>
    simp only [preparedAppendAsked]
    have nextWords : ((analyticClosure H rm).next (R.member e)).derivatives =
        ((analyticClosure H rm).next (R₀.member e)).derivatives :=
      Finset.Subset.antisymm ((analyticClosure H rm).next_words words.subset)
        ((analyticClosure H rm).next_words words.symm.subset)
    exact joinDemands_congr X
      (memberRequest_listItems T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) ((analyticClosure H rm).next_listItems same))
      (memberRequest_words T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) nextWords)
  | some _ =>
    simp only [preparedAppendAsked]
    exact joinDemands_congr X same words

#print axioms preparedAppendGather_items

/-- The room fits the finite gathered operand asks. A copied occurrence
keeps its existing fit. For an analytic occurrence, closing its new
demands supplies the fit for every operand's expanded request.
Source: `03-separation.tex:91–112,142–147,191–205` and
`04-calculus.tex:34–77,245–313`. -/
theorem preparedAppendGather_fits (a : DS.Answer) (P : Set (Fin w))
    (R : ListRequest m n k w b) (controls : PacketRequest m n k b)
    (I : Fin w → PacketRequest m n k b)
    (paid : ∀ e ∈ P, appendOccurrencePaidAt c₀ input H (DS.working a) (I e) (place e))
    (closed : ∀ e ∈ P, place e = none → ClosedDemands (core H rm) (I e))
    (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
    (room : controls.ordinary.larger ⊆ R.controls.ordinary.larger)
    (fits : ∀ e ∈ P, OrdinaryRoomFits (extendedList Y newAtom (place e)).core
      (((DS.working a).controls.withItems (I e)).withRoom R.controls.ordinary) (R.member e)) :
    ∀ x, OrdinaryRoomFits (Y x).core (((DS.working a).member x).withRoom controls.ordinary)
      ((preparedAppendGather c₀ input H rm DS place a P R controls).member x) := by
  classical
  intro x
  let readers := preparedAppendReaders c₀ input place P x
  have gathered : OrdinaryRoomFits (Y x).core (((DS.working a).member x).withRoom controls.ordinary)
      (gatherDemands ((DS.working a).items x) (fun e => preparedAppendAsked H rm (R.member e) (place e)) readers) := by
    refine gatherDemands_fits _ readers
      ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩ ?_
    intro e he
    obtain ⟨here, o, rfl⟩ := (mem_preparedAppendReaders c₀ input place).mp he
    have fit := fits e here
    have payment := paid e here
    cases q : place e with
    | none =>
      rw [q] at fit payment
      have settled : OrdinaryRoomFits (core H rm) ((I e).withRoom controls.ordinary) (R.member e) :=
        fits_base fit ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩
          (closure_mono room)
      have expanded := (analyticClosure H rm).next_fits (closed e here q) settled
      have coreOf : (Y (op o)).core = C ∨ ∃ j, (Y (op o)).core = T.core j := by
        cases o with
        | none => exact Or.inl isContext
        | some j => exact Or.inr ⟨j, isInput j⟩
      exact memberRequest_fits H rm coreOf (payment o) expanded
    | some y =>
      rw [q] at fit payment
      have included := (refines_iff.mp payment).2
      exact fits_base fit ⟨included.labels, included.words, included.uses, included.transitions,
        included.normalizations, included.named⟩ (closure_mono room)
  exact fits_demands gathered ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩

#print axioms preparedAppendGather_fits

private theorem gatherDemands_words_subset {α : Type} (base : PacketRequest m n k b)
    (need : α → PacketRequest m n k b) (readers : List α)
    (words : ∀ e ∈ readers, (need e).derivatives ⊆ base.derivatives) :
    (gatherDemands base need readers).derivatives ⊆ base.derivatives := by
  induction readers with
  | nil => exact subset_rfl
  | cons e rest ih =>
    intro word present
    change word ∈ (gatherDemands base need rest).derivatives ∪ (need e).derivatives at present
    rcases Finset.mem_union.mp present with prior | this
    · exact ih (fun f hf => words f (List.mem_cons_of_mem _ hf)) prior
    · exact words e List.mem_cons_self this

/-- When a join is retained, every gathered operand word was paid at
the previous working request. Analytic expansion preserves the word
scope of the continuation at that join.
Source: `03-separation.tex:91–112,142–147` and
`04-calculus.tex:101–109,494–537,623–652`. -/
theorem preparedAppendGather_wordsKept (a : DS.Answer) (P : Set (Fin w))
    (R : ListRequest m n k w b) (controls : PacketRequest m n k b)
    (I : Fin w → PacketRequest m n k b)
    (paid : ∀ e ∈ P, appendOccurrencePaidAt c₀ input H (DS.working a) (I e) (place e))
    (later : ∀ e ∈ P, LaterRequestExtension ((DS.working a).controls.withItems (I e)) (R.member e))
    (words : ∀ e ∈ P, WordsKept ((DS.working a).controls.withItems (I e)) (R.member e)) (x : Fin v) :
    WordsKept ((DS.working a).member x) ((preparedAppendGather c₀ input H rm DS place a P R controls).member x) := by
  intro held
  refine gatherDemands_words_subset _ _ _ fun e reads => ?_
  obtain ⟨here, o, rfl⟩ := (mem_preparedAppendReaders c₀ input place).mp reads
  have kept : (R.member e).derivatives ⊆ (I e).derivatives := words e here held
  have old := paid e here
  cases h : place e with
  | none =>
    rw [h] at old
    have requested : (R.member e).derivatives = (I e).derivatives :=
      Finset.Subset.antisymm kept (later_withItems.mp (later e here)).2.words
    have expanded := memberRequest_words T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H)
      (R := I e) (R' := (analyticClosure H rm).next (R.member e)) requested
    change (memberRequest T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) ((analyticClosure H rm).next (R.member e))).derivatives ⊆
      ((DS.working a).items (Option.elim o c₀ input)).derivatives
    rw [expanded]
    exact (refines_iff.mp (old o)).2.words
  | some y =>
    rw [h] at old
    exact kept.trans (refines_iff.mp old).2.words

#print axioms preparedAppendGather_wordsKept

theorem preparedAppendGather_later (a : DS.Answer) (P : Set (Fin w))
    (R : ListRequest m n k w b) (controls : PacketRequest m n k b)
    (I : Fin w → PacketRequest m n k b)
    (paid : ∀ e ∈ P, appendOccurrencePaidAt c₀ input H (DS.working a) (I e) (place e))
    (later : ∀ e ∈ P, LaterRequestExtension ((DS.working a).controls.withItems (I e)) (R.member e))
    (numerical : LaterControls (DS.working a).controls controls) (x : Fin v) :
    LaterRequestExtension ((DS.working a).member x)
      ((preparedAppendGather c₀ input H rm DS place a P R controls).member x) := by
  refine later_withItems.mpr ⟨numerical, ?_⟩
  refine gatherDemands_later _ (preparedAppendReaders c₀ input place P x) fun e he => ?_
  obtain ⟨here, o, rfl⟩ := (mem_preparedAppendReaders c₀ input place).mp he
  have d := (later_withItems.mp (later e here)).2
  have h := paid e here
  cases q : place e with
  | none =>
    rw [q] at h
    have need := demands_of_member (refines_iff.mp (h o)).2
    have own := (refines_iff.mp (memberRequest_pays T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) (I e)).refines).2.trans need
    exact preparedAppendAsked_joined (v := v) H rm d none own (fun _ => need)
  | some x =>
    rw [q] at h
    have own := demands_withItems.mp (refines_iff.mp h).2
    exact preparedAppendAsked_joined H rm d (some x) own (fun impossible => by cases impossible)

theorem preparedAppendGather_reached (a a' : DS.Answer) (P : Set (Fin w))
    (R : ListRequest m n k w b) (controls : PacketRequest m n k b)
    (pays : ∀ x ∈ appendReads c₀ input place P, PaysFiniteRequest
      ((preparedAppendGather c₀ input H rm DS place a P R controls).member x) ((DS.working a').member x)) :
    ∀ e ∈ P, ∀ o, DemandsIn (preparedAppendAsked H rm (R.member e) (place e))
      ((DS.working a').items (appendOperand c₀ input (place e) o)) := by
  intro e he o
  let x := appendOperand c₀ input (place e) o
  have hx : x ∈ appendReads c₀ input place P := ⟨e, he, o, rfl⟩
  have contains : DemandsIn (preparedAppendAsked H rm (R.member e) (place e))
      ((preparedAppendGather c₀ input H rm DS place a P R controls).items x) :=
    gatherDemands_contains (base := (DS.working a).items x)
      (fun f => preparedAppendAsked H rm (R.member f) (place f)) (preparedAppendReaders c₀ input place P x)
      ((mem_preparedAppendReaders c₀ input place).mpr ⟨he, o, rfl⟩)
  exact contains.trans (demands_withItems.mp (refines_iff.mp (pays x hx).refines).2)

#print axioms preparedAppendGather_later
#print axioms preparedAppendGather_reached

/-- At the settled common controls, select the actual old answer for the
later demands before choosing any family. The gathered demands preserve
the transitions at every retained join. -/
theorem exists_preparedAppendOperandAnswer (a : S.Answer) (P : Set (Fin w))
    (R : ListRequest m n k w b) (controls : PacketRequest m n k b)
    (nonempty : P.Nonempty) (on : S.On a (appendReads c₀ input place P))
    (I : Fin w → PacketRequest m n k b)
    (paid : ∀ e ∈ P, appendOccurrencePaid c₀ input H S a (I e) (place e))
    (later : ∀ e ∈ P, LaterRequestExtension ((S.working a).controls.withItems (I e)) (R.member e))
    (words : ∀ e ∈ P, WordsKept ((S.working a).controls.withItems (I e)) (R.member e))
    (numerical : LaterControls (S.working a).controls controls) :
    let asks := preparedAppendGather c₀ input H rm S.answerData place a P R controls
    ∃ a', S.On a' (appendReads c₀ input place P) ∧
      (∀ x ∈ appendReads c₀ input place P, PaysFiniteRequest (asks.member x) ((S.working a').member x) ∧
        LaterRequestExtension ((S.working a).member x) ((S.working a').member x)) ∧
      (S.working a').controls.retainedJoins = controls.retainedJoins ∧
      (∀ e ∈ P, ∀ o, DemandsIn (preparedAppendAsked H rm (R.member e) (place e))
        ((S.working a').items (appendOperand c₀ input (place e) o))) ∧
      ((∀ x ∈ appendReads c₀ input place P,
        OrdinaryRoomFits (Y x).core (((S.working a).member x).withRoom controls.ordinary) (asks.member x)) →
        controls.ordinary.larger ⊆ (S.working a').controls.ordinary.larger ∧
        ∀ x ∈ appendReads c₀ input place P,
          OrdinaryRoomFits (Y x).core (((S.working a).member x).withRoom controls.ordinary)
            ((S.working a').member x)) := by
  obtain ⟨e, he⟩ := nonempty
  have inhabited : (appendReads c₀ input place P).Nonempty := ⟨_, e, he, none, rfl⟩
  let asks := preparedAppendGather c₀ input H rm S.answerData place a P R controls
  obtain ⟨a', on', each, joins, fits⟩ := S.later a _ asks inhabited on
    (fun x _ => preparedAppendGather_later c₀ input H rm S.answerData place a P R controls I paid later numerical x)
  exact ⟨a', on', each, joins,
    preparedAppendGather_reached c₀ input H rm S.answerData place a a' P R controls (fun x hx => (each x hx).1), fits⟩

#print axioms exists_preparedAppendOperandAnswer

/-- Select the gathered requests on the actual old answer at arbitrary
finite derivative words. The demand extension still preserves the
transitions at each retained join.
Source: `03-separation.tex:91–112,142–147,1211–1218`; `04-calculus.tex:34–40,417–429`. -/
theorem exists_preparedAppendOperandAnswer_forAllWords
    (select : S.LaterForAllWords) (a : S.Answer) (P : Set (Fin w))
    (R : ListRequest m n k w b) (controls : PacketRequest m n k b)
    (nonempty : P.Nonempty) (on : S.On a (appendReads c₀ input place P))
    (I : Fin w → PacketRequest m n k b)
    (paid : ∀ e ∈ P, appendOccurrencePaid c₀ input H S a (I e) (place e))
    (later : ∀ e ∈ P, LaterRequestExtension ((S.working a).controls.withItems (I e)) (R.member e))
    (numerical : LaterControls (S.working a).controls controls) :
    let asks := preparedAppendGather c₀ input H rm S.answerData place a P R controls
    ∃ a', S.On a' (appendReads c₀ input place P) ∧
      (∀ x ∈ appendReads c₀ input place P, PaysFiniteRequest (asks.member x) ((S.working a').member x) ∧
        LaterRequestExtension ((S.working a).member x) ((S.working a').member x)) ∧
      (S.working a').controls.retainedJoins = controls.retainedJoins ∧
      (∀ e ∈ P, ∀ o, DemandsIn (preparedAppendAsked H rm (R.member e) (place e))
        ((S.working a').items (appendOperand c₀ input (place e) o))) ∧
      ((∀ x ∈ appendReads c₀ input place P,
        OrdinaryRoomFits (Y x).core (((S.working a).member x).withRoom controls.ordinary) (asks.member x)) →
        controls.ordinary.larger ⊆ (S.working a').controls.ordinary.larger ∧
        ∀ x ∈ appendReads c₀ input place P,
          OrdinaryRoomFits (Y x).core (((S.working a).member x).withRoom controls.ordinary)
            ((S.working a').member x)) := by
  obtain ⟨e, he⟩ := nonempty
  have inhabited : (appendReads c₀ input place P).Nonempty := ⟨_, e, he, none, rfl⟩
  let asks := preparedAppendGather c₀ input H rm S.answerData place a P R controls
  obtain ⟨a', on', each, joins, fits⟩ := select a _ asks inhabited on
    (fun x _ => preparedAppendGather_later c₀ input H rm S.answerData place a P R controls I paid later numerical x)
  exact ⟨a', on', each, joins,
    preparedAppendGather_reached c₀ input H rm S.answerData place a a' P R controls (fun x hx => (each x hx).1), fits⟩

#print axioms exists_preparedAppendOperandAnswer_forAllWords

/-- Before a retained join is selected, the old list supplies one
numerical order bound for the gathered later asks with fixed items.
The selected answer under this bound has the same payment and fit
receipts used by the unbounded later assembly.
Source: `03-separation.tex:91–112,142–147,191–205` and
`04-calculus.tex:34–77,245–313,494–537`. -/
theorem exists_preparedAppendBoundedOperandAnswer (a : S.Answer) (P : Set (Fin w))
    (nonempty : P.Nonempty) (on : S.On a (appendReads c₀ input place P))
    (unjoined : (S.working a).controls.retainedJoins = ∅)
    (I : Fin w → PacketRequest m n k b)
    (paid : ∀ e ∈ P, appendOccurrencePaid c₀ input H S a (I e) (place e))
    (R₀ : ListRequest m n k w b) (limit : ℕ) :
    ∃ bound : ℕ, ∀ R : ListRequest m n k w b,
      R.controls.retainedJoins = R₀.controls.retainedJoins →
      (∀ e ∈ P, R.items e = R₀.items e) →
      R.controls.jetOrder ≤ limit → R.controls.taylorOrder ≤ limit →
      (∀ e ∈ P, LaterRequestExtension ((S.working a).controls.withItems (I e)) (R.member e)) →
      let asks := preparedAppendGather c₀ input H rm S.answerData place a P R R.controls
      ∃ a', S.On a' (appendReads c₀ input place P) ∧
        (∀ x ∈ appendReads c₀ input place P, PaysFiniteRequest (asks.member x) ((S.working a').member x) ∧
          LaterRequestExtension ((S.working a).member x) ((S.working a').member x)) ∧
        (S.working a').controls.retainedJoins = R.controls.retainedJoins ∧
        (∀ e ∈ P, ∀ o, DemandsIn (preparedAppendAsked H rm (R.member e) (place e))
          ((S.working a').items (appendOperand c₀ input (place e) o))) ∧
        ((∀ x ∈ appendReads c₀ input place P,
          OrdinaryRoomFits (Y x).core (((S.working a).member x).withRoom R.controls.ordinary) (asks.member x)) →
          R.controls.ordinary.larger ⊆ (S.working a').controls.ordinary.larger ∧
          ∀ x ∈ appendReads c₀ input place P,
            OrdinaryRoomFits (Y x).core (((S.working a).member x).withRoom R.controls.ordinary)
              ((S.working a').member x)) ∧
        (S.working a').controls.jetOrder ≤ bound ∧ (S.working a').controls.taylorOrder ≤ bound := by
  obtain ⟨e, he⟩ := nonempty
  have inhabited : (appendReads c₀ input place P).Nonempty := ⟨_, e, he, none, rfl⟩
  let base := preparedAppendGather c₀ input H rm S.answerData place a P R₀ R₀.controls
  obtain ⟨bound, select⟩ := S.later_bounded a _ inhabited on unjoined base limit
  refine ⟨bound, fun R joins items jet taylor later => ?_⟩
  let asks := preparedAppendGather c₀ input H rm S.answerData place a P R R.controls
  have numerical := (later_withItems.mp (later e he)).1
  have gathered := preparedAppendGather_later c₀ input H rm S.answerData place a P R R.controls I paid later numerical
  obtain ⟨a', on', each, retained, fits, jets, taylors⟩ := select asks joins
    (fun x _ => preparedAppendGather_items c₀ input H rm S.answerData place a P R₀ R R₀.controls R.controls joins items x)
    jet taylor (fun x _ => gathered x)
  exact ⟨a', on', each, retained,
    preparedAppendGather_reached c₀ input H rm S.answerData place a a' P R R.controls (fun x hx => (each x hx).1),
    fits, jets, taylors⟩

#print axioms exists_preparedAppendBoundedOperandAnswer

def appendOccurrenceFittedAt (D : PreparedListAnswerData V Y G) (a : D.Answer) : Option (Fin v) → PacketRequest m n k b → Prop
  | none, R => ClosedDemands (core H rm) R ∧ FitsAll (core H rm) (D.working a).controls.ordinary R
  | some x, R => ∀ h : D.On a {x}, CutsClosed (D.cuts a x h) R

abbrev appendOccurrenceFitted (a : S.Answer) : Option (Fin v) → PacketRequest m n k b → Prop :=
  appendOccurrenceFittedAt H rm S.answerData a

/-- The old answer covers the selected operands and supplies the paid
finite demands and fitted cuts for each selected occurrence. -/
def PreparedAppendAnswer.FittedOn (A : PreparedAppendAnswer S w) (P : Set (Fin w)) : Prop :=
  S.On A.inner (appendReads c₀ input place P) ∧ ∀ e ∈ P,
    appendOccurrencePaid c₀ input H S A.inner (A.items e) (place e) ∧
    appendOccurrenceFitted H rm S A.inner (place e) (A.items e)

def PreparedAppendAnswer.On (A : PreparedAppendAnswer S w) (P : Set (Fin w)) : Prop :=
  S.On A.inner (appendReads c₀ input place P) ∧ ∀ e ∈ P,
    appendOccurrencePaid c₀ input H S A.inner (A.items e) (place e) ∧
    appendOccurrenceFitted H rm S A.inner (place e) (A.items e) ∧
    (place e = none → PreparedAnalyticOccurrenceFit (V := V) (G := G) c₀ input H rm
      (S.working A.inner).controls (A.items e) A.analyticReserve A.analyticReserve_nonnegative)

theorem PreparedAppendAnswer.On.fitted {A : PreparedAppendAnswer S w} {P : Set (Fin w)}
    (on : PreparedAppendAnswer.On c₀ input H rm S place A P) :
    PreparedAppendAnswer.FittedOn c₀ input H rm S place A P :=
  ⟨on.1, fun e he => ⟨(on.2 e he).1, (on.2 e he).2.1⟩⟩

theorem PreparedAppendAnswer.FittedOn.mono {A : PreparedAppendAnswer S w} {P P' : Set (Fin w)}
    (on : PreparedAppendAnswer.FittedOn c₀ input H rm S place A P) (included : P' ⊆ P) :
    PreparedAppendAnswer.FittedOn c₀ input H rm S place A P' :=
  ⟨S.on_subset A.inner _ _ (by rintro x ⟨e, he, o, h⟩; exact ⟨e, included he, o, h⟩) on.1,
    fun e he => on.2 e (included he)⟩

theorem PreparedAppendAnswer.on_subset {A : PreparedAppendAnswer S w} {P P' : Set (Fin w)}
    (included : P' ⊆ P) (on : PreparedAppendAnswer.On c₀ input H rm S place A P) :
    PreparedAppendAnswer.On c₀ input H rm S place A P' :=
  ⟨S.on_subset A.inner _ _ (by rintro x ⟨e, he, o, h⟩; exact ⟨e, included he, o, h⟩) on.1,
    fun e he => on.2 e (included he)⟩

private theorem appendOperand_on {A : PreparedAppendAnswer S w} {e : Fin w}
    (on : PreparedAppendAnswer.On c₀ input H rm S place A {e}) :
    ∀ o, S.On A.inner {appendOperand c₀ input (place e) o} :=
  fun o => S.on_subset A.inner _ _ (singleton_subset_iff.mpr
    (show appendOperand c₀ input (place e) o ∈ appendReads c₀ input place {e} from ⟨e, rfl, o, rfl⟩)) on.1

private theorem appendFramePays (D : PreparedListAnswerData V Y G) (a : D.Answer) (R : PacketRequest m n k b)
    (paid : appendOccurrencePaidAt c₀ input H (D.working a) R none) : R.Refines ((D.working a).member c₀) :=
  (memberRequest_pays T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) R).refines.trans (paid none)

/-- The selected old answer supplies the old members' labels, words
and uses. Their transitions and normalizations are those of the later
ask. The analytic occurrence has the closed items of its own ask.
Source: `03-separation.tex:91–112,132–147,191–205`;
`04-calculus.tex:245–313,494–537`. -/
def preparedAppendLaterItems (W : ListRequest m n k v b) (R : PacketRequest m n k b) :
    Option (Fin v) → PacketRequest m n k b
  | none => (analyticClosure H rm).next R
  | some x => { W.items x with
      transitions := R.transitions
      normalizations := R.normalizations
      ordinaryDomainRequirements := R.ordinaryDomainRequirements }

/-- The selected working room fits the closed analytic demand. Its
inclusions pay the inherited domains from the old working room and the
new domains from the room of the ask.
Source: `03-separation.tex:91–112,142–147` and `04-calculus.tex:34–77,245–313`. -/
private theorem preparedAppendLaterFitsAll_of_fittedParent (A : PreparedAppendAnswer S w)
    (P : Set (Fin w)) (R : ListRequest m n k w b) (a' : S.Answer)
    (before : PreparedAppendAnswer.FittedOn c₀ input H rm S place A P)
    (pays : PaysControls R.controls (S.working a').controls)
    (advance : LaterControls (S.working A.inner).controls (S.working a').controls)
    (fits : ∀ e ∈ P, OrdinaryRoomFits (extendedList Y newAtom (place e)).core
      (((PreparedAppendAnswer.working S A).member e).withRoom R.controls.ordinary) (R.member e)) :
    ∀ e ∈ P, place e = none →
      FitsAll (core H rm) (S.working a').controls.ordinary ((analyticClosure H rm).next (R.member e)) := by
  intro e he q
  let room := (S.working a').controls.ordinary
  have old := (before.2 e he).2
  have requested := fits e he
  rw [q] at old requested
  have inherited : FitsAll (core H rm) room (A.items e) :=
    FitsAll.demands old.2 (closure_mono advance.controls.larger) subset_rfl (fun _ h => h) (fun _ h => h)
  have new : OrdinaryRoomFits (core H rm) ((A.items e).withRoom room) (R.member e) :=
    fits_base requested ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩
      (closure_mono pays.controls.larger)
  exact inherited.union ((analyticClosure H rm).next_fits old.1 new)

theorem preparedAppendLaterFitsAll_of_selected (A : PreparedAppendAnswer S w)
    (P : Set (Fin w)) (R : ListRequest m n k w b) (a' : S.Answer)
    (before : PreparedAppendAnswer.On c₀ input H rm S place A P)
    (pays : PaysControls R.controls (S.working a').controls)
    (advance : LaterControls (S.working A.inner).controls (S.working a').controls)
    (fits : ∀ e ∈ P, OrdinaryRoomFits (extendedList Y newAtom (place e)).core
      (((PreparedAppendAnswer.working S A).member e).withRoom R.controls.ordinary) (R.member e)) :
    ∀ e ∈ P, place e = none →
      FitsAll (core H rm) (S.working a').controls.ordinary ((analyticClosure H rm).next (R.member e)) :=
  preparedAppendLaterFitsAll_of_fittedParent c₀ input H rm free S place A P R a'
    (PreparedAppendAnswer.On.fitted c₀ input H rm S place before) pays advance fits

#print axioms preparedAppendLaterFitsAll_of_selected

/-- A paid later answer of the operands supplies the items, payment and
cut fit for each occurrence before the native probes are chosen.
Source: `03-separation.tex:91–112,142–147,191–205` and
`04-calculus.tex:34–77,245–313`. -/
theorem preparedAppendLaterData_of_selected (parent : ListRequest m n k w b)
    (P : Set (Fin w)) (R : ListRequest m n k w b) (a' : DS.Answer)
    (controls : PaysControls R.controls (DS.working a').controls)
    (previous : LaterControls parent.controls (DS.working a').controls)
    (later : ∀ e ∈ P, LaterRequestExtension (parent.member e) (R.member e))
    (reached : ∀ e ∈ P, ∀ o, DemandsIn (preparedAppendAsked H rm (R.member e) (place e))
      ((DS.working a').items (appendOperand c₀ input (place e) o)))
    (fit : ∀ e ∈ P, place e = none →
      FitsAll (core H rm) (DS.working a').controls.ordinary ((analyticClosure H rm).next (R.member e))) :
    let items := fun e => preparedAppendLaterItems H rm (DS.working a') (R.member e) (place e)
    let W : ListRequest m n k w b := ⟨(DS.working a').controls, items⟩
    (∀ e ∈ P, appendOccurrencePaidAt c₀ input H (DS.working a') (items e) (place e) ∧
      appendOccurrenceFittedAt H rm DS a' (place e) (items e)) ∧
      ∀ e ∈ P, PaysFiniteRequest (R.member e) (W.member e) ∧
        LaterRequestExtension (parent.member e) (W.member e) := by
  let I' (e : Fin w) := preparedAppendLaterItems H rm (DS.working a') (R.member e) (place e)
  have oldItems (e : Fin w) (he : e ∈ P) (x : Fin v) (atOld : place e = some x) :
      DemandsIn (R.member e) ((DS.working a').items x) := by
    have read := reached e he none
    rw [atOld] at read
    exact read
  have contains (e : Fin w) (he : e ∈ P) : DemandsIn (R.member e) (I' e) ∧
      (I' e).transitions = (R.member e).transitions ∧ (I' e).normalizations = (R.member e).normalizations := by
    rcases q : place e with _ | x
    · have h := (refines_iff.mp ((analyticClosure H rm).next_pays (R.member e)).refines).2
      simpa only [I', q, preparedAppendLaterItems] using
        (show DemandsIn (R.member e) ((analyticClosure H rm).next (R.member e)) ∧
          ((analyticClosure H rm).next (R.member e)).transitions = (R.member e).transitions ∧
          ((analyticClosure H rm).next (R.member e)).normalizations = (R.member e).normalizations from
          ⟨h, (analyticClosure H rm).next_transitions _, (analyticClosure H rm).next_normalizations _⟩)
    · have read := oldItems e he x q
      refine ⟨?_, ?_, ?_⟩
      · simp only [I', q, preparedAppendLaterItems]
        exact ⟨read.labels, read.words, read.uses, fun _ h => h, subset_rfl, fun _ h => h⟩
      · simp only [I', q, preparedAppendLaterItems]
      · simp only [I', q, preparedAppendLaterItems]
  refine ⟨?_, ?_⟩
  · intro e he
    rcases q : place e with _ | x
    · change appendOccurrencePaidAt c₀ input H (DS.working a') (I' e) none ∧
        appendOccurrenceFittedAt H rm DS a' none (I' e)
      simp only [I', q, preparedAppendLaterItems, appendOccurrenceFittedAt]
      refine ⟨fun o => ?_, (analyticClosure H rm).next_closed _ _, fit e he q⟩
      have read := reached e he o
      rw [q] at read
      have c := controls.controls
      exact refines_member ⟨c.joins, c.side, c.angle, c.jet, c.taylor, c.backstep, c.smaller, c.larger⟩ read
    · have read := oldItems e he x q
      change appendOccurrencePaidAt c₀ input H (DS.working a') (I' e) (some x) ∧
        appendOccurrenceFittedAt H rm DS a' (some x) (I' e)
      simp only [I', q, preparedAppendLaterItems, appendOccurrenceFittedAt]
      exact ⟨DemandsIn.refines ⟨subset_rfl, subset_rfl, fun _ h => h, read.transitions,
        read.normalizations, read.named⟩, fun single => cutsClosed_of_uses (DS.cuts a' x single) fun _ h => h⟩
  · intro e he
    obtain ⟨inside, transitions, normalizations⟩ := contains e he
    have slots : DemandsIn (R.items e) (I' e) :=
      ⟨inside.labels, inside.words, inside.uses, inside.transitions, inside.normalizations, inside.named⟩
    have original := (later_withItems.mp (later e he)).2
    refine ⟨pays_iff.mpr ⟨controls.withItems, ?_⟩, later_withItems.mpr ⟨previous,
      ⟨original.toDemandsIn.trans slots, fun r h fresh => ?_, fun t h held => ?_⟩⟩⟩
    · exact ⟨inside.labels, inside.words, inside.uses, inside.transitions, inside.normalizations, inside.named⟩
    · exact original.new_normalizations r (normalizations ▸ h) fresh
    · exact original.joined t (transitions ▸ h) held

#print axioms preparedAppendLaterData_of_selected

/-- A paid later answer of the operands supplies the appended answer
with its own items and the exact operand truncations. The ordinary room
and the analytic schedule are checked at the selected working request. -/
theorem preparedAppendLaterAnswer_of_selected (A : PreparedAppendAnswer S w)
    (P : Set (Fin w)) (R : ListRequest m n k w b) (a' : S.Answer)
    (on : S.On a' (appendReads c₀ input place P))
    (controls : PaysControls R.controls (S.working a').controls)
    (previous : LaterControls (S.working A.inner).controls (S.working a').controls)
    (later : ∀ e ∈ P, LaterRequestExtension ((PreparedAppendAnswer.working S A).member e) (R.member e))
    (reached : ∀ e ∈ P, ∀ o, DemandsIn (preparedAppendAsked H rm (R.member e) (place e))
      ((S.working a').items (appendOperand c₀ input (place e) o)))
    {reserve : ℝ} (reserve0 : 0 ≤ reserve)
    (fit : ∀ e ∈ P, place e = none →
      FitsAll (core H rm) (S.working a').controls.ordinary ((analyticClosure H rm).next (R.member e)))
    (scheduled : ∀ e ∈ P, place e = none →
      PreparedAnalyticOccurrenceFit (V := V) (G := G) c₀ input H rm
        (S.working a').controls ((analyticClosure H rm).next (R.member e)) reserve reserve0) :
    let next : PreparedAppendAnswer S w :=
      ⟨a', fun e => preparedAppendLaterItems H rm (S.working a') (R.member e) (place e), reserve, reserve0⟩
    PreparedAppendAnswer.On c₀ input H rm S place next P ∧
      ∀ e ∈ P, PaysFiniteRequest (R.member e) ((PreparedAppendAnswer.working S next).member e) ∧
        LaterRequestExtension ((PreparedAppendAnswer.working S A).member e) ((PreparedAppendAnswer.working S next).member e) := by
  obtain ⟨data, demand⟩ :=
    preparedAppendLaterData_of_selected c₀ input H rm S.answerData place (PreparedAppendAnswer.working S A) P R a' controls previous later reached fit
  refine ⟨⟨on, fun e he => ⟨(data e he).1, (data e he).2, ?_⟩⟩, demand⟩
  intro q
  simpa only [q, preparedAppendLaterItems] using scheduled e he q

#print axioms preparedAppendLaterAnswer_of_selected

/-- The selected later answer carries the ordinary fit over the old output
demands. An analytic occurrence reads the fit of its closed demands. An
old occurrence reads its coefficient and item domains from its selected
operand answer and keeps the ordinary domains named in its ask.
Source: `03-separation.tex:91–112,142–147,191–205` and
`04-calculus.tex:34–77,245–313`. -/
theorem preparedAppendLaterRoom_of_selected (A A' : PreparedAppendAnswer S w)
    (P : Set (Fin w)) (R : ListRequest m n k w b)
    (before : PreparedAppendAnswer.On c₀ input H rm S place A P)
    (after : PreparedAppendAnswer.On c₀ input H rm S place A' P)
    (items : ∀ e ∈ P, A'.items e = preparedAppendLaterItems H rm (S.working A'.inner) (R.member e) (place e))
    (fits : ∀ e ∈ P, OrdinaryRoomFits (extendedList Y newAtom (place e)).core
      (((PreparedAppendAnswer.working S A).member e).withRoom R.controls.ordinary) (R.member e))
    (kept : R.controls.ordinary.larger ⊆ (S.working A'.inner).controls.ordinary.larger) :
    ∀ e ∈ P, OrdinaryRoomFits (extendedList Y newAtom (place e)).core
      (((PreparedAppendAnswer.working S A).member e).withRoom R.controls.ordinary)
      ((PreparedAppendAnswer.working S A').member e) := by
  intro e he
  let base := ((PreparedAppendAnswer.working S A).member e).withRoom R.controls.ordinary
  have asks := fits e he
  have result : OrdinaryRoomFits (extendedList Y newAtom (place e)).core base (A'.items e) := by
    cases q : place e with
    | none =>
      have closed := (before.2 e he).2.1
      rw [q] at closed asks
      rw [items e he, q, preparedAppendLaterItems]
      have simple : OrdinaryRoomFits (core H rm) ((A.items e).withRoom R.controls.ordinary) (R.member e) :=
        fits_base asks ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩ subset_rfl
      exact fits_base ((analyticClosure H rm).next_fits closed.1 simple)
        ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩ subset_rfl
    | some x =>
      have single := appendOperand_on c₀ input H rm S place
        (PreparedAppendAnswer.on_subset c₀ input H rm S place (singleton_subset_iff.mpr he) after) none
      rw [q] at single
      have paid := (after.2 e he).1
      rw [q] at paid asks
      have demands := (refines_iff.mp paid).2
      have all : FitsAll (Y x).core R.controls.ordinary (A'.items e) :=
        FitsAll.demands (S := (S.working A'.inner).member x) (S.fits A'.inner x single).1
          (closure_mono kept) demands.labels demands.uses demands.transitions
      refine all.over ?_
      intro U present fresh
      rw [items e he, q, preparedAppendLaterItems] at present
      exact asks.2.1 U present fresh
  exact fits_demands result ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩

#print axioms preparedAppendLaterRoom_of_selected

private theorem preparedAppendLater_of_fittedSelection (A : PreparedAppendAnswer S w)
    (P : Set (Fin w)) (R : ListRequest m n k w b) (a' : S.Answer)
    (before : PreparedAppendAnswer.On c₀ input H rm S place A P)
    (on : S.On a' (appendReads c₀ input place P))
    (pays : PaysControls R.controls (S.working a').controls)
    (previous : LaterControls (S.working A.inner).controls (S.working a').controls)
    (joins : (S.working a').controls.retainedJoins = R.controls.retainedJoins)
    (later : ∀ e ∈ P, LaterRequestExtension ((PreparedAppendAnswer.working S A).member e) (R.member e))
    (reached : ∀ e ∈ P, ∀ o, DemandsIn (preparedAppendAsked H rm (R.member e) (place e))
      ((S.working a').items (appendOperand c₀ input (place e) o)))
    (fits : ∀ e ∈ P, OrdinaryRoomFits (extendedList Y newAtom (place e)).core
      (((PreparedAppendAnswer.working S A).member e).withRoom R.controls.ordinary) (R.member e))
    (kept : R.controls.ordinary.larger ⊆ (S.working a').controls.ordinary.larger)
    (reserve : ℝ) (reserve0 : 0 ≤ reserve)
    (scheduled : ∀ e ∈ P, place e = none →
      PreparedAnalyticOccurrenceFit (V := V) (G := G) c₀ input H rm
        (S.working a').controls ((analyticClosure H rm).next (R.member e)) reserve reserve0) :
    let next : PreparedAppendAnswer S w :=
      ⟨a', fun e => preparedAppendLaterItems H rm (S.working a') (R.member e) (place e), reserve, reserve0⟩
    PreparedAppendAnswer.On c₀ input H rm S place next P ∧
      (PreparedAppendAnswer.working S next).controls.retainedJoins = R.controls.retainedJoins ∧
      R.controls.ordinary.larger ⊆ (PreparedAppendAnswer.working S next).controls.ordinary.larger ∧
      ∀ e ∈ P, PaysFiniteRequest (R.member e) ((PreparedAppendAnswer.working S next).member e) ∧
        LaterRequestExtension ((PreparedAppendAnswer.working S A).member e)
          ((PreparedAppendAnswer.working S next).member e) ∧
        OrdinaryRoomFits (extendedList Y newAtom (place e)).core
          (((PreparedAppendAnswer.working S A).member e).withRoom (S.working a').controls.ordinary)
          ((PreparedAppendAnswer.working S next).member e) := by
  have fitAll := preparedAppendLaterFitsAll_of_selected c₀ input H rm free S place A P R a'
    before pays previous fits
  obtain ⟨after, output⟩ := preparedAppendLaterAnswer_of_selected c₀ input H rm S place A P R a'
    on pays previous later reached reserve0 fitAll scheduled
  have actualFit := preparedAppendLaterRoom_of_selected c₀ input H rm free S place A _ P R
    before after (fun _ _ => rfl) fits kept
  refine ⟨after, joins, kept, fun e he => ⟨(output e he).1, (output e he).2, ?_⟩⟩
  exact fits_base (actualFit e he) ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩
    (closure_mono pays.controls.larger)

private theorem exists_preparedAppendOperandAnswer_of_fittedAsk (A : PreparedAppendAnswer S w)
    (P : Set (Fin w)) (R : ListRequest m n k w b) (controls : PacketRequest m n k b)
    (nonempty : P.Nonempty) (before : PreparedAppendAnswer.FittedOn c₀ input H rm S place A P)
    (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
    (later : ∀ e ∈ P, LaterRequestExtension ((PreparedAppendAnswer.working S A).member e) (R.member e))
    (words : ∀ e ∈ P, WordsKept ((PreparedAppendAnswer.working S A).member e) (R.member e))
    (advance : LaterControls (S.working A.inner).controls controls)
    (pays : PaysControls R.controls controls)
    (joins : controls.retainedJoins = R.controls.retainedJoins)
    (keeps : R.controls.ordinary.larger ⊆ controls.ordinary.larger)
    (fits : ∀ e ∈ P, OrdinaryRoomFits (extendedList Y newAtom (place e)).core
      (((PreparedAppendAnswer.working S A).member e).withRoom R.controls.ordinary) (R.member e)) :
    ∃ a' : S.Answer, S.On a' (appendReads c₀ input place P) ∧
      PaysControls controls (S.working a').controls ∧
      LaterControls (S.working A.inner).controls (S.working a').controls ∧
      (S.working a').controls.retainedJoins = R.controls.retainedJoins ∧
      R.controls.ordinary.larger ⊆ (S.working a').controls.ordinary.larger ∧
      ∀ e ∈ P, ∀ o, DemandsIn (preparedAppendAsked H rm (R.member e) (place e))
        ((S.working a').items (appendOperand c₀ input (place e) o)) := by
  have paid e he := (before.2 e he).1
  have closed (e : Fin w) (he : e ∈ P) (h : place e = none) : ClosedDemands (core H rm) (A.items e) := by
    have fitted := (before.2 e he).2
    rw [h] at fitted
    exact fitted.1
  have gathered := preparedAppendGather_fits c₀ input H rm free S.answerData place A.inner P R controls A.items
    paid closed isContext isInput pays.controls.larger fits
  obtain ⟨a', on', each, hjoins, reached, room⟩ :=
    exists_preparedAppendOperandAnswer c₀ input H rm S place A.inner P R controls nonempty before.1 A.items paid later words advance
  obtain ⟨e, he⟩ := nonempty
  let x := appendOperand c₀ input (place e) none
  have observed := each x ⟨e, he, none, rfl⟩
  have common : PaysControls controls (S.working a').controls := (pays_iff.mp observed.1).1.of_withItems
  have extended : LaterControls (S.working A.inner).controls (S.working a').controls :=
    (later_withItems.mp observed.2).1
  exact ⟨a', on', common, extended, hjoins.trans joins, keeps.trans (room (fun x _ => gathered x)).1, reached⟩

/-- A fitted later ask selects one actual operand answer at the asked
ordinary room. It supplies the appended demands and their fit before the
analytic probe schedule is chosen.
Source: `03-separation.tex:91–112,142–147,191–205` and
`04-calculus.tex:34–77,245–313,494–537`. -/
theorem exists_preparedAppendLaterData_of_fittedParent (A : PreparedAppendAnswer S w)
    (P : Set (Fin w)) (R : ListRequest m n k w b) (controls : PacketRequest m n k b)
    (nonempty : P.Nonempty) (before : PreparedAppendAnswer.FittedOn c₀ input H rm S place A P)
    (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
    (later : ∀ e ∈ P, LaterRequestExtension ((PreparedAppendAnswer.working S A).member e) (R.member e))
    (words : ∀ e ∈ P, WordsKept ((PreparedAppendAnswer.working S A).member e) (R.member e))
    (advance : LaterControls (S.working A.inner).controls controls)
    (pays : PaysControls R.controls controls)
    (joins : controls.retainedJoins = R.controls.retainedJoins)
    (keeps : R.controls.ordinary.larger ⊆ controls.ordinary.larger)
    (fits : ∀ e ∈ P, OrdinaryRoomFits (extendedList Y newAtom (place e)).core
      (((PreparedAppendAnswer.working S A).member e).withRoom R.controls.ordinary) (R.member e)) :
    ∃ a' : S.Answer, S.On a' (appendReads c₀ input place P) ∧
      (S.working a').controls.retainedJoins = R.controls.retainedJoins ∧
      (S.working a').controls.ordinary.larger = R.controls.ordinary.larger ∧
      let items := fun e => preparedAppendLaterItems H rm (S.working a') (R.member e) (place e)
      let W : ListRequest m n k w b := ⟨(S.working a').controls, items⟩
      (∀ e ∈ P, appendOccurrencePaid c₀ input H S a' (items e) (place e) ∧
        appendOccurrenceFitted H rm S a' (place e) (items e)) ∧
      ∀ e ∈ P, PaysFiniteRequest (R.member e) (W.member e) ∧
        LaterRequestExtension ((PreparedAppendAnswer.working S A).member e) (W.member e) := by
  obtain ⟨a', on', common, previous, retained, kept, reached⟩ :=
    exists_preparedAppendOperandAnswer_of_fittedAsk c₀ input H rm free S place A P R controls nonempty before isContext
      isInput later words advance pays joins keeps fits
  have outputPays := pays.trans common
  have fitAll := preparedAppendLaterFitsAll_of_fittedParent c₀ input H rm free S place A P R a'
    before outputPays previous fits
  exact ⟨a', on', retained, Subset.antisymm outputPays.controls.larger kept,
    preparedAppendLaterData_of_selected c₀ input H rm S.answerData place (PreparedAppendAnswer.working S A) P R a' outputPays previous later reached fitAll⟩

#print axioms exists_preparedAppendLaterData_of_fittedParent

theorem exists_preparedAppendLaterData_of_fittedAsk (A : PreparedAppendAnswer S w)
    (P : Set (Fin w)) (R : ListRequest m n k w b) (controls : PacketRequest m n k b)
    (nonempty : P.Nonempty) (before : PreparedAppendAnswer.On c₀ input H rm S place A P)
    (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
    (later : ∀ e ∈ P, LaterRequestExtension ((PreparedAppendAnswer.working S A).member e) (R.member e))
    (words : ∀ e ∈ P, WordsKept ((PreparedAppendAnswer.working S A).member e) (R.member e))
    (advance : LaterControls (S.working A.inner).controls controls)
    (pays : PaysControls R.controls controls)
    (joins : controls.retainedJoins = R.controls.retainedJoins)
    (keeps : R.controls.ordinary.larger ⊆ controls.ordinary.larger)
    (fits : ∀ e ∈ P, OrdinaryRoomFits (extendedList Y newAtom (place e)).core
      (((PreparedAppendAnswer.working S A).member e).withRoom R.controls.ordinary) (R.member e)) :
    ∃ a' : S.Answer, S.On a' (appendReads c₀ input place P) ∧
      (S.working a').controls.retainedJoins = R.controls.retainedJoins ∧
      (S.working a').controls.ordinary.larger = R.controls.ordinary.larger ∧
      let items := fun e => preparedAppendLaterItems H rm (S.working a') (R.member e) (place e)
      let W : ListRequest m n k w b := ⟨(S.working a').controls, items⟩
      (∀ e ∈ P, appendOccurrencePaid c₀ input H S a' (items e) (place e) ∧
        appendOccurrenceFitted H rm S a' (place e) (items e)) ∧
      ∀ e ∈ P, PaysFiniteRequest (R.member e) (W.member e) ∧
        LaterRequestExtension ((PreparedAppendAnswer.working S A).member e) (W.member e) :=
  exists_preparedAppendLaterData_of_fittedParent c₀ input H rm free S place A P R controls nonempty
    (PreparedAppendAnswer.On.fitted c₀ input H rm S place before) isContext isInput later words advance pays joins keeps fits

#print axioms exists_preparedAppendLaterData_of_fittedAsk

/-- Choose the old operand answer for a fitted later ask before
supplying the analytic occurrence schedule. The continuation uses that
answer's exact working request and retains its transition cuts.
Source: `03-separation.tex:91–112,142–147,191–205` and
`04-calculus.tex:34–77,245–313,494–537`. -/
theorem exists_preparedAppendLaterAnswer_of_fittedAsk (A : PreparedAppendAnswer S w)
    (P : Set (Fin w)) (R : ListRequest m n k w b) (controls : PacketRequest m n k b)
    (nonempty : P.Nonempty) (before : PreparedAppendAnswer.On c₀ input H rm S place A P)
    (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
    (later : ∀ e ∈ P, LaterRequestExtension ((PreparedAppendAnswer.working S A).member e) (R.member e))
    (words : ∀ e ∈ P, WordsKept ((PreparedAppendAnswer.working S A).member e) (R.member e))
    (advance : LaterControls (S.working A.inner).controls controls)
    (pays : PaysControls R.controls controls)
    (joins : controls.retainedJoins = R.controls.retainedJoins)
    (keeps : R.controls.ordinary.larger ⊆ controls.ordinary.larger)
    (fits : ∀ e ∈ P, OrdinaryRoomFits (extendedList Y newAtom (place e)).core
      (((PreparedAppendAnswer.working S A).member e).withRoom R.controls.ordinary) (R.member e)) :
    ∃ a' : S.Answer, S.On a' (appendReads c₀ input place P) ∧
      PaysControls controls (S.working a').controls ∧
      (∀ e ∈ P, ∀ o, DemandsIn (preparedAppendAsked H rm (R.member e) (place e))
        ((S.working a').items (appendOperand c₀ input (place e) o))) ∧
      ∀ (reserve : ℝ) (reserve0 : 0 ≤ reserve),
        (∀ e ∈ P, place e = none → PreparedAnalyticOccurrenceFit (V := V) (G := G) c₀ input H rm
          (S.working a').controls ((analyticClosure H rm).next (R.member e)) reserve reserve0) →
        let next : PreparedAppendAnswer S w :=
          ⟨a', fun e => preparedAppendLaterItems H rm (S.working a') (R.member e) (place e), reserve, reserve0⟩
        PreparedAppendAnswer.On c₀ input H rm S place next P ∧
          (PreparedAppendAnswer.working S next).controls.retainedJoins = R.controls.retainedJoins ∧
          R.controls.ordinary.larger ⊆ (PreparedAppendAnswer.working S next).controls.ordinary.larger ∧
          ∀ e ∈ P, PaysFiniteRequest (R.member e) ((PreparedAppendAnswer.working S next).member e) ∧
            LaterRequestExtension ((PreparedAppendAnswer.working S A).member e)
              ((PreparedAppendAnswer.working S next).member e) ∧
            OrdinaryRoomFits (extendedList Y newAtom (place e)).core
              (((PreparedAppendAnswer.working S A).member e).withRoom (S.working a').controls.ordinary)
              ((PreparedAppendAnswer.working S next).member e) := by
  obtain ⟨a', on', common, extended, retained, kept, reached⟩ :=
    exists_preparedAppendOperandAnswer_of_fittedAsk c₀ input H rm free S place A P R controls nonempty
      (PreparedAppendAnswer.On.fitted c₀ input H rm S place before) isContext isInput later words advance pays joins keeps fits
  exact ⟨a', on', common, reached,
    preparedAppendLater_of_fittedSelection c₀ input H rm free S place A P R a'
      before on' (pays.trans common) extended retained later reached fits kept⟩

#print axioms exists_preparedAppendLaterAnswer_of_fittedAsk

private theorem exists_preparedAppendBoundedOperandAnswer_of_fittedAsk (A : PreparedAppendAnswer S w)
    (P : Set (Fin w)) (nonempty : P.Nonempty) (before : PreparedAppendAnswer.On c₀ input H rm S place A P)
    (unjoined : (PreparedAppendAnswer.working S A).controls.retainedJoins = ∅)
    (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
    (R₀ : ListRequest m n k w b) (limit : ℕ) :
    ∃ bound : ℕ, ∀ R : ListRequest m n k w b,
      R.controls.retainedJoins = R₀.controls.retainedJoins →
      (∀ e ∈ P, R.items e = R₀.items e) →
      R.controls.jetOrder ≤ limit → R.controls.taylorOrder ≤ limit →
      (∀ e ∈ P, LaterRequestExtension ((PreparedAppendAnswer.working S A).member e) (R.member e)) →
      (∀ e ∈ P, OrdinaryRoomFits (extendedList Y newAtom (place e)).core
        (((PreparedAppendAnswer.working S A).member e).withRoom R.controls.ordinary) (R.member e)) →
      ∃ a' : S.Answer, S.On a' (appendReads c₀ input place P) ∧
        PaysControls R.controls (S.working a').controls ∧
        LaterControls (S.working A.inner).controls (S.working a').controls ∧
        (S.working a').controls.retainedJoins = R.controls.retainedJoins ∧
        R.controls.ordinary.larger ⊆ (S.working a').controls.ordinary.larger ∧
        (∀ e ∈ P, ∀ o, DemandsIn (preparedAppendAsked H rm (R.member e) (place e))
          ((S.working a').items (appendOperand c₀ input (place e) o))) ∧
        (S.working a').controls.jetOrder ≤ bound ∧ (S.working a').controls.taylorOrder ≤ bound := by
  have paid e he := (before.2 e he).1
  have closed (e : Fin w) (he : e ∈ P) (h : place e = none) : ClosedDemands (core H rm) (A.items e) := by
    have fitted := (before.2 e he).2.1
    rw [h] at fitted
    exact fitted.1
  obtain ⟨bound, select⟩ := exists_preparedAppendBoundedOperandAnswer c₀ input H rm S place A.inner P
    nonempty before.1 unjoined A.items paid R₀ limit
  refine ⟨bound, fun R joins items jet taylor later fits => ?_⟩
  obtain ⟨a', on', each, hjoins, reached, room, jets, taylors⟩ := select R joins items jet taylor later
  obtain ⟨e, he⟩ := nonempty
  let x := appendOperand c₀ input (place e) none
  have observed := each x ⟨e, he, none, rfl⟩
  have common : PaysControls R.controls (S.working a').controls := (pays_iff.mp observed.1).1.of_withItems
  have extended : LaterControls (S.working A.inner).controls (S.working a').controls :=
    (later_withItems.mp observed.2).1
  have gathered := preparedAppendGather_fits c₀ input H rm free S.answerData place A.inner P R R.controls A.items
    paid closed isContext isInput subset_rfl fits
  exact ⟨a', on', common, extended, hjoins, (room (fun x _ => gathered x)).1, reached, jets, taylors⟩

/-- The fitted later selection provides the occurrence data under a
common jet and Taylor order bound, before the probes are selected.
Source: `03-separation.tex:91–112,142–147,191–205` and
`04-calculus.tex:34–77,245–313`. -/
theorem exists_preparedAppendBoundedLaterData_of_fittedAsk (A : PreparedAppendAnswer S w)
    (P : Set (Fin w)) (nonempty : P.Nonempty) (before : PreparedAppendAnswer.On c₀ input H rm S place A P)
    (unjoined : (PreparedAppendAnswer.working S A).controls.retainedJoins = ∅)
    (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
    (R₀ : ListRequest m n k w b) (limit : ℕ) :
    ∃ bound : ℕ, ∀ R : ListRequest m n k w b,
      R.controls.retainedJoins = R₀.controls.retainedJoins →
      (∀ e ∈ P, R.items e = R₀.items e) →
      R.controls.jetOrder ≤ limit → R.controls.taylorOrder ≤ limit →
      (∀ e ∈ P, LaterRequestExtension ((PreparedAppendAnswer.working S A).member e) (R.member e)) →
      (∀ e ∈ P, OrdinaryRoomFits (extendedList Y newAtom (place e)).core
        (((PreparedAppendAnswer.working S A).member e).withRoom R.controls.ordinary) (R.member e)) →
      ∃ a' : S.Answer, S.On a' (appendReads c₀ input place P) ∧
        (S.working a').controls.retainedJoins = R.controls.retainedJoins ∧
        (S.working a').controls.ordinary.larger = R.controls.ordinary.larger ∧
        (S.working a').controls.jetOrder ≤ bound ∧ (S.working a').controls.taylorOrder ≤ bound ∧
        let items := fun e => preparedAppendLaterItems H rm (S.working a') (R.member e) (place e)
        let W : ListRequest m n k w b := ⟨(S.working a').controls, items⟩
        (∀ e ∈ P, appendOccurrencePaid c₀ input H S a' (items e) (place e) ∧
          appendOccurrenceFitted H rm S a' (place e) (items e)) ∧
        ∀ e ∈ P, PaysFiniteRequest (R.member e) (W.member e) ∧
          LaterRequestExtension ((PreparedAppendAnswer.working S A).member e) (W.member e) := by
  obtain ⟨bound, select⟩ := exists_preparedAppendBoundedOperandAnswer_of_fittedAsk c₀ input H rm free S place A P
    nonempty before unjoined isContext isInput R₀ limit
  refine ⟨bound, fun R joins items jet taylor later fits => ?_⟩
  obtain ⟨a', on', common, previous, retained, kept, reached, jets, taylors⟩ :=
    select R joins items jet taylor later fits
  have fitAll := preparedAppendLaterFitsAll_of_selected c₀ input H rm free S place A P R a'
    before common previous fits
  exact ⟨a', on', retained, Subset.antisymm common.controls.larger kept, jets, taylors,
    preparedAppendLaterData_of_selected c₀ input H rm S.answerData place (PreparedAppendAnswer.working S A) P R a' common previous later reached fitAll⟩

#print axioms exists_preparedAppendBoundedLaterData_of_fittedAsk

/-- One bound on the working jet and Taylor orders serves the fitted
later asks with the same items and selected joins. The analytic schedule
is supplied at the exact working request of the selected operand answer.
Source: `03-separation.tex:91–112,142–147,191–205` and
`04-calculus.tex:34–77,245–313`. -/
theorem exists_preparedAppendBoundedLaterAnswer_of_fittedAsk (A : PreparedAppendAnswer S w)
    (P : Set (Fin w)) (nonempty : P.Nonempty) (before : PreparedAppendAnswer.On c₀ input H rm S place A P)
    (unjoined : (PreparedAppendAnswer.working S A).controls.retainedJoins = ∅)
    (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
    (R₀ : ListRequest m n k w b) (limit : ℕ) :
    ∃ bound : ℕ, ∀ R : ListRequest m n k w b,
      R.controls.retainedJoins = R₀.controls.retainedJoins →
      (∀ e ∈ P, R.items e = R₀.items e) →
      R.controls.jetOrder ≤ limit → R.controls.taylorOrder ≤ limit →
      (∀ e ∈ P, LaterRequestExtension ((PreparedAppendAnswer.working S A).member e) (R.member e)) →
      (∀ e ∈ P, OrdinaryRoomFits (extendedList Y newAtom (place e)).core
        (((PreparedAppendAnswer.working S A).member e).withRoom R.controls.ordinary) (R.member e)) →
      ∃ a' : S.Answer, S.On a' (appendReads c₀ input place P) ∧
        PaysControls R.controls (S.working a').controls ∧
        (∀ e ∈ P, ∀ o, DemandsIn (preparedAppendAsked H rm (R.member e) (place e))
          ((S.working a').items (appendOperand c₀ input (place e) o))) ∧
        (S.working a').controls.jetOrder ≤ bound ∧ (S.working a').controls.taylorOrder ≤ bound ∧
        ∀ (reserve : ℝ) (reserve0 : 0 ≤ reserve),
          (∀ e ∈ P, place e = none → PreparedAnalyticOccurrenceFit (V := V) (G := G) c₀ input H rm
            (S.working a').controls ((analyticClosure H rm).next (R.member e)) reserve reserve0) →
          let next : PreparedAppendAnswer S w :=
            ⟨a', fun e => preparedAppendLaterItems H rm (S.working a') (R.member e) (place e), reserve, reserve0⟩
          PreparedAppendAnswer.On c₀ input H rm S place next P ∧
            (PreparedAppendAnswer.working S next).controls.retainedJoins = R.controls.retainedJoins ∧
            R.controls.ordinary.larger ⊆ (PreparedAppendAnswer.working S next).controls.ordinary.larger ∧
            (∀ e ∈ P, PaysFiniteRequest (R.member e) ((PreparedAppendAnswer.working S next).member e) ∧
              LaterRequestExtension ((PreparedAppendAnswer.working S A).member e)
                ((PreparedAppendAnswer.working S next).member e) ∧
              OrdinaryRoomFits (extendedList Y newAtom (place e)).core
                (((PreparedAppendAnswer.working S A).member e).withRoom (S.working a').controls.ordinary)
                ((PreparedAppendAnswer.working S next).member e)) ∧
            (PreparedAppendAnswer.working S next).controls.jetOrder ≤ bound ∧
            (PreparedAppendAnswer.working S next).controls.taylorOrder ≤ bound := by
  obtain ⟨bound, select⟩ := exists_preparedAppendBoundedOperandAnswer_of_fittedAsk c₀ input H rm free S place A P
    nonempty before unjoined isContext isInput R₀ limit
  refine ⟨bound, fun R joins items jet taylor later fits => ?_⟩
  obtain ⟨a', on', common, extended, hjoins, kept, reached, jets, taylors⟩ :=
    select R joins items jet taylor later fits
  refine ⟨a', on', common, reached, jets, taylors, fun reserve reserve0 scheduled => ?_⟩
  obtain ⟨after, retained, larger, fields⟩ :=
    preparedAppendLater_of_fittedSelection c₀ input H rm free S place A P R a'
      before on' common extended hjoins later reached fits kept reserve reserve0 scheduled
  exact ⟨after, retained, larger, fields, jets, taylors⟩

#print axioms exists_preparedAppendBoundedLaterAnswer_of_fittedAsk

section SelectedCuts

variable (D : PreparedListAnswerData V Y G)

/-- The chosen truncations of an occurrence of the extended list. -/
def preparedAppendCutsAt (a : D.Answer) (R : PacketRequest m n k b) :
    ∀ q, (∀ o, D.On a {appendOperand c₀ input q o}) →
      appendOccurrencePaidAt c₀ input H (D.working a) R q → appendOccurrenceFittedAt H rm D a q R →
      WorkingCuts (extendedList Y newAtom q).core ((D.working a).controls.withItems R)
  | none, on, paid, fitted => analyticOccurrenceCuts H rm free (Y c₀) (D.cuts a c₀ (on none))
      fitted.1 (refines_iff.mp (appendFramePays c₀ input H D a R paid)).2.transitions
  | some x, on, paid, fitted =>
      (fitted (on none)).cuts (refines_iff.mp paid).2.transitions

theorem preparedAppendCutsAt_chosen (a : D.Answer) (R : PacketRequest m n k b) (q : Option (Fin v))
    (on : ∀ o, D.On a {appendOperand c₀ input q o})
    (paid : appendOccurrencePaidAt c₀ input H (D.working a) R q) (fitted : appendOccurrenceFittedAt H rm D a q R) :
    appendOccurrenceCutsAt c₀ H rm free (D.working a) (D.cuts a) R q (preparedAppendCutsAt c₀ input H rm free D a R q on paid fitted) := by
  cases q with
  | none => exact ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
  | some _ => exact fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

theorem preparedAppendCutsAt_canonical (a : D.Answer) (R : PacketRequest m n k b) (q : Option (Fin v))
    (on : ∀ o, D.On a {appendOperand c₀ input q o})
    (paid : appendOccurrencePaidAt c₀ input H (D.working a) R q) (fitted : appendOccurrenceFittedAt H rm D a q R)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) :
    ((preparedAppendCutsAt c₀ input H rm free D a R q on paid fitted).truncation t ht).terms =
      (sourcePrefixTruncation (extendedList Y newAtom q).core.tree t.sign t.band t.prefixValues t.budget).terms := by
  cases q with
  | none => rfl
  | some x => exact D.cuts_canonical a x (on none) t ((refines_iff.mp paid).2.transitions t ht)

theorem preparedAppendFitsAt (a : D.Answer) (R : PacketRequest m n k b) (q : Option (Fin v))
    (on : ∀ o, D.On a {appendOperand c₀ input q o})
    (paid : appendOccurrencePaidAt c₀ input H (D.working a) R q) (fitted : appendOccurrenceFittedAt H rm D a q R) :
    let O := (D.working a).controls
    let K := (extendedList Y newAtom q).core
    FitsAll K O.ordinary (O.withItems R) ∧ BackgroundRoomFits K (PacketRequest.empty O.ordinary) (O.withItems R) ∧
      RoomInRequirements (O.withItems R) := by
  cases q with
  | none =>
    have fit := D.fits a c₀ (on none)
    have ref := (refines_iff.mp (appendFramePays c₀ input H D a R paid)).2
    exact ⟨fitted.2.demands subset_rfl subset_rfl (fun _ h => h) (fun _ h => h),
      BackgroundRoomFits.ofAtlas (sameAtlas (Y c₀) newAtom)
        (BackgroundRoomFits.demands fit.2.1 subset_rfl ref.uses ref.transitions),
      fun U listed near => fit.2.2 U (ref.named U listed) near⟩
  | some x =>
    have fit := D.fits a x (on none)
    have ref := (refines_iff.mp paid).2
    exact ⟨FitsAll.demands (S := (D.working a).member x) fit.1 subset_rfl ref.labels ref.uses ref.transitions,
      BackgroundRoomFits.demands fit.2.1 subset_rfl ref.uses ref.transitions, fun U listed near => fit.2.2 U (ref.named U listed) near⟩

end SelectedCuts

/-- A room fitting all working background demands fits those added over
any earlier request.
Source: `03-separation.tex:91–105`; `04-calculus.tex:46–57,141–158`. -/
theorem backgroundRoomFits_over {K : PacketCore Tag F n b} (old W : PacketRequest m n k b)
    (fit : BackgroundRoomFits K (PacketRequest.empty W.ordinary) W) :
    BackgroundRoomFits K (old.withRoom W.ordinary) W :=
  backgroundRoomFits_of_answer (R := old) fit W.refines_refl Set.Subset.rfl

/-- The background fit of an appended answer covers the new demands
of a selected edge in the room of its later working request. The
background atlas used for an analytic occurrence is the frame's atlas.
Source: `03-separation.tex:91–112,142–147` and `04-calculus.tex:46–77,141–158`. -/
theorem preparedAppendLaterBackgroundFits (A A' : PreparedAppendAnswer S w)
    (P : Set (Fin w)) (after : PreparedAppendAnswer.On c₀ input H rm S place A' P) :
    ∀ e ∈ P, BackgroundRoomFits (extendedList Y newAtom (place e)).core
      (((PreparedAppendAnswer.working S A).member e).withRoom (S.working A'.inner).controls.ordinary)
      ((PreparedAppendAnswer.working S A').member e) := by
  intro e he
  have on := PreparedAppendAnswer.on_subset c₀ input H rm S place (singleton_subset_iff.mpr he) after
  have operands := appendOperand_on c₀ input H rm S place on
  have selected := after.2 e he
  have fit := (preparedAppendFitsAt c₀ input H rm free S.answerData A'.inner (A'.items e) (place e)
    operands selected.1 selected.2.1).2.1
  exact backgroundRoomFits_over ((PreparedAppendAnswer.working S A).member e) _ fit

#print axioms backgroundRoomFits_over
#print axioms preparedAppendLaterBackgroundFits

variable (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
  (ordinary : C.ordinaryDomain ⊆ rm.ordinary)
  (marks : ∀ e, TerminalMarksFree (T.core e).toPacketAtlas)
  (backgrounds : ∀ e l, TerminalMarksFree ((T.core e).backgroundAtlas l))
  (positive : ∀ e, (T.core e).tree.array.IsPositive)

local notation "AnswerType" => PreparedAppendAnswer S w
local notation "workingOf" => PreparedAppendAnswer.working S
local notation "onPart" => PreparedAppendAnswer.On c₀ input H rm S place
local notation "newList" => (fun e => extendedList Y newAtom (place e))

def PreparedAppendInitialWithOn (on : AnswerType → Set (Fin w) → Prop) : Prop :=
  ∀ R : PacketRequest m n k b, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
    ∀ Rw : PacketRequest m n k b, R.SameItems Rw → ∃ room : Set (ComplexSpace n), IsOpen room ∧
    Hilbert16.Blueprint.complexify b ∈ room ∧ ∃ bound : ℕ, ∃ W₀ : PacketRequest m n k b,
      ∀ R', Rw.SameBeforeCeiling R' → (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ (a : AnswerType) (W : PacketRequest m n k b), on a univ ∧ (∀ e, (workingOf a).member e = W) ∧ LaterRequestExtension R' W ∧
          W.retainedJoins = R'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧ W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧
          W₀.SameBeforeCeiling W

abbrev PreparedAppendInitial : Prop :=
  PreparedAppendInitialWithOn S onPart

def PreparedAppendLaterWithOn (on : AnswerType → Set (Fin w) → Prop) : Prop :=
  ∀ (a : AnswerType) P (R : ListRequest m n k w b), P.Nonempty → on a P →
    (∀ e ∈ P, LaterRequestExtension ((workingOf a).member e) (R.member e)) →
    (∀ e ∈ P, WordsKept ((workingOf a).member e) (R.member e)) → ∃ a', on a' P ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) ((workingOf a').member e) ∧
        LaterRequestExtension ((workingOf a).member e) ((workingOf a').member e)) ∧
      (workingOf a').controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits (newList e).core (((workingOf a).member e).withRoom R.controls.ordinary) (R.member e)) →
        R.controls.ordinary.larger ⊆ (workingOf a').controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits (newList e).core (((workingOf a).member e).withRoom R.controls.ordinary)
          ((workingOf a').member e))

abbrev PreparedAppendLater : Prop :=
  PreparedAppendLaterWithOn H rm free S place onPart

/-- Continue the appended list on its selected joins for every finite
derivative request, preserving its chosen answer invariant.
Source: `03-separation.tex:91–112,142–147,1211–1218` and
`04-calculus.tex:34–77,417–429`. -/
def PreparedAppendLaterForAllWordsWithOn (on : AnswerType → Set (Fin w) → Prop) : Prop :=
  ∀ (a : AnswerType) P (R : ListRequest m n k w b), P.Nonempty → on a P →
    (∀ e ∈ P, LaterRequestExtension ((workingOf a).member e) (R.member e)) → ∃ a', on a' P ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) ((workingOf a').member e) ∧
        LaterRequestExtension ((workingOf a).member e) ((workingOf a').member e)) ∧
      (workingOf a').controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits (newList e).core (((workingOf a).member e).withRoom R.controls.ordinary) (R.member e)) →
        R.controls.ordinary.larger ⊆ (workingOf a').controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits (newList e).core (((workingOf a).member e).withRoom R.controls.ordinary)
          ((workingOf a').member e))

theorem PreparedAppendLaterForAllWordsWithOn.guarded {on : AnswerType → Set (Fin w) → Prop}
    (select : PreparedAppendLaterForAllWordsWithOn H rm free S place on) :
    PreparedAppendLaterWithOn H rm free S place on :=
  fun a P R nonempty before later _ => select a P R nonempty before later

def PreparedAppendLaterBoundedWithOn (on : AnswerType → Set (Fin w) → Prop) : Prop :=
  ∀ (a : AnswerType) P, P.Nonempty → on a P → (workingOf a).controls.retainedJoins = ∅ →
    ∀ (R₀ : ListRequest m n k w b) (T : ℕ), ∃ bound : ℕ,
    ∀ R : ListRequest m n k w b, R.controls.retainedJoins = R₀.controls.retainedJoins →
      (∀ e ∈ P, R.items e = R₀.items e) → R.controls.jetOrder ≤ T → R.controls.taylorOrder ≤ T →
      (∀ e ∈ P, LaterRequestExtension ((workingOf a).member e) (R.member e)) → ∃ a', on a' P ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) ((workingOf a').member e) ∧
        LaterRequestExtension ((workingOf a).member e) ((workingOf a').member e)) ∧
      (workingOf a').controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits (newList e).core (((workingOf a).member e).withRoom R.controls.ordinary) (R.member e)) →
        R.controls.ordinary.larger ⊆ (workingOf a').controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits (newList e).core (((workingOf a).member e).withRoom R.controls.ordinary)
          ((workingOf a').member e)) ∧
      (workingOf a').controls.jetOrder ≤ bound ∧ (workingOf a').controls.taylorOrder ≤ bound

abbrev PreparedAppendLaterBounded : Prop :=
  PreparedAppendLaterBoundedWithOn H rm free S place onPart

/-- The appended answer uses the reserved selection of the old list and
the analytic demands on that same answer. The reserve for its reply pays
both the old answer and the analytic estimate. Selection may carry an
additional invariant on that answer.
Source: `03-separation.tex:91–112,142–205` and `04-calculus.tex:40–77,407–429`. -/
def appendPreparedAnswersWithOn
    (onAnswer : AnswerType → Set (Fin w) → Prop)
    (onPart_of : ∀ {a P}, onAnswer a P → onPart a P)
    (on_subset : ∀ a P P', P' ⊆ P → onAnswer a P → onAnswer a P')
    (initial : PreparedAppendInitialWithOn S onAnswer)
    (later : PreparedAppendLaterForAllWordsWithOn H rm free S place onAnswer)
    (laterBounded : PreparedAppendLaterBoundedWithOn H rm free S place onAnswer) :
    PreparedListAnswers V newList (fun e => extendedGrowth G newGrowth (place e)) where
  Answer := AnswerType
  working := workingOf
  On := onAnswer
  on_subset := on_subset
  cuts A e selected :=
    let on := onPart_of selected
    preparedAppendCutsAt c₀ input H rm free S.answerData A.inner (A.items e) (place e)
      (appendOperand_on c₀ input H rm S place on) (on.2 e rfl).1 (on.2 e rfl).2.1
  cuts_canonical A e selected :=
    let on := onPart_of selected
    preparedAppendCutsAt_canonical c₀ input H rm free S.answerData A.inner (A.items e) (place e)
      (appendOperand_on c₀ input H rm S place on) (on.2 e rfl).1 (on.2 e rfl).2.1
  ordinary A e selected t here := by
    have on := onPart_of selected
    have read (o) := S.ordinary A.inner _ (appendOperand_on c₀ input H rm S place on o) t here
    cases h : place e with
    | none =>
      have frame := read none
      rw [h] at frame
      change t ∈ (Y c₀).core.ordinaryDomain at frame
      exact ordinary (isContext ▸ frame)
    | some x =>
      have old := read none
      rw [h] at old
      exact old
  fits A e selected :=
    let on := onPart_of selected
    preparedAppendFitsAt c₀ input H rm free S.answerData A.inner (A.items e) (place e)
      (appendOperand_on c₀ input H rm S place on) (on.2 e rfl).1 (on.2 e rfl).2.1
  initial := initial
  later := later
  later_bounded := laterBounded
  good A := S.good A.inner
  reserve A := max 1 (max (S.reserve A.inner) A.analyticReserve)
  reserve_nonnegative _ := zero_le_one.trans (le_max_left _ _)
  reply A _ index selected _ reference angular carried seed lifts δ hδ := by
    have on := onPart_of selected
    have atOne e := on.2 (index e) (mem_range_self e)
    have used : S.On A.inner {x | ∃ e o, appendOperand c₀ input (place (index e)) o = x} :=
      S.on_subset A.inner (appendReads c₀ input place (range index)) _
        (by rintro x ⟨e, o, h⟩; exact ⟨index e, mem_range_self e, o, h⟩) on.1
    have oneOn e o : S.On A.inner {appendOperand c₀ input (place (index e)) o} :=
      S.on_subset A.inner (appendReads c₀ input place (range index)) _ (singleton_subset_iff.mpr
        (show appendOperand c₀ input (place (index e)) o ∈ appendReads c₀ input place (range index)
          from ⟨index e, mem_range_self e, o, rfl⟩)) on.1
    exact appendPreparedReply c₀ input H rm free S A.inner isContext isInput marks backgrounds positive
      (fun e => place (index e)) (fun e => A.items (index e)) (fun e => (atOne e).1) used
      (zero_le_one.trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_right _ _))
      A.analyticReserve_nonnegative ((le_max_right _ _).trans (le_max_right _ _))
      (fun e => (atOne e).2.2) reference angular carried seed lifts _
      (fun e => preparedAppendCutsAt_chosen c₀ input H rm free S.answerData A.inner (A.items (index e)) (place (index e))
        (oneOn e) (atOne e).1 (atOne e).2.1) δ hδ

set_option maxHeartbeats 1600000 in
/-- The selected operand sweeps still fit the appended working controls.
Their short windows give safe columns for every appended occurrence on
the literal restriction of the admitted family.
Source: `03-separation.tex:142–172` and `04-calculus.tex:42–77,101–127,407–429`. -/
theorem appendPreparedAnswersWithOn_shortWindows
    (short : S.ShortWindows)
    (onAnswer : AnswerType → Set (Fin w) → Prop)
    (onPart_of : ∀ {a P}, onAnswer a P → onPart a P)
    (on_subset : ∀ a P P', P' ⊆ P → onAnswer a P → onAnswer a P')
    (initial : PreparedAppendInitialWithOn S onAnswer)
    (later : PreparedAppendLaterForAllWordsWithOn H rm free S place onAnswer)
    (laterBounded : PreparedAppendLaterBoundedWithOn H rm free S place onAnswer) :
    (appendPreparedAnswersWithOn c₀ input H rm free S place isContext isInput ordinary marks backgrounds positive
      onAnswer onPart_of on_subset initial later laterBounded).ShortWindows where
  fits A := short.fits A.inner
  orders A := short.orders A.inner
  reply A _ index selected _ reference angular carried seed lifts δ hδ := by
    have on := onPart_of selected
    have atOne e := on.2 (index e) (mem_range_self e)
    have used : S.On A.inner {x | ∃ e o, appendOperand c₀ input (place (index e)) o = x} :=
      S.on_subset A.inner (appendReads c₀ input place (range index)) _
        (by rintro x ⟨e, o, h⟩; exact ⟨index e, mem_range_self e, o, h⟩) on.1
    have oneOn e o : S.On A.inner {appendOperand c₀ input (place (index e)) o} :=
      S.on_subset A.inner (appendReads c₀ input place (range index)) _ (singleton_subset_iff.mpr
        (show appendOperand c₀ input (place (index e)) o ∈ appendReads c₀ input place (range index)
          from ⟨index e, mem_range_self e, o, rfl⟩)) on.1
    let W := S.working A.inner
    let reserve := max 1 (max (S.reserve A.inner) A.analyticReserve)
    have reserve0 : 0 ≤ reserve := zero_le_one.trans (le_max_left _ _)
    have oldReserve : S.reserve A.inner ≤ reserve := (le_max_left _ _).trans (le_max_right _ _)
    have analyticReserve : A.analyticReserve ≤ reserve := (le_max_right _ _).trans (le_max_right _ _)
    exact appendReplyWithinFromAdmissionAt c₀ input H rm free W (S.on_subset A.inner) (S.cuts A.inner)
      (S.cuts_canonical A.inner) (fun x hx => (S.fits A.inner x hx).1)
      isContext isInput marks backgrounds positive
      (fun e => place (index e)) (fun e => A.items (index e)) (fun e => (atOne e).1) used
      reserve0 A.analyticReserve_nonnegative analyticReserve (fun e => (atOne e).2.2)
      reference angular carried (S.good A.inner).sets (width := W.controls.safeIntervalLength / 3)
      (fun operandIndex operandOn admitted rooms carriage =>
        short.reply_at_larger_reserve A.inner operandIndex operandOn reserve0 oldReserve admitted rooms carriage)
      seed lifts _
      (fun e => preparedAppendCutsAt_chosen c₀ input H rm free S.answerData A.inner (A.items (index e)) (place (index e))
        (oneOn e) (atOne e).1 (atOne e).2.1) δ hδ

#print axioms appendPreparedAnswersWithOn_shortWindows

/-- The next append can use the all-word continuation of this list with
the same working answers, reserves and read invariant. -/
theorem appendPreparedAnswersWithOn_laterForAllWords
    (onAnswer : AnswerType → Set (Fin w) → Prop)
    (onPart_of : ∀ {a P}, onAnswer a P → onPart a P)
    (on_subset : ∀ a P P', P' ⊆ P → onAnswer a P → onAnswer a P')
    (initial : PreparedAppendInitialWithOn S onAnswer)
    (later : PreparedAppendLaterForAllWordsWithOn H rm free S place onAnswer)
    (laterBounded : PreparedAppendLaterBoundedWithOn H rm free S place onAnswer) :
    (appendPreparedAnswersWithOn c₀ input H rm free S place isContext isInput ordinary marks backgrounds positive
      onAnswer onPart_of on_subset initial later laterBounded).LaterForAllWords :=
  later

#print axioms appendPreparedAnswersWithOn_laterForAllWords

/-- The appended list on its selected analytic occurrence fits. -/
def appendPreparedAnswers
    (initial : PreparedAppendInitial c₀ input H rm S place)
    (later : PreparedAppendLaterForAllWordsWithOn H rm free S place onPart)
    (laterBounded : PreparedAppendLaterBounded c₀ input H rm free S place) :
    PreparedListAnswers V newList (fun e => extendedGrowth G newGrowth (place e)) :=
  appendPreparedAnswersWithOn c₀ input H rm free S place isContext isInput ordinary marks backgrounds positive
    onPart (fun h => h) (fun _ _ _ => PreparedAppendAnswer.on_subset c₀ input H rm S place) initial later laterBounded

theorem appendPreparedAnswers_reserve_pos
    (initial : PreparedAppendInitial c₀ input H rm S place)
    (later : PreparedAppendLaterForAllWordsWithOn H rm free S place onPart)
    (laterBounded : PreparedAppendLaterBounded c₀ input H rm free S place)
    (a : AnswerType) :
    0 < (appendPreparedAnswers c₀ input H rm free S place isContext isInput ordinary
      marks backgrounds positive initial later laterBounded).reserve a :=
  zero_lt_one.trans_le (le_max_left _ _)

#print axioms appendPreparedAnswers_reserve_pos
#print axioms preparedAppendCutsAt
#print axioms preparedAppendFitsAt
#print axioms appendPreparedAnswersWithOn
#print axioms appendPreparedAnswers

end Hilbert16.CleanRoom.PositiveAnalytic
namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ e, ZeroCoefficientData (T.core e)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {G : Fin v → PacketRequest m n k b → ℝ}
  (c₀ : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)
  (S : PreparedListAnswers V Y G) (place : Fin w → Option (Fin v))

/-- The common initial demand is closed first for all old members and then
for the new scalar. The ordinary room can be selected after the words.
Source: `03-separation.tex:91–112,142–172` and `04-calculus.tex:34–77,141–158`. -/
def analyticInitialItems (R : PacketRequest m n k b) (room : OrdinaryRoom n b) : PacketRequest m n k b :=
  ((analyticClosure H rm).next (closeDemands (fun x => (Y x).core) R)).withRoom room

/-- At the selected initial working controls the common paid demand
supplies the occurrence payments and fits before the probes are chosen.
Source: `03-separation.tex:91–112,142–172` and `04-calculus.tex:34–77,141–158,245–313`. -/
theorem analyticInitialData_of_selected (D : PreparedListAnswerData V Y G)
    (idx : Fin w → Option (Fin v)) (R : PacketRequest m n k b) (room : OrdinaryRoom n b)
    (a : D.Answer) (W : PacketRequest m n k b)
    (same : ∀ x, (D.working a).member x = W)
    (paid : (memberRequest T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) (analyticInitialItems (Y := Y) H rm R room)).Refines W)
    (fit : FitsAll (core H rm) room (analyticInitialItems (Y := Y) H rm R room)) :
    let J := analyticInitialItems (Y := Y) H rm R room
    ∀ e, appendOccurrencePaidAt c₀ input H (D.working a) J (idx e) ∧ appendOccurrenceFittedAt H rm D a (idx e) J := by
  let base := closeDemands (fun x => (Y x).core) R
  let J := analyticInitialItems (Y := Y) H rm R room
  have serves (x : Fin v) : (memberRequest T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) J).Refines ((D.working a).member x) :=
    (same x).symm ▸ paid
  have owns (x : Fin v) : J.Refines ((D.working a).member x) :=
    (memberRequest_pays T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) J).refines.trans (serves x)
  have oldChildren (x : Fin v) : HasChildren (Y x).core J := by
    refine (closeDemands_closed (fun x => (Y x).core) R room x).children.mono (fun t ht => ?_)
      (refines_iff.mp ((analyticClosure H rm).next_pays base).refines).2.uses
    exact (analyticClosure H rm).next_transitions base ▸ ht
  have contains : (D.working a).controls.ordinary.larger ⊆ room.larger :=
    (refines_iff.mp (owns c₀)).1.larger
  change ∀ e, appendOccurrencePaidAt c₀ input H (D.working a) J (idx e) ∧ appendOccurrenceFittedAt H rm D a (idx e) J
  intro e
  cases h : idx e with
  | none =>
    exact ⟨fun o => serves (Option.elim o c₀ input),
      (analyticClosure H rm).next_closed base room,
      fit.demands (closure_mono contains) subset_rfl (fun _ hx => hx) (fun _ hx => hx)⟩
  | some x =>
    exact ⟨(demands_of_member (refines_iff.mp (owns x)).2).refines,
      fun single => (oldChildren x).cutsClosed (D.cuts a x single)⟩

#print axioms analyticInitialData_of_selected

/-- The initial answer keeps the literal old answer and the paid items
at the controls where the analytic schedule is supplied. -/
theorem analyticInitialAnswer_of_selected (R : PacketRequest m n k b) (room : OrdinaryRoom n b)
    (a : S.Answer) (all : S.On a univ) (W : PacketRequest m n k b)
    (same : ∀ x, (S.working a).member x = W)
    (paid : (memberRequest T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) (analyticInitialItems (Y := Y) H rm R room)).Refines W)
    (fit : FitsAll (core H rm) room (analyticInitialItems (Y := Y) H rm R room))
    {reserve : ℝ} (reserve0 : 0 ≤ reserve)
    (scheduled : PreparedAnalyticOccurrenceFit (V := V) (G := G) c₀ input H rm
      (S.working a).controls (analyticInitialItems (Y := Y) H rm R room) reserve reserve0) :
    let J := analyticInitialItems (Y := Y) H rm R room
    let A : PreparedAppendAnswer S w := ⟨a, fun _ => J, reserve, reserve0⟩
    PreparedAppendAnswer.On c₀ input H rm S place A univ := by
  have data := analyticInitialData_of_selected c₀ input H rm S.answerData place R room a W same paid fit
  exact ⟨S.on_subset a univ _ (subset_univ _) all, fun e _ => ⟨(data e).1, (data e).2, fun _ => scheduled⟩⟩

#print axioms analyticInitialAnswer_of_selected

/-- The initial room, retained-angle ceiling and order bound precede
selection of the operand answer. Its occurrence fits precede the probes.
Source: `03-separation.tex:91–112,142–172` and
`04-calculus.tex:34–77,141–158,245–313,494–537`. -/
theorem exists_preparedAppendInitialData (R : PacketRequest m n k b)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :
    ∃ (room : OrdinaryRoom n b) (ceiling : Fin m → ℝ) (bound : ℕ), (∀ j, 0 < ceiling j) ∧
      ∀ (_ : ∀ j ∈ R.retainedJoins, R.maximumJoinEpsilon j ≤ ceiling j),
        ∃ a : S.Answer, S.On a univ ∧
          (∀ j, (S.working a).controls.maximumJoinEpsilon j ≤ cap j) ∧
          (S.working a).controls.jetOrder ≤ bound ∧ (S.working a).controls.taylorOrder ≤ bound ∧
          (S.working a).controls.ordinary.larger ⊆ R.ordinary.larger ∧
          let J := analyticInitialItems (Y := Y) H rm R room
          analyticSideWeight H rm (fun o => Option.elim o c₀ input) G J ≤ (S.working a).controls.minimumSideWeight ∧
          (∀ e, appendOccurrencePaid c₀ input H S a J (place e) ∧ appendOccurrenceFitted H rm S a (place e) J) ∧
          LaterRequestExtension R ((S.working a).controls.withItems J) ∧
          (S.working a).controls.retainedJoins = R.retainedJoins := by
  let base := closeDemands (fun x => (Y x).core) R
  let J₀ := (analyticClosure H rm).next base
  obtain ⟨room, smaller, larger, fits⟩ := exists_fittingRoom (core H rm) J₀ R.ordinary
  let J := analyticInitialItems (Y := Y) H rm R room
  let D₀ := memberRequest T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) J
  obtain ⟨oldCeiling, oldPositive, prepare⟩ := S.initial D₀
  let side := analyticSideWeight H rm (fun o => Option.elim o c₀ input) G J
  let D := capAngles (D₀.raiseSideWeight side) cap positive
  obtain ⟨_, _, _, bound, _, serve⟩ := prepare D₀ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have keeps (j : Fin m) (joined : j ∈ R.retainedJoins) : D.maximumJoinEpsilon j = R.maximumJoinEpsilon j :=
    capAngles_joined _ _ positive joined
  refine ⟨room, fun j => min (oldCeiling j) (cap j), bound, fun j => lt_min (oldPositive j) (positive j), ?_⟩
  intro held
  obtain ⟨a, W, on, same, advance, joins, _, jets, taylors, _⟩ :=
    serve D (capAngles_before D₀ side cap positive) fun j joined =>
      (keeps j joined).le.trans ((held j joined).trans (min_le_left _ _))
  have paid := pays_of_later advance
  have memberPaid : D₀.Refines W := (pays_capAngles D₀ side cap positive).refines.trans paid.refines
  have atFrame : PaysFiniteRequest D ((S.working a).member c₀) := (same c₀).symm ▸ paid
  have controls := (pays_iff.mp atFrame).1
  have workingAngles (j : Fin m) : (S.working a).controls.maximumJoinEpsilon j ≤ cap j := by
    refine (controls.controls.angle j).trans ?_
    by_cases joined : j ∈ R.retainedJoins
    · exact (keeps j joined).le.trans ((held j joined).trans (min_le_right _ _))
    · exact capAngles_free _ _ positive joined
  have initialFit : FitsAll (core H rm) room J :=
    fits.demands subset_rfl subset_rfl (fun _ h => h) (fun _ h => h)
  have data := analyticInitialData_of_selected c₀ input H rm S.answerData place R room a W same memberPaid initialFit
  have payBase : PaysFiniteRequest R base :=
    pays_iff.mpr ⟨⟨⟨subset_rfl, le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl⟩,
      fun _ h => h, le_rfl, le_rfl⟩, demands_closeDemands (fun x => (Y x).core) R⟩
  have fitRoom : PaysFiniteRequest J₀ J :=
    ⟨refines_withRoom (PacketRequest.refines_refl J₀) smaller larger, fun _ h => h, le_rfl, le_rfl⟩
  have payJ := (payBase.trans ((analyticClosure H rm).next_pays base)).trans fitRoom
  have common := (pays_iff.mp ((payJ.trans (memberRequest_pays T (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) J)).trans
    ((pays_capAngles D₀ side cap positive).trans atFrame))).1
  have commonLater : LaterControls R (S.working a).controls := by
    refine ⟨?_, fun j joined => ?_⟩
    · have c := common.controls
      exact ⟨⟨c.joins, c.side, c.angle, c.jet, c.taylor, c.backstep, c.smaller, c.larger⟩,
        common.buffers, common.safe, common.collar⟩
    · have h := advance.2.1 j joined
      rw [keeps j joined, ← same c₀] at h
      exact h
  have items := (pays_iff.mp payJ).2
  refine ⟨a, on, workingAngles, ?_, ?_, common.controls.larger,
    (le_max_right D₀.minimumSideWeight side).trans controls.controls.side, data,
    later_iff.mpr ⟨⟨commonLater.toPaysControls.withItems, commonLater.ceilings⟩, ?_⟩, ?_⟩
  · change ((S.working a).member c₀).jetOrder ≤ bound
    rwa [same c₀]
  · change ((S.working a).member c₀).taylorOrder ≤ bound
    rwa [same c₀]
  · exact ⟨⟨items.labels, items.words, items.uses, items.transitions, items.normalizations, items.named⟩,
      fun r present fresh => (fresh present).elim, fun t present _ => present⟩
  · exact (congrArg PacketRequest.retainedJoins (same c₀)).trans joins

#print axioms exists_preparedAppendInitialData

/-- Choose the initial operand answer for one finite analytic ask and
attach the analytic schedule at its selected working controls. -/
theorem exists_preparedAppendInitialAnswer (R : PacketRequest m n k b)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :
    ∃ (room : OrdinaryRoom n b) (ceiling : Fin m → ℝ), (∀ j, 0 < ceiling j) ∧
      ∀ (_ : ∀ j ∈ R.retainedJoins, R.maximumJoinEpsilon j ≤ ceiling j),
        ∃ a : S.Answer, S.On a univ ∧
          (∀ j, (S.working a).controls.maximumJoinEpsilon j ≤ cap j) ∧
          ∀ (reserve : ℝ) (reserve0 : 0 ≤ reserve),
            (∃ U : Set (ComplexSpace n), (S.working a).controls.ordinary.larger ⊆ U ∧
              AnalyticOperandReadsOnReference V H (S.working a).controls
                (analyticInitialItems (Y := Y) H rm R room) U reserve reserve0) →
            let J := analyticInitialItems (Y := Y) H rm R room
            let answer : PreparedAppendAnswer S w := ⟨a, fun _ => J, reserve, reserve0⟩
            PreparedAppendAnswer.On c₀ input H rm S place answer univ ∧
              LaterRequestExtension R ((PreparedAppendAnswer.working S answer).controls.withItems J) ∧
              (PreparedAppendAnswer.working S answer).controls.retainedJoins = R.retainedJoins := by
  obtain ⟨room, ceiling, _, ceiling0, select⟩ := exists_preparedAppendInitialData c₀ input H rm S place R cap positive
  refine ⟨room, ceiling, ceiling0, fun held => ?_⟩
  obtain ⟨a, on, angles, _, _, _, side, data, later, retained⟩ := select held
  exact ⟨a, on, angles, fun _ _ reads =>
    ⟨⟨S.on_subset a univ _ (subset_univ _) on, fun e _ => ⟨(data e).1, (data e).2, fun _ => ⟨side, reads⟩⟩⟩,
      later, retained⟩⟩

#print axioms exists_preparedAppendInitialAnswer

end Hilbert16.CleanRoom.PositiveAnalytic
