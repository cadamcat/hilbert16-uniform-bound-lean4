import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.CleanRoom.Calculus.AngularListPrecision
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReply
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleReply
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLeaves
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOccurrenceCuts
/-! # Analytic append on prepared list answers -/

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

variable (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
  (ordinary : C.ordinaryDomain ⊆ rm.ordinary)
  (marks : ∀ e, TerminalMarksFree (T.core e).toPacketAtlas)
  (backgrounds : ∀ e l, TerminalMarksFree ((T.core e).backgroundAtlas l))
  (positive : ∀ e, (T.core e).tree.array.IsPositive)

local notation "AnswerType" => PreparedAppendAnswer S w
local notation "workingOf" => PreparedAppendAnswer.working S
local notation "onPart" => PreparedAppendAnswer.On c₀ input H rm S place
local notation "newList" => (fun e => extendedList Y newAtom (place e))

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

end Hilbert16.CleanRoom.PositiveAnalytic
