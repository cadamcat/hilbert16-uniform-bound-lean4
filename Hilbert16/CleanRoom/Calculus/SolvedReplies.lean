import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DefectSources
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.MemberEstimates
import Hilbert16.CleanRoom.Calculus.MemberPoints
import Hilbert16.CleanRoom.Calculus.PointBounds
import Hilbert16.CleanRoom.Calculus.PointReply
import Hilbert16.CleanRoom.Calculus.SolvedJoins
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.RequestRooms.AngularRooms
/-! # The reply of a list from the replies of its members

Each member of a list replies on a family by itself: its evaluations at the lifts and the cutoffs of the seeds, its bounds at points
and its transitions at its own threshold and constants, the rules of its cutoffs, the growth of its labels, safe columns at the times
whose column windows have good real inputs, and safe columns at some real times of each test. When these real times meet every safe interval far out, the members reply
together, with common thresholds and constants.
Source: `03-separation.tex:78–205`; `04-calculus.tex:90–158,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {ι : Type} {v : ℕ}
  {C : PacketCore Tag F n b} {W : ListRequest m n k v b}

variable (A : ControlledPacketTests F b W.controls ι) (L : Fin v → FrameAtom C) (cuts : ∀ e, WorkingCuts (L e).core (W.member e))
  (seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i))
  (G : Fin v → PacketRequest m n k b → ℝ) (Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k)))

/-- The data of one evaluated member reply, with safe columns at the
specified real times. Source: `03-separation.tex:78–205`; `04-calculus.tex:90–158,407–429`. -/
def MemberReplyWithinAt (cols : ι → Set ℝ) (width : ℝ) (e : Fin v)
    (E : ∀ i, PacketEvaluation (L e).core ((A.withItems (W.items e)).test i))
    (H : RateThreshold m) (c p joinPrecision M K : ℝ) (rule : (L e).core.Cutoff) : Prop :=
    (∀ i, (E i).lift = (seed e i).lift) ∧
    (∀ i c word z, z ∈ (E i).cutoffDomain c → z ∈ (seed e i).cutoffDomain c →
      ((E i).cutoff c).jet word z = ((seed e i).cutoff c).jet word z) ∧
    CommonFar A H ∧ 0 ≤ c ∧ 0 < p ∧ MemberBounds E H c p joinPrecision ∧
    PointTransitions (A.withItems (W.items e)) E H 1 (cuts e) ∧
    (∀ i, Live (E i) rule) ∧
    (∀ i c z, z ∈ (E i).cutoffDomain c → ∀ w ∈ (W.items e).derivatives, ‖((E i).cutoff c).jet w z‖ ≤ M) ∧
    (∀ Q, Q.Refines (W.member e) → PacketLabelGrowth (A.withItems (W.items e)) E Q (G e Q)) ∧
    (∀ i (u : ℝ), (A.test i).geometry.commonStart < u → ForwardTarget A H i u →
      GoodWindows (A.test i) W.controls.collarWindowConstant
        (Icc (u - width) (u + width))
        (packetRealSourcePath (A.test i)) (Good (seed e i).lift) u → SafeColumn (E i) H K u) ∧
    ∀ i u, u ∈ cols i → SafeColumn (E i) H K u

/-- One member's reply at a common precision for bands and collars. -/
def MemberReplyWithin (cols : ι → Set ℝ) (width : ℝ) (e : Fin v) : Prop :=
  ∃ (E : ∀ i, PacketEvaluation (L e).core ((A.withItems (W.items e)).test i)) (H : RateThreshold m) (c p M K : ℝ)
    (rule : (L e).core.Cutoff), MemberReplyWithinAt A L cuts seed G Good cols width e E H c p p M K rule

/-- The selected member pays the prescribed band precision and its own
positive collar precision at the same estimates and columns. -/
def MemberReplyWithinWithPrecisions (cols : ι → Set ℝ) (width floor : ℝ) (e : Fin v) : Prop :=
  ∃ (E : ∀ i, PacketEvaluation (L e).core ((A.withItems (W.items e)).test i)) (H : RateThreshold m)
    (c p joinPrecision M K : ℝ) (rule : (L e).core.Cutoff), floor ≤ p ∧ 0 < joinPrecision ∧
      MemberReplyWithinAt A L cuts seed G Good cols width e E H c p joinPrecision M K rule

/-- A precise reply also pays a common rate for its bands and collars. -/
theorem MemberReplyWithinWithPrecisions.toMemberReplyWithin
    {cols : ι → Set ℝ} {width floor : ℝ} {e : Fin v}
    (reply : MemberReplyWithinWithPrecisions A L cuts seed G Good cols width floor e) :
    MemberReplyWithin A L cuts seed G Good cols width e := by
  obtain ⟨E, H, c, p, joinPrecision, M, K, rule, _, joinPositive, lifts, agree, common, c0, positive,
    members, rest⟩ := reply
  exact ⟨E, H, c, min p joinPrecision, M, K, rule, lifts, agree, common, c0, lt_min positive joinPositive,
    members.monoWithPrecisions (fun _ _ h => h) c0 le_rfl (min_le_left _ _) (min_le_right _ _), rest⟩

/-- The member reply on the working request’s safe window. -/
def MemberReply (cols : ι → Set ℝ) (e : Fin v) : Prop :=
  MemberReplyWithin A L cuts seed G Good cols W.controls.safeIntervalLength e

/-- The common columns assemble the exact replies at the supplied band
floor. Source: `03-separation.tex:78–205`; `04-calculus.tex:90–158,407–429`. -/
theorem listReplyWithin_of_memberReplies_withPrecisions (rooms : A.InAngularRooms) (order : m + 3 ≤ W.controls.taylorOrder)
    {cols : ι → Set ℝ} {width floor : ℝ} (floorPositive : 0 < floor)
    {Hm : RateThreshold m} (commonM : CommonFar A Hm)
    (meets : ∀ i a, (A.test i).geometry.commonStart < a →
      (∀ u ∈ Icc a (a + W.controls.safeIntervalLength), Hm.Ready (A.test i).path u) →
        ∃ u ∈ Icc a (a + W.controls.safeIntervalLength), u ∈ cols i)
    (replies : ∀ e, MemberReplyWithinWithPrecisions A L cuts seed G Good cols width floor e) :
    ∃ J : OwnEstimates W A L, (∀ e, (J.bounds e).sourcePrecision = min (floor / 2) 1 ∧
      (J.bounds e).fringePrecision = floor) ∧ ListReplyWithinAt W A L cuts seed G Good width J := by
  choose E H c p joinPrecision M K rule floorLe joinPositive lifts agree commonH c0 _ members transitions live rules growth good safe using replies
  obtain ⟨T, commonT, readyT⟩ := exists_common_threshold A H commonH
  let Hc : RateThreshold m := ⟨Hm.comparisons ++ T.comparisons⟩
  have toM {P : FreePath F} {u : ℝ} (h : Hc.Ready P u) : Hm.Ready P u := ((RateThreshold.ready_append Hm T).mp h).1
  have toE {P : FreePath F} {u : ℝ} (h : Hc.Ready P u) (e : Fin v) : (H e).Ready P u :=
    readyT ((RateThreshold.ready_append Hm T).mp h).2 e
  let K' : ℝ := ∑ e, |K e|
  have hK (e : Fin v) : K e ≤ K' :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun e => |K e|) (fun e _ => abs_nonneg _) (Finset.mem_univ e))
  let M' : ℝ := ∑ e, |M e|
  have hM (e : Fin v) : M e ≤ M' :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun e => |M e|) (fun e _ => abs_nonneg _) (Finset.mem_univ e))
  have columns (i : ι) (a : ℝ) (after : (A.test i).geometry.commonStart < a)
      (ready : ∀ u ∈ Icc a (a + W.controls.safeIntervalLength), Hc.Ready (A.test i).path u) :
      ∃ u ∈ Icc a (a + W.controls.safeIntervalLength), ∀ e, SafeColumn (E e i) Hc K' u := by
    obtain ⟨u, hu, mem⟩ := meets i a after fun u hu => toM (ready u hu)
    exact ⟨u, hu, fun e => SafeColumn.mono (safe e i u mem) (fun u h => toE h e) (hK e)⟩
  obtain ⟨J, precision, read⟩ := listReplyWithin_of_members_withPrecisions rooms order E lifts agree commonH c0
    floorPositive floorLe joinPositive members (c₁ := 1) transitions (commonM.append commonT) columns rule live
    (M := M') (fun e i c z hz w hw => (rules e i c z hz w hw).trans (hM e)) growth (far := T) commonT
    fun e i u after target hgood =>
      SafeColumn.mono (good e i u after ⟨target.1, target.2.1, readyT target.2.2 e⟩ hgood) (fun u h => toE h e) (hK e)
  exact ⟨J, fun e => ⟨(precision e).1, (precision e).2.2⟩, read⟩

/-- Replies certified at common column times give the joint short-window reply. -/
theorem listReplyWithin_of_memberReplies (rooms : A.InAngularRooms) (order : m + 3 ≤ W.controls.taylorOrder) {cols : ι → Set ℝ} {width : ℝ}
    {Hm : RateThreshold m} (commonM : CommonFar A Hm)
    (meets : ∀ i a, (A.test i).geometry.commonStart < a →
      (∀ u ∈ Icc a (a + W.controls.safeIntervalLength), Hm.Ready (A.test i).path u) →
        ∃ u ∈ Icc a (a + W.controls.safeIntervalLength), u ∈ cols i)
    (replies : ∀ e, MemberReplyWithin A L cuts seed G Good cols width e) : ListReplyWithin W A L cuts seed G Good width := by
  have precise (e : Fin v) : ∃ p : ℝ, 0 < p ∧ MemberReplyWithinWithPrecisions A L cuts seed G Good cols width p e := by
    obtain ⟨E, H, c, p, M, K, rule, read⟩ := replies e
    have positive : 0 < p := read.2.2.2.2.1
    exact ⟨p, positive, E, H, c, p, p, M, K, rule, le_rfl, positive, read⟩
  choose p positive selected using precise
  obtain ⟨floor, floorPositive, floorLe⟩ := exists_positive_floor p positive
  obtain ⟨J, _, read⟩ := listReplyWithin_of_memberReplies_withPrecisions A L cuts seed G Good rooms order
    floorPositive commonM meets fun e => by
      obtain ⟨E, H, c, rate, joinPrecision, M, K, rule, lower, joinPositive, bounds⟩ := selected e
      exact ⟨E, H, c, rate, joinPrecision, M, K, rule, (floorLe e).trans lower, joinPositive, bounds⟩
  exact ⟨J, read⟩

/-- Combine the member replies on the working request’s safe window. -/
theorem listReply_of_memberReplies (rooms : A.InAngularRooms) (order : m + 3 ≤ W.controls.taylorOrder) {cols : ι → Set ℝ}
    {Hm : RateThreshold m} (commonM : CommonFar A Hm)
    (meets : ∀ i a, (A.test i).geometry.commonStart < a →
      (∀ u ∈ Icc a (a + W.controls.safeIntervalLength), Hm.Ready (A.test i).path u) →
        ∃ u ∈ Icc a (a + W.controls.safeIntervalLength), u ∈ cols i)
    (replies : ∀ e, MemberReply A L cuts seed G Good cols e) : ListReply W A L cuts seed G Good :=
  listReplyWithin_of_memberReplies A L cuts seed G Good rooms order commonM meets replies

#print axioms listReplyWithin_of_memberReplies_withPrecisions
#print axioms listReplyWithin_of_memberReplies
#print axioms listReply_of_memberReplies

end Hilbert16.CleanRoom.Series
