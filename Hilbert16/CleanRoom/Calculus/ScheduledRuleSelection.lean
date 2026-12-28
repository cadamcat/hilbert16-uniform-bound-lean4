import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleReply
import Hilbert16.CleanRoom.Calculus.ScheduledUnreservedClasses
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # The finite source classes of a formula extension -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ} {V : ServedChart C} (rule : ListRule V Y G Z g)
  (S : ListAnswers V Y G) (place : Fin w → Option (Fin v)) (injective : Function.Injective place)
  (propagate : ∀ floor : ℝ, 0 < floor → ∃ next : ℝ, 0 < next ∧
    ∀ a : LongAnswer S w, S.ShortSourceFloor a.inner floor →
      (rule.extend S place injective).ShortSourceFloor a next)

include propagate

set_option maxHeartbeats 2200000 in
/-- Close the new demands first. The resulting operand class fixes
both its angular ceiling and its source precision before the numerical
angles, side weight and start of the extended answer.
Source: `03-separation.tex:91–112,142–172`;
`04-calculus.tex:34–77,223–241,245–354,505–537`. -/
theorem measuredInitial_extend (measured : S.MeasuredInitial) :
    (rule.extend S place injective).MeasuredInitial := by
  intro R
  let c₀ := rule.operand rule.top
  let close := closeDemands fun x => (Y x).core
  obtain ⟨σ, smaller, larger, fit⟩ := exists_fittingRoom Z.core (rule.next (close R)) R.ordinary
  obtain ⟨ceiling₀, room, bound, W₀, floor, positive₀, opened, center, positive, serve⟩ :=
    measured (rule.need c₀ ((rule.next (close R)).withRoom σ))
  obtain ⟨next, next0, advance⟩ := propagate floor positive
  let ceiling (j : Fin m) : ℝ := min (ceiling₀ j) (rule.ceil ((rule.next (close R)).withRoom σ) j)
  refine ⟨ceiling, room, bound, W₀.withItems ((rule.next (close R)).withRoom σ), next,
    fun j => lt_min (positive₀ j) (rule.ceil_positive _ j), opened, center, next0, ?_⟩
  intro R' words below
  have alike := words.sameItems
  let R₁ := close R'
  let J₀ := rule.next R₁
  let J := J₀.withRoom σ
  let D₀ := rule.need c₀ J
  let D := capAngles (D₀.raiseSideWeight (rule.side J)) (rule.ceil J) (rule.ceil_positive J)
  have alikeJ₀ : (rule.next (close R)).SameItems J₀ := rule.next_items (closeDemands_items _ alike)
  have paysR : PaysFiniteRequest R' R₁ := ⟨refines_iff.mpr ⟨⟨subset_rfl, le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl,
    subset_rfl, subset_rfl⟩, demands_closeDemands (fun x => (Y x).core) R'⟩, fun _ h => h, le_rfl, le_rfl⟩
  have paysJ₀ : PaysFiniteRequest R₁ J₀ := rule.next_pays R₁
  have roomJ₀ : J₀.ordinary = R.ordinary := (rule.next_ordinary R₁).trans alike.ordinary
  have paysJ : PaysFiniteRequest J₀ J := ⟨refines_withRoom (PacketRequest.refines_refl J₀)
    (by rw [roomJ₀]; exact smaller) (by rw [roomJ₀]; exact larger), fun _ h => h, le_rfl, le_rfl⟩
  have paysD : PaysFiniteRequest J D :=
    (rule.need_pays c₀ J).trans (pays_capAngles D₀ (rule.side J) (rule.ceil J) (rule.ceil_positive J))
  have joinsD₀ : D₀.retainedJoins = R'.retainedJoins := (rule.need_joins c₀ J).trans (rule.next_joins R₁)
  have joinsD : D.retainedJoins = R'.retainedJoins := joinsD₀
  have ceilingsD₀ : D₀.maximumJoinEpsilon = R'.maximumJoinEpsilon :=
    (rule.need_ceilings c₀ J).trans (rule.next_ceilings R₁)
  have ceilingsD (j : Fin m) (held : j ∈ R'.retainedJoins) : D.maximumJoinEpsilon j = R'.maximumJoinEpsilon j := by
    have h : j ∈ (D₀.raiseSideWeight (rule.side J)).retainedJoins := by
      change j ∈ D₀.retainedJoins
      rw [joinsD₀]
      exact held
    exact (capAngles_joined _ _ (rule.ceil_positive J) h).trans (congrFun ceilingsD₀ j)
  obtain ⟨a, W, on, same, later, joins, wide, jet, taylor, agree, paidFloor⟩ :=
    serve D ((rule.need_before c₀ ((rule.next_before (closeDemands_before _ words)).withRoom σ)).trans
      (capAngles_before D₀ (rule.side J) (rule.ceil J) (rule.ceil_positive J))) fun j held => by
    rw [ceilingsD j (joinsD ▸ held)]
    exact (below j (joinsD ▸ held)).trans (min_le_left _ _)
  have asks (x : Fin v) : PaysFiniteRequest D ((S.working a).member x) := (same x).symm ▸ pays_of_later later
  have inside (x : Fin v) := refines_iff.mp (paysD.trans (asks x)).refines
  have demands (x : Fin v) : DemandsIn J ((S.working a).items x) := demands_of_member (inside x).2
  have children (x : Fin v) : HasChildren (Y x).core J := by
    refine (closeDemands_closed (fun x => (Y x).core) R' R'.ordinary x).children.mono (fun t ht => ?_)
      (refines_iff.mp paysJ₀.refines).2.uses
    exact (rule.next_transitions R₁) ▸ ht
  have joinsA : (S.working a).controls.retainedJoins = R'.retainedJoins :=
    (congrArg PacketRequest.retainedJoins (same c₀)).trans (joins.trans joinsD)
  have ctl := (refines_iff.mp (asks c₀).refines).1
  let A : LongAnswer S w := ⟨a, fun _ => J⟩
  have inherited : ∀ q, rule.Paid S a J q ∧ rule.Fitted S a q J ∧ rule.Controlled S a q J := by
    rintro (_ | x)
    · refine ⟨fun o => (rule.need_top o J).trans
        ((pays_capAngles D₀ (rule.side J) (rule.ceil J) (rule.ceil_positive J)).refines.trans (asks _).refines),
        ⟨rule.next_closed R₁ σ,
        fit.demands (closure_mono (inside c₀).1.larger) alikeJ₀.labels.subset
          (fun u h => alikeJ₀.domainUses ▸ h) fun t h => alikeJ₀.transitions ▸ h⟩, (le_max_right _ _).trans ctl.side,
        fun t _ => ?_⟩
      by_cases held : t.band ∈ R'.retainedJoins
      · have sameBand : ∀ t' : TransitionRequest m, t'.band = t.band →
            (t' ∈ ((rule.next (close R)).withRoom σ).transitions ↔ t' ∈ J.transitions) :=
          fun t' _ => Iff.of_eq (congrArg (t' ∈ ·) alikeJ₀.transitions.symm)
        exact (ctl.angle t.band).trans ((ceilingsD t.band held).le.trans ((below t.band held).trans
          ((min_le_right _ _).trans (le_of_eq (rule.ceil_band _ _ t.band sameBand)))))
      · refine (ctl.angle t.band).trans (capAngles_free _ _ (rule.ceil_positive J) ?_)
        change t.band ∉ D₀.retainedJoins
        rw [joinsD₀]
        exact held
    · exact ⟨(demands x).refines, fun _ => (children x).cutsClosed _, trivial⟩
  refine ⟨A, (S.working a).controls.withItems J, ⟨S.on_subset _ _ _ (subset_univ _) on,
    fun e _ => inherited (place e)⟩, fun _ => rfl, ?_, joinsA,
    wide.trans (congrArg (fun W : PacketRequest m n k b => W.ordinary.larger) (same c₀)).ge,
    (congrArg PacketRequest.jetOrder (same c₀)).trans_le jet, (congrArg PacketRequest.taylorOrder (same c₀)).trans_le taylor,
    ?_, advance A paidFloor⟩
  · have h := (pays_iff.mp ((((paysR.trans paysJ₀).trans paysJ).trans paysD).trans (asks c₀))).1
    have d := (refines_iff.mp ((paysR.trans paysJ₀).trans paysJ).refines).2
    refine later_iff.mpr ⟨⟨⟨⟨h.controls.joins, h.controls.side, h.controls.angle, h.controls.jet, h.controls.taylor,
      h.controls.backstep, h.controls.smaller, h.controls.larger⟩, h.buffers, h.safe, h.collar⟩, fun j held => ?_⟩,
      ⟨⟨d.labels, d.words, d.uses, d.transitions, d.normalizations, d.named⟩, fun r present fresh => ?_,
        fun t present _ => ?_⟩⟩
    · have ceiling := later.2.1 j (joinsD.symm ▸ held)
      rw [ceilingsD j held, ← same c₀] at ceiling
      exact ceiling
    · exact (fresh (rule.next_normalizations R₁ ▸ present)).elim
    · exact rule.next_transitions R₁ ▸ present
  · have old : W₀.SameBeforeCeiling ((S.working a).member c₀) := by
      rw [same c₀]
      exact agree
    have items : ((rule.next (close R)).withRoom σ).SameBeforeCeiling J :=
      (rule.next_before (closeDemands_before _ words)).withRoom σ
    exact ⟨items.labels, old.retainedJoins, items.domainUses, items.derivatives, items.transitions,
      items.normalizations, old.jetOrder, old.taylorOrder, old.angularBufferPowers, old.safeIntervalLength,
      old.collarWindowConstant, old.ordinary, items.ordinaryDomainRequirements⟩

set_option maxHeartbeats 2200000 in
/-- Gather the old items of each reader at the prescribed order
bound. The selected inner answer pays the floor used by the rule
and the bounded order whenever no join is held.
Source: `04-calculus.tex:34–77,223–241,245–354,505–537`. -/
theorem measuredLater_extend (measured : S.MeasuredLater) :
    (rule.extend S place injective).MeasuredLater := by
  intro A P some on R₀ T
  obtain ⟨e₁, he₁⟩ := some
  let asks₀ : ListRequest m n k v b := ⟨R₀.controls, fun x => gatherDemands ((S.working A.inner).items x)
    (fun e => rule.asked x (place e) (R₀.member e)) (rule.readersOf place P x)⟩
  obtain ⟨bound, floor, positive, serve⟩ := measured A.inner (rule.reads place P)
    ⟨_, mem_reads (rule := rule) he₁ rfl rule.top⟩ on.1 asks₀ (T + w * T)
  obtain ⟨next, next0, advance⟩ := propagate floor positive
  refine ⟨bound, next, next0, fun R joinsR same jetR taylorR extension => ?_⟩
  have memberSame (e : Fin w) (he : e ∈ P) : (R₀.member e).SameListItems (R.member e) := by
    change (R₀.controls.withItems (R₀.items e)).SameListItems (R.controls.withItems (R.items e))
    rw [same e he]
    exact PacketRequest.withItems_sameListItems joinsR
  have memberWords (e : Fin w) (he : e ∈ P) : (R.member e).derivatives = (R₀.member e).derivatives :=
    (congrArg PacketRequest.derivatives (same e he) : (R.items e).derivatives = (R₀.items e).derivatives)
  have askedSame (x : Fin v) : gatherDemands ((S.working A.inner).items x)
      (fun e => rule.asked x (place e) (R.member e)) (rule.readersOf place P x) = asks₀.items x := by
    refine gatherDemands_congr _ _ fun e he X => rule.asked_join_congr x (place e) (memberSame e ?_)
      (memberWords e ?_) X <;>
    · simp only [readersOf, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at he
      exact he.1
  have orders : max R.controls.jetOrder R.controls.taylorOrder + w * max R.controls.jetOrder R.controls.taylorOrder ≤
      T + w * T := Nat.add_le_add (max_le jetR taylorR) (Nat.mul_le_mul_left _ (max_le jetR taylorR))
  obtain ⟨a', I', on', own, paid, joins, room, paidFloor, bounded⟩ := rule.extendedLater S place injective A.inner A.items P R
    ⟨e₁, he₁⟩ on.1 (fun e he => (on.2 e he).1) (fun e he => (on.2 e he).2.1) (fun e he => (on.2 e he).2.2) extension
    (fun a' => S.ShortSourceFloor a' floor ∧ ((S.working a').controls.jetOrder ≤ bound ∧ (S.working a').controls.taylorOrder ≤ bound))
    fun asks items joinsAsks jetAsks taylorAsks later => by
      obtain ⟨a₂, ⟨h, p, j, r⟩, rate, size⟩ := serve asks (joinsAsks.trans joinsR)
        (fun x _ => (items x).trans (askedSame x)) (jetAsks.trans orders) (taylorAsks.trans orders) later
      exact ⟨a₂, h, p, j, r, rate, size⟩
  exact ⟨⟨a', I'⟩, ⟨⟨on', own⟩, paid, joins, room⟩, advance ⟨a', I'⟩ paidFloor, bounded⟩

#print axioms measuredInitial_extend
#print axioms measuredLater_extend

end Hilbert16.CleanRoom.JointGrowth.ListRule
