import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionCuts
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionData
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionReply
import Hilbert16.CleanRoom.Calculus.ScheduledFixedItems
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPreparedListRule
import Hilbert16.OwningSymbols.NeedCeiling
/-! # The initial selector of a scheduled list extension

Fix the closed operand demand with its words and room before choosing
the old class. Its order ceiling, reserve and reply estimates hold at
the very answer used by the extended list.
Source: `03-separation.tex:91–112,142–172`;
`04-calculus.tex:34–77,223–241,245–354,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {S : PreparedListAnswerData V Y G} {R : PacketRequest m n k b}

def ScheduledInitialClass.SelectsWith (cls : ScheduledInitialClass S R) (receipt : S.Answer → Prop) : Prop :=
  ∀ Q, R.SameBeforeCeiling Q → (∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ cls.ceiling j) →
    ∃ a W, S.On a univ ∧ (∀ e, (S.working a).member e = W) ∧ LaterRequestExtension Q W ∧
      W.retainedJoins = Q.retainedJoins ∧ cls.room ⊆ W.ordinary.larger ∧
      W.jetOrder ≤ cls.orderBound ∧ W.taylorOrder ≤ cls.orderBound ∧
      cls.model.SameBeforeCeiling W ∧ S.reserve a ≤ cls.reserveBound ∧ (R.SameExceptAngles Q → receipt a)

theorem ScheduledInitialClass.selectsWith_true (cls : ScheduledInitialClass S R) :
    cls.SelectsWith (fun _ => True) := by
  intro Q same below
  obtain ⟨a, W, on, common, advance, joins, fits, jets, taylor, model, reserve⟩ := cls.select Q same below
  exact ⟨a, W, on, common, advance, joins, fits, jets, taylor, model, reserve, fun _ => trivial⟩

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ} {V : ServedChart C} (rule : ListRule V Y G Z g)
  (S : PreparedListAnswerData V Y G) (place : Fin w → Option (Fin v))

/-- The non-angular controls of the closure and operand request are
fixed by the old class before its contour angles are chosen. -/
structure Numerical : Prop where
  closure : ∀ {R Q : PacketRequest m n k b}, R.SameExceptAngles Q →
    (rule.next R).SameExceptAngles (rule.next Q)
  operand : ∀ x {R Q : PacketRequest m n k b}, R.SameExceptAngles Q →
    (rule.need x R).SameExceptAngles (rule.need x Q)

set_option maxHeartbeats 3000000 in
/-- The selected inner answer pays the full reserve of the longer list. -/
theorem scheduledInitialWhen (fixed : Prop) (R : PacketRequest m n k b) :
    ∃ need : PacketRequest m n k b, ∀ (cls : ScheduledInitialClass S need) (receipt : S.Answer → Prop),
      cls.SelectsWhen fixed receipt →
      ∃ next : ScheduledInitialClass (rule.extendScheduledData S place) R,
        next.reserveBound = cls.reserveBound ∧
        next.model.ordinaryDomainRequirements =
          (rule.next (closeDemands (fun x => (Y x).core) (withZeros Z.core R))).ordinaryDomainRequirements ∧
        next.SelectsWhen fixed (fun a : ScheduledLongAnswer S w => (fixed → rule.Numerical) → receipt a.inner) := by
  let c₀ := rule.operand rule.top
  let close := fun R => closeDemands (fun x => (Y x).core) (withZeros Z.core R)
  obtain ⟨σ, smaller, larger, fit⟩ := exists_fittingRoom Z.core (rule.next (close R)) R.ordinary
  let base := (rule.next (close R)).withRoom σ
  refine ⟨(rule.need c₀ base).raiseSideWeight (rule.side base), fun cls receipt serve => ?_⟩
  let ceiling (j : Fin m) : ℝ := min (cls.ceiling j) (rule.ceil ((rule.next (close R)).withRoom σ) j)
  let model := cls.model.withItems ((rule.next (close R)).withRoom σ)
  let T := rule.extendScheduledData S place
  suffices ready : ∀ Q, R.SameBeforeCeiling Q → (∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ ceiling j) →
      ∃ (a : ScheduledLongAnswer S w) (W : PacketRequest m n k b),
        T.On a univ ∧ (∀ e, (T.working a).member e = W) ∧ LaterRequestExtension Q W ∧
        W.retainedJoins = Q.retainedJoins ∧ cls.room ⊆ W.ordinary.larger ∧
        W.jetOrder ≤ cls.orderBound ∧ W.taylorOrder ≤ cls.orderBound ∧
        model.SameBeforeCeiling W ∧ T.reserve a ≤ cls.reserveBound ∧ ((fixed → R.SameExceptAngles Q) → (fixed → rule.Numerical) → receipt a.inner) by
    refine ⟨⟨ceiling, fun j => lt_min (cls.ceiling_positive j) (rule.ceil_positive _ j),
      cls.room, cls.room_open, cls.room_contains, cls.orderBound, model, cls.reserveBound, cls.reserve_nonnegative,
      ?_⟩, rfl, rfl, ready⟩
    intro Q same small
    obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, paid, _⟩ := ready Q same small
    exact ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, paid⟩
  intro R' words below
  have enriched := fixedItems_before Z.core words
  have alike := enriched.sameItems
  let R₁ := close R'
  let J₀ := rule.next R₁
  let J := J₀.withRoom σ
  let D₀ := rule.need c₀ J
  let D := capAngles (D₀.raiseSideWeight (rule.side J)) (rule.ceil J) (rule.ceil_positive J)
  have alikeJ₀ : (rule.next (close R)).SameItems J₀ := rule.next_items (closeDemands_items _ alike)
  have paysClosed : PaysFiniteRequest (withZeros Z.core R') R₁ := ⟨refines_iff.mpr ⟨⟨subset_rfl, le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl,
    subset_rfl, subset_rfl⟩, demands_closeDemands (fun x => (Y x).core) (withZeros Z.core R')⟩, fun _ h => h, le_rfl, le_rfl⟩
  have paysR : PaysFiniteRequest R' R₁ :=
    ⟨(withZeros_refines _ _).trans paysClosed.refines, fun _ h => h, le_rfl, le_rfl⟩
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
  have pre := rule.need_before c₀ ((rule.next_before (closeDemands_before (fun x => (Y x).core) enriched)).withRoom σ)
  have before : ((rule.need c₀ base).raiseSideWeight (rule.side base)).SameBeforeCeiling D :=
    ⟨pre.labels, pre.retainedJoins, pre.domainUses, pre.derivatives, pre.transitions, pre.normalizations,
      pre.jetOrder, pre.taylorOrder, pre.angularBufferPowers, pre.safeIntervalLength, pre.collarWindowConstant,
      pre.ordinary, pre.ordinaryDomainRequirements⟩
  obtain ⟨a, W, on, same, later, joins, wide, jet, taylor, agree, reserve, paid⟩ :=
    serve D before fun j held => by
    rw [ceilingsD j (joinsD ▸ held)]
    exact (below j (joinsD ▸ held)).trans (min_le_left _ _)
  have receiptAt (agrees : fixed → R.SameExceptAngles R') (numeric : fixed → rule.Numerical) : receipt a := by
    apply paid
    intro active
    have agrees := agrees active
    have numeric := numeric active
    have closed : (close R).SameExceptAngles R₁ :=
      ⟨closeDemands_before (fun x => (Y x).core) enriched, agrees.backstep, agrees.minimumSideWeight⟩
    have next := numeric.closure closed
    have common : base.SameExceptAngles J :=
      ⟨next.toSameBeforeCeiling.withRoom σ, next.backstep, next.minimumSideWeight⟩
    have sameD := numeric.operand c₀ common
    refine ⟨?_, sameD.backstep, ?_⟩
    · exact ⟨sameD.labels, sameD.retainedJoins, sameD.domainUses, sameD.derivatives,
        sameD.transitions, sameD.normalizations, sameD.jetOrder, sameD.taylorOrder,
        sameD.angularBufferPowers, sameD.safeIntervalLength, sameD.collarWindowConstant,
        sameD.ordinary, sameD.ordinaryDomainRequirements⟩
    · exact congrArg₂ max sameD.minimumSideWeight
        (rule.side_shape _ _ common.toSameBeforeCeiling.sameGrowthShape).symm
  have asks (x : Fin v) : PaysFiniteRequest D ((S.working a).member x) := (same x).symm ▸ pays_of_later later
  have inside (x : Fin v) := refines_iff.mp (paysD.trans (asks x)).refines
  have demands (x : Fin v) : DemandsIn J ((S.working a).items x) := demands_of_member (inside x).2
  have children (x : Fin v) : HasChildren (Y x).core J := by
    refine (closeDemands_closed (fun x => (Y x).core) (withZeros Z.core R') R'.ordinary x).children.mono (fun t ht => ?_)
      (refines_iff.mp paysJ₀.refines).2.uses
    exact (rule.next_transitions R₁) ▸ ht
  have joinsA : (S.working a).controls.retainedJoins = R'.retainedJoins :=
    (congrArg PacketRequest.retainedJoins (same c₀)).trans (joins.trans joinsD)
  have ctl := (refines_iff.mp (asks c₀).refines).1
  let A : ScheduledLongAnswer S w := ⟨a, fun _ => J⟩
  have inherited : ∀ q, (listRule_zero rule).PaidAtAnswer S a J q ∧ rule.ScheduledFitted S a q J ∧ (listRule_zero rule).ControlledAtAnswer S a q J := by
    rintro (_ | x)
    · refine ⟨fun o => (rule.need_top o J).trans
        ((pays_capAngles D₀ (rule.side J) (rule.ceil J) (rule.ceil_positive J)).refines.trans (asks _).refines),
        ⟨⟨rule.next_closed R₁ σ, (rule.next_joins R₁).trans joinsA.symm,
          (listsFixedZeros_withZeros Z.core R').mono ((paysClosed.trans paysJ₀).trans paysJ).refines⟩,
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
    ?_, reserve, receiptAt⟩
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
  · have old : cls.model.SameBeforeCeiling ((S.working a).member c₀) := by
      rw [same c₀]
      exact agree
    have items : ((rule.next (close R)).withRoom σ).SameBeforeCeiling J :=
      (rule.next_before (closeDemands_before (fun x => (Y x).core) enriched)).withRoom σ
    exact ⟨items.labels, old.retainedJoins, items.domainUses, items.derivatives, items.transitions,
      items.normalizations, old.jetOrder, old.taylorOrder, old.angularBufferPowers, old.safeIntervalLength,
      old.collarWindowConstant, old.ordinary, items.ordinaryDomainRequirements⟩

theorem scheduledInitialWith (R : PacketRequest m n k b) :
    ∃ need : PacketRequest m n k b, ∀ (cls : ScheduledInitialClass S need) (receipt : S.Answer → Prop),
      cls.SelectsWith receipt →
      ∃ next : ScheduledInitialClass (rule.extendScheduledData S place) R,
        next.reserveBound = cls.reserveBound ∧
        next.model.ordinaryDomainRequirements =
          (rule.next (closeDemands (fun x => (Y x).core) (withZeros Z.core R))).ordinaryDomainRequirements ∧
        next.SelectsWith (fun a : ScheduledLongAnswer S w => rule.Numerical → receipt a.inner) := by
  obtain ⟨need, lift⟩ := rule.scheduledInitialWhen S place True R
  refine ⟨need, fun cls receipt serves => ?_⟩
  have serve : cls.SelectsWhen True receipt := by
    intro Q same under
    obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, paid⟩ := serves Q same under
    exact ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, fun h => paid (h trivial)⟩
  obtain ⟨next, bound, domains, select⟩ := lift cls receipt serve
  refine ⟨next, bound, domains, fun Q same under => ?_⟩
  obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, paid⟩ := select Q same under
  exact ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve,
    fun h numeric => paid (fun _ => h) (fun _ => numeric)⟩

theorem scheduledInitial (A : ScheduledPreparedListAnswers V Y G) (R : PacketRequest m n k b) :
    Nonempty (ScheduledInitialClass (rule.extendScheduledData A.toPreparedListAnswerData place) R) := by
  obtain ⟨need, lift⟩ := rule.scheduledInitialWith A.toPreparedListAnswerData place R
  obtain ⟨cls⟩ := A.initial need
  obtain ⟨next, _⟩ := lift cls _ cls.selectsWith_true
  exact ⟨next⟩

#print axioms scheduledInitialWhen
#print axioms scheduledInitialWith
#print axioms scheduledInitial

end Hilbert16.CleanRoom.JointGrowth.ListRule
