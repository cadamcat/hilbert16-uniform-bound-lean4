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
import Hilbert16.CleanRoom.Calculus.FormationLaterAsk
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # Initial answers to a formation request -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {Z : FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {g : PacketRequest m n k b → ℝ}

/-- The selected old answer pays the literal items of an old occurrence or
    the prepared demand of each operand of the appended member. -/
def PaidAt (rule : ListRule V Y G Z g) (working : ListRequest m n k v b)
    (items : PacketRequest m n k b) : Option (Fin v) → Prop
  | some x => (working.controls.withItems items).Refines (working.member x)
  | none => ∀ o, (rule.need (rule.operand o) items).Refines (working.member (rule.operand o))

/-- The old cuts or the fitted room pay the occurrence's closing demands. -/
def FittedAt (rule : ListRule V Y G Z g) (working : ListRequest m n k v b)
    (on : Set (Fin v) → Prop) (cuts : ∀ x, on {x} → WorkingCuts (Y x).core (working.member x)) :
    Option (Fin v) → PacketRequest m n k b → Prop
  | some x, R => ∀ h : on {x}, CutsClosed (cuts x h) R
  | none, R => rule.Closed R ∧ FitsAll Z.core working.controls.ordinary R

/-- The selected working controls meet the rule's side and angular bounds. -/
def ControlledAt (rule : ListRule V Y G Z g) (working : ListRequest m n k v b) :
    Option (Fin v) → PacketRequest m n k b → Prop
  | some _, _ => True
  | none, R => rule.side R ≤ working.controls.minimumSideWeight ∧
      ∀ t ∈ R.transitions, working.controls.maximumJoinEpsilon t.band ≤ rule.ceil R t.band

/-- Use the operand's initial selection to pay the closed finite formation
request. The working controls and cuts suffice for this selection.
Source: `03-separation.tex:91–112,132–172`; `04-calculus.tex:34–77,223–241,291–313`. -/
theorem initialFromOperands (rule : ListRule V Y G Z g) {Answer : Type}
    (working : Answer → ListRequest m n k v b) (On : Answer → Set (Fin v) → Prop)
    (cuts : ∀ a x, On a {x} → WorkingCuts (Y x).core ((working a).member x))
    (initial : ∀ R : PacketRequest m n k b, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ Rw : PacketRequest m n k b, R.SameItems Rw →
        ∃ room : Set (ComplexSpace n), IsOpen room ∧ complexify b ∈ room ∧
        ∃ bound : ℕ, ∃ W₀ : PacketRequest m n k b,
          ∀ R', Rw.SameBeforeCeiling R' → (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) →
            ∃ a W, On a univ ∧ (∀ e, (working a).member e = W) ∧ LaterRequestExtension R' W ∧
              W.retainedJoins = R'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧ W.jetOrder ≤ bound ∧
              W.taylorOrder ≤ bound ∧ W₀.SameBeforeCeiling W)
    (R : PacketRequest m n k b) :
    ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧ ∀ Rw : PacketRequest m n k b, R.SameItems Rw →
      ∃ room : Set (ComplexSpace n), IsOpen room ∧ complexify b ∈ room ∧
      ∃ bound : ℕ, ∃ W₀ : PacketRequest m n k b,
      ∀ R', Rw.SameBeforeCeiling R' → (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) →
      ∃ (a : Answer) (J : PacketRequest m n k b), On a univ ∧
        (∀ q, rule.PaidAt (working a) J q ∧ rule.FittedAt (working a) (On a) (cuts a) q J ∧
          rule.ControlledAt (working a) q J) ∧
        LaterRequestExtension R' ((working a).controls.withItems J) ∧
        (working a).controls.retainedJoins = R'.retainedJoins ∧ room ⊆ (working a).controls.ordinary.larger ∧
        (working a).controls.jetOrder ≤ bound ∧ (working a).controls.taylorOrder ≤ bound ∧
        W₀.SameBeforeCeiling ((working a).controls.withItems J) := by
  let c₀ := rule.operand rule.top
  let close := closeDemands fun x => (Y x).core
  obtain ⟨σ, smaller, larger, fit⟩ := exists_fittingRoom Z.core (rule.next (close R)) R.ordinary
  obtain ⟨ceiling₀, positive₀, serveAll⟩ := initial (rule.need c₀ ((rule.next (close R)).withRoom σ))
  let ceiling (j : Fin m) : ℝ := min (ceiling₀ j) (rule.ceil ((rule.next (close R)).withRoom σ) j)
  refine ⟨ceiling, fun j => lt_min (positive₀ j) (rule.ceil_positive _ j), fun Rw alikeW => ?_⟩
  have alikeW₀ : (rule.next (close R)).SameItems (rule.next (close Rw)) := rule.next_items (closeDemands_items _ alikeW)
  obtain ⟨room, opened, center, bound, W₀, serve⟩ :=
    serveAll (rule.need c₀ ((rule.next (close Rw)).withRoom σ)) (rule.need_items c₀ (alikeW₀.withRoom σ))
  refine ⟨room, opened, center, bound, W₀.withItems ((rule.next (close Rw)).withRoom σ),
    fun R' words below => ?_⟩
  have alike : R.SameItems R' := alikeW.trans words.sameItems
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
  obtain ⟨a, W, on, same, later, joins, wide, jet, taylor, agree⟩ :=
    serve D ((rule.need_before c₀ ((rule.next_before (closeDemands_before _ words)).withRoom σ)).trans
      (capAngles_before D₀ (rule.side J) (rule.ceil J) (rule.ceil_positive J))) fun j held => by
    rw [ceilingsD j (joinsD ▸ held)]
    exact (below j (joinsD ▸ held)).trans (min_le_left _ _)
  have asks (x : Fin v) : PaysFiniteRequest D ((working a).member x) := (same x).symm ▸ pays_of_later later
  have inside (x : Fin v) := refines_iff.mp (paysD.trans (asks x)).refines
  have demands (x : Fin v) : DemandsIn J ((working a).items x) := demands_of_member (inside x).2
  have children (x : Fin v) : HasChildren (Y x).core J := by
    refine (closeDemands_closed (fun x => (Y x).core) R' R'.ordinary x).children.mono (fun t ht => ?_)
      (refines_iff.mp paysJ₀.refines).2.uses
    exact (rule.next_transitions R₁) ▸ ht
  have joinsA : (working a).controls.retainedJoins = R'.retainedJoins :=
    (congrArg PacketRequest.retainedJoins (same c₀)).trans (joins.trans joinsD)
  have ctl := (refines_iff.mp (asks c₀).refines).1
  refine ⟨a, J, on, ?_, ?_, joinsA,
    wide.trans (congrArg (fun W : PacketRequest m n k b => W.ordinary.larger) (same c₀)).ge,
    (congrArg PacketRequest.jetOrder (same c₀)).trans_le jet, (congrArg PacketRequest.taylorOrder (same c₀)).trans_le taylor,
    ?_⟩
  · rintro (_ | x)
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
  · have old : W₀.SameBeforeCeiling ((working a).member c₀) := by
      rw [same c₀]
      exact agree
    have items : ((rule.next (close Rw)).withRoom σ).SameBeforeCeiling J :=
      (rule.next_before (closeDemands_before _ words)).withRoom σ
    exact ⟨items.labels, old.retainedJoins, items.domainUses, items.derivatives, items.transitions,
      items.normalizations, old.jetOrder, old.taylorOrder, old.angularBufferPowers, old.safeIntervalLength,
      old.collarWindowConstant, old.ordinary, items.ordinaryDomainRequirements⟩

set_option maxHeartbeats 1600000 in

#print axioms initialFromOperands

end Hilbert16.CleanRoom.JointGrowth.ListRule
