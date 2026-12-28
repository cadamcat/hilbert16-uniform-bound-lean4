import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleReply
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOwnExtension
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOwnReply
import Hilbert16.CleanRoom.Calculus.ScheduledUnreservedClasses
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.CleanRoom.WeightedCurves.SweptListExtension
import Hilbert16.CleanRoom.WeightedCurves.SweptOwnPlans
import Hilbert16.OneRateLayers.Pending.InitialUses
/-! # The initial class after a primitive call -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.SweptOwnPlans

open Hilbert16.OneRateLayers (requestedMainLabels)
open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.RateFamilyPreparation OwnPlanRequests

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ} {V : ServedChart C} (swept : SweptOwnPlans V Z g) (S : ListAnswers V Y G)

set_option maxHeartbeats 3200000 in
/-- The planned labels of the closed request determine the primitive's
source rate. The old list is called on those same demands, in a box
fitted before the angles of the selected working answer.
Source: `03-separation.tex:91–112,142–172`;
`04-calculus.tex:34–77,95–127,223–241,505–537`. -/
theorem measuredInitial_extendSwept (short : S.ShortWindows) (c₀ : Fin v)
    (place : Fin w → Option (Fin v)) (injective : Function.Injective place)
    (labels : swept.MeasuredItems) (measured : S.MeasuredInitial) :
    (swept.extendSwept S short c₀ place injective).MeasuredInitial := by
  intro R
  let own := swept.toOwnPlanRequests
  let close := closeDemands fun x => (Y x).core
  obtain ⟨ρ₁, ρ₁small, ρ₁box, -⟩ := R.ordinary.bounded_refinement_within own.box own.box_open own.box_germ
  obtain ⟨ρ₂, ρ₂small, -, -⟩ := ρ₁.bounded_refinement_within univ isOpen_univ (mem_univ _)
  obtain ⟨σ, smaller, larger, fit⟩ := exists_fittingRoom Z.core (own.plan (close R)) ρ₂
  have wide (r : OrdinaryRoom n b) : r.smaller ⊆ r.larger := fun _ h => r.closure_inside (subset_closure h)
  have closedBox : closure σ.larger ⊆ own.box :=
    (closure_mono (larger.trans ρ₂small)).trans (ρ₁.closure_inside.trans ρ₁box)
  have σsmall : σ.smaller ⊆ R.ordinary.smaller :=
    (wide σ).trans (larger.trans (ρ₂small.trans ((wide ρ₁).trans ρ₁small)))
  have σlarge : σ.larger ⊆ R.ordinary.larger :=
    larger.trans (ρ₂small.trans ((wide ρ₁).trans (ρ₁small.trans (wide _))))
  let model := own.plan ((close R).withRoom σ)
  obtain ⟨ceiling, room, bound, W₀, prev, positive, opened, center, prev0, serve⟩ := measured model
  obtain ⟨rate, rate0, read⟩ := labels.2 (requestedMainLabels model) (model.derivatives.sup List.length)
  refine ⟨ceiling, room, bound, W₀.withItems model, min prev rate, positive, opened, center,
    lt_min prev0 rate0, ?_⟩
  intro R' words below
  have alike := words.sameItems
  let R₁ := (close R').withRoom σ
  have alikeJ : (own.plan (close R)).SameListItems (own.plan R₁) := by
    have h := closeDemands_items (fun x => (Y x).core) alike
    exact own.plan_listItems ⟨h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations,
      h.ordinaryDomainRequirements⟩
  have laterClose : LaterRequestExtension R' (close R') :=
    later_iff.mpr ⟨⟨⟨⟨subset_rfl, le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl⟩,
      fun _ h => h, le_rfl, le_rfl⟩, fun _ _ => le_rfl⟩,
      ⟨demands_closeDemands (fun x => (Y x).core) R', fun _ h fresh => (fresh h).elim, fun _ h _ => h⟩⟩
  have laterR₁ : LaterRequestExtension R' R₁ := by
    refine laterExtension_trans laterClose (later_withRoom (close R') ?_ ?_)
    · show σ.smaller ⊆ R'.ordinary.smaller
      rw [alike.ordinary]
      exact σsmall
    · show σ.larger ⊆ R'.ordinary.larger
      rw [alike.ordinary]
      exact σlarge
  have laterP : LaterRequestExtension R₁ (own.plan R₁) := own.plan_later R₁
  have joinsP : (own.plan R₁).retainedJoins = R'.retainedJoins := own.plan_joins R₁
  obtain ⟨a, W, on, same, later, joins, wideRoom, jet, taylor, agree, oldFloor⟩ :=
    serve (own.plan R₁) (own.plan_before ((closeDemands_before _ words).withRoom σ)) fun j held =>
      ((refines_iff.mp laterP.1).1.angle j).trans (below j (joinsP ▸ held))
  let O := (S.working a).controls
  let J := (own.plan R₁).lowerAngles O.maximumJoinEpsilon O.maximumJoinEpsilon_positive
  have asks (x : Fin v) : PaysFiniteRequest (own.plan R₁) ((S.working a).member x) :=
    (same x).symm ▸ pays_of_later later
  have inside (x : Fin v) := refines_iff.mp (asks x).refines
  have demands (x : Fin v) : DemandsIn J ((S.working a).items x) := by
    have d := demands_of_member (inside x).2
    exact ⟨d.labels, d.words, d.uses, d.transitions, d.normalizations, d.named⟩
  have children (x : Fin v) : HasChildren (Y x).core J := by
    have h := (closeDemands_closed (fun x => (Y x).core) R' σ x).children.mono (R' := own.plan R₁)
      (fun t ht => own.plan_transitions R₁ t ht) (refines_iff.mp laterP.1).2.uses
    exact ⟨h.main, h.background⟩
  have controlsJ : ControlsIn (O.withItems J) O :=
    ⟨subset_rfl, le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl⟩
  have floors := (inside c₀).1
  have roomP : (own.plan R₁).ordinary.larger ⊆ σ.larger := (refines_iff.mp laterP.1).1.larger
  have laterJ : LaterRequestExtension J (O.withItems J) :=
    later_lowered (PaysControls.ofItems (O := O) (X := (S.working a).items c₀) (pays_iff.mp (asks c₀)).1)
  have laterR : LaterRequestExtension R' (O.withItems J) := by
    have up : LaterRequestExtension (own.plan R₁) (O.withItems J) := by
      refine laterExtension_trans (O := J) (later_iff.mpr ⟨⟨⟨⟨subset_rfl, le_rfl, fun j => ?_, le_rfl, le_rfl, le_rfl,
        subset_rfl, subset_rfl⟩, fun _ h => h, le_rfl, le_rfl⟩, fun j held => ?_⟩,
        ⟨⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩,
          fun _ h fresh => (fresh h).elim, fun _ h _ => h⟩⟩) laterJ
      · exact min_le_left _ _
      · have top := later.2.1 j held
        rw [← same c₀] at top
        exact le_min le_rfl top
    exact laterExtension_trans laterR₁ (laterExtension_trans laterP up)
  have each : ∀ q, Paid S a J q ∧ own.Fitted S a q J := by
    rintro (_ | x)
    · refine ⟨trivial, (own.plan_closed R₁).lowerAngles _ _, ⟨R₁, rfl⟩, laterJ, ?_,
        (closure_mono (floors.larger.trans roomP)).trans closedBox, ?_⟩
      · exact fit.demands (closure_mono (floors.larger.trans roomP)) alikeJ.labels.subset
          (fun u h => alikeJ.domainUses ▸ h) fun t h => alikeJ.transitions ▸ h
      · exact fun U listed near => (S.fits a c₀ (S.on_subset a _ _ (subset_univ _) on)).2.2 U ((demands c₀).named U listed)
          near
    · have d := demands x
      exact ⟨refines_member controlsJ ⟨d.labels, d.words, d.uses, d.transitions, d.normalizations, d.named⟩,
        fun _ => (children x).cutsClosed _⟩
  let out : LongAnswer S w := ⟨a, fun _ => J⟩
  have pay : (swept.extendSwept S short c₀ place injective).ShortSourceFloor out (min prev rate) := by
    refine swept.shortSourceFloor_extendSwept S short c₀ place injective out (oldFloor.mono (min_le_left _ _)) ?_
    intro Q e _ key wordsQ
    have classQ : model.SameBeforeCeiling (own.plan R₁) :=
      own.plan_before ((closeDemands_before _ words).withRoom σ)
    have order : (own.plan Q).derivatives = model.derivatives := wordsQ.trans classQ.derivatives
    refine (read Q ?_ (by rw [order])).mono (min_le_right _ _)
    have sameLabels : requestedMainLabels J = requestedMainLabels model :=
      requested_eq classQ.labels classQ.domainUses
    exact (key.trans sameLabels).subset
  refine ⟨out, O.withItems J, ⟨S.on_subset _ _ _ (subset_univ _) on, fun e _ => each (place e)⟩,
    fun _ => rfl, laterR, (congrArg PacketRequest.retainedJoins (same c₀)).trans (joins.trans joinsP),
    wideRoom.trans (congrArg (fun W : PacketRequest m n k b => W.ordinary.larger) (same c₀)).ge,
    (congrArg PacketRequest.jetOrder (same c₀)).trans_le jet, (congrArg PacketRequest.taylorOrder (same c₀)).trans_le taylor,
    ?_, pay⟩
  · have old : W₀.SameBeforeCeiling ((S.working a).member c₀) := by
      rw [same c₀]
      exact agree
    have items : (own.plan ((close R).withRoom σ)).SameBeforeCeiling (own.plan R₁) :=
      own.plan_before ((closeDemands_before _ words).withRoom σ)
    exact ⟨items.labels, old.retainedJoins, items.domainUses, items.derivatives, items.transitions,
      items.normalizations, old.jetOrder, old.taylorOrder, old.angularBufferPowers, old.safeIntervalLength,
      old.collarWindowConstant, old.ordinary, items.ordinaryDomainRequirements⟩

#print axioms measuredInitial_extendSwept

end Hilbert16.CleanRoom.JointGrowth.SweptOwnPlans
