import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PlannedRoomFits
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
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.Retest.FormalArray
/-! # Later classes after a primitive call -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.SweptOwnPlans

open Hilbert16.OneRateLayers (requestedMainLabels)
open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.RateFamilyPreparation OwnPlanRequests

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ} {V : ServedChart C} (swept : SweptOwnPlans V Z g) (S : ListAnswers V Y G)

set_option maxHeartbeats 6500000 in
/-- The selected primitive keeps its planned working labels on every
ordinary room of a fixed item class. Inactive slots may use the template
itself. The finite union of these two label sets for each index fixes
a positive source rate before the room and the angles are chosen.
Source: `03-separation.tex:91–112,142–172`;
`04-calculus.tex:34–77,95–127,223–241,505–537`. -/
theorem measuredLater_extendSwept (short : S.ShortWindows) (c₀ : Fin v)
    (place : Fin w → Option (Fin v)) (injective : Function.Injective place)
    (labels : swept.MeasuredItems) (measured : S.MeasuredLater) :
    (swept.extendSwept S short c₀ place injective).MeasuredLater := by
  classical
  intro original P some active R₀ limit
  let a := original.inner
  let I := original.items
  let own := swept.toOwnPlanRequests
  have on : S.On a (reads c₀ place P) := active.1
  have paid (e : Fin w) (he : e ∈ P) : Paid S a (I e) (place e) := (active.2 e he).1
  have fitted (e : Fin w) (he : e ∈ P) : own.Fitted S a (place e) (I e) := (active.2 e he).2
  let asks₀ : ListRequest m n k v b := ⟨R₀.controls, fun x => gatherDemands ((S.working a).items x)
    (fun e => R₀.member e) (readersOf place P x)⟩
  obtain ⟨bound, prev, prev0, serve⟩ := measured a (reads c₀ place P) ⟨c₀, Or.inl rfl⟩ on asks₀ limit
  let inventory := Finset.univ.biUnion fun e =>
    requestedMainLabels (own.plan (R₀.member e)) ∪ requestedMainLabels (R₀.items e)
  let depth := Finset.univ.sup fun e => (R₀.items e).derivatives.sup List.length
  obtain ⟨rate, rate0, read⟩ := labels.2 inventory depth
  refine ⟨bound, min prev rate, lt_min prev0 rate0, ?_⟩
  intro R joinsR items jetR taylorR later
  have memberSame (e : Fin w) (he : e ∈ P) : (R₀.member e).SameListItems (R.member e) := by
    change (R₀.controls.withItems (R₀.items e)).SameListItems (R.controls.withItems (R.items e))
    rw [items e he]
    exact PacketRequest.withItems_sameListItems joinsR
  have extension (e : Fin w) (he : e ∈ P) :
      LaterRequestExtension ((S.working a).controls.withItems (I e)) (R.member e) := later e he
  let O := (S.working a).controls
  let ρ := R.controls.ordinary
  obtain ⟨e₁, he₁⟩ := some
  have controls : LaterControls O R.controls := (later_withItems.mp (extension e₁ he₁)).1
  have demandsR (e : Fin w) (he : e ∈ P) : LaterDemands O.retainedJoins (I e) (R.member e) := by
    have h := (later_withItems.mp (extension e he)).2
    exact ⟨⟨h.labels, h.words, h.uses, h.transitions, h.normalizations, h.named⟩, h.new_normalizations, h.joined⟩
  have paidOld (e : Fin w) (he : e ∈ P) (x : Fin v) (h : place e = Option.some x) :
      (O.withItems (I e)).Refines ((S.working a).member x) := by
    have h' := paid e he
    rw [h] at h'
    exact h'
  have closed (e : Fin w) (he : e ∈ P) (h : place e = none) := by
    have h' := fitted e he
    rw [h] at h'
    exact h'
  -- the plan of the new scalar under the later request
  have planOf (e : Fin w) (he : e ∈ P) (h : place e = none) (σ : OrdinaryRoom n b) (inner : σ.smaller ⊆ ρ.smaller)
      (outer : σ.larger ⊆ ρ.larger) : ∃ R₀ : PacketRequest m n k b,
      LaterRequestExtension ((own.plan R₀).lowerAngles O.maximumJoinEpsilon O.maximumJoinEpsilon_positive)
        ((R.member e).withRoom σ) ∧ σ.larger ⊆ (own.plan R₀).ordinary.larger ∧
      I e = (own.plan R₀).lowerAngles O.maximumJoinEpsilon O.maximumJoinEpsilon_positive := by
    obtain ⟨R₀, hR₀⟩ := (closed e he h).2.1
    have later := (closed e he h).2.2.1
    have room : σ.larger ⊆ (I e).ordinary.larger :=
      outer.trans (controls.controls.larger.trans (refines_iff.mp later.1).1.larger)
    have next : LaterRequestExtension (O.withItems (I e)) ((R.member e).withRoom σ) :=
      laterExtension_trans (extension e he) (later_withRoom (R.member e) inner outer)
    rw [hR₀] at later room next
    exact ⟨R₀, laterExtension_trans later next, room, hR₀⟩
  have keepsFits (e : Fin w) (he : e ∈ P) (h : place e = none) (σ : OrdinaryRoom n b) (inner : σ.smaller ⊆ ρ.smaller)
      (outer : σ.larger ⊆ ρ.larger) (fit : OrdinaryRoomFits Z.core ((I e).withRoom σ) ((R.member e).withRoom σ)) :
      (own.plan ((R.member e).withRoom σ)).ordinary = σ ∧
        OrdinaryRoomFits Z.core ((I e).withRoom σ) (own.plan ((R.member e).withRoom σ)) := by
    obtain ⟨R₀, later, room, hR₀⟩ := planOf e he h σ inner outer
    rw [hR₀] at fit
    have base : OrdinaryRoomFits Z.core ((own.plan R₀).withRoom σ) ((R.member e).withRoom σ) :=
      fits_base fit ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩ subset_rfl
    refine ⟨own.plan_keeps R₀ _ _ _ later room base, ?_⟩
    rw [hR₀]
    exact fits_base (own.plan_fits R₀ _ _ _ later room base)
      ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩ subset_rfl
  -- the room of the later answer
  let Fits : Prop := ∀ e ∈ P, OrdinaryRoomFits (extendedList Y Z (place e)).core ((O.withItems (I e)).withRoom ρ)
    (R.member e)
  have zedFits (fits : Fits) (e : Fin w) (he : e ∈ P) (h : place e = none) :
      OrdinaryRoomFits Z.core ((I e).withRoom ρ) ((R.member e).withRoom ρ) := by
    have h' := fits e he
    rw [h] at h'
    exact fits_demands (fits_base h' ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩
      subset_rfl) ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩
  obtain ⟨σ, inner, outer, prepared, keepRoom⟩ : ∃ σ : OrdinaryRoom n b, σ.smaller ⊆ ρ.smaller ∧ σ.larger ⊆ ρ.larger ∧
      (∀ e ∈ P, place e = none → FitsAll Z.core σ (own.plan ((R.member e).withRoom σ)) ∧
        ∀ U ∈ (R.member e).ordinaryDomainRequirements, U ∈ nhds (Hilbert16.Blueprint.complexify b) → closure σ.larger ⊆ U) ∧
      (Fits → σ = ρ ∧ ∀ e ∈ P, place e = none → (own.plan ((R.member e).withRoom σ)).ordinary = σ ∧
        OrdinaryRoomFits Z.core ((I e).withRoom σ) (own.plan ((R.member e).withRoom σ))) := by
    by_cases fits : Fits
    · refine ⟨ρ, subset_rfl, subset_rfl, fun e he h => ⟨?_, fun U listed near => ?_⟩,
        fun _ => ⟨rfl, fun e he h => keepsFits e he h ρ subset_rfl subset_rfl (zedFits fits e he h)⟩⟩
      · exact ((closed e he h).2.2.2.1.demands (closure_mono controls.controls.larger) subset_rfl
          (fun _ h => h) fun _ h => h).union (keepsFits e he h ρ subset_rfl subset_rfl (zedFits fits e he h)).2
      · by_cases old : U ∈ (I e).ordinaryDomainRequirements
        · exact (closure_mono controls.controls.larger).trans ((closed e he h).2.2.2.2.2 U old near)
        · have h' := fits e he
          rw [h] at h'
          exact h'.2.1 U listed old
    · by_cases last : ∃ e, e ∈ P ∧ place e = none
      · obtain ⟨e₀, inP, h₀⟩ := last
        let named : Set (Set (ComplexSpace n)) :=
          {U | U ∈ (R.member e₀).ordinaryDomainRequirements ∧ U ∈ nhds (Hilbert16.Blueprint.complexify b)}
        have finite : named.Finite :=
          (R.member e₀).ordinaryDomainRequirements.finite_toSet.subset fun U h => h.1
        obtain ⟨σ, small, large, extra, fit⟩ := exists_fitRoom Z.core (own.plan (R.member e₀)) ρ named finite
          fun U h => h.2
        refine ⟨σ, small, large, fun e _ h => ?_, fun h => (fits h).elim⟩
        obtain rfl : e = e₀ := injective (h.trans h₀.symm)
        have same : (own.plan (R.member e)).SameListItems (own.plan ((R.member e).withRoom σ)) :=
          own.plan_listItems ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨FitsAll.demands (ordinaryRoomFits_empty fit) subset_rfl same.labels.subset
          (fun u h => same.domainUses ▸ h) (fun t h => same.transitions ▸ h), fun U listed near => extra U ⟨listed, near⟩⟩
      · exact ⟨ρ, subset_rfl, subset_rfl, fun e he h => (last ⟨e, he, h⟩).elim, fun h => (fits h).elim⟩
  -- the controls at which the old list is asked
  obtain ⟨T, toT, ceilingsT, joinsT, jetT, taylorT, roomT, keptT, zedT⟩ : ∃ T : PacketRequest m n k b,
      PaysControls R.controls T ∧
      (∀ j ∈ R.controls.retainedJoins, R.controls.maximumJoinEpsilon j ≤ T.maximumJoinEpsilon j) ∧
      T.retainedJoins = R.controls.retainedJoins ∧ T.jetOrder = R.controls.jetOrder ∧
      T.taylorOrder = R.controls.taylorOrder ∧ T.ordinary.larger ⊆ σ.larger ∧ (Fits → T.ordinary = ρ) ∧
      ∀ e ∈ P, place e = none → T = own.plan ((R.member e).withRoom σ) := by
    by_cases hZ : ∃ e, e ∈ P ∧ place e = none
    · obtain ⟨eZ, inZ, atZ⟩ := hZ
      have laterP := own.plan_later ((R.member eZ).withRoom σ)
      have c := (refines_iff.mp laterP.1).1
      have floors : own.jetFloor ≤ R.controls.jetOrder ∧ own.taylorFloor ≤ R.controls.taylorOrder := by
        obtain ⟨R₀, hR₀⟩ := (closed eZ inZ atZ).2.1
        have up := (refines_iff.mp (closed eZ inZ atZ).2.2.1.1).1
        have floor := own.plan_floor R₀
        rw [hR₀] at up
        exact ⟨floor.1.trans (up.jet.trans controls.controls.jet),
          floor.2.trans (up.taylor.trans controls.controls.taylor)⟩
      refine ⟨own.plan ((R.member eZ).withRoom σ),
        (⟨⟨subset_rfl, le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl, inner, outer⟩, fun _ h => h, le_rfl, le_rfl⟩ :
          PaysControls R.controls ((R.member eZ).withRoom σ)).trans (pays_iff.mp (pays_of_later laterP)).1,
        fun j held => laterP.2.1 j held, own.plan_joins _,
        le_antisymm ((own.plan_orders _).1.trans (max_le le_rfl floors.1)) c.jet,
        le_antisymm ((own.plan_orders _).2.trans (max_le le_rfl floors.2)) c.taylor, c.larger,
        fun fits => ((keepRoom fits).2 eZ inZ atZ).1.trans (keepRoom fits).1, fun e _ h => ?_⟩
      rw [injective (h.trans atZ.symm)]
    · exact ⟨R.controls.withRoom σ, ⟨⟨subset_rfl, le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl, inner, outer⟩,
        fun _ h => h, le_rfl, le_rfl⟩, fun _ _ => le_rfl, rfl, rfl, rfl, subset_rfl, fun fits => (keepRoom fits).1,
        fun e he h => (hZ ⟨e, he, h⟩).elim⟩
  have laterT : LaterControls O T :=
    ⟨controls.toPaysControls.trans toT,
      fun j held => (controls.ceilings j held).trans (ceilingsT j (controls.controls.joins held))⟩
  let readers (x : Fin v) : List (Fin w) := readersOf place P x
  have reader {x : Fin v} {e : Fin w} : e ∈ readers x ↔ e ∈ P ∧ place e = Option.some x := by
    simp only [readers, readersOf, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  let asks : ListRequest m n k v b := ⟨T, fun x => gatherDemands ((S.working a).items x) (fun e => R.member e) (readers x)⟩
  have gathered (x : Fin v) : LaterDemands O.retainedJoins ((S.working a).items x) (asks.items x) := by
    refine gatherDemands_later (fun e => R.member e) (readers x) fun e he => ?_
    obtain ⟨inP, at_x⟩ := reader.mp he
    have inside := (refines_iff.mp (paidOld e inP x at_x)).2
    have later := demandsR e inP
    exact ⟨fun r h fresh => later.new_normalizations r h fun old => fresh (inside.normalizations old),
      fun t h held => inside.transitions t (later.joined t h held)⟩
  have sameAsks (x : Fin v) : asks.items x = asks₀.items x := by
    refine gatherDemands_congr _ _ fun e he X => joinDemands_congr X (memberSame e (reader.mp he).1) ?_
    exact (congrArg PacketRequest.derivatives (items e (reader.mp he).1) :
      (R.items e).derivatives = (R₀.items e).derivatives)
  obtain ⟨a', ⟨on', each, joins', kept⟩, oldFloor, bounded⟩ :=
    serve asks (joinsT.trans joinsR) (fun x _ => sameAsks x) (jetT.trans_le jetR) (taylorT.trans_le taylorR)
      (fun x _ => later_withItems.mpr ⟨laterT, gathered x⟩)
  let O' := (S.working a').controls
  have context : c₀ ∈ reads c₀ place P := Or.inl rfl
  have paidT : PaysControls T O' := (pays_iff.mp (each c₀ context).1).1.of_withItems
  have laterO : LaterControls O O' := (later_withItems.mp (each c₀ context).2).1
  have ownNew (e : Fin w) (he : e ∈ P) (x : Fin v) (h : place e = Option.some x) :
      DemandsIn (R.member e) ((S.working a').items x) := by
    have here : x ∈ reads c₀ place P := Or.inr ⟨e, he, h⟩
    exact (gatherDemands_contains (fun e => R.member e) (readers x) (reader.mpr ⟨he, h⟩)).trans
      (demands_withItems.mp (pays_iff.mp (each x here).1).2)
  -- the demands of the longer list
  let I' (e : Fin w) := if e ∈ P then own.answered (S.working a') σ (place e) (R.member e) else R₀.items e
  have zedPlan (e : Fin w) (he : e ∈ P) (h : place e = none) :
      I' e = (own.plan ((R.member e).withRoom σ)).lowerAngles O'.maximumJoinEpsilon O'.maximumJoinEpsilon_positive := by
    dsimp only [I']
    rw [if_pos he, h]
    rfl
  have oldPlan (e : Fin w) (he : e ∈ P) (x : Fin v) (h : place e = Option.some x) :
      I' e = { (S.working a').items x with
        transitions := (R.member e).transitions
        normalizations := (R.member e).normalizations
        ordinaryDomainRequirements := (R.member e).ordinaryDomainRequirements } := by
    dsimp only [I']
    rw [if_pos he, h]
    rfl
  have contains (e : Fin w) (he : e ∈ P) : DemandsIn (R.member e) (I' e) := by
    rcases h : place e with _ | x
    · rw [zedPlan e he h]
      have d := (refines_iff.mp (own.plan_later ((R.member e).withRoom σ)).1).2
      exact ⟨d.labels, d.words, d.uses, d.transitions, d.normalizations, d.named⟩
    · rw [oldPlan e he x h]
      have h' := ownNew e he x h
      exact ⟨h'.labels, h'.words, h'.uses, fun _ h => h, subset_rfl, fun _ h => h⟩
  have laterItems (e : Fin w) (he : e ∈ P) : LaterDemands O.retainedJoins (I e) (I' e) := by
    refine ⟨(demandsR e he).toDemandsIn.trans (contains e he), fun r present fresh => ?_, fun t present held => ?_⟩
    · rcases h : place e with _ | x
      · rw [zedPlan e he h] at present
        by_cases old : r ∈ (R.member e).normalizations
        · exact (demandsR e he).new_normalizations r old fresh
        · exact fun j held l le => (own.plan_later ((R.member e).withRoom σ)).2.2.2.2.2.1 r present old j
            (controls.controls.joins held) l le
      · rw [oldPlan e he x h] at present
        exact (demandsR e he).new_normalizations r present fresh
    · rcases h : place e with _ | x
      · rw [zedPlan e he h] at present
        exact (demandsR e he).joined t (own.plan_transitions ((R.member e).withRoom σ) t present) held
      · rw [oldPlan e he x h] at present
        exact (demandsR e he).joined t present held
  have ownAnswer (e : Fin w) (he : e ∈ P) : Paid S a' (I' e) (place e) ∧ own.Fitted S a' (place e) (I' e) := by
    rcases h : place e with _ | x
    · rw [zedPlan e he h]
      obtain ⟨fit, named⟩ := prepared e he h
      have narrow : O'.ordinary.larger ⊆ σ.larger := paidT.controls.larger.trans roomT
      have pays : PaysControls (own.plan ((R.member e).withRoom σ)) O' := by
        rw [← zedT e he h]
        exact paidT
      refine ⟨trivial, (own.plan_closed _).lowerAngles _ _, ⟨(R.member e).withRoom σ, rfl⟩, later_lowered pays,
        FitsAll.demands fit (closure_mono narrow) subset_rfl (fun _ h => h) fun _ h => h, ?_, fun U listed near => ?_⟩
      · exact (closure_mono (narrow.trans (outer.trans controls.controls.larger))).trans (closed e he h).2.2.2.2.1
      · have listed' : U ∈ (R.member e).ordinaryDomainRequirements := by
          have same := own.plan_named ((R.member e).withRoom σ)
          change U ∈ (own.plan ((R.member e).withRoom σ)).ordinaryDomainRequirements at listed
          rw [same] at listed
          exact listed
        exact (closure_mono narrow).trans (named U listed' near)
    · rw [oldPlan e he x h]
      have h' := ownNew e he x h
      exact ⟨DemandsIn.refines ⟨subset_rfl, subset_rfl, fun _ h => h, h'.transitions, h'.normalizations, h'.named⟩,
        fun single => cutsClosed_of_uses (S.cuts a' x single) fun _ h => h⟩
  let out : LongAnswer S w := ⟨a', I'⟩
  have measuredOut : (swept.extendSwept S short c₀ place injective).ShortSourceFloor out (min prev rate) := by
    refine swept.shortSourceFloor_extendSwept S short c₀ place injective out (oldFloor.mono (min_le_left _ _)) ?_
    intro Q e h key wordKey
    have order : (own.plan Q).derivatives = (R₀.items e).derivatives := by
      change (own.plan Q).derivatives = (I' e).derivatives at wordKey
      rw [wordKey]
      by_cases he : e ∈ P
      · rw [zedPlan e he h]
        change (swept.plan ((R.member e).withRoom σ)).derivatives = _
        rw [labels.1]
        exact (congrArg PacketRequest.derivatives (items e he) : (R.items e).derivatives = (R₀.items e).derivatives)
      · rw [show I' e = R₀.items e from if_neg he]
    have limited : (own.plan Q).derivatives.sup List.length ≤ depth := by
      rw [order]
      exact Finset.le_sup (f := fun x => (R₀.items x).derivatives.sup List.length) (Finset.mem_univ e)
    refine (read Q ?_ limited).mono (min_le_right _ _)
    intro l hl
    have mem : l ∈ requestedMainLabels (I' e) := key ▸ hl
    refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, ?_⟩
    by_cases he : e ∈ P
    · have h₀ := memberSame e he
      have alike : (R₀.member e).SameListItems ((R.member e).withRoom σ) :=
        ⟨h₀.labels, h₀.retainedJoins, h₀.domainUses, h₀.transitions, h₀.normalizations, h₀.ordinaryDomainRequirements⟩
      rw [zedPlan e he h] at mem
      have same := own.plan_listItems alike
      have eq : requestedMainLabels (own.plan ((R.member e).withRoom σ)) =
          requestedMainLabels (own.plan (R₀.member e)) := requested_eq same.labels same.domainUses
      exact Finset.mem_union.mpr (Or.inl (eq.subset mem))
    · rw [show I' e = R₀.items e from if_neg he] at mem
      exact Finset.mem_union.mpr (Or.inr mem)
  refine ⟨out, ⟨⟨on', ownAnswer⟩, fun e he => ⟨pays_iff.mpr ⟨(toT.trans paidT).withItems, ?_⟩,
    later_withItems.mpr ⟨laterO, laterItems e he⟩⟩, joins'.trans joinsT, fun fits => ?_⟩, measuredOut, bounded⟩
  · have h := contains e he
    exact ⟨h.labels, h.words, h.uses, h.transitions, h.normalizations, h.named⟩
  · change Fits at fits
    obtain ⟨rfl, keptPlan⟩ := keepRoom fits
    have roomAsk : asks.controls.ordinary = ρ := keptT fits
    have fitsAsked : ∀ x ∈ reads c₀ place P,
        OrdinaryRoomFits (Y x).core (((S.working a).member x).withRoom asks.controls.ordinary) (asks.member x) := by
      intro x _
      rw [roomAsk]
      have base : OrdinaryRoomFits (Y x).core (((S.working a).member x).withRoom ρ) (asks.items x) := by
        refine gatherDemands_fits (fun e => R.member e) (readers x) ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h,
          subset_rfl, fun _ h => h⟩ fun e he => ?_
        obtain ⟨inP, at_x⟩ := reader.mp he
        have inside := (refines_iff.mp (paidOld e inP x at_x)).2
        have wider : DemandsIn ((O.withItems (I e)).withRoom ρ) (((S.working a).member x).withRoom ρ) :=
          ⟨inside.labels, inside.words, inside.uses, inside.transitions, inside.normalizations, inside.named⟩
        have h' := fits e inP
        rw [at_x] at h'
        exact fits_base h' wider subset_rfl
      exact fits_demands base ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩
    obtain ⟨keptRoom, _⟩ := kept fitsAsked
    rw [roomAsk] at keptRoom
    refine ⟨keptRoom, fun e he => ?_⟩
    have result : OrdinaryRoomFits (extendedList Y Z (place e)).core ((O.withItems (I e)).withRoom ρ) (I' e) := by
      rcases h : place e with _ | x
      · rw [zedPlan e he h]
        exact fits_demands (fits_base (keptPlan e he h).2
          ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩ subset_rfl)
          ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩
      · rw [oldPlan e he x h]
        have single : S.On a' {x} := S.on_subset a' _ _ (singleton_subset_iff.mpr (Or.inr ⟨e, he, h⟩)) on'
        have h' := fits e he
        rw [h] at h'
        have small := ownNew e he x h
        have all : FitsAll (Y x).core ρ (own.answered (S.working a') ρ (Option.some x) (R.member e)) :=
          FitsAll.demands (S := (S.working a').member x) (S.fits a' x single).1 (closure_mono keptRoom) subset_rfl
            (fun _ h => h) small.transitions
        exact all.over h'.2.1
    exact fits_demands result ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩

#print axioms measuredLater_extendSwept

end Hilbert16.CleanRoom.JointGrowth.SweptOwnPlans
