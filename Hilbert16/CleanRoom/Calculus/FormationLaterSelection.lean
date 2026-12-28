import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationInitialSelection
import Hilbert16.CleanRoom.Calculus.FormationLaterAsk
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.Retest.FormalArray
/-! # Later selections for a formation request -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {Z : FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {g : PacketRequest m n k b → ℝ}

/-- The selected ordinary room fits the prepared demand. It is the caller
room whenever that room fits all selected occurrences. -/
def FitsLaterOperandRoom (rule : ListRule V Y G Z g) (place : Fin w → Option (Fin v))
    (working : ListRequest m n k v b) (I : Fin w → PacketRequest m n k b) (P : Set (Fin w))
    (R : ListRequest m n k w b) (room : OrdinaryRoom n b) : Prop :=
  let requested := R.controls.ordinary
  room.smaller ⊆ requested.smaller ∧ room.larger ⊆ requested.larger ∧
    (∀ e ∈ P, place e = none →
      let demand := rule.need (rule.operand rule.top) (rule.next (R.member e))
      room.smaller ⊆ demand.ordinary.smaller ∧ room.larger ⊆ demand.ordinary.larger ∧
        FitsAll Z.core room (rule.next (R.member e))) ∧
    ((∀ e ∈ P, OrdinaryRoomFits (extendedList Y Z (place e)).core
      ((working.controls.withItems (I e)).withRoom requested) (R.member e)) → room = requested)

/-- Choose a room for the actual pulled request from the fitted earlier
occurrences. Source: `04-calculus.tex:34–77,223–241,291–313`. -/
theorem exists_laterOperandRoom (rule : ListRule V Y G Z g) (place : Fin w → Option (Fin v))
    (injective : Function.Injective place) {Answer : Type}
    (working : Answer → ListRequest m n k v b) (On : Answer → Set (Fin v) → Prop)
    (cuts : ∀ a x, On a {x} → WorkingCuts (Y x).core ((working a).member x))
    (a : Answer) (I : Fin w → PacketRequest m n k b) (P : Set (Fin w)) (R : ListRequest m n k w b)
    (some : P.Nonempty) (own : ∀ e ∈ P, rule.PaidAt (working a) (I e) (place e))
    (fitted : ∀ e ∈ P, rule.FittedAt (working a) (On a) (cuts a) (place e) (I e))
    (extension : ∀ e ∈ P, LaterRequestExtension ((working a).controls.withItems (I e)) (R.member e)) :
    ∃ room, rule.FitsLaterOperandRoom place (working a) I P R room := by
  classical
  let O := (working a).controls
  let ρ := R.controls.ordinary
  let c₀ := rule.operand rule.top
  let D (e : Fin w) := rule.need c₀ (rule.next (R.member e))
  obtain ⟨e₁, he₁⟩ := some
  have controls : LaterControls O R.controls := (later_withItems.mp (extension e₁ he₁)).1
  have demandsR (e : Fin w) (he : e ∈ P) : LaterDemands O.retainedJoins (I e) (R.member e) := by
    have h := (later_withItems.mp (extension e he)).2
    exact ⟨⟨h.labels, h.words, h.uses, h.transitions, h.normalizations, h.named⟩, h.new_normalizations, h.joined⟩
  have paidNew (e : Fin w) (he : e ∈ P) (h : place e = none) (o : rule.Slot) :
      (rule.need (rule.operand o) (I e)).Refines ((working a).member (rule.operand o)) := by
    have h' := own e he
    rw [h] at h'
    exact h' o
  have closed (e : Fin w) (he : e ∈ P) (h : place e = none) : rule.Closed (I e) ∧ FitsAll Z.core O.ordinary (I e) := by
    have h' := fitted e he
    rw [h] at h'
    exact h'
  have nextLater (e : Fin w) (he : e ∈ P) (h : place e = none) : (I e).Refines (rule.next (R.member e)) := by
    have first := (refines_iff.mp ((rule.need_pays _ (I e)).refines.trans (paidNew e he h rule.top))).1
    have second := (refines_iff.mp (extension e he).1).1
    refine (refines_iff.mpr ⟨?_, (demandsR e he).toDemandsIn⟩).trans (rule.next_pays (R.member e)).refines
    exact ControlsIn.trans (S := O) ⟨first.joins, first.side, first.angle, first.jet, first.taylor, first.backstep,
      first.smaller, first.larger⟩ ⟨second.joins, second.side, second.angle, second.jet, second.taylor, second.backstep,
      second.smaller, second.larger⟩
  -- the room of the later answer
  let Fits : Prop := ∀ e ∈ P, OrdinaryRoomFits (extendedList Y Z (place e)).core ((O.withItems (I e)).withRoom ρ) (R.member e)
  have nextFits (fits : Fits) (e : Fin w) (he : e ∈ P) (h : place e = none) :
      OrdinaryRoomFits Z.core ((I e).withRoom ρ) (rule.next (R.member e)) := by
    have h' := fits e he
    rw [h] at h'
    exact rule.next_fits (closed e he h).1 (fits_base h' ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h,
      subset_rfl, fun _ h => h⟩ subset_rfl)
  have roomNext (e : Fin w) : (rule.next (R.member e)).ordinary = ρ := rule.next_ordinary (R.member e)
  have roomD (e : Fin w) : (D e).ordinary.smaller ⊆ ρ.smaller ∧ (D e).ordinary.larger ⊆ ρ.larger := by
    have h := (refines_iff.mp (rule.need_pays c₀ (rule.next (R.member e))).refines).1
    rw [← roomNext e]
    exact ⟨h.smaller, h.larger⟩
  change ∃ σ : OrdinaryRoom n b, σ.smaller ⊆ ρ.smaller ∧ σ.larger ⊆ ρ.larger ∧
    (∀ e ∈ P, place e = none → σ.smaller ⊆ (D e).ordinary.smaller ∧ σ.larger ⊆ (D e).ordinary.larger ∧
      FitsAll Z.core σ (rule.next (R.member e))) ∧ (Fits → σ = ρ)
  by_cases fits : Fits
  · refine ⟨ρ, subset_rfl, subset_rfl, fun e he h => ?_, fun _ => rfl⟩
    have kept := rule.need_keeps (S := rule.next (R.member e)) (paidNew e he h rule.top) (nextLater e he h)
      controls.controls.smaller controls.controls.larger (nextFits fits e he h) (by rw [roomNext e]) (by rw [roomNext e])
    exact ⟨kept.1, kept.2, ((closed e he h).2.demands (closure_mono controls.controls.larger) subset_rfl
      (fun _ h => h) fun _ h => h).union (nextFits fits e he h)⟩
  · by_cases last : ∃ e, place e = none
    · obtain ⟨e₀, h₀⟩ := last
      obtain ⟨σ, small, large, fit⟩ := exists_fittingRoom Z.core (rule.next (R.member e₀)) (D e₀).ordinary
      refine ⟨σ, small.trans (roomD e₀).1, large.trans (roomD e₀).2, fun e _ h => ?_, fun h => (fits h).elim⟩
      obtain rfl : e = e₀ := injective (h.trans h₀.symm)
      exact ⟨small, large, fit⟩
    · exact ⟨ρ, subset_rfl, subset_rfl, fun e _ h => (last ⟨e, h⟩).elim, fun h => (fits h).elim⟩

/-- Assemble the later result answer from a selector at the exact pulled
request in the chosen fitted room. Source:
`03-separation.tex:91–112,1211–1254`; `04-calculus.tex:34–77,223–241,291–313,409–429`. -/
theorem laterFromOperandsAt (rule : ListRule V Y G Z g) (place : Fin w → Option (Fin v))
    {Answer : Type} (working : Answer → ListRequest m n k v b) (On : Answer → Set (Fin v) → Prop)
    (onSubset : ∀ a P P', P' ⊆ P → On a P → On a P')
    (cuts : ∀ a x, On a {x} → WorkingCuts (Y x).core ((working a).member x))
    (fitsOld : ∀ a x, On a {x} → FitsAll (Y x).core (working a).controls.ordinary ((working a).member x))
    (a : Answer) (I : Fin w → PacketRequest m n k b) (P : Set (Fin w)) (R : ListRequest m n k w b)
    (some : P.Nonempty) (own : ∀ e ∈ P, rule.PaidAt (working a) (I e) (place e))
    (fitted : ∀ e ∈ P, rule.FittedAt (working a) (On a) (cuts a) (place e) (I e))
    (controlled : ∀ e ∈ P, rule.ControlledAt (working a) (place e) (I e))
    (extension : ∀ e ∈ P, LaterRequestExtension ((working a).controls.withItems (I e)) (R.member e))
    (room : OrdinaryRoom n b) (roomFit : rule.FitsLaterOperandRoom place (working a) I P R room)
    (good : Answer → Prop)
    (serve : let asks := rule.laterOperandRequest place (working a) P R room
      (∀ x ∈ rule.reads place P, LaterRequestExtension ((working a).member x) (asks.member x)) →
        ∃ a', On a' (rule.reads place P) ∧
          (∀ x ∈ rule.reads place P, PaysFiniteRequest (asks.member x) ((working a').member x) ∧
            LaterRequestExtension ((working a).member x) ((working a').member x)) ∧
          (working a').controls.retainedJoins = asks.controls.retainedJoins ∧
          ((∀ x ∈ rule.reads place P,
              OrdinaryRoomFits (Y x).core (((working a).member x).withRoom asks.controls.ordinary) (asks.member x)) →
            asks.controls.ordinary.larger ⊆ (working a').controls.ordinary.larger ∧
            ∀ x ∈ rule.reads place P,
              OrdinaryRoomFits (Y x).core (((working a).member x).withRoom asks.controls.ordinary)
                ((working a').member x)) ∧ good a') :
    ∃ (a' : Answer) (I' : Fin w → PacketRequest m n k b), On a' (rule.reads place P) ∧
      (∀ e ∈ P, rule.PaidAt (working a') (I' e) (place e) ∧ rule.FittedAt (working a') (On a') (cuts a') (place e) (I' e) ∧
        rule.ControlledAt (working a') (place e) (I' e)) ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) ((working a').controls.withItems (I' e)) ∧
        LaterRequestExtension ((working a).controls.withItems (I e)) ((working a').controls.withItems (I' e))) ∧
      (working a').controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits (extendedList Y Z (place e)).core
          (((working a).controls.withItems (I e)).withRoom R.controls.ordinary) (R.member e)) →
        R.controls.ordinary.larger ⊆ (working a').controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits (extendedList Y Z (place e)).core
          (((working a).controls.withItems (I e)).withRoom R.controls.ordinary)
          ((working a').controls.withItems (I' e))) ∧ good a' := by
  classical
  let O := (working a).controls
  let ρ := R.controls.ordinary
  let c₀ := rule.operand rule.top
  let D (e : Fin w) := rule.need c₀ (rule.next (R.member e))
  obtain ⟨e₁, he₁⟩ := some
  have controls : LaterControls O R.controls := (later_withItems.mp (extension e₁ he₁)).1
  have demandsR (e : Fin w) (he : e ∈ P) : LaterDemands O.retainedJoins (I e) (R.member e) := by
    have h := (later_withItems.mp (extension e he)).2
    exact ⟨⟨h.labels, h.words, h.uses, h.transitions, h.normalizations, h.named⟩, h.new_normalizations, h.joined⟩
  have paidNew (e : Fin w) (he : e ∈ P) (h : place e = none) (o : rule.Slot) :
      (rule.need (rule.operand o) (I e)).Refines ((working a).member (rule.operand o)) := by
    have h' := own e he
    rw [h] at h'
    exact h' o
  have paidOld (e : Fin w) (he : e ∈ P) (x : Fin v) (h : place e = Option.some x) :
      (O.withItems (I e)).Refines ((working a).member x) := by
    have h' := own e he
    rw [h] at h'
    exact h'
  have closed (e : Fin w) (he : e ∈ P) (h : place e = none) : rule.Closed (I e) ∧ FitsAll Z.core O.ordinary (I e) := by
    have h' := fitted e he
    rw [h] at h'
    exact h'
  have nextLater (e : Fin w) (he : e ∈ P) (h : place e = none) : (I e).Refines (rule.next (R.member e)) := by
    have first := (refines_iff.mp ((rule.need_pays _ (I e)).refines.trans (paidNew e he h rule.top))).1
    have second := (refines_iff.mp (extension e he).1).1
    refine (refines_iff.mpr ⟨?_, (demandsR e he).toDemandsIn⟩).trans (rule.next_pays (R.member e)).refines
    exact ControlsIn.trans (S := O) ⟨first.joins, first.side, first.angle, first.jet, first.taylor, first.backstep,
      first.smaller, first.larger⟩ ⟨second.joins, second.side, second.angle, second.jet, second.taylor, second.backstep,
      second.smaller, second.larger⟩
  -- the room of the later answer
  let Fits : Prop := ∀ e ∈ P, OrdinaryRoomFits (extendedList Y Z (place e)).core ((O.withItems (I e)).withRoom ρ) (R.member e)
  have nextFits (fits : Fits) (e : Fin w) (he : e ∈ P) (h : place e = none) :
      OrdinaryRoomFits Z.core ((I e).withRoom ρ) (rule.next (R.member e)) := by
    have h' := fits e he
    rw [h] at h'
    exact rule.next_fits (closed e he h).1 (fits_base h' ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h,
      subset_rfl, fun _ h => h⟩ subset_rfl)
  have roomNext (e : Fin w) : (rule.next (R.member e)).ordinary = ρ := rule.next_ordinary (R.member e)
  obtain ⟨inner, outer, prepared, exact⟩ := roomFit
  -- the later request of the old list
  -- the side weight and the ceilings which the rule asks of the new demands
  let sideT : ℝ := ∑ e, |(D e).minimumSideWeight| + ∑ e, |rule.side (rule.next (R.member e))|
  let cap (j : Fin m) : ℝ :=
    (insert (1 : ℝ) (Finset.univ.image fun e => rule.ceil (rule.next (R.member e)) j)).min' (Finset.insert_nonempty _ _)
  have capPos (j : Fin m) : 0 < cap j := by
    refine (Finset.lt_min'_iff _ _).mpr fun y hy => ?_
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact one_pos
    · obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hy
      exact rule.ceil_positive _ _
  have capLe (e : Fin w) (j : Fin m) : cap j ≤ rule.ceil (rule.next (R.member e)) j :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  let T := (capAnglesOff (raiseOrders R.controls sideT (∑ e, (D e).jetOrder) (∑ e, (D e).taylorOrder)
    (∑ e, |(D e).backstep|)) O.retainedJoins cap capPos).withRoom room
  have above (f : Fin w → ℝ) (e : Fin w) : f e ≤ ∑ e, |f e| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun e => |f e|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e))
  have aboveN (f : Fin w → ℕ) (e : Fin w) : f e ≤ ∑ e, f e :=
    Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  have toT : PaysControls R.controls T := ⟨⟨subset_rfl, le_max_left _ _, fun j => capAnglesOff_le _ _ cap capPos j,
    le_max_left _ _, le_max_left _ _, le_max_left _ _, inner, outer⟩, fun _ h => h, le_rfl, le_rfl⟩
  have laterT : LaterControls O T := ⟨controls.toPaysControls.trans toT, fun j h =>
    (controls.ceilings j h).trans (capAnglesOff_kept _ _ cap capPos h).ge⟩
  let readers (x : Fin v) : List (Fin w) := rule.readersOf place P x
  have reader {x : Fin v} {e : Fin w} : e ∈ readers x ↔ e ∈ P ∧ ∃ o, rule.member (place e) o = x := by
    simp only [readers, readersOf, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  let need (x : Fin v) (e : Fin w) := rule.asked x (place e) (R.member e)
  let asks : ListRequest m n k v b := ⟨T, fun x => gatherDemands ((working a).items x) (need x) (readers x)⟩
  have old (x : Fin v) (e : Fin w) (he : e ∈ readers x) : DemandsIn (I e) ((working a).items x) ∧
      (place e = none → DemandsIn (rule.need x (I e)) ((working a).items x)) := by
    obtain ⟨inP, o, at_x⟩ := reader.mp he
    rcases h : place e with _ | x'
    · rw [h] at at_x
      obtain rfl : rule.operand o = x := at_x
      have contained := demands_of_member (refines_iff.mp (paidNew e inP h o)).2
      exact ⟨(refines_iff.mp (rule.need_pays _ (I e)).refines).2.trans contained, fun _ => contained⟩
    · rw [h] at at_x
      obtain rfl : x' = x := at_x
      have h' := (refines_iff.mp (paidOld e inP x' h)).2
      exact ⟨⟨h'.labels, h'.words, h'.uses, h'.transitions, h'.normalizations, h'.named⟩, fun no => (nomatch no)⟩
  have gathered (x : Fin v) : LaterDemands O.retainedJoins ((working a).items x) (asks.items x) := by
    refine gatherDemands_later (need x) (readers x) fun e he => ?_
    obtain ⟨inside, source⟩ := old x e he
    exact asked_later (demandsR e (reader.mp he).1) (place e) inside source
  have pulled : asks = rule.laterOperandRequest place (working a) P R room := rfl
  have extensionAt : ∀ x ∈ rule.reads place P,
      LaterRequestExtension ((working a).member x) (asks.member x) :=
    fun x _ => later_withItems.mpr ⟨laterT, gathered x⟩
  have serveAt := serve
  dsimp only at serveAt
  rw [← pulled] at serveAt
  obtain ⟨a', on', each, joins', kept, goodA⟩ := serveAt extensionAt
  let O' := (working a').controls
  have paidT : PaysControls T O' :=
    (pays_iff.mp (each _ (mem_reads he₁ rfl rule.top)).1).1.of_withItems
  have laterO : LaterControls O O' := (later_withItems.mp (each _ (mem_reads he₁ rfl rule.top)).2).1
  have reached (x : Fin v) (e : Fin w) (he : e ∈ readers x) : DemandsIn (need x e) ((working a').items x) := by
    obtain ⟨inP, o, at_x⟩ := reader.mp he
    have here : x ∈ rule.reads place P := ⟨e, inP, o, at_x⟩
    exact (gatherDemands_contains (need x) (readers x) he).trans
      (demands_withItems.mp (pays_iff.mp (each x here).1).2)
  -- the demands of the longer list
  let I' (e : Fin w) := rule.answered (working a') (place e) (R.member e)
  have ownNew (e : Fin w) (he : e ∈ P) (x : Fin v) (h : place e = Option.some x) :
      DemandsIn (R.member e) ((working a').items x) := by
    have h' := reached x e (reader.mpr ⟨he, rule.top, by rw [h]; rfl⟩)
    change DemandsIn (rule.asked x (place e) (R.member e)) _ at h'
    rw [h] at h'
    exact h'
  have contains (e : Fin w) (he : e ∈ P) : DemandsIn (R.member e) (I' e) ∧
      (I' e).transitions = (R.member e).transitions ∧ (I' e).normalizations = (R.member e).normalizations := by
    change DemandsIn _ (rule.answered (working a') (place e) _) ∧ (rule.answered _ (place e) _).transitions = _ ∧
      (rule.answered _ (place e) _).normalizations = _
    rcases h : place e with _ | x
    · exact ⟨(refines_iff.mp (rule.next_pays (R.member e)).refines).2, rule.next_transitions _, rule.next_normalizations _⟩
    · have h' := ownNew e he x h
      exact ⟨⟨h'.labels, h'.words, h'.uses, fun _ h => h, subset_rfl, fun _ h => h⟩, rfl, rfl⟩
  have ownAnswer (e : Fin w) (he : e ∈ P) :
      rule.PaidAt (working a') (I' e) (place e) ∧ rule.FittedAt (working a') (On a') (cuts a') (place e) (I' e) ∧ rule.ControlledAt (working a') (place e) (I' e) := by
    change rule.PaidAt (working a') (rule.answered (working a') (place e) (R.member e)) (place e) ∧
      rule.FittedAt (working a') (On a') (cuts a') (place e) (rule.answered (working a') (place e) (R.member e)) ∧
      rule.ControlledAt (working a') (place e) (rule.answered (working a') (place e) (R.member e))
    rcases h : place e with _ | x
    · obtain ⟨small, large, fit⟩ := prepared e he h
      have joinsD : (D e).retainedJoins = R.controls.retainedJoins := (rule.need_joins _ _).trans (rule.next_joins _)
      have ceilingsD : (D e).maximumJoinEpsilon = R.controls.maximumJoinEpsilon :=
        (rule.need_ceilings _ _).trans (rule.next_ceilings _)
      have controlsD : ControlsIn (D e) O' := ControlsIn.trans (S := T)
        ⟨joinsD.subset, ((above (fun e => (D e).minimumSideWeight) e).trans
            (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))).trans
            (le_max_right R.controls.minimumSideWeight _),
          fun j => (capAnglesOff_le _ _ cap capPos j).trans (congrFun ceilingsD j).ge,
          (aboveN (fun e => (D e).jetOrder) e).trans (le_max_right R.controls.jetOrder _),
          (aboveN (fun e => (D e).taylorOrder) e).trans (le_max_right R.controls.taylorOrder _),
          (above (fun e => (D e).backstep) e).trans (le_max_right R.controls.backstep _), small, large⟩ paidT.controls
      refine ⟨fun o => refines_member ((refines_iff.mp (rule.need_top o (rule.next (R.member e)))).1.trans controlsD) ?_,
        ⟨?_, fit.demands (closure_mono paidT.controls.larger) subset_rfl (fun _ h => h) fun _ h => h⟩,
        (((above (fun e => rule.side (rule.next (R.member e))) e).trans
          (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _))).trans (le_max_right _ _)).trans
          paidT.controls.side, fun t ht => ?_⟩
      · have h' := reached (rule.operand o) e (reader.mpr ⟨he, o, by rw [h]; rfl⟩)
        change DemandsIn (rule.asked (rule.operand o) (place e) (R.member e)) _ at h'
        rw [h] at h'
        exact h'
      · have h' := rule.next_closed (R.member e) (rule.next (R.member e)).ordinary
        exact h'
      · by_cases held : t.band ∈ O.retainedJoins
        · -- a selected join of the old answer: its angle and its transitions at that band are kept
          have old : ∀ t ∈ (I e).transitions, O.maximumJoinEpsilon t.band ≤ rule.ceil (I e) t.band := by
            have h' := controlled e he
            rw [h] at h'
            exact h'.2
          have nextT : (rule.next (R.member e)).transitions = (R.member e).transitions := rule.next_transitions _
          have inR : t ∈ (R.member e).transitions := by
            have ht' : t ∈ (rule.next (R.member e)).transitions := ht
            rwa [nextT] at ht'
          have sameBand : ∀ t' : TransitionRequest m, t'.band = t.band →
              (t' ∈ (I e).transitions ↔ t' ∈ (rule.next (R.member e)).transitions) := by
            intro t' band
            rw [nextT]
            exact ⟨fun h1 => (demandsR e he).toDemandsIn.transitions t' h1,
              fun h1 => (demandsR e he).joined t' h1 (band ▸ held)⟩
          exact (paidT.controls.angle t.band).trans ((capAnglesOff_kept _ _ cap capPos held).le.trans
            ((controls.controls.angle t.band).trans ((old t ((demandsR e he).joined t inR held)).trans
              (le_of_eq (rule.ceil_band _ _ t.band sameBand)))))
        · exact (paidT.controls.angle t.band).trans ((capAnglesOff_free _ _ cap capPos held).trans (capLe e t.band))
    · have h' := ownNew e he x h
      refine ⟨DemandsIn.refines ⟨subset_rfl, subset_rfl, fun _ h => h, h'.transitions, h'.normalizations, h'.named⟩,
        fun single => cutsClosed_of_uses (cuts a' x single) fun _ h => h, trivial⟩
  refine ⟨a', I', on', ownAnswer, fun e he => ⟨pays_iff.mpr ⟨(toT.trans paidT).withItems, ?_⟩,
    later_withItems.mpr ⟨laterO, ?_⟩⟩, joins', fun fits => ?_, goodA⟩
  · have h := (contains e he).1
    exact ⟨h.labels, h.words, h.uses, h.transitions, h.normalizations, h.named⟩
  · obtain ⟨h, transitions, normalizations⟩ := contains e he
    refine ⟨(demandsR e he).toDemandsIn.trans h, fun r present fresh => ?_, fun t present held => ?_⟩
    · exact (demandsR e he).new_normalizations r (normalizations ▸ present) fresh
    · exact (demandsR e he).joined t (transitions ▸ present) held
  · obtain rfl : room = ρ := exact fits
    have fitsAsked : ∀ x ∈ rule.reads place P,
        OrdinaryRoomFits (Y x).core (((working a).member x).withRoom asks.controls.ordinary) (asks.member x) := by
      intro x _
      have base : OrdinaryRoomFits (Y x).core (((working a).member x).withRoom ρ) (asks.items x) := by
        refine gatherDemands_fits (need x) (readers x) ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl,
          fun _ h => h⟩ fun e he => ?_
        obtain ⟨inP, o, at_x⟩ := reader.mp he
        have inside := (old x e he).1
        have wider : DemandsIn ((O.withItems (I e)).withRoom ρ) (((working a).member x).withRoom ρ) :=
          ⟨inside.labels, inside.words, inside.uses, inside.transitions, inside.normalizations, inside.named⟩
        change OrdinaryRoomFits (Y x).core _ (rule.asked x (place e) (R.member e))
        rcases h : place e with _ | x'
        · rw [h] at at_x
          obtain rfl : rule.operand o = x := at_x
          exact rule.need_fits o (paidNew e inP h o) (nextLater e inP h) controls.controls.smaller
            controls.controls.larger (nextFits fits e inP h)
        · rw [h] at at_x
          obtain rfl : x' = x := at_x
          have h' := fits e inP
          rw [h] at h'
          exact fits_base h' wider subset_rfl
      exact fits_demands base ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩
    obtain ⟨keptRoom, _⟩ := kept fitsAsked
    refine ⟨keptRoom, fun e he => ?_⟩
    have result : OrdinaryRoomFits (extendedList Y Z (place e)).core ((O.withItems (I e)).withRoom ρ) (I' e) := by
      change OrdinaryRoomFits (extendedList Y Z (place e)).core _ (rule.answered (working a') (place e) (R.member e))
      rcases h : place e with _ | x
      · exact fits_base (nextFits fits e he h) ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl,
          fun _ h => h⟩ subset_rfl
      · have single : On a' {x} := onSubset a' _ _ (singleton_subset_iff.mpr (mem_reads he h rule.top)) on'
        have h' := fits e he
        rw [h] at h'
        have small := ownNew e he x h
        have all : FitsAll (Y x).core ρ (rule.answered (working a') (Option.some x) (R.member e)) :=
          FitsAll.demands (S := (working a').member x) (fitsOld a' x single) (closure_mono keptRoom) subset_rfl
            (fun _ h => h) small.transitions
        exact all.over h'.2.1
    exact fits_demands result ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩

#print axioms exists_laterOperandRoom
#print axioms laterFromOperandsAt

end Hilbert16.CleanRoom.JointGrowth.ListRule
