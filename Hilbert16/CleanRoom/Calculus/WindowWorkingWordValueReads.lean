import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.CleanRoom.Calculus.WindowWorkingWordValues
import Hilbert16.CleanRoom.Calculus.WordSymbolBounds
import Hilbert16.CleanRoom.Calculus.PreparedWordReads
/-! Differentiated cleanup from the selected cofinal label upgrades.
Source: 04-calculus.tex:46–77,494–537. -/

noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

set_option maxHeartbeats 6500000 in
/-- The fixed negative-label values of the requested words are read at
exactly the inputs and marks of the original family, with carriage
on the individual word frames at this request. -/
theorem exists_window_word_values_along_from_admitted_maps {hm : 0 < m} (D : PacketData C)
    (Dc : DerivativeChain C hm)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (power : ℝ) (N : ℕ)
    (maps : ∀ w : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N},
      LooseEvaluationMap C (Dc.packet w.val))
    (samePreparation : ∀ w R R', R.SameBeforeCeiling R' →
      ((maps w).prepare R).SameBeforeCeiling ((maps w).prepare R'))
    (admission : ∀ (w : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N})
      {W : PacketRequest m n k b} {ι : Type}, ControlledPacketTests F b W ι → (ι → Bool → Fin m → Tag) → Prop)
    (prepare : ∀ (w : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N})
      (α : ReadNegativeChild Dc N w.val),
      ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ)
        (lead angle weight decay : ℝ), IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
        0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧ WindowNegativeLabelValuesFromWhere mark U jets side ceil
          lead angle weight power decay α.sign α.band α.coefficients (C := Dc.packet w.val) (admission w)) :
    let Words := {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N}
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ)
      (lead angle weight decay : ℝ), IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧
      ∀ W : PacketRequest m n k b,
        jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
        (∀ j, W.maximumJoinEpsilon j ≤ ceil j) → W.ordinary.larger ⊆ U →
        (∀ w : Words, DemandsIn ((maps w).prepare (wordLabelRequest Dc N w.val)) W) →
      ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation C (A.test i))
        (controls : FamilyControls m), A.WithinWindowControls controls → (∀ w : Words, admission w A (fun i => (seed i).lift)) →
        (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
      ∀ (O : FlagPacketResponse A seed) (d : ℕ), d ≤ N →
        ∀ (sign : Bool) (j : Fin m) (hp : j.val + 1 < m) (i : ℕ → ι) (z : ℕ → ℂ),
        (∀ q, z q ∈ (O.family.test (i q)).admittedRegion (leafThreshold O.bounds.threshold q) sign j .fringe ∧
          (A.test (i q)).workingAnchor - W.backstep + lead ≤ (z q).re ∧
          InnerVerticalAt (O.family.test (i q)) angle weight power sign j (z q)) →
        WordValuesAlong Dc O.family O.evaluation d sign j hp decay i z := by
  classical
  intro Words
  let _ : Fintype Words := (List.finite_length_le (ComplexDerivativeSlot (n + k)) N).fintype
  obtain ⟨U, jets, side, ceil, lead, angle, weight, decay, openU, memU, hceil, lead0, angle0, decay0, reads⟩ :=
    exists_window_working_word_label_values_from_admission Dc N mark power admission prepare
  let demand (w : Words) := (maps w).prepare (wordLabelRequest Dc N w.val)
  let commonOrder := Finset.univ.sup fun w : Words => max (demand w).jetOrder (demand w).taylorOrder
  let commonRoom := ⋂ w : Words, (demand w).ordinary.smaller
  have roomOpen : IsOpen commonRoom := isOpen_iInter_of_finite fun w => (demand w).ordinary.smaller_open
  have roomGerm : (fun j => (b j : ℂ)) ∈ commonRoom :=
    Set.mem_iInter.mpr fun w => (demand w).ordinary.contains_germ
  refine ⟨U ∩ commonRoom, max jets commonOrder, side, ceil, lead, angle, weight, decay,
    openU.inter roomOpen, ⟨memU, roomGerm⟩, hceil, lead0, angle0, decay0, ?_⟩
  intro W hjet htaylor hside hangles hbox demands ι A seed controls within carries lifts
    O d hN sign j hp i z hz
  have prepares (w : Words) : ((maps w).prepare (withCeilingOf (wordLabelRequest Dc N w.val) W)).Refines W := by
    let r := wordLabelRequest Dc N w.val
    let r' := withCeilingOf r W
    have same := samePreparation w r r' (sameBeforeCeiling_withCeilingOf r W)
    let loose := (maps w).controlsLoose r'
    have joined : (demand w).retainedJoins = ∅ := ((maps w).controlsLoose r).retainedJoins
    have order : max (demand w).jetOrder (demand w).taylorOrder ≤ commonOrder :=
      Finset.le_sup (f := fun w => max (demand w).jetOrder (demand w).taylorOrder) (Finset.mem_univ w)
    have room : W.ordinary.larger ⊆ (demand w).ordinary.smaller :=
      fun x hx => Set.mem_iInter.mp (hbox hx).2 w
    refine refines_of_sameBeforeCeiling same (demands w) (by rw [joined]; exact Finset.empty_subset _)
      (((le_max_left _ _).trans order).trans ((le_max_right _ _).trans hjet))
      (((le_max_right _ _).trans order).trans ((le_max_right _ _).trans htaylor))
      ((subset_closure.trans W.ordinary.closure_inside).trans room)
      (room.trans (subset_closure.trans (demand w).ordinary.closure_inside))
      (le_of_eq loose.minimumSideWeight) (fun j => (congrFun loose.maximumJoinEpsilon j).ge)
      (le_of_eq loose.backstep)
  let Word := {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ d}
  let toWords (w : Word) : Words := ⟨w.val, w.property.trans hN⟩
  let S (w : Word) := withCeilingOf (wordLabelRequest Dc N w.val) W
  let Aw (w : Word) := O.family.withItems ((S w).overlay W)
  have pay (w : Word) := ((maps (toWords w)).exists_evaluation_at_controls O.family O.evaluation (S w)
    (prepares (toWords w)))
  choose Ew hEw covers using pay
  have same (w : Word) (i : ι) : SameTests ((Aw w).test i) (O.family.test i) :=
    ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have childCover (w : Word) (α : Space (j.val + 1))
      (reach : reachableRawPrefix (Dc.packet w.val).tree sign (Nat.succ_le_of_lt j.isLt) α)
      (read : Dc.ReadLabel d α) (i : ι)
      (z : ℂ) (hz : z ∈ (O.family.test i).admittedRegion O.bounds.threshold sign j .fringe) :
      z ∈ (Ew w i).domain sign ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, α⟩ := by
    have lab := mem_wordLabelRequest Dc hN w.val sign ⟨j.val + 1, hp⟩ α reach read
    exact word_label_covered_on_fringe (Ew w i) hp lab hz.1 (covers w i z (O.bounds.coverage i z hz.2))
  refine wordValuesAlong_of_prepared_words_from Dc O.family O.evaluation O.bounds d sign j hp (D₀ := lead)
    (fun w => W.withItems ((S w).overlay W)) Aw Ew same hEw (fun _ => le_rfl)
    (fun i => (A.test i).workingAnchor - W.backstep)
    (fun w α _ read reach i z hz => childCover w α reach read i z hz) ?_ i z hz
  intro w α reach neg read
  let entry : ReadNegativeChild Dc N (toWords w).val := ⟨sign, j, hp, α, reach, neg, ⟨d, hN, read⟩⟩
  have markReads (i : ι) : (seed i).lift = (Ew w i).lift := by
    rw [hEw w i]
    exact funext fun s => funext fun l => (O.lifts i s l).symm
  obtain ⟨q, bound⟩ := reads (toWords w) entry W
    ((le_max_left _ _).trans hjet) ((le_max_left _ _).trans htaylor) hside hangles
    (hbox.trans Set.inter_subset_left) ι A (fun i => (seed i).lift) controls within
    (carries (toWords w)) lifts (Aw w) (Ew w) O.same_inputs markReads
    (fun i => O.domain_subset i sign j) (fun i => O.side_eq i sign j) O.bounds.threshold
    (fun i z hz => childCover w α reach read i z hz)
  exact ⟨_, q, bound⟩

end Hilbert16.CleanRoom.Cleanup
