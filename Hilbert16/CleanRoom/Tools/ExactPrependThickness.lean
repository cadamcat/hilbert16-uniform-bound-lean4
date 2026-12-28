import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Tools.MatchedPrefixReplay
import Hilbert16.CleanRoom.Tools.PromotionGroupedSelectedLayout
import Hilbert16.CleanRoom.Tools.PromotionScalingAsThickness
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionChangeList
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionThicknessBoundaries
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.Retest.PrefixSupport
/-! # Exact continuation after a plain calibrated prefix

The existing scaling and thickness changes replay at their matched
boundaries. The final restriction reads the original input and selected
clock. Source: `05-elimination.tex:233–245,383–401,792–816,1098–1125`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

theorem Change.structuralOrThickness_preserves_free {M K : ℕ} (cs : List (Change M K))
    (allowed : ∀ c ∈ cs, c.StructuralOrThickness) (j : ℕ) :
    Change.preserves cs (.free j) (.free j) := by
  apply Change.preserves_of_each
  intro sh h
  obtain ⟨c,mem,eq⟩ := List.mem_filterMap.mp h
  have legal := allowed c mem
  cases c <;> simp [Change.shape,Change.StructuralOrThickness] at eq legal
  all_goals subst sh
  · exact Or.inl ⟨j,rfl,rfl⟩
  all_goals exact ⟨trivial,rfl⟩

private theorem LiftedChange.shape_length {m k e M K : ℕ} {cs : List (Change m k)} {ds : List (Change M K)}
    (pairs : List.Forall₂ (LiftedChange source e) cs ds) :
    (cs.filterMap Change.shape).length = (ds.filterMap Change.shape).length := by
  induction pairs with
  | nil => rfl
  | @cons c d cs ds head tail ih =>
    have shape := head.2.2.2.1
    cases a : c.shape <;> cases b : d.shape <;>
      simp [a,b,ih] at shape ⊢

namespace InductionCases

variable {X Y J E : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
private theorem replay_plain_thicknesses_with_pairs (B : Segment X X Y) (p : Retention Y J)
    (active : 0 < B.shape.length) (allowed : ∀ c ∈ B.changes, c.StructuralOrThickness)
    (valid : ∀ j c, B.changes[j]? = some c → B.validChange j c) : MatchedPrefixReplayWith (X := X) p (fun I V =>
      List.Forall₂ (LiftedChange source (I.n-X.n)) B.changes V.changes) := by
  intro I q skip t start before ppass receipts bound selected length ins
  have matched := receipts.lifted_instructions bound selected ins.2.2.2.symm
    before.current.choose (Endpoint.inputAt_free before).choose.symm
  have suffix := List.forall₂_drop X.path.length matched
  rw [← B.expands,List.drop_append_of_le_length (by simp [Endpoint.instructions]),
    List.drop_of_length_le (by simp [Endpoint.instructions]),List.nil_append] at suffix
  simp only [Endpoint.instructions] at suffix
  rw [List.drop_drop,Nat.add_comm skip X.path.length,← length] at suffix
  obtain ⟨cs,flat,pairs⟩ := Change.replay_structural_or_thickness_list _ allowed _ suffix
  have expands : I.instructions ++ cs.flatMap Change.instructions = J.instructions := by
    rw [flat,← before.instructions_eq]
    exact List.take_append_drop _ _
  let V := replayedPrefix q t start before cs expands
  have newAllowed : ∀ c ∈ V.changes, c.StructuralOrThickness := by
    intro c mem
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    have hb : i < B.changes.length := pairs.length_eq.symm ▸ hi
    exact ((List.forall₂_iff_get.mp pairs).2 i hb hi).2.1
  have keep : ∀ j < I.n-X.n, ∀ sh ∈ V.changes.filterMap Change.shape,
      sh.keeps (.ordinary j) (.ordinary j) := by
    intro j hj sh mem
    obtain ⟨c,used,read⟩ := List.mem_filterMap.mp mem
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp used
    have hb : i < B.changes.length := pairs.length_eq.symm ▸ hi
    exact ((List.forall₂_iff_get.mp pairs).2 i hb hi).2.2.2.2 j hj sh read
  have trace := V.replayed_addedTrace_of_retention p B.sameFree ppass ins
    (Change.structuralOrThickness_preserves_free V.changes newAllowed) keep
  exact ⟨cs,expands,LiftedChange.shape_length pairs ▸ active,
    Segment.valid_of_lifted_thickness_changes (B := B) (V := V) receipts length pairs allowed valid,trace,pairs⟩

private theorem replay_plain_thicknesses (B : Segment X X Y) (p : Retention Y J)
    (active : 0 < B.shape.length) (allowed : ∀ c ∈ B.changes, c.StructuralOrThickness)
    (valid : ∀ j c, B.changes[j]? = some c → B.validChange j c) : MatchedPrefixReplay (X := X) p := by
  intro I q skip t start before ppass receipts bound selected length ins
  obtain ⟨cs,expands,h,valid',trace,_⟩ :=
    replay_plain_thicknesses_with_pairs B p active allowed valid q skip t start before ppass receipts bound selected length ins
  exact ⟨cs,expands,h,valid',trace,trivial⟩

private theorem asThickness_calibration (B : Segment X X Y)
    (plain : B.Plain) (active : 0 < B.shape.length)
    (valid : ∀ j c, B.changes[j]? = some c → B.validChange j c) :
    let C := B.asThickness
    C.Plain ∧ 0 < C.shape.length ∧ (∀ j c, C.changes[j]? = some c → C.validChange j c) ∧
      ∀ c ∈ C.changes, c.StructuralOrThickness := by
  let C := B.asThickness
  have active' : 0 < C.shape.length := by
    change 0 < ((B.changes.map Change.asThickness).filterMap Change.shape).length
    rw [Change.asThickness_shapes]
    exact active
  have valid' : ∀ j c, C.changes[j]? = some c → C.validChange j c := by
    intro j c read
    change (B.changes.map Change.asThickness)[j]? = some c at read
    rw [List.getElem?_map] at read
    obtain ⟨old,readOld,rfl⟩ := Option.map_eq_some_iff.mp read
    exact B.validChange_asThickness j old (valid j old readOld)
  exact ⟨plain, active', valid', plain.asThickness_replayable valid⟩

/-- At the end of the retested calibrated prefix, the old input
map is compared on each admitted regime of the actual retest. -/
theorem replay_plain_calibration_retained (B : Segment X X Y) (p : Retention Y J)
    (plain : B.Plain) (active : 0 < B.shape.length)
    (valid : ∀ j c, B.changes[j]? = some c → B.validChange j c)
    {s : ℕ → ℕ} (chron : p.chronological s)
    (primitive : ∃ (g : Retention Y.first J.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) :
    ∃ (I : Endpoint source) (V : Segment X I J),
      0 < V.shape.length ∧ (∀ j c, V.changes[j]? = some c → V.validChange j c) ∧
      (∀ j ∉ range p.position, ∃ l ∉ range V.retention.position,
        Change.preserves V.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j)) ∧
      p.AlongFree (fun x => V.input x = B.input (p.project x)) ∧
      (∀ᶠ a in atTop, V.index a = B.index (s a)) ∧ p.sameInsertion V.retention ∧
      V.retention.LiteralStart V.clock := by
  let C := B.asThickness
  obtain ⟨plain',active',valid',allowed⟩ := asThickness_calibration B plain active valid
  exact compare_matched_prefix C p plain' active'
    (replay_plain_thicknesses C p active' allowed valid') chron primitive

/-- At the end of the retested calibrated prefix, the old input
map is compared on each admitted regime of the actual retest. -/
theorem replay_plain_calibration_retained_with_pairs (B : Segment X X Y) (p : Retention Y J)
    (plain : B.Plain) (active : 0 < B.shape.length)
    (valid : ∀ j c, B.changes[j]? = some c → B.validChange j c)
    {s : ℕ → ℕ} (chron : p.chronological s)
    (primitive : ∃ (g : Retention Y.first J.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) :
    ∃ (I : Endpoint source) (V : Segment X I J),
      0 < V.shape.length ∧ (∀ j c, V.changes[j]? = some c → V.validChange j c) ∧
      (∀ j ∉ range p.position, ∃ l ∉ range V.retention.position,
        Change.preserves V.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j)) ∧
      p.AlongFree (fun x => V.input x = B.input (p.project x)) ∧
      (∀ᶠ a in atTop, V.index a = B.index (s a)) ∧ p.sameInsertion V.retention ∧
      List.Forall₂ (LiftedChange source (I.n-X.n)) B.asThickness.changes V.changes ∧
      (∀ c ∈ B.asThickness.changes, c.StructuralOrThickness) ∧
      V.retention.LiteralStart V.clock ∧
      ∃ skip ≤ 1, (skip = 1 → J.instructions[0]? = some .select) ∧
        p.StageReceipts skip ∧ I.path.length = X.path.length + skip := by
  let C := B.asThickness
  obtain ⟨plain',active',valid',allowed⟩ := asThickness_calibration B plain active valid
  obtain ⟨I,V,h,validV,trace,map,time,ins,pairs,receipt⟩ :=
    compare_matched_prefix_with_receipt C p plain' active'
      (extra := fun I V => List.Forall₂ (LiftedChange source (I.n-X.n)) C.changes V.changes)
      (fun {I} => replay_plain_thicknesses_with_pairs C p active' allowed valid' (I := I)) chron primitive
  exact ⟨I,V,h,validV,trace,map,time,ins,pairs,allowed,receipt⟩

/-- The selected replay retains the actual calibrated maps and
the added positions for a later retested continuation. -/
theorem replay_plain_calibration_maps (B : Segment X X Y) (S : Segment Y J E)
    (plain : B.Plain) (active : 0 < B.shape.length)
    (valid : ∀ j c, B.changes[j]? = some c → B.validChange j c)
    (hits : S.Hits) (chron : S.retention.chronological S.clock)
    (primitive : ∃ (g : Retention Y.first J.first) (u : ℕ → ℕ),
      g.Primitive u ∧ S.retention.sameInsertion g) :
    ∃ (I : Endpoint source) (V : Segment X I J),
      0 < V.shape.length ∧ (∀ j c, V.changes[j]? = some c → V.validChange j c) ∧
      (∀ j ∉ range S.retention.position, ∃ l ∉ range V.retention.position,
        Change.preserves V.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j)) ∧
      (∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in Filter.atTop,
        V.input (S.atStart (W.point a)) = B.input (S.input (W.point a))) ∧
      (∀ᶠ a in Filter.atTop, (V.extend S.suffix).index a = (B.index ∘ S.index) a) ∧
      S.retention.sameInsertion V.retention ∧ V.retention.LiteralStart V.clock := by
  let C := B.asThickness
  obtain ⟨plain',active',valid',allowed⟩ := asThickness_calibration B plain active valid
  exact compare_plain_replay C S plain' active'
    (replay_plain_thicknesses C S.retention active' allowed valid') hits chron primitive

/-- The lower exact output may begin on a retested chart. Replaying a
plain calibrated prefix on that insertion preserves its exact hits. -/
theorem exact_prepend_plain_calibration (B : Segment X X Y) (i : Fin (X.d+1))
    (plain : B.Plain) (hits : B.Hits) (active : 0 < B.shape.length)
    (valid : ∀ j c, B.changes[j]? = some c → B.validChange j c) (dim : Y.n ≤ X.n)
    (output : ExactOutput Y (B.outputSlot i hits.slots)) : ExactOutput X i := by
  let C := B.asThickness
  obtain ⟨plain',active',valid',allowed⟩ := asThickness_calibration B plain active valid
  have hits' : C.Hits := B.asThickness_hits hits
  apply Reached.elim output
  intro J reached
  apply Reached.elim reached
  rintro E ⟨S,hs,validS,dim',zero,through,literal⟩
  exact exact_prepend_of_plain_replay C S plain' hits' valid' active'
    (replay_plain_thicknesses C S.retention active' allowed valid') hs literal validS dim dim' i zero through

#print axioms replay_plain_calibration_retained
#print axioms replay_plain_calibration_retained_with_pairs
#print axioms replay_plain_calibration_maps
#print axioms exact_prepend_plain_calibration

end InductionCases
end Hilbert16.CleanRoom
