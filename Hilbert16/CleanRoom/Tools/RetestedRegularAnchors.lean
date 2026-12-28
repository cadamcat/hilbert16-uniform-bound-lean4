import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RetestLiteralFactors
import Hilbert16.CleanRoom.Tools.UnboundedAnchorRead
/-! # Exact initial anchor readings of a passive regular retest

When the old active ordinary block has no reference adjustment,
its chronological counterpart has none either. The retained added
inputs keep their values at the transported old indices. Exact
physical hits then identify the entire earlier matched anchor.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:636–659,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W J K E : Endpoint source}

namespace Retention

/-- The matched instruction is an adjustment exactly when the
original instruction is one. -/
theorem step.adjust_iff {p : Retention X J} {i j : Instruction} (h : p.step i j) :
    i = .adjust ↔ j = .adjust := by
  rcases h with ⟨f,rfl,rfl⟩ | ⟨c,L,c',L',rfl,rfl,_⟩ | ⟨q,r,rfl,rfl⟩ |
    ⟨l,l',_,_,rfl,rfl,_⟩ | ⟨l,l',q,c,c',r,idx,_,_,rfl,rfl,_⟩ |
    ⟨U,W,U',W',rfl,rfl,_,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

/-- Every actual chronological position preserves the adjustment
indicator, including stores with different expressions. -/
theorem StageReceipts.adjust_pairs {p : Retention W K} {skip : ℕ} (receipt : p.StageReceipts skip) :
    List.Forall₂ (fun i j : Instruction => i = .adjust ↔ j = .adjust) W.instructions (K.instructions.drop skip) := by
  rw [Endpoint.instructions,Endpoint.instructions,← List.map_drop,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  apply List.Forall₂.imp _ receipt
  rintro a b ⟨g,s,stage,ins,step⟩
  exact step.adjust_iff

end Retention

namespace Segment

/-- The absence of an adjustment in the old suffix transfers to the
corresponding regrouped actual suffix. -/
theorem no_adjust_of_retested_suffix (B : Segment X X W) (C : Segment X J K)
    {p : Retention W K} {skip : ℕ} (receipt : p.StageReceipts skip)
    (aligned : J.path.length = X.path.length+skip)
    (no : Instruction.adjust ∉ B.changes.flatMap Change.instructions) :
    Instruction.adjust ∉ C.changes.flatMap Change.instructions := by
  have pairs := List.forall₂_drop X.path.length receipt.adjust_pairs
  rw [← B.expands,← show X.instructions.length = X.path.length from List.length_map _,List.drop_left] at pairs
  rw [List.drop_drop,show X.instructions.length = X.path.length from List.length_map _,
    Nat.add_comm skip X.path.length,← aligned] at pairs
  have tail : K.instructions.drop J.path.length = C.changes.flatMap Change.instructions := by
    rw [← C.expands,← show J.instructions.length = J.path.length from List.length_map _,List.drop_left]
  rw [tail] at pairs
  have transfer {l r : List Instruction}
      (pairs : List.Forall₂ (fun i j => i = .adjust ↔ j = .adjust) l r) :
      Instruction.adjust ∉ l → Instruction.adjust ∉ r := by
    induction pairs with
    | nil => simp
    | cons h _ ih =>
      simp only [List.mem_cons,not_or]
      intro no
      refine ⟨fun eq => no.1 ?_,ih no.2⟩
      first | exact h.mpr eq | exact (h.mpr eq.symm).symm
  exact transfer pairs no

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the retained added positions and original physical inputs are
exact, the entire initial anchor is read exactly on the completed
reference clock. -/
theorem anchorsKept_of_passive_regular_eventually_of_free (C : Segment X J E)
    (hits : ∀ᶠ a in atTop, C.input (E.anchors.point a) = X.anchors.point (C.index a))
    (pass : C.retention.Passive) (dim : J.n = E.n)
    (free : ∀ j, Change.preserves C.changes (.free j) (.free j))
    (keep : ∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a))
    (no : Instruction.adjust ∉ C.changes.flatMap Change.instructions) : J.AnchorsKept E C.earlier := by
  have tail : E.instructions.drop J.instructions.length = C.changes.flatMap Change.instructions := by
    rw [← C.expands,List.drop_left]
  have anchors := E.retained_anchor_suffixes J C.earlier (fun q mem h => by rw [tail] at mem; exact no (h ▸ mem))
  rw [tail] at anchors
  obtain ⟨older,anchorRead⟩ := anchors
  have readFixed {i : Fin (J.n+J.k)} {j : Fin (E.n+E.k)}
      (trace : Change.preserves C.changes (InputPlace.ofIndex i) (InputPlace.ofIndex j)) (a : ℕ) :
      C.atStart (E.anchors.point a) i = J.anchors.point (J.indexAt E C.earlier a) i := by
    have read := (anchorRead _ _ trace.instructions (InputPlace.valid_index i)).2 a
    rw [InputPlace.read_index,InputPlace.read_index] at read
    exact (C.read_retained trace (E.anchors.point a)).trans read.symm
  filter_upwards [hits,(Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually C.initial.project_anchors] with a hit ha
  funext i
  change C.atStart (E.anchors.point a) i = J.anchors.point (J.indexAt E C.earlier a) i
  by_cases old : i ∈ range C.retention.position
  · obtain ⟨j,rfl⟩ := old
    have same : C.retention.project (C.atStart (E.anchors.point a)) =
        C.retention.project (J.anchors.point (J.indexAt E C.earlier a)) := hit.trans ha.symm
    have read := congrFun same j
    rw [C.retention.project_eq] at read
    exact read
  · induction i using Fin.addCases with
    | left j =>
      have early := (pass.ordinary_not_range j).mp ((Retention.position_ordinary_not_range j).mp old)
      let j' := Fin.cast dim j
      have trace : Change.preserves C.changes (InputPlace.ofIndex (Fin.castAdd J.k j)) (InputPlace.ofIndex (Fin.castAdd E.k j')) := by
        rw [InputPlace.ofIndex_left,InputPlace.ofIndex_left]
        exact Change.preserves_of_each _ _ (keep j.val early)
      exact readFixed trace a
    | right j =>
      let j' := Fin.cast C.sameFree j
      have trace : Change.preserves C.changes (InputPlace.ofIndex (Fin.natAdd J.n j)) (InputPlace.ofIndex (Fin.natAdd E.n j')) := by
        rw [InputPlace.ofIndex_right,InputPlace.ofIndex_right]
        exact free j.val
      exact readFixed trace a

theorem anchorsKept_of_passive_regular_eventually (C : Segment X J E)
    (hits : ∀ᶠ a in atTop, C.input (E.anchors.point a) = X.anchors.point (C.index a))
    (pass : C.retention.Passive) (dim : J.n = E.n)
    (structural : ∀ c ∈ C.changes, c.Structural)
    (keep : ∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a))
    (no : Instruction.adjust ∉ C.changes.flatMap Change.instructions) : J.AnchorsKept E C.earlier :=
  anchorsKept_of_passive_regular_eventually_of_free C hits pass dim (Change.structural_preserves_free _ structural) keep no

/-- Exact hits give the same reading on the full tail. -/
theorem anchorsKept_of_passive_regular (C : Segment X J E) (hits : C.Hits)
    (pass : C.retention.Passive) (dim : J.n = E.n)
    (structural : ∀ c ∈ C.changes, c.Structural)
    (keep : ∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a))
    (no : Instruction.adjust ∉ C.changes.flatMap Change.instructions) : J.AnchorsKept E C.earlier :=
  anchorsKept_of_passive_regular_eventually C (Eventually.of_forall hits.exact_hit) pass dim structural keep no

#print axioms anchorsKept_of_passive_regular_eventually
#print axioms Retention.step.adjust_iff
#print axioms Retention.StageReceipts.adjust_pairs
#print axioms no_adjust_of_retested_suffix
#print axioms anchorsKept_of_passive_regular

end Segment
end Hilbert16.CleanRoom
