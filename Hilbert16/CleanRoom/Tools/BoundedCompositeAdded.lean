import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.BoundedCompositeCounts
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.ReplayedAddedInputs
import Hilbert16.CleanRoom.Tools.ReplayedAdmission
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
/-! # The added inputs of the smaller block through the composite start

The inputs which the smaller block adds to its start are reached along the
changes of the composite start from inputs which the composite start adds over
the active chart. The same insertion identifies the added ordinary block and
the fresh free inputs of the two starts; the replay keeps every input of the
added ordinary block, and no replayed promotion consumes a fresh free input.
Source: `05-elimination.tex:84–98,233–245,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem free_val_of_heq' {a a' c c' : ℕ} (ha : a = a') (hc : c = c') {f : Fin a ↪o Fin c}
    {g : Fin a' ↪o Fin c'} (h : HEq f g) (j : Fin a) : (g (Fin.cast ha j)).val = (f j).val := by
  subst ha hc
  rw [← eq_of_heq h]
  rfl

/-- The inputs a comparison adds to the end of a segment are reached along its
changes from the inputs a comparison with the same insertion adds to its start,
when the changes keep the added ordinary block and the fresh free inputs. -/
theorem Segment.added_trace_of_insertion {X X' Y I J : Endpoint source} (V : Segment X I J)
    (q : Retention X' I) (p : Retention Y J) (oldFree : X'.k = Y.k) (pass : p.Passive)
    (ins : p.sameInsertion q)
    (free : ∀ j : Fin I.k, j ∉ range q.free → Change.preserves V.changes (.free j.val) (.free j.val))
    (keep : ∀ j < I.n - X'.n, ∀ sh ∈ V.changes.filterMap Change.shape,
      sh.keeps (.ordinary j) (.ordinary j)) :
    ∀ j ∉ range p.position, ∃ l ∉ range q.position,
      Change.preserves V.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j) := by
  intro j hj
  induction j using Fin.addCases with
  | left j =>
    have short := pass.ordinary_not_range j |>.mp ((Retention.position_ordinary_not_range j).mp hj)
    have hI : j.val < I.n - X'.n := by rwa [ins.2.2.2]
    let l : Fin I.n := ⟨j.val, lt_of_lt_of_le hI (Nat.sub_le _ _)⟩
    refine ⟨Fin.castAdd I.k l, (Retention.position_ordinary_not_range l).mpr
      ((ins.2.2.1.ordinary_not_range l).mpr hI), ?_⟩
    rw [InputPlace.ofIndex_left, InputPlace.ofIndex_left]
    exact Change.preserves_of_each V.changes (.ordinary j.val) (keep _ hI)
  | right j =>
    let l := Fin.cast V.sameFree.symm j
    have nd : j ∉ range p.free := (Retention.position_free_not_range j).mp hj
    have nl : l ∉ range q.free := by
      rintro ⟨i, eq⟩
      have read := free_val_of_heq' oldFree V.sameFree ins.2.1 i
      have same : (q.free i).val = j.val := congrArg Fin.val eq
      exact nd ⟨Fin.cast oldFree i, Fin.ext (read.trans same)⟩
    refine ⟨Fin.natAdd I.n l, (Retention.position_free_not_range l).mpr nl, ?_⟩
    simpa [l] using free l nl

/-- A paired replay has the shapes of its paired changes: the quiet changes
carry no shape. -/
theorem Retention.PairedPaths.split_quiet {α : Type} {M K : ℕ} {R : α → Change M K → Prop}
    {xs : List α} {ds : List (Change M K)} (rp : Retention.PairedPaths R Change.Quiet xs ds) :
    ∃ ds' : List (Change M K), List.Forall₂ R xs ds' ∧
      ds.filterMap Change.shape = ds'.filterMap Change.shape := by
  induction rp with
  | nil => exact ⟨[], .nil, rfl⟩
  | @pair x d xs ds r _ ih =>
    obtain ⟨ds', fa, e⟩ := ih
    refine ⟨d :: ds', .cons r fa, ?_⟩
    cases hd : d.shape <;> simp [List.filterMap_cons, hd, e]
  | @quiet d xs ds q _ ih =>
    obtain ⟨ds', fa, e⟩ := ih
    refine ⟨ds', fa, ?_⟩
    rw [List.filterMap_cons, Change.shape_of_quiet q]
    exact e

/-- The inputs which the smaller block adds to its start are reached along the
changes of the composite start from inputs which the composite start adds over
the active chart. -/
theorem bounded_composite_added {X W' X' U' D J I' V' : Endpoint source}
    {VV : Segment W' U' D} {R₁ : Segment X X' U'}
    {B : Segment D I' V'} {q₂ : Retention X' J} {R₂ : Segment X J I'} (passiveB : B.retention.Passive)
    (ins₂ : B.retention.sameInsertion q₂)
    (ret₂ : R₂.retention = (R₁.extend VV.suffix).retention.compose q₂)
    (rep₂ : B.retention.ReplayedBy B.clock q₂ (R₁.extend VV.suffix) R₂) :
    ∀ i ∉ range B.retention.position, ∃ l ∉ range R₂.retention.position,
      Change.preserves R₂.changes (InputPlace.ofIndex l) (InputPlace.ofIndex i) := by
  have rp := rep₂.pairs
  obtain ⟨ds', fa, e⟩ := rp.split_quiet
  have free : ∀ j : Fin J.k, j ∉ range q₂.free → Change.preserves R₂.changes (.free j.val) (.free j.val) := by
    intro j fresh
    unfold Change.preserves
    rw [e]
    exact LiftedResidual.preserves_added_free (fa.imp fun _ _ h => h.2.1) j fresh
  have cnt₂ : J.n - X'.n = I'.n - D.n := ins₂.2.2.2
  have keep : ∀ j < J.n - X'.n, ∀ sh ∈ R₂.changes.filterMap Change.shape,
      sh.keeps (.ordinary j) (.ordinary j) := by
    intro j hj sh mem
    obtain ⟨d, hd, hsh⟩ := List.mem_filterMap.mp mem
    rcases rp.target_mem d hd with qd | ⟨x, _, r⟩
    · rw [Change.shape_of_quiet qd] at hsh
      cases hsh
    · exact r.1.2.2.2.2.2 j (by omega) sh hsh
  have oldFree : X'.k = D.k := R₁.sameFree.trans VV.sameFree
  intro i hi
  obtain ⟨l, hl, pres⟩ := R₂.added_trace_of_insertion q₂ B.retention oldFree passiveB ins₂ free keep i hi
  refine ⟨l, ?_, pres⟩
  rw [ret₂]
  exact Retention.not_mem_range_compose_position hl

#print axioms Segment.added_trace_of_insertion
#print axioms Retention.PairedPaths.split_quiet
#print axioms bounded_composite_added

end Hilbert16.CleanRoom
