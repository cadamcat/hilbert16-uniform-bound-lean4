import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.RestrictionReplayFields
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.Retest.PrefixSupport
/-! # The trace of the added passive block through structural changes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J E : Endpoint source}

/-- Under a passive insertion the unretained ordinary inputs are
precisely its first block. -/
theorem Retention.Passive.ordinary_not_range {p : Retention X I} (hp : p.Passive)
    (j : Fin I.n) : j ∉ range p.ordinary ↔ j.val < I.n-X.n := by
  have le : X.n ≤ I.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  constructor
  · intro outside
    by_contra no
    let i : Fin X.n := ⟨j.val-(I.n-X.n),by have := j.isLt; omega⟩
    apply outside
    refine ⟨i,Fin.ext ?_⟩
    rw [hp.1 i]
    change I.n-X.n+(j.val-(I.n-X.n)) = j.val
    omega
  · intro before ⟨i,eq⟩
    rw [← eq,hp.1 i] at before
    omega

theorem Retention.position_free_not_range {p : Retention X I} (j : Fin I.k) :
    Fin.natAdd I.n j ∉ range p.position ↔ j ∉ range p.free := by
  constructor
  · intro h hmem
    obtain ⟨i,hi⟩ := hmem
    apply h
    exact ⟨Fin.natAdd X.n i,by simp [Retention.position,hi]⟩
  · intro h ⟨i,eq⟩
    induction i using Fin.addCases with
    | left i =>
      simp only [Retention.position,Fin.addCases_left] at eq
      have := congrArg Fin.val eq
      have hi := (p.ordinary i).isLt
      simp at this
      omega
    | right i =>
      simp only [Retention.position,Fin.addCases_right] at eq
      exact h ⟨i,Fin.ext (by have := congrArg Fin.val eq; simpa using this)⟩

theorem Retention.position_ordinary_not_range {p : Retention X I} (j : Fin I.n) :
    Fin.castAdd I.k j ∉ range p.position ↔ j ∉ range p.ordinary := by
  constructor
  · intro h hmem
    obtain ⟨i,hi⟩ := hmem
    apply h
    exact ⟨Fin.castAdd X.k i,by simp [Retention.position,hi]⟩
  · intro h ⟨i,eq⟩
    induction i using Fin.addCases with
    | left i =>
      simp only [Retention.position,Fin.addCases_left] at eq
      exact h ⟨i,Fin.ext (by have := congrArg Fin.val eq; simpa using this)⟩
    | right i =>
      simp only [Retention.position,Fin.addCases_right] at eq
      have := congrArg Fin.val eq
      have hj := j.isLt
      simp at this
      omega

/-- If every structural shape retains a position, so does the whole
finite change list. -/
theorem Change.preserves_of_each {M K : ℕ} (cs : List (Change M K)) (i : InputPlace)
    (keep : ∀ sh ∈ cs.filterMap Change.shape, sh.keeps i i) : Change.preserves cs i i := by
  unfold Change.preserves
  generalize cs.filterMap Change.shape = shapes at *
  induction shapes with
  | nil => rfl
  | cons s rest ih =>
    exact ⟨i,keep s List.mem_cons_self,ih (fun sh h => keep sh (List.mem_cons_of_mem _ h))⟩

/-- A structural list preserves every independent free position. -/
theorem Change.structural_preserves_free {M K : ℕ} (cs : List (Change M K))
    (structural : ∀ c ∈ cs, c.Structural) (j : ℕ) :
    Change.preserves cs (.free j) (.free j) := by
  apply Change.preserves_of_each
  intro sh h
  obtain ⟨c,mem,eq⟩ := List.mem_filterMap.mp h
  have hs := structural c mem
  cases c <;> simp [Change.shape,Change.Structural] at eq hs
  all_goals subst sh
  · exact Or.inl ⟨j,rfl,rfl⟩
  all_goals exact ⟨trivial,rfl⟩

private theorem embedding_val_of_heq {a a' c c' : ℕ} (ha : a = a') (hc : c = c')
    {f : Fin a ↪o Fin c} {g : Fin a' ↪o Fin c'} (h : HEq f g)
    (i : Fin a) (j : Fin a') (eq : i.val = j.val) : (f i).val = (g j).val := by
  subst a'
  subst c'
  cases h
  obtain rfl : i = j := Fin.ext eq
  rfl

/-- It is enough to check preservation of the first ordinary passive
block at each structural change. The added free inputs keep their
indices, and the same insertion identifies the two added blocks. -/
theorem Segment.replayed_addedTrace_of_retention (V : Segment X I J) (p : Retention Y J)
    (oldFree : X.k = Y.k) (pass : p.Passive) (ins : p.sameInsertion V.retention)
    (free : ∀ j, Change.preserves V.changes (.free j) (.free j))
    (keep : ∀ j < I.n-X.n, ∀ sh ∈ V.changes.filterMap Change.shape,
      sh.keeps (.ordinary j) (.ordinary j)) :
    ∀ j ∉ range p.position, ∃ l ∉ range V.retention.position,
      Change.preserves V.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j) := by
  intro j hj
  induction j using Fin.addCases with
  | left j =>
    have short := pass.ordinary_not_range j |>.mp ((Retention.position_ordinary_not_range j).mp hj)
    have hI : j.val < I.n-X.n := by rwa [ins.2.2.2]
    let l : Fin I.n := ⟨j.val,lt_of_lt_of_le hI (Nat.sub_le _ _)⟩
    refine ⟨Fin.castAdd I.k l, (Retention.position_ordinary_not_range l).mpr
      ((ins.2.2.1.ordinary_not_range l).mpr hI),?_⟩
    rw [InputPlace.ofIndex_left,InputPlace.ofIndex_left]
    exact Change.preserves_of_each V.changes (.ordinary j.val) (keep _ hI)
  | right j =>
    let l := Fin.cast V.sameFree.symm j
    have nd : j ∉ range p.free := (Retention.position_free_not_range j).mp hj
    have nl : l ∉ range V.retention.free := by
      intro existsL
      obtain ⟨i,eq⟩ := existsL
      let i' := Fin.cast oldFree i
      have read := embedding_val_of_heq oldFree V.sameFree ins.2.1 i i' rfl
      have same : (V.retention.free i).val = j.val := congrArg Fin.val eq
      exact nd ⟨i',Fin.ext (read.symm.trans same)⟩
    refine ⟨Fin.natAdd I.n l,(Retention.position_free_not_range l).mpr nl,?_⟩
    simpa [l] using free j.val

theorem Segment.replayed_addedTrace_of_free (V : Segment X I J) (S : Segment Y J E)
    (oldFree : X.k = Y.k) (pass : S.retention.Passive) (ins : S.retention.sameInsertion V.retention)
    (free : ∀ j, Change.preserves V.changes (.free j) (.free j))
    (keep : ∀ j < I.n-X.n, ∀ sh ∈ V.changes.filterMap Change.shape,
      sh.keeps (.ordinary j) (.ordinary j)) :
    ∀ j ∉ range S.retention.position, ∃ l ∉ range V.retention.position,
      Change.preserves V.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j) :=
  V.replayed_addedTrace_of_retention S.retention oldFree pass ins free keep

theorem Segment.replayed_addedTrace (V : Segment X I J) (S : Segment Y J E)
    (oldFree : X.k = Y.k) (pass : S.retention.Passive) (ins : S.retention.sameInsertion V.retention)
    (structural : ∀ c ∈ V.changes, c.Structural)
    (keep : ∀ j < I.n-X.n, ∀ sh ∈ V.changes.filterMap Change.shape,
      sh.keeps (.ordinary j) (.ordinary j)) :
    ∀ j ∉ range S.retention.position, ∃ l ∉ range V.retention.position,
      Change.preserves V.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j) :=
  V.replayed_addedTrace_of_free S oldFree pass ins (Change.structural_preserves_free V.changes structural) keep

#print axioms Segment.replayed_addedTrace_of_retention
#print axioms Segment.replayed_addedTrace_of_free
#print axioms Retention.Passive.ordinary_not_range
#print axioms Change.structural_preserves_free
#print axioms Segment.replayed_addedTrace

end Hilbert16.CleanRoom
