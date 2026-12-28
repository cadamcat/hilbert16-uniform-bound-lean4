import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundaryInputs
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedReferenceValidChange
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestedResidualGrouping
import Hilbert16.CleanRoom.Tools.RetestedResidualSuffix
import Hilbert16.Retest.PrefixSupport
/-! # The unused free input of a matched promotion

A structural step cannot turn an ordinary position into a free
one. A free position is retained until it is consumed by its
own promotion. A further free insertion transports that exact
trace along the old position embedding.
Source: `05-elimination.tex:84–98,103–118,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem Shape.keeps_source_of_free {M K : ℕ} (a : Shape M K) {u : InputPlace} {i : ℕ}
    (h : a.keeps u (.free i)) : u = .free i := by
  cases a <;> simp only [Shape.keeps] at h
  case affine =>
    rcases h with ⟨j,rfl,eq⟩ | ⟨a,b,eq,h,_,_⟩
    · exact eq.symm
    · cases h
  case promotion => exact h.2.2
  all_goals exact h.2

private theorem free_source {M K : ℕ} (cs : List (Shape M K)) {u : InputPlace} {i : ℕ}
    (h : Follows Shape.keeps cs u (.free i)) : u = .free i := by
  induction cs generalizing u with
  | nil => exact h
  | cons c cs ih =>
    obtain ⟨v,a,b⟩ := h
    rw [ih b] at a
    exact c.keeps_source_of_free a

private def Change.freeUnused {M K : ℕ} (i : ℕ) : Change M K → Prop
  | .promotion _ _ p _ => .free i ≠ InputPlace.residual p.residual
  | _ => True

private theorem Change.preserves_free_iff {M K : ℕ} (cs : List (Change M K)) (i : ℕ) :
    Change.preserves cs (.free i) (.free i) ↔ ∀ c ∈ cs, c.freeUnused i := by
  induction cs with
  | nil => simp [Change.preserves,Follows]
  | cons c cs ih =>
    have step {a : Shape M K} (head : c.shape = some a) :
        Change.preserves (c :: cs) (.free i) (.free i) ↔
          a.keeps (.free i) (.free i) ∧ Change.preserves cs (.free i) (.free i) := by
      simp only [Change.preserves,List.filterMap_cons,head,Follows]
      constructor
      · rintro ⟨u,h,t⟩
        obtain rfl := free_source (cs.filterMap Change.shape) t
        exact ⟨h,t⟩
      · exact fun ⟨h,t⟩ => ⟨_,h,t⟩
    have cons : (∀ c' ∈ c :: cs, c'.freeUnused i) ↔ c.freeUnused i ∧ ∀ c' ∈ cs, c'.freeUnused i := by
      simp only [List.mem_cons, forall_eq_or_imp]
    rw [cons,← ih]
    cases c
    all_goals try (change Change.preserves cs (.free i) (.free i) ↔ True ∧ _; simp)
    case affine =>
      rw [step rfl]
      exact ⟨fun h => ⟨trivial,h.2⟩,fun h => ⟨Or.inl ⟨i,rfl,rfl⟩,h.2⟩⟩
    all_goals rw [step rfl] <;> simp [Shape.keeps,InputPlace.retained,Change.freeUnused]

private theorem RetestedResidual.freeUnused {M K M' K' : ℕ} (f : Fin K ↪o Fin K')
    {c : Change M K} {d : Change M' K'} (h : RetestedResidual f c d) (i : Fin K)
    (unused : c.freeUnused i.val) : d.freeUnused (f i).val := by
  cases d <;> try exact True.intro
  case promotion d b q v =>
    cases c <;> try exact False.elim h
    case promotion c b' p u =>
      unfold Change.freeUnused at unused ⊢
      dsimp only at unused ⊢
      cases hp : p.residual <;> cases hq : q.residual <;>
        simp only [RetestedResidual,hp,hq] at h <;> try exact h.elim
      · simp [InputPlace.residual]
      · simp only [hp,hq,InputPlace.residual] at unused ⊢
        rw [← h]
        intro eq
        apply unused
        exact congrArg (fun j : Fin K => InputPlace.free j.val)
          (f.injective (Fin.ext (InputPlace.free.inj eq)))

/-- The actual corresponding prefix has the same unused free
position of each of its previously retained inputs. -/
theorem RetestedResidual.preserves_retained_free {M K M' K' : ℕ} {f : Fin K ↪o Fin K'}
    {cs : List (Change M K)} {ds : List (Change M' K')}
    (pairs : List.Forall₂ (RetestedResidual f) cs ds) (i : Fin K)
    (trace : Change.preserves cs (.free i.val) (.free i.val)) :
    Change.preserves ds (.free (f i).val) (.free (f i).val) := by
  apply (Change.preserves_free_iff ds (f i).val).mpr
  intro d mem
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
  have j' : j < cs.length := pairs.length_eq.symm ▸ hj
  exact ((List.forall₂_iff_get.mp pairs).2 j j' hj).freeUnused f i
    ((Change.preserves_free_iff cs i.val).mp trace _ (List.getElem_mem j'))

namespace Segment

variable {X I E J K : Endpoint source}

/-- The position that will be consumed is the old free position
in the further insertion, with its exact retained prefix trace. -/
theorem retested_free_origin (B : Segment X I E) (C : Segment X J K) (q : Retention I J)
    (start : C.retention = B.retention.compose q)
    (pairs : List.Forall₂ (RetestedResidual q.free) B.changes C.changes)
    (t : ℕ) (i : Fin I.k)
    (origin : ∃ j ∉ range B.retention.position,
      Change.preserves (B.changes.take t) (InputPlace.ofIndex j) (.free i.val)) :
    ∃ j ∉ range C.retention.position,
      Change.preserves (C.changes.take t) (InputPlace.ofIndex j) (.free (q.free i).val) := by
  obtain ⟨j,fresh,trace⟩ := origin
  have shape := free_source ((B.changes.take t).filterMap Change.shape) trace
  have read : j = Fin.natAdd I.n i := by
    induction j using Fin.addCases with
    | left j => simp at shape
    | right j =>
      rw [InputPlace.ofIndex_right] at shape
      exact congrArg (Fin.natAdd I.n) (Fin.ext (InputPlace.free.inj shape))
  subst j
  refine ⟨Fin.natAdd J.n (q.free i),?_,?_⟩
  · have place : q.position (Fin.natAdd I.n i) = Fin.natAdd J.n (q.free i) := by
      simp [Retention.position]
    rw [← place,start,Retention.compose_position]
    rintro ⟨a,ha⟩
    exact fresh ⟨a,q.position_injective ha⟩
  · rw [InputPlace.ofIndex_right]
    rw [InputPlace.ofIndex_right] at trace
    exact RetestedResidual.preserves_retained_free (List.forall₂_take t pairs) i trace


private theorem free_slot_heq {n k n' k' : ℕ} (hn : n = n') (hk : k = k') (u : Fin k) :
    HEq (Fin.natAdd n' (Fin.cast hk u)) (Fin.natAdd n u) := by
  subst n' k'
  rfl

private theorem last_ordinary_slot_heq {l k n' k' : ℕ} (hn : l+1 = n') (hk : k = k') :
    HEq (Fin.castAdd k' (Fin.cast hn (Fin.last l))) (Fin.castAdd k (Fin.last l)) := by
  subst n' k'
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The promoted free input has its old trace at the new station.
The width and logarithmic tests are made at that actual station. -/
theorem retested_free_promotion_admission (B : Segment X I E) (C : Segment X J K)
    (q : Retention I J) (start : C.retention = B.retention.compose q)
    (pairs : List.Forall₂ (RetestedResidual q.free) B.changes C.changes)
    (t : ℕ) (i : Fin I.k) {d l : ℕ} (a : Space l) (p : Promotion l J.m J.k)
    (v : Option (PacketFormula d (l+1) J.m J.k)) (residual : p.residual = .free (q.free i))
    (origin : ∃ j ∉ range B.retention.position,
      Change.preserves (B.changes.take t) (InputPlace.ofIndex j) (.free i.val))
    (dim : (C.stage t).n = l+1) (w : StageWidth (C.stage t))
    (actual : HEq w (p.width.corrected v)) (regular : w.Regular (C.stage t))
    (correction : Correction (C.stage t) v)
    (reference : C.ReferenceAdmission t (.promotion d a p v)) :
    C.validChange t (.promotion d a p v) := by
  obtain ⟨j,fresh,trace⟩ := B.retested_free_origin C q start pairs t i origin
  have hk := (Endpoint.inputAt_free (C.earlier_stage t)).choose
  let ξ := Fin.natAdd (C.stage t).n (Fin.cast hk (q.free i))
  let z := Fin.castAdd (C.stage t).k (Fin.cast dim.symm (Fin.last l))
  have exactξ : HEq ξ p.directSlot := by
    rw [Promotion.directSlot,residual]
    exact free_slot_heq dim.symm hk (q.free i)
  have exactz : HEq z (Fin.castAdd J.k (Fin.last l)) := last_ordinary_slot_heq dim.symm hk
  refine ⟨correction,w,ξ,z,actual,exactξ,exactz,regular,
    reference w ξ z actual exactξ exactz regular,j,fresh,?_⟩
  change Change.preserves (C.changes.take t) (InputPlace.ofIndex j)
    (InputPlace.ofIndex (Fin.natAdd (C.stage t).n (Fin.cast hk (q.free i))))
  rw [InputPlace.ofIndex_right,Fin.val_cast]
  exact trace

#print axioms retested_free_origin
#print axioms retested_free_promotion_admission

end Segment
end Hilbert16.CleanRoom
