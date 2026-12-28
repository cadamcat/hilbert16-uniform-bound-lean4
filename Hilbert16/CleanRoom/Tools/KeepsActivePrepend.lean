import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftStart
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompositeKeepsActive
import Hilbert16.CleanRoom.Tools.ExtendedSuffixIntervals
import Hilbert16.CleanRoom.Tools.PendingPlanLift
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # The active boundary of a member read after a prefix

A member of a smaller family which keeps the active block of that family keeps,
after a prefix which replays the continuation in front of that block, the
active block of the composed family: the continuation followed by the smaller
block. Its clock and retention are those of the prefix. The completed stage,
the quiet prelude and the pending floor are the member's, read after the
prefix. Its pending list is the smaller family's, passed through the equal flag
types, and its first thickness is at the width which the prefix reads.
Source: `05-elimination.tex:636–673,793–816,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Dropping past the first list drops in the second. -/
theorem List.drop_length_add_append' {α : Type*} (l₁ l₂ : List α) (i : ℕ) :
    (l₁ ++ l₂).drop (l₁.length + i) = l₂.drop i := by
  induction l₁ with
  | nil => simp
  | cons a l ih => rw [List.cons_append, List.length_cons, Nat.add_right_comm, List.drop_succ_cons, ih]

/-- The shapes of cast changes are the cast shapes. -/
theorem Change.filterMap_shape_cast {m k m' k' : ℕ} (hm : m = m') (hk : k = k') (cs : List (Change m k)) :
    (cs.map (Change.cast hm hk)).filterMap Change.shape =
      (cs.filterMap Change.shape).map (_root_.cast (congrArg₂ Shape hm hk)) := by
  subst hm
  subst hk
  rw [show Change.cast (rfl : m = m) (rfl : k = k) = id from funext fun _ => rfl, List.map_id,
    show (_root_.cast (congrArg₂ Shape (rfl : m = m) (rfl : k = k)) : Shape m k → Shape m k) = id from
      funext fun _ => rfl, List.map_id]

/-- A cast change has no shape and is no correction when the change has none
and is none. -/
theorem Change.cast_quiet {m k m' k' : ℕ} (hm : m = m') (hk : k = k') {c : Change m k}
    (h : c.shape = none ∧ c ≠ .adjust) : (Change.cast hm hk c).shape = none ∧ Change.cast hm hk c ≠ .adjust := by
  subst hm
  subst hk
  exact h

namespace Segment

variable {X Y J K E : Endpoint source}

/-- A quiet prelude of a continuation is a quiet prelude of the concatenation,
read after the first segment. -/
theorem QuietPrelude.prepend (G : Segment X J K) {S : Segment Y K E} {start finish : ℕ}
    (h : S.QuietPrelude start finish) :
    (G.extend S.suffix).QuietPrelude (G.changes.length + start) (G.changes.length + finish) := by
  obtain ⟨le, bound, quiet⟩ := h
  refine ⟨by omega, ?_, ?_⟩
  · rw [Segment.extend_changes, List.length_append, List.length_map]
    change G.changes.length + finish ≤ G.changes.length + S.changes.length
    omega
  · intro c hc
    have e : ((G.extend S.suffix).changes.drop (G.changes.length + start)).take
        (G.changes.length + finish - (G.changes.length + start)) =
        ((S.changes.drop start).take (finish - start)).map (Change.cast G.sameFlag.symm G.sameFree.symm) := by
      rw [Segment.extend_changes, List.drop_length_add_append',
        show G.changes.length + finish - (G.changes.length + start) = finish - start by omega]
      simp [List.map_drop, List.map_take, Segment.suffix]
    rw [e] at hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact Change.cast_quiet _ _ (quiet c' hc')

end Segment

set_option backward.isDefEq.respectTransparency false in
/-- The suffix's pending-floor test at any of its boundaries is the composite
test at the same boundary read after the first segment. -/
theorem PendingFloor.prepend_at {X Y J K E : Endpoint source} (G : Segment X J K) (S : Segment Y K E)
    {w : StageWidth J} {v : StageWidth K} {t : ℕ} (h : PendingFloor S v t)
    (width : EqOn (v.current K) (w.current J ∘ G.atStart) K.field.core.realDomain) :
    PendingFloor (G.extend S.suffix) w (G.changes.length + t) := by
  let Q := G.extend S.suffix
  have tail : Q.changes.drop (G.changes.length + t) =
      (S.changes.drop t).map (Change.cast G.sameFlag.symm G.sameFree.symm) := by
    rw [Segment.extend_changes, List.drop_length_add_append']
    simp [List.map_drop, Segment.suffix]
  rcases h with empty | ⟨j,d,l,c,u,floor,after,same₀,get,prior,widthHere,same,read,base,dim,ratio⟩
  · left
    rw [tail]
    exact Change.filterMap_cast_empty G.sameFlag.symm G.sameFree.symm empty
  · obtain ⟨floor',cast,eq⟩ := Change.cast_thickness G.sameFlag.symm G.sameFree.symm c u floor
    have entry : Q.changes[G.changes.length+j]?=some (.thickness c u floor') := by
      rw [G.extend_getElem?_tail S.suffix j]
      change (S.changes[j]?).map (Change.cast G.sameFlag.symm G.sameFree.symm) = _
      rw [get,Option.map_some,cast]
    have stage : Q.stage (G.changes.length+j)=S.stage j := G.extend_stage_tail S.suffix j
    have wf := ThicknessFloor.width_heq G.sameFlag.symm G.sameFree.symm eq
    have power : floor'.power=floor.power := by
      have H {m k m' k' : ℕ} (hm : m=m') (hk : k=k')
          (f : ThicknessFloor d l m k) (f' : ThicknessFloor d l m' k') (eq : HEq f f') : f.power=f'.power := by
        subst m' k'
        obtain rfl := eq_of_heq eq
        rfl
      exact (H G.sameFlag.symm G.sameFree.symm floor floor' eq).symm
    have readAt : EqOn (widthHere.current (S.stage j))
        (w.current J ∘ J.inputAt (S.stage j) (G.earlier.trans prior)) (S.stage j).field.core.realDomain := by
      intro x hx
      have old := read hx
      have base := width (prior.inside x hx)
      rw [Function.comp_apply,Endpoint.inputAt_trans G.earlier prior,Function.comp_apply]
      exact old.trans base
    have atStage (U : Endpoint source) (hu : U=S.stage j) :
        ∃ (h : J.Earlier U) (v' : StageWidth U), HEq v' floor'.width ∧
          EqOn (v'.current U) (w.current J ∘ J.inputAt U h) U.field.core.realDomain ∧
          u=0 ∧ ∃ dim' : U.n=l+1,
            Tendsto (fun a => U.anchors.point a (Fin.castAdd U.k (Fin.cast dim'.symm (Fin.last l))) /
              v'.current U (U.anchors.point a)^floor'.power) atTop (𝓝 0) := by
      subst U
      exact ⟨G.earlier.trans prior,widthHere,same.trans wf,readAt,base,dim,by rwa [power]⟩
    right
    refine ⟨G.changes.length+j,d,l,c,u,floor',by omega,?_,entry,atStage _ stage⟩
    rw [G.structuralIndex_extend_tail S.suffix j,G.structuralIndex_extend_tail S.suffix t]
    change G.shape.length+S.structuralIndex j=G.shape.length+S.structuralIndex t
    rw [same₀]

private theorem heq_exponent {a b : ℕ} (h : a = b) (f : Space a) (g : Space b)
    (e : ∀ i, f i = g (Fin.cast h i)) : HEq f g := by
  subst h
  exact heq_of_eq (funext fun i => by simpa using e i)

/-- A member of the smaller family which keeps its active block keeps, after a
prefix which replays the continuation, the active block of the composed
family. -/
theorem KeepsActive.prepend {X D₀ J I' V J₁ K E : Endpoint source} (R : Segment X J I') (B : Segment D₀ I' V)
    {planD : List (PendingStep I'.m I'.k)} {out : Retention I' K} {sD : ℕ → ℕ} {u : StageWidth K}
    {C' : Segment D₀ K E} {st : ℕ} (hD : KeepsActive B planD out sD u C' st)
    (Pre : Segment X J₁ K) {p : Retention J J₁} {s : ℕ → ℕ} {w : StageWidth J₁}
    (clock : Pre.clock = R.clock ∘ s)
    (node : ∀ i, Pre.retention.node i = p.node (R.retention.node i))
    (free : ∀ i, Pre.retention.free i = p.free (R.retention.free i))
    (ordinary : ∀ i, Pre.retention.ordinary i = p.ordinary (R.retention.ordinary i))
    (slots : ∀ i, Pre.retention.slot i = p.slot (R.retention.slot i))
    (same : out.sameInsertion p)
    (names : ∀ j : Fin (J.d+1), (out.slot (Fin.castLE (Nat.succ_le_succ R.earlier.d_le) j)).val = (p.slot j).val)
    (expo : ∃ hm : K.m = J₁.m, ∀ i, u.exponent i = w.exponent (Fin.cast hm i))
    (width : EqOn (u.current K) (w.current J₁ ∘ Pre.atStart) K.field.core.realDomain) :
    KeepsActive (R.extend B.suffix) (planD.map (cast (congrArg₂ PendingStep R.sameFlag.symm R.sameFree.symm)))
      p s w (Pre.extend C'.suffix) (Pre.changes.length + st) := by
  obtain ⟨_, _, _, _, _, reached⟩ := hD
  refine ⟨clock, node, free, ordinary, slots, ?_⟩
  apply Reached.elim reached
  rintro K' ⟨hK, hE, g, sub, start, gn, gf, gnames, stage, finish, quiet, permits, pending⟩
  refine K'.reached _ ⟨Pre.earlier.trans hK, hE, g, sub, start, gn.trans same.1.symm, gf.trans same.2.1.symm,
    fun j => ?_, ?_, Pre.changes.length + finish, quiet.prepend Pre, ?_, pending.prepend_at Pre C' width⟩
  · let j' : Fin (I'.d+1) := Fin.castLE (Nat.succ_le_succ R.earlier.d_le) j
    have e := gnames j'
    rw [← names j, ← e]
    rfl
  · rw [stage]
    exact (Pre.extend_stage_tail C'.suffix st).symm
  · have tail : (Pre.extend C'.suffix).changes.drop (Pre.changes.length + finish) =
        (C'.changes.drop finish).map (Change.cast Pre.sameFlag.symm Pre.sameFree.symm) := by
      rw [Segment.extend_changes, List.drop_length_add_append']
      simp [List.map_drop, Segment.suffix]
    rw [tail, Change.filterMap_shape_cast]
    obtain ⟨hm, he⟩ := expo
    exact PendingStep.permits_list_cast R.sameFlag.symm R.sameFree.symm Pre.sameFlag.symm Pre.sameFree.symm
      same.1.symm same.2.1.symm (heq_exponent hm u.exponent w.exponent he) permits

#print axioms Change.filterMap_shape_cast
#print axioms Change.cast_quiet
#print axioms Segment.QuietPrelude.prepend
#print axioms PendingFloor.prepend_at
#print axioms KeepsActive.prepend

/-- The field bound of a member of the smaller family in its call width is the
field bound of the composed member in the realization's width. -/
theorem Segment.output_bound_prepend {X D₀ J₁ K E : Endpoint source} (Pre : Segment X J₁ K) (C' : Segment D₀ K E)
    {w : StageWidth J₁} {u : StageWidth K}
    (width : EqOn (u.current K) (w.current J₁ ∘ Pre.atStart) K.field.core.realDomain) {M : ℕ} {iE : Fin (E.d+1)}
    (hD : ∀ x ∈ E.field.core.realDomain, let r := u.current K (C'.atStart x)
      0 < r ∧ |(E.slots iE).value x| ≤ r ^ M) :
    ∀ x ∈ E.field.core.realDomain, let r := w.current J₁ ((Pre.extend C'.suffix).atStart x)
      0 < r ∧ |(E.slots iE).value x| ≤ r ^ M := by
  intro x hx
  have h := hD x hx
  have read : w.current J₁ ((Pre.extend C'.suffix).atStart x) = u.current K (C'.atStart x) := by
    rw [Segment.extend_atStart, Function.comp_apply]
    exact (width (C'.earlier.inside x hx)).symm
  simp only at h ⊢
  rw [read]
  exact h

#print axioms Segment.output_bound_prepend

end Hilbert16.CleanRoom
