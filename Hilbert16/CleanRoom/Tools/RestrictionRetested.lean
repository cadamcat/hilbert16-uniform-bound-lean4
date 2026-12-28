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
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Tools.RestrictionPlain
import Hilbert16.CleanRoom.Tools.RestrictionThrough
import Hilbert16.Retest.PrefixSupport
/-! # The admission tests after a retested restriction prefix -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Change

theorem preserves_cast {M K M' K' : ℕ} (hm : M = M') (hk : K = K')
    (cs : List (Change M K)) (i j : InputPlace) :
    Change.preserves (cs.map (Change.cast hm hk)) i j ↔ Change.preserves cs i j := by
  subst M'
  subst K'
  have eq : Change.cast (rfl : M = M) (rfl : K = K) = id := funext fun _ => rfl
  rw [eq, List.map_id]

theorem preserves_append {M K : ℕ} (cs ds : List (Change M K)) {i j l : InputPlace}
    (first : Change.preserves cs i j) (second : Change.preserves ds j l) :
    Change.preserves (cs ++ ds) i l := by
  unfold Change.preserves at *
  rw [List.filterMap_append, follows_append]
  exact ⟨j, first, second⟩

/-- After the first structural operation, a promotion needs the same
local tests and a trace of its residual from the added inputs. -/
def tailTest {M K : ℕ} (U : Endpoint source)
    (trace : Fin (U.n + U.k) → Prop) : Change M K → Prop
  | .promotion (n := l) count _ p v =>
      Correction U v ∧ ∃ (w : StageWidth U) (ξ z : Fin (U.n + U.k)),
        HEq w (p.width.corrected (d := count) v) ∧
        HEq ξ p.directSlot ∧ HEq z (Fin.castAdd K (Fin.last l)) ∧
        w.Regular U ∧ trace ξ
  | c => c.localTest U

theorem tailTest_cast {M K M' K' : ℕ} (U : Endpoint source)
    (trace : Fin (U.n + U.k) → Prop) (hm : M = M') (hk : K = K')
    (c : Change M K) :
    (c.cast hm hk).tailTest U trace ↔ c.tailTest U trace := by
  subst M'
  subst K'
  rfl

theorem tailTest_mono {M K : ℕ} (U : Endpoint source)
    {trace trace' : Fin (U.n + U.k) → Prop} (c : Change M K)
    (h : c.tailTest U trace) (lift : ∀ i, trace i → trace' i) :
    c.tailTest U trace' := by
  cases c with
  | promotion _ _ _ _ =>
    obtain ⟨corr,w,ξ,z,hw,hξ,hz,reg,hit⟩ := h
    exact ⟨corr,w,ξ,z,hw,hξ,hz,reg,lift _ hit⟩
  | _ => exact h

theorem tailTest_transfer {M K : ℕ} {U W : Endpoint source}
    (eq : U = W) (c : Change M K)
    {trace : Fin (U.n + U.k) → Prop} {trace' : Fin (W.n + W.k) → Prop}
    (test : c.tailTest U trace)
    (lift : ∀ i, trace i → trace' (eq ▸ i)) : c.tailTest W trace' := by
  subst W
  exact tailTest_mono _ c test lift

end Change

theorem InputPlace.ofIndex_transfer {U W : Endpoint source} (eq : U = W)
    (i : Fin (U.n + U.k)) :
    InputPlace.ofIndex (eq ▸ i : Fin (W.n + W.k)) = InputPlace.ofIndex i := by
  subst W
  rfl

namespace Segment

variable {X I Y J E : Endpoint source}

def traces (C : Segment X I E) (j : ℕ) (ξ : Fin ((C.stage j).n + (C.stage j).k)) : Prop :=
  ∃ l ∉ range C.retention.position,
    Change.preserves (C.changes.take j) (InputPlace.ofIndex l) (InputPlace.ofIndex ξ)

theorem tailTest_of_valid (C : Segment X I E) (j : ℕ) (c : Change I.m I.k)
    (h : C.validChange j c) : c.tailTest (C.stage j) (C.traces j) := by
  cases c with
  | promotion _ _ _ _ =>
    obtain ⟨corr,w,ξ,z,hw,hξ,hz,reg,_,hit⟩ := h
    exact ⟨corr,w,ξ,z,hw,hξ,hz,reg,hit⟩
  | _ => exact h

theorem valid_of_tailTest (C : Segment X I E) (j : ℕ) (c : Change I.m I.k)
    (after : C.structuralIndex j ≠ 0)
    (h : c.tailTest (C.stage j) (C.traces j)) : C.validChange j c := by
  cases c with
  | promotion _ _ _ _ =>
    obtain ⟨corr,w,ξ,z,hw,hξ,hz,reg,hit⟩ := h
    exact ⟨corr,w,ξ,z,hw,hξ,hz,reg,fun eq => (after eq).elim,hit⟩
  | _ => exact h

/-- Read just the chronological suffix of a calculation that starts
on a retested chart. Its original retention remains available separately. -/
def suffix (S : Segment Y J E) : Segment J J E where
  retention := Retention.identity J
  clock := id
  initial := Or.inl ⟨rfl, HEq.rfl, rfl⟩
  earlier := S.earlier
  sameFlag := S.sameFlag
  sameFree := S.sameFree
  changes := S.changes
  expands := S.expands

/-- Every residual of the lower initial chart that is used by a promotion
has a retained added position at the start of the preceding segment. -/
theorem extend_valid_retested (V : Segment X I J) (S : Segment Y J E)
    (active : 0 < V.shape.length)
    (first : ∀ j c, V.changes[j]? = some c → V.validChange j c)
    (second : ∀ j c, S.changes[j]? = some c → S.validChange j c)
    (added : ∀ j ∉ range S.retention.position, ∃ l ∉ range V.retention.position,
      Change.preserves V.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j)) :
    ∀ j c, (V.extend S.suffix).changes[j]? = some c →
      (V.extend S.suffix).validChange j c := by
  intro j c hc
  by_cases lt : j < V.changes.length
  · exact V.extend_valid_prefix S.suffix first j lt c hc
  obtain ⟨i, rfl⟩ : ∃ i, j = V.changes.length + i := ⟨j - V.changes.length, by omega⟩
  rw [V.extend_getElem?_tail S.suffix i] at hc
  obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hc
  apply valid_of_tailTest
  · unfold structuralIndex
    rw [extend_changes, List.take_length_add_append, List.filterMap_append, List.length_append]
    exact Nat.ne_of_gt (Nat.add_pos_left active _)
  · have st : (V.extend S.suffix).stage (V.changes.length + i) = S.stage i :=
      V.extend_stage_tail S.suffix i
    have test := S.tailTest_of_valid i c' (second i c' hc')
    rw [Change.tailTest_cast]
    apply Change.tailTest_transfer st.symm c' test
    intro ξ hξ
    obtain ⟨j, hj, path⟩ := hξ
    obtain ⟨l, hl, before⟩ := added j hj
    refine ⟨l, hl, ?_⟩
    rw [InputPlace.ofIndex_transfer, extend_changes, List.take_length_add_append, ← List.map_take]
    exact Change.preserves_append _ _ before ((Change.preserves_cast _ _ _ _ _).mpr path)

/-- The two input maps of the restriction and the lower elimination
agree on the actual final room. The old scales and independent free
positions are retained by the same embeddings. -/
theorem hits_prepend_retested
    (B : Segment X X Y) (V : Segment X I J) (S : Segment Y J E)
    (hb : B.Hits) (hs : S.Hits)
    (map : ∀ x ∈ E.field.core.realDomain,
      V.input (S.atStart x) = B.input (S.input x))
    (clock : (V.extend S.suffix).index = B.index ∘ S.index)
    (nodes : ∀ i, (V.extend S.suffix).oldNode i = S.oldNode (B.oldNode i))
    (free : ∀ i, (V.extend S.suffix).oldFree i = S.oldFree (B.oldFree i))
    (slots : ∀ i, (V.retention.slot i).val = (S.retention.slot (B.outputSlot i hb.slots)).val) :
    (V.extend S.suffix).Hits := by
  let C := V.extend S.suffix
  have cmp (x : Space (E.n + E.k)) (hx : x ∈ E.field.core.realDomain) :
      C.input x = B.input (S.input x) := by
    rw [Segment.extend_input]
    exact map x hx
  refine ⟨hb.slots.trans hs.slots, C.input_analytic, ?_, ?_, ?_, ?_, C.index_strict, ?_⟩
  · intro x hx
    rw [cmp x hx]
    exact hb.inside (hs.inside hx)
  · intro x hx i
    rw [cmp x hx, nodes, hs.current x hx, hb.current _ (hs.inside hx)]
  · intro x hx i
    rw [cmp x hx, free, hb.explicit _ (hs.inside hx), hs.explicit x hx]
  · intro i x hx
    rw [cmp x hx]
    have slot : C.outputSlot i (hb.slots.trans hs.slots) =
      S.outputSlot (B.outputSlot i hb.slots) hs.slots := Fin.ext (slots i)
    rw [slot, hs.values _ x hx, hb.values _ _ (hs.inside hx)]
  · intro a
    rw [cmp _ (E.anchors.admissible a), hs.exact_hit, hb.exact_hit, clock]
    rfl

/-- Concatenate the restriction prefix replayed on the enlarged
flag with the lower exact elimination. -/
theorem exact_prepend_retested
    (B : Segment X X Y) (V : Segment X I J) (S : Segment Y J E)
    (hb : B.Hits) (hs : S.Hits) (plain : B.Plain)
    (active : 0 < V.shape.length)
    (first : ∀ j c, V.changes[j]? = some c → V.validChange j c)
    (second : ∀ j c, S.changes[j]? = some c → S.validChange j c)
    (added : ∀ j ∉ range S.retention.position, ∃ l ∉ range V.retention.position,
      Change.preserves V.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j))
    (map : ∀ x ∈ E.field.core.realDomain,
      V.input (S.atStart x) = B.input (S.input x))
    (clock : (V.extend S.suffix).index = B.index ∘ S.index)
    (nodes : ∀ i, (V.extend S.suffix).oldNode i = S.oldNode (B.oldNode i))
    (free : ∀ i, (V.extend S.suffix).oldFree i = S.oldFree (B.oldFree i))
    (slots : ∀ i, (V.retention.slot i).val = (S.retention.slot (B.outputSlot i hb.slots)).val)
    (literal : V.retention.LiteralStart V.clock)
    (dim : Y.n ≤ X.n) (dim' : E.n ≤ Y.n) (i : Fin (X.d + 1))
    (zero : (E.slots (S.outputSlot (B.outputSlot i hb.slots) hs.slots)).core.tree.array.IsZero)
    (through : Y.history.Through → E.history.Through) : ExactOutput X i := by
  apply I.reached
  apply E.reached
  let hits := hits_prepend_retested B V S hb hs map clock nodes free slots
  refine ⟨V.extend S.suffix, hits, V.extend_valid_retested S active first second added,
    dim'.trans dim, ?_, ?_, literal⟩
  · have eq : (V.extend S.suffix).outputSlot i hits.slots =
      S.outputSlot (B.outputSlot i hb.slots) hs.slots := Fin.ext (slots i)
    rwa [eq]
  · intro originHit
    apply through
    apply B.earlier.through_of_hit ?_ originHit
    intro a
    have eq := hb.exact_hit a
    rwa [plain.input, plain.index] at eq

end Segment

#print axioms Segment.extend_valid_retested
#print axioms Segment.exact_prepend_retested

end Hilbert16.CleanRoom
