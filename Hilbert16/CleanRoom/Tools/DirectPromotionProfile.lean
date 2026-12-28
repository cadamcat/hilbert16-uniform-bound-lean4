import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BackgroundClosure
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SingleChange
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ControlledFromBoundaries
import Hilbert16.CleanRoom.Tools.DirectPromotionAdmission
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.SingleRecordLayout
import Hilbert16.CleanRoom.Tools.StructuralArity
import Hilbert16.Retest.PrefixSupport
/-! # The complete prefix profile of a direct promotion

All added inputs are exogenous up to the final promotion; that
change consumes the unique residual as a record. The original
square's power room and inverse estimate pay the forward bounds
on every completed boundary.
Source: `05-elimination.tex:84–118,403–435,495–526,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X J K E : Endpoint source}

private theorem index_place_cast {n k n' k' : ℕ} (hn : n = n') (hk : k = k') (i : Fin (n+k)) :
    InputPlace.ofIndex (Fin.cast (congrArg₂ (·+·) hn hk) i) = InputPlace.ofIndex i := by
  subst n'
  subst k'
  rfl

private theorem cast_promotion_tests {m k m' k' l : ℕ} (hm : m = m') (hk : k = k')
    (d : ℕ) (c : Space l) (q : Promotion l m k) :
    (Change.cast hm hk (.promotion d c q none)).shape.isSome = true ∧
      (∀ j, Change.cast hm hk (.promotion d c q none) ≠ .restrict j) ∧
      (match Change.cast hm hk (.promotion d c q none) with | .promotion .. => true | _ => false) = true := by
  subst m'
  subst k'
  refine ⟨rfl,?_,rfl⟩
  intro j h
  cases h

private theorem cast_promotion_eq {m k m' k' l : ℕ} (hm : m = m') (hk : k = k')
    (d : ℕ) (c : Space l) (q : Promotion l m k) :
    ∃ q' : Promotion l m' k', Change.cast hm hk (.promotion d c q none) = .promotion d c q' none := by
  subst m'
  subst k'
  exact ⟨q,rfl⟩

namespace Layout

variable (C : Segment X J K) (S : Segment K K E)

/-- The nonempty structural prefix has unchanged ordinary arity. Its
boundary layouts keep all added independent coordinates. -/
theorem passive_prefix {U : Endpoint source} (B : Segment X J U) (j : ℕ)
    (retain : B.retention = C.retention) (changes : B.changes = C.changes.take j)
    (arity : J.n = U.n) (pass : C.retention.Passive)
    (structural : ∀ c ∈ C.changes, c.Structural)
    (keep : ∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) :
    ∃ L : Layout B B.retention.addedCount 0,
      List.ofFn L.records = [] ∧ List.ofFn L.exogenous = List.ofFn B.retention.extra := by
  have keeps (a : Fin (J.n+J.k)) (outside : a ∉ range B.retention.position) :
      Change.preserves B.changes (InputPlace.ofIndex a) (InputPlace.ofIndex a) := by
    rw [retain] at outside
    induction a using Fin.addCases with
    | left a =>
      have small := (pass.ordinary_not_range a).mp ((Retention.position_ordinary_not_range a).mp outside)
      rw [InputPlace.ofIndex_left,changes]
      apply Change.preserves_of_each
      intro sh hs
      obtain ⟨c,mem,eq⟩ := List.mem_filterMap.mp hs
      exact keep _ small _ (List.mem_filterMap.mpr ⟨c,List.mem_of_mem_take mem,eq⟩)
    | right a =>
      rw [InputPlace.ofIndex_right,changes]
      exact Change.structural_preserves_free _ (fun c mem => structural c (List.mem_of_mem_take mem)) a.val
  have trace (a : Fin B.retention.addedCount) :
      Change.preserves B.changes (InputPlace.ofIndex (B.retention.extra a))
        (InputPlace.ofIndex (Fin.cast (by rw [arity,B.sameFree]) (B.retention.extra a))) := by
    rw [index_place_cast arity B.sameFree]
    exact keeps _ ((B.retention.mem_extra _).mp ⟨a,rfl⟩)
  exact ⟨Layout.all_exogenous B arity trace,rfl,rfl⟩

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- After the fixed promotion the one-record layout is controlled
through every prefix, as soon as the terminal inverse estimate and
charged monomials have been paid. -/
theorem direct_promotion_profile (L : Layout (C.extend S) 0 1)
    (calculus : Packages.FormulaPacketClosure source) (hits : (C.extend S).Hits) (dim : J.n = K.n) (pass : C.retention.Passive)
    (structural : ∀ c ∈ C.changes, c.Structural) (active : 0 < C.shape.length)
    (keep : ∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a))
    (l : ℕ) (d : ℕ) (c : Space l) (q : Promotion l K.m K.k)
    (steps : S.changes = [.promotion d c q none])
    (ρ : ℕ → ℝ) (pw loss : ℕ)
    (lim : Tendsto ((C.extend S).hitScale ρ) atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < (C.extend S).hitScale ρ i ∧ (C.extend S).hitScale ρ i ≤ 1)
    (charges : (C.extend S).chargesAtHits ρ)
    (room : RoomIn E.anchors.point ((C.extend S).hitScale ρ) pw
      (frozenSlice (C.extend S).oldFree E.anchors.point) E.field.core.realDomain)
    (jacobian : L.JacobianBound id L.anchor ((C.extend S).hitScale ρ) loss)
    (valid : ∀ j v, (C.extend S).changes[j]? = some v → (C.extend S).validChange j v) :
    L.Regular ∧ ∀ order : ℕ, ∃ D : PrefixData J, L.Controlled D ρ order none := by
  let Q := C.extend S
  let u := Change.cast C.sameFlag.symm C.sameFree.symm (.promotion d c q none)
  have tests := cast_promotion_tests C.sameFlag.symm C.sameFree.symm d c q
  have list : Q.changes = C.changes ++ [u] := by rw [Segment.extend_changes,steps,List.map_singleton]
  have full : Q.noRestriction := by
    intro j h
    rw [list] at h
    rcases List.mem_append.mp h with old | new
    · exact C.noRestriction_of_ordinaryCount dim j old
    · exact tests.2.1 j (List.mem_singleton.mp new).symm
  obtain ⟨q',castEq⟩ := cast_promotion_eq C.sameFlag.symm C.sameFree.symm d c q
  have hu : u = .promotion d c q' none := castEq
  have empty (f : Change J.m J.k → Bool) (h : ∀ v, v.Structural → f v ≠ true) :
      C.changes.filter f = [] := List.filter_eq_nil_iff.mpr (fun v mem => h v (structural v mem))
  have inverse : ∀ᶠ a in atTop, (fderiv ℝ (L.square a) (L.anchor a)).IsInvertible := by
    obtain ⟨_,_,ev⟩ := jacobian
    exact ev.mono fun _ h => h.1
  have regular : L.Regular := by
    refine ⟨hits,full,valid,?_,inverse⟩
    change 1 = (Q.changes.filter _).length
    rw [list,List.filter_append,empty _ (by intro v hv; cases v <;> simp_all [Change.Structural]),hu]
    rfl
  obtain ⟨before,length,atj,idx,stage,last,_,_⟩ := Segment.next_change (S := S) C steps
  have arity : Q.shape.length = C.shape.length+1 := by
    have h := Q.structuralIndex_succ atj (by exact tests.1)
    rw [← length,Q.structuralIndex_last,idx] at h
    exact h
  let records j := if j = Q.shape.length then List.ofFn L.records else []
  let extra j := if j = Q.shape.length then [] else List.ofFn Q.retention.extra
  have nonempty : 0 < Q.shape.length := by omega
  refine ⟨regular,fun order => L.controlled_of_boundary_layouts calculus hits (fun X => X.near_background_jets)
    ρ order pw loss lim unit full nonempty charges room jacobian records extra ?_ ?_ ?_⟩
  · change records 0 = [] ∧ extra 0 = List.ofFn Q.retention.extra
    simp [records,extra,nonempty.ne]
  · change records Q.shape.length = List.ofFn L.records ∧ extra Q.shape.length = List.ofFn L.exogenous
    simp [records,extra]
  · intro j hj positive
    have le : j ≤ C.changes.length := by omega
    have take : Q.changes.take j = C.changes.take j := by rw [list,List.take_append_of_le_length le]
    have eqStage : Q.stage j = C.stage j := C.extend_stage S le
    have eqIndex : Q.structuralIndex j = C.structuralIndex j := by simp only [Segment.structuralIndex,take]
    have bound : C.structuralIndex j ≤ C.shape.length :=
      ((List.take_sublist j C.changes).filterMap Change.shape).length_le
    have notLast : Q.structuralIndex j ≠ Q.shape.length := by omega
    have dim' : J.n = (Q.stage j).n := by rw [eqStage,C.boundary_ordinaryCount dim j]
    obtain ⟨N,rec,ex⟩ := passive_prefix C (Q.atBoundary j) j rfl take dim' pass structural keep
    refine ⟨C.retention.addedCount,0,N,?_,?_⟩
    · change List.ofFn N.records = records (Q.structuralIndex j)
      rw [rec]
      simp [records,notLast]
    · change List.ofFn N.exogenous = extra (Q.structuralIndex j)
      rw [ex]
      change List.ofFn Q.retention.extra = extra (Q.structuralIndex j)
      simp [extra,notLast]

#print axioms passive_prefix
#print axioms direct_promotion_profile

end Layout
end Hilbert16.CleanRoom
