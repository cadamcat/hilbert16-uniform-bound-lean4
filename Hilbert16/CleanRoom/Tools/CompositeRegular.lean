import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InsertionIndex
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.StructuralArity
import Hilbert16.Retest.PrefixSupport
/-! # The regular composite layout

The active regular prefix introduces no promotion. The suffix
consumes exactly its recorded residuals. The actual composite
Jacobian and validity tests therefore give the regular layout
with the same record count. Source: `05-elimination.tex:84–98,636–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y J K E : Endpoint source} {C : Segment X J K} {S : Segment Y K E}
  {M : Layout S e r} {L : Layout (C.extend S.suffix) e r} {ρ : ℕ → ℝ} {p : Powers} {accuracy : Option ℕ}

/-- The measured composite layout is regular, with precisely the
promotion count of the actual regular suffix. -/
theorem regular_composite (regular : M.Regular) (structural : ∀ c ∈ C.changes, c.Structural)
    (dim : J.n=K.n) (hits : (C.extend S.suffix).Hits)
    (valid : ∀ j c, (C.extend S.suffix).changes[j]?=some c → (C.extend S.suffix).validChange j c)
    (bounds : L.Bounds ρ order p accuracy) : L.Regular := by
  let Q := C.extend S.suffix
  have noRest : Q.noRestriction := by
    intro j mem
    rw [C.extend_changes,List.mem_append] at mem
    rcases mem with prev | later
    · exact C.noRestriction_of_ordinaryCount dim j prev
    · obtain ⟨c,hc,eq⟩ := List.mem_map.mp later
      have H {m k m' k' : ℕ} (hm : m=m') (hk : k=k') (c : Change m k)
          (eq : Change.cast hm hk c = .restrict j) : c = .restrict j := by
        subst m' k'
        exact eq
      exact regular.2.1 j ((H C.sameFlag.symm C.sameFree.symm c eq) ▸ hc)
  have empty : C.promotionCount=0 := by
    unfold Segment.promotionCount
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    have ok := structural c hc
    cases c <;> simp_all [Change.Structural]
  have castCount {m k m' k' : ℕ} (hm : m=m') (hk : k=k') (cs : List (Change m k)) :
      (((cs.map (Change.cast hm hk)).filterMap Change.shape).map Shape.promotes).sum =
        ((cs.filterMap Change.shape).map Shape.promotes).sum := by
    subst m' k'
    rw [show Change.cast (rfl : m=m) (rfl : k=k) = id from funext fun _ => rfl,List.map_id]
  have count : r = Q.promotionCount := by
    rw [← Q.promotion_sum,Segment.shape,C.extend_changes,List.filterMap_append,List.map_append,List.sum_append,castCount]
    change r = (C.shape.map Shape.promotes).sum+(S.shape.map Shape.promotes).sum
    rw [C.promotion_sum,S.promotion_sum,empty,Nat.zero_add]
    exact regular.count
  refine ⟨hits,noRest,valid,?_,?_⟩
  · rw [count,Segment.promotionCount]
    apply congrArg List.length
    apply congrArg (fun test => Q.changes.filter test)
    funext c
    cases c <;> rfl
  · obtain ⟨_,_,_,_,_,_,_,_,ev⟩ := bounds
    exact ev.mono fun _ h => h.2.2.2.1

#print axioms regular_composite

end Hilbert16.CleanRoom.Layout
