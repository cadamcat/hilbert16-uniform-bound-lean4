import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedHistoryAllMaps
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
/-! # Actual grouped and ungrouped stations of the literal replay -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X X' I I' E E' : Endpoint source} (B : Segment X I E) (C : Segment X' I' E')

/-- Exact field copies at every corresponding active instruction
station, with all actual interval maps between these stations. -/
structure ReplayGeometry (B : Segment X I E) (C : Segment X' I' E') : Prop where
  fields : ∀ a ≤ (E.instructions.drop I.path.length).length,
    ∃ (y : ℕ → Space ((E.atStep (I.path.length+a)).n+(E.atStep (I.path.length+a)).k)) (s : ℕ → ℕ),
      (E.atStep (I.path.length+a)).FieldsAt (E'.atStep (I'.path.length+a)) y s
  maps : ∀ a b, a ≤ b → b ≤ (E.instructions.drop I.path.length).length →
    ∃ (old : (E.atStep (I.path.length+a)).Earlier (E.atStep (I.path.length+b)))
      (new : (E'.atStep (I'.path.length+a)).Earlier (E'.atStep (I'.path.length+b))),
      HEq ((E'.atStep (I'.path.length+a)).inputAt _ new) ((E.atStep (I.path.length+a)).inputAt _ old)

variable {B C}

theorem ReplayGeometry.lengths {x : ℕ → Space (I.n+I.k)} {s : ℕ → ℕ}
    (ref : I.FieldsAt I' x s) (changes : HEq C.changes B.changes) :
    let n := (E.instructions.drop I.path.length).length
    E.path.length = I.path.length+n ∧ E'.path.length = I'.path.length+n := by
  obtain ⟨W,H,rfl,_,_,_⟩ := ref
  have one := congrArg List.length B.expands
  have two := congrArg List.length C.expands
  simp only [Endpoint.instructions,List.length_map,List.length_append] at one two
  have suff : E.instructions.drop I.path.length = B.changes.flatMap Change.instructions := by
    rw [show I.path.length = I.instructions.length from (List.length_map _).symm,← B.expands,List.drop_left]
  rw [suff]
  rw [eq_of_heq changes] at two
  exact ⟨one.symm,two.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- Each paired active station has both the exact initial-to-station
and station-to-final maps of the original calculation. -/
theorem ReplayGeometry.at_offset (geo : B.ReplayGeometry C)
    {x : ℕ → Space (I.n+I.k)} {s : ℕ → ℕ} (ref : I.FieldsAt I' x s)
    (changes : HEq C.changes B.changes) (a : ℕ) (ha : a ≤ (E.instructions.drop I.path.length).length) :
    let U := E.atStep (I.path.length+a)
    let U' := E'.atStep (I'.path.length+a)
    ∃ (y : ℕ → Space (U.n+U.k)) (u : ℕ → ℕ), U.FieldsAt U' y u ∧
      ∃ (old : I.Earlier U) (new : I'.Earlier U') (tail : U.Earlier E) (tail' : U'.Earlier E'),
        HEq (I'.inputAt U' new) (I.inputAt U old) ∧ HEq (U'.inputAt E' tail') (U.inputAt E tail) := by
  dsimp only
  obtain ⟨len,len'⟩ := ReplayGeometry.lengths ref changes
  obtain ⟨y,u,receipt⟩ := geo.fields a ha
  obtain ⟨p,p',prefixMap⟩ := geo.maps 0 a (Nat.zero_le _) ha
  obtain ⟨h,h',suffixMap⟩ := geo.maps a _ ha le_rfl
  have start : E.atStep (I.path.length+0) = I := B.earlier.atStep_length
  have start' : E'.atStep (I'.path.length+0) = I' := C.earlier.atStep_length
  have finish : E.atStep (I.path.length+(E.instructions.drop I.path.length).length) = E := by
    rw [← len,E.atStep_length]
  have finish' : E'.atStep (I'.path.length+(E.instructions.drop I.path.length).length) = E' := by
    rw [← len',E'.atStep_length]
  have prefix_transfer {J J' U U' : Endpoint source} (eq : J=I) (eq' : J'=I')
      (p : J.Earlier U) (p' : J'.Earlier U') (map : HEq (J'.inputAt U' p') (J.inputAt U p)) :
      ∃ (g : I.Earlier U) (g' : I'.Earlier U'), HEq (I'.inputAt U' g') (I.inputAt U g) := by
    subst J J'
    exact ⟨p,p',map⟩
  have tail_transfer {V V' U U' : Endpoint source} (eq : V=E) (eq' : V'=E')
      (h : U.Earlier V) (h' : U'.Earlier V') (map : HEq (U'.inputAt V' h') (U.inputAt V h)) :
      ∃ (g : U.Earlier E) (g' : U'.Earlier E'), HEq (U'.inputAt E' g') (U.inputAt E g) := by
    subst V V'
    exact ⟨h,h',map⟩
  obtain ⟨p,p',prefixMap⟩ := prefix_transfer start start' p p' prefixMap
  obtain ⟨h,h',suffixMap⟩ := tail_transfer finish finish' h h' suffixMap
  exact ⟨y,u,receipt,p,p',h,h',prefixMap,suffixMap⟩

/-- The instruction count of a grouped change boundary depends only
on the literal changes, even when the initial histories differ. -/
theorem ReplayGeometry.boundary_offset {x : ℕ → Space (I.n+I.k)} {s : ℕ → ℕ}
    (ref : I.FieldsAt I' x s) (changes : HEq C.changes B.changes) (j : ℕ) :
    let a := ((B.changes.take j).flatMap Change.instructions).length
    B.boundary j = I.path.length+a ∧ C.boundary j = I'.path.length+a ∧
    a ≤ (E.instructions.drop I.path.length).length := by
  obtain ⟨W,H,rfl,_,_,_⟩ := ref
  dsimp only
  have b := B.boundary_le j
  have suff : E.instructions.drop I.path.length = B.changes.flatMap Change.instructions := by
    rw [show I.path.length = I.instructions.length from (List.length_map _).symm,← B.expands,List.drop_left]
  simp only [Segment.boundary,Endpoint.instructions,List.length_map] at b
  have total := congrArg List.length B.expands
  simp only [Endpoint.instructions,List.length_map,List.length_append] at total
  refine ⟨by simp only [Segment.boundary,Endpoint.instructions,List.length_map],?_,?_⟩
  · simp only [Segment.boundary,Endpoint.instructions,List.length_map,eq_of_heq changes]
    rfl
  · rw [suff]
    omega

/-- The same-field station and both exact maps occur at every grouped
change boundary. -/
theorem ReplayGeometry.at_boundary (geo : B.ReplayGeometry C)
    {x : ℕ → Space (I.n+I.k)} {s : ℕ → ℕ} (ref : I.FieldsAt I' x s)
    (changes : HEq C.changes B.changes) (j : ℕ) :
    ∃ (y : ℕ → Space ((B.stage j).n+(B.stage j).k)) (u : ℕ → ℕ),
      (B.stage j).FieldsAt (C.stage j) y u ∧
      ∃ (old : I.Earlier (B.stage j)) (new : I'.Earlier (C.stage j))
        (tail : (B.stage j).Earlier E) (tail' : (C.stage j).Earlier E'),
        HEq (I'.inputAt _ new) (I.inputAt _ old) ∧ HEq ((C.stage j).inputAt E' tail') ((B.stage j).inputAt E tail) := by
  obtain ⟨old,new,bound⟩ := ReplayGeometry.boundary_offset ref changes j
  unfold Segment.stage
  rw [old,new]
  exact geo.at_offset ref changes _ bound

#print axioms ReplayGeometry.at_offset
#print axioms ReplayGeometry.at_boundary

end Hilbert16.CleanRoom.Segment
