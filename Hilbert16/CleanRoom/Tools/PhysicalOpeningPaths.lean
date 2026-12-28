import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreshPositions
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSegment
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PhysicalFrontRetention
import Hilbert16.CleanRoom.WrittenSlot
import Hilbert16.Retest.PrefixSupport
/-! # The transverse and parameter rows of the thickness opening -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace InputPlace

/-- The opening swap sends the old last coordinate to the last
unknown, leaving the fresh parameter just before it. -/
theorem swap_old_last {n : ℕ} (b : Space n) (w u : Space 1) :
    InputPlace.affine (Fin.append (Fin.append b w) u) (Fin.append (Fin.append b u) w)
      (Replacement.swap n) (.ordinary n) (.ordinary (n+1)) := by
  apply affine_row (u := (Fin.last n).castSucc) (v := Fin.last (n+1))
  · change Fin.append (Fin.append b w) u (Fin.castAdd 1 (Fin.last n)) =
      Fin.append (Fin.append b u) w (Fin.natAdd (n+1) (0 : Fin 1))
    rw [Fin.append_left,Fin.append_right,
      show (Fin.last n : Fin (n+1)) = Fin.natAdd n (0 : Fin 1) from rfl,Fin.append_right]
  · intro x
    change Equiv.piCongrLeft (fun _ : Fin (n+2) => ℝ)
      (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc) x (Fin.last n).castSucc = _
    rw [Equiv.piCongrLeft_apply,eq_rec_constant,Equiv.symm_swap,Equiv.swap_apply_right]

/-- The permutation immediately following thickness moves the
fresh last parameter into the first ordinary position. -/
theorem rotate_last {n : ℕ} (b : Space n) (u : Space 1)
    (L : Space (n+1) ≃L[ℝ] Space (n+1)) (row : ∀ x, L x (Fin.last n) = x 0) :
    InputPlace.affine (Fin.append b u) (Fin.cons (u 0) b) L (.ordinary n) (.ordinary 0) := by
  apply affine_row (u := Fin.last n) (v := 0)
  · change Fin.append b u (Fin.natAdd n (0 : Fin 1)) = (Fin.cons (u 0) b : Space (n+1)) 0
    rw [Fin.append_right,Fin.cons_zero]
  · exact row

end InputPlace

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E Y J D : Endpoint source} {C : Segment Y J D} {V : Segment X I E}

set_option maxHeartbeats 3000000 in
/-- From the literal chronological thickness opening and its paired
lower list, read the old transverse coordinate at the equation
station and the parameter at the final station. -/
theorem Segment.thickness_opening_paths {l d : ℕ} {b : Space l} {u : Space 1}
    (floor : ThicknessFloor d l I.m I.k)
    (L : Space (l+1) ≃L[ℝ] Space (l+1)) (row : ∀ x, L x (Fin.last l) = x 0)
    (initial rest : List (Change I.m I.k))
    (changes : V.changes = initial ++ .thickness b u floor :: .affine (Fin.append b u) (Fin.cons (u 0) b) L :: rest)
    (quiet : initial.filterMap Change.shape = [])
    (paired : List.Forall₂ Shape.lifted C.shape (rest.filterMap Change.shape))
    (dim : I.n = l+1) (lower : J.n = l) :
    let t := V.boundary initial.length
    let Q := E.atStep (t+3)
    ∃ (before : I.Earlier Q) (after : Q.Earlier E),
      (∀ x, (InputPlace.ordinary l).read (I.inputAt E V.earlier x) =
        (InputPlace.ordinary (l+1)).read (Q.inputAt E after x)) ∧
      0 < E.n ∧ ∀ x, (InputPlace.ordinary l).read (Q.inputAt E after x) = (InputPlace.ordinary 0).read x := by
  dsimp only
  let t := V.boundary initial.length
  let Q := E.atStep (t+3)
  have get : V.changes[initial.length]? = some (.thickness b u floor) := by
    rw [changes,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have length := V.boundary_succ get
  change V.boundary (initial.length+1) = t+5 at length
  have bound : t+3 ≤ E.path.length := by have := V.boundary_le (initial.length+1); omega
  have before : I.Earlier Q := V.earlier.atStep_after (by unfold t Segment.boundary; omega) bound
  have after : Q.Earlier E := E.atStep_earlier _
  let first := initial.flatMap Change.instructions
  let opening := Replacement.thickness b u floor
  let rotation := Instruction.affine (Fin.append b u) (Fin.cons (u 0) b) L
  let tail := rest.flatMap Change.instructions
  have expansion : E.instructions = I.instructions ++ first ++ opening ++ [rotation] ++ tail := by
    rw [← V.expands,changes]
    simp [first,opening,rotation,tail,Change.instructions,List.append_assoc]
  have time : t = I.instructions.length + first.length := by
    simp [t,Segment.boundary,changes,first]
  let frontList := I.instructions ++ first ++
      [.absorb floor.width.formula,.passive u,.affine (Fin.append (Fin.append b (0 : Space 1)) u)
        (Fin.append (Fin.append b u) 0) (Replacement.swap l)]
  let backList := [.absorb (Replacement.widthEquation d l I.m I.k floor.power),
        .solve (Fin.append b u) (0 : Space 1) (fun _ => Fin.last (d+1)),rotation] ++ tail
  have split : E.instructions = frontList ++ backList := by
    rw [expansion]
    simp [frontList,backList,opening,Replacement.thickness,Replacement.withFresh,List.append_assoc]
  have hlen : frontList.length = t+3 := by simp [frontList,time,Nat.add_assoc]
  have prefixList : Q.instructions = frontList := by
    change (E.atStep (t+3)).instructions = _
    rw [E.atStep_instructions bound,split,← hlen,List.take_left]
  have suffix : E.instructions.drop Q.instructions.length = backList := by
    change E.instructions.drop (E.atStep (t+3)).instructions.length = _
    rw [show (E.atStep (t+3)).instructions.length = (E.atStep (t+3)).path.length from List.length_map _,
      E.atStep_path_length bound,split,← hlen,List.drop_left]
  have startPath : Follows Instruction.keeps first (.ordinary l) (.ordinary l) := by
    apply Change.preserves.instructions
    change Follows Shape.keeps (initial.filterMap Change.shape) _ _
    rw [quiet]
    rfl
  have prePath : Follows Instruction.keeps (Q.instructions.drop I.instructions.length)
      (.ordinary l) (.ordinary (l+1)) := by
    rw [prefixList]
    dsimp only [frontList]
    rw [List.append_assoc,List.drop_append_of_le_length le_rfl,List.drop_length,List.nil_append,follows_append]
    exact ⟨_,startPath,_,rfl,_,rfl,_,InputPlace.swap_old_last b 0 u,rfl⟩
  have shapes : V.shape = .thickness b u floor.width.exponent floor.power ::
      .affine (Fin.append b u) (Fin.cons (u 0) b) L :: rest.filterMap Change.shape := by
    simp [Segment.shape,changes,List.filterMap_append,quiet,Change.shape]
  have fit := V.shape_fits
  rw [shapes] at fit
  obtain ⟨mid,hm,late,hl,remaining⟩ := fit
  simp only [Shape.fits] at hm hl
  have restPath : Follows Instruction.keeps tail (.ordinary 0) (.ordinary 0) :=
    Change.preserves.instructions (Shape.follows_lifted_front paired C.shape_fits remaining (by omega))
  have endPath : Follows Instruction.keeps (E.instructions.drop Q.instructions.length) (.ordinary l) (.ordinary 0) := by
    rw [suffix]
    dsimp only [backList]
    rw [follows_append]
    refine ⟨.ordinary 0,?_,restPath⟩
    exact ⟨.ordinary l,rfl,.ordinary l,⟨by simp [InputPlace.retained],rfl⟩,
      .ordinary 0,InputPlace.rotate_last b u L row,rfl⟩
  obtain ⟨_,_,readBefore⟩ := Q.retained_suffixes I before
  obtain ⟨_,_,readAfter⟩ := E.retained_suffixes Q after
  have old := readBefore _ _ prePath (by change l < I.n; omega)
  have qsize : Q.n = l+2 := by
    have read := V.fresh_indices get (show (Change.thickness b u floor).instructions =
      Replacement.withFresh b 0 u floor.width.formula (Replacement.widthEquation d l I.m I.k floor.power) from rfl)
    have w := E.each_write _ _ read.2.2.2.2.1
    obtain ⟨_,_,_,eq,_,_,_⟩ := w (d+1) rfl
    exact (Instruction.absorb.inj eq).2.1.symm
  have final := readAfter _ _ endPath (by change l < Q.n; omega)
  refine ⟨before,after,?_,final.1,final.2⟩
  intro x
  have eq : I.inputAt E V.earlier = I.inputAt Q before ∘ Q.inputAt E after := Endpoint.inputAt_trans before after
  rw [eq,Function.comp_apply]
  exact old.2 _

#print axioms InputPlace.swap_old_last
#print axioms InputPlace.rotate_last
#print axioms Segment.thickness_opening_paths

end Hilbert16.CleanRoom
