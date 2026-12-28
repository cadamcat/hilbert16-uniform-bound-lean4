import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreshPositions
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveChronology
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PhysicalOpeningPaths
import Hilbert16.CleanRoom.Tools.PhysicalPureWidthRead
import Hilbert16.CleanRoom.Tools.PhysicalWidthEquationRead
import Hilbert16.CleanRoom.Tools.UnboundedEquationRead
import Hilbert16.CleanRoom.WrittenSlot
import Hilbert16.Retest.PrefixSupport
/-! # The real equation of a chronological pure thickness lift -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E Y J D : Endpoint source} {C : Segment Y J D} {V : Segment X I E} {L : Layout C e r}

set_option maxHeartbeats 6000000 in
/-- The actual chronological stores, selected implicit equation and
retained rows force the real thickness equation throughout the
final domain. No choice of Taylor polynomials or correction points
changes this equation for a pure monomial width. -/
theorem LiftRequest.Chronological.pure_thickness_equation {R : LiftRequest X I L}
    (chron : R.Chronological V) {d a : ℕ} {b : Space a} {u : Space 1}
    {floor : ThicknessFloor d a I.m I.k} (mode : R.mode = .thickness b u floor)
    (pure : R.width.unit = .const 1) :
    ∃ j : Fin E.n, j.val=0 ∧ ∀ x ∈ E.field.core.realDomain,
      V.atStart x (Fin.castAdd I.k (Fin.cast R.augmented.1.symm (Fin.last J.n))) =
        R.width.current I (V.atStart x) ^ floor.power * x (Fin.castAdd E.k j) := by
  have spec := R.prescribed
  rw [mode,Transverse.matchesWidth] at spec
  obtain ⟨hd,hn,base,eqWidth⟩ := spec
  have aEq : a=J.n := Nat.succ.inj (hn.trans R.augmented.1)
  have unit : floor.width.unit = .const 1 := by
    have read {D N D' N' : ℕ} {w : Width D N I.m I.k} {v : Width D' N' I.m I.k}
        (eq : HEq w v) (d : D = D') (n : N=N') (unit : w.unit = .const 1) : v.unit = .const 1 := by
      subst D' N'
      obtain rfl := eq_of_heq eq
      exact unit
    exact read eqWidth hd.symm hn.symm pure
  have expEq : floor.width.exponent = R.width.exponent := by
    have read {D N D' N' : ℕ} {w : Width D N I.m I.k} {v : Width D' N' I.m I.k} (eq : HEq w v)
        (d : D = D') (n : N=N') : w.exponent = v.exponent := by
      subst D' N'
      obtain rfl := eq_of_heq eq
      rfl
    exact read eqWidth hd.symm hn.symm |>.symm
  obtain ⟨_,_,depth,extra,perm,rest,_,changes,only,reorder,paired⟩ := chron
  let initial := reverseBlock J.n (I.d+1) I.m I.k depth ++ extra
  let stored := (initial.filter (fun c => match c with | .store _ => true | _ => false)).length
  rw [mode] at changes reorder
  obtain ⟨Lrot,_,row,permRead⟩ := reorder
  rw [permRead] at changes
  let shifted : ThicknessFloor (d+stored) a I.m I.k :=
    ⟨⟨floor.width.exponent,floor.width.strict,floor.width.unit.map (Fin.castAdd stored) id id id⟩,floor.power,floor.positive⟩
  have list : V.changes = initial ++ .thickness b u shifted :: .affine (Fin.append b u) (Fin.cons (u 0) b) Lrot :: rest := by
    exact changes
  have quiet : initial.filterMap Change.shape = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun s hs => ?_
    obtain ⟨c,hc,eq⟩ := List.mem_filterMap.mp hs
    rcases List.mem_append.mp hc with left | right
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp left
      cases eq
    · have h := only _ right
      cases c <;> first | exact False.elim h | cases eq
  obtain ⟨before,after,old,fresh,front⟩ := V.thickness_opening_paths (C := C) shifted Lrot row initial rest list quiet paired hn.symm aEq.symm
  let t := V.boundary initial.length
  let W := V.stage initial.length
  let Q := E.atStep (t+3)
  let U := E.atStep (t+4)
  have get : V.changes[initial.length]? = some (.thickness b u shifted) := by
    rw [list,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  obtain ⟨len,first,_,_,equation,solve⟩ := V.fresh_indices get
    (show (Change.thickness b u shifted).instructions = Replacement.withFresh b 0 u shifted.width.formula
      (Replacement.widthEquation (d+stored) a I.m I.k shifted.power) from rfl)
  have length : t+5 ≤ E.path.length := by have := V.boundary_le (initial.length+1); omega
  have wlen : W.instructions.length = t := by
    change (E.atStep t).instructions.length = t
    rw [show (E.atStep t).instructions.length = (E.atStep t).path.length from List.length_map _,E.atStep_path_length (by omega)]
  have qlen : Q.instructions.length = t+3 := by
    change (E.atStep (t+3)).instructions.length = t+3
    rw [show (E.atStep (t+3)).instructions.length = (E.atStep (t+3)).path.length from List.length_map _,E.atStep_path_length (by omega)]
  have ulen : U.instructions.length = t+4 := by
    change (E.atStep (t+4)).instructions.length = t+4
    rw [show (E.atStep (t+4)).instructions.length = (E.atStep (t+4)).path.length from List.length_map _,E.atStep_path_length (by omega)]
  have actual := (E.each_write _ _ equation) (d+stored+1) rfl
  have count : d+stored+1 ≤ E.d := by
    exact (actual.1.trans actual.2.1.symm).le.trans (E.atStep_earlier (t+3+1)).d_le
  let slot : Fin (E.d+1) := ⟨d+stored+1,by omega⟩
  let widthSlot : Fin (E.d+1) := ⟨d+stored,by omega⟩
  have readW : E.instructions[W.instructions.length]? = some (.absorb
      (PacketFormula.mul (PacketFormula.const 1) (.monomial R.width.exponent) : PacketFormula (d+stored) (a+1) I.m I.k)) := by
    rw [wlen]
    simpa only [shifted,Width.formula,unit,PacketFormula.map,expEq,id_eq] using first
  have readEq : E.instructions[Q.instructions.length]? = some (.absorb (Replacement.widthEquation (d+stored) a I.m I.k shifted.power)) := by
    rw [qlen]
    exact equation
  have readSolve : E.instructions[U.instructions.length]? = some (.solve (Fin.append b u) (0 : Space 1) (fun _ => Fin.last (d+stored+1))) := by
    rw [ulen]
    exact solve
  let j : Fin E.n := ⟨0,fresh⟩
  refine ⟨j,rfl,?_⟩
  intro x hx
  have val := after.width_equation_read readEq slot rfl x hx
  have zero := (E.atStep_earlier (t+4)).last_equation_zero (by decide : 0 < 1) readSolve slot rfl x hx
  have width := (V.earlier_stage initial.length).pure_width_read (V.stage_earlier initial.length) R.width pure readW widthSlot rfl x hx
  rw [zero,← old x,front x] at val
  change (E.slots widthSlot).value x = _ at width
  rw [width] at val
  have oldDim : a < I.n := by omega
  have oldIndex : (Fin.cast R.augmented.1.symm (Fin.last J.n)).val = a := by simp [aEq]
  rw [InputPlace.read,dif_pos oldDim,InputPlace.read,dif_pos fresh] at val
  have transverse : (⟨a,oldDim⟩ : Fin I.n) = Fin.cast R.augmented.1.symm (Fin.last J.n) := Fin.ext oldIndex.symm
  rw [transverse] at val
  exact sub_eq_zero.mp val.symm

#print axioms LiftRequest.Chronological.pure_thickness_equation

end Hilbert16.CleanRoom
