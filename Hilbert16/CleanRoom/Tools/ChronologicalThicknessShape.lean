import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PendingLiftedShapes
import Hilbert16.CleanRoom.Tools.ThicknessShapeArities
import Hilbert16.Retest.PrefixSupport
/-! # The prescribed first thickness and the inherited structural list

The actual chronological lift has an initial stretch of scalar stores
and selections, then the prescribed thickness and its rotation.
The retained lower structural list is lifted with one more ordinary
input at every position. Source: `05-elimination.tex:233–269,653–673,870–909,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} {V : Segment X I E}

set_option backward.isDefEq.respectTransparency false in
/-- The actual prescribed thickness and rotation are followed by
exactly the lower structural list with one more independent input. -/
theorem Chronological.thickness_shape (chron : R.Chronological V)
    {d l : ℕ} {c : Space l} {u : Space 1} {t : ThicknessFloor d l I.m I.k}
    (mode : R.mode = .thickness c u t) :
    ∃ (L' : Space (l+1) ≃L[ℝ] Space (l+1)) (tail : List (Shape I.m I.k)),
      PendingStep.rotation 0 (Fin.append c u) (Fin.cons (u 0) c) L' ∧
      V.shape = .thickness c u t.width.exponent t.power ::
        .affine (Fin.append c u) (Fin.cons (u 0) c) L' :: tail ∧
      List.Forall₂ Shape.thicknessLifted C.shape tail := by
  obtain ⟨_,_,depth,extra,perm,rest,_,changes,only,reorder,lifted⟩ := chron
  let initial := reverseBlock J.n (I.d+1) I.m I.k depth ++ extra
  have none : initial.filterMap Change.shape = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun s hs => ?_
    obtain ⟨c,hc,eq⟩ := List.mem_filterMap.mp hs
    rcases List.mem_append.mp hc with left | right
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp left
      cases eq
    · have h := only _ right
      cases c <;> first | exact False.elim h | cases eq
  rw [mode] at reorder
  obtain ⟨L',left,right,rfl⟩ := reorder
  let tail := rest.filterMap Change.shape
  have shape : V.shape = .thickness c u t.width.exponent t.power ::
      .affine (Fin.append c u) (Fin.cons (u 0) c) L' :: tail := by
    rw [Segment.shape,changes,List.filterMap_append,none,List.nil_append,mode]
    rfl
  have base : L' (Fin.cons (u 0) c) = Fin.append c u := by
    funext j
    induction j using Fin.lastCases with
    | last =>
      rw [right]
      change (Fin.cons (u 0) c : Space (l+1)) 0 = Fin.append c u (Fin.last l)
      rw [show Fin.last l = Fin.natAdd l (0:Fin 1) from rfl,Fin.append_right]
      rfl
    | cast i =>
      rw [left]
      change (Fin.cons (u 0) c : Space (l+1)) (Fin.succ i) = Fin.append c u (Fin.castAdd 1 i)
      rw [Fin.cons_succ,Fin.append_left]
  have rotation : PendingStep.rotation 0 (Fin.append c u) (Fin.cons (u 0) c) L' := by
    refine ⟨by omega,base,?_⟩
    intro x j
    simp only [Nat.not_lt_zero,if_false]
    induction j using Fin.lastCases with
    | last =>
      rw [right]
      have h : ¬ (Fin.last l).val+1<l+1 := by simp
      simp only [dif_neg h]
      rfl
    | cast j =>
      rw [left]
      have h : (j.castSucc).val+1<l+1 := by
        simp only [Fin.val_castSucc]
        exact Nat.succ_lt_succ j.isLt
      rw [dif_pos h]
      congr
  have oldFits := Change.fits_list C.changes C.retained_changes.2.1
  have newFits := Change.fits_list V.changes V.retained_changes.2.1
  change Follows Shape.fits V.shape I.n E.n at newFits
  rw [shape] at newFits
  obtain ⟨a,first,b,second,restFits⟩ := newFits
  simp only [Shape.fits] at first second
  have start : b = J.n+1 := by
    have h := R.augmented.1
    omega
  exact ⟨L',tail,rotation,shape,(Shape.paired_arity lifted oldFits restFits start).1⟩

#print axioms Chronological.thickness_shape

end Hilbert16.CleanRoom.LiftRequest
