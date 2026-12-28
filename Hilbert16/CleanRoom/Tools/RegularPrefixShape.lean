import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixBuild
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RegularRetainedPlaces
import Hilbert16.CleanRoom.Tools.RestrictionAxis
import Hilbert16.Retest.PrefixSupport
/-! # The structural prefix of an actual regular coordinate replacement -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y W U : Endpoint source}
  {i : Fin (X.d+1)} {p l a : ℕ} {z : Fin Y.n}

/-- The executed list preceding the lower lift contains an actual
affine coordinate change and a regular replacement. In particular
it is full dimensional, nonempty structurally and uses no restriction. -/
theorem regular_prefix_shape (C : Segment X X U) (ax : axis X i p Y z)
    (b : Space a) (u : Space 1)
    (dimY : Y.n=a+1) (dimU : U.n=a+1)
    (steps : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[p-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)))
    (tail : List Instruction) (final : U.instructions = W.instructions ++ tail)
    (only : ∀ q ∈ tail, q = .select ∨ q = .adjust) :
    U.n=X.n ∧ C.noRestriction ∧ 0 < C.shape.length := by
  obtain ⟨_,dim,_,_,nz,c,L,axisSteps⟩ := ax
  let f : PacketFormula (Y.d+1) Y.n Y.m Y.k :=
    (PacketFormula.base (Fin.last Y.d)).centerSum z p l (p-1)
  let g : PacketFormula (Y.d+2) (a+1) Y.m Y.k :=
    (PacketFormula.deriv (Fin.last a))^[p-1] (.base (Fin.last Y.d).castSucc)
  have read : C.changes.flatMap Change.instructions =
      [.absorb (X.division i nz),.affine X.b c L] ++
        [.absorb f] ++ Replacement.regular b u 0 g ++ tail := by
    calc
      C.changes.flatMap Change.instructions = U.instructions.drop X.instructions.length := by
        rw [← C.expands,List.drop_left]
      _ = _ := by
        rw [final,steps,axisSteps,List.append_assoc,List.append_assoc,List.append_assoc,List.drop_left]
        simp only [f,g,List.append_assoc]
  refine ⟨dimU.trans (dimY.symm.trans dim),?_,?_⟩
  · intro j belongs
    have mem : Instruction.restrict j ∈ C.changes.flatMap Change.instructions :=
      List.mem_flatMap.mpr ⟨.restrict j,belongs,by simp [Change.instructions]⟩
    rw [read] at mem
    rcases List.mem_append.mp mem with left | right
    · simp [Replacement.regular,Replacement.withFresh] at left
    · rcases only _ right with impossible | impossible <;> cases impossible
  · have mem : Instruction.affine X.b c L ∈ C.changes.flatMap Change.instructions := by
      rw [read]
      simp
    obtain ⟨q,hq,hmem⟩ := List.mem_flatMap.mp mem
    have someShape : ∃ sh, q.shape = some sh := by
      cases q <;> try exact ⟨_,rfl⟩
      all_goals simp [Change.instructions] at hmem
    obtain ⟨sh,eq⟩ := someShape
    have inShape : sh ∈ C.shape := List.mem_filterMap.mpr ⟨q,hq,eq⟩
    have ne : C.shape ≠ [] := fun h => List.not_mem_nil (h ▸ inShape)
    exact List.length_pos_iff.mpr ne

#print axioms regular_prefix_shape

end Hilbert16.CleanRoom.InductionCases
