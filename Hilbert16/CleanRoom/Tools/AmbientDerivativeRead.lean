import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ProjectedCenterZero
import Hilbert16.CleanRoom.Tools.ProjectedDerivativeStore
import Hilbert16.CleanRoom.Tools.ProjectedEquationRead
import Hilbert16.CleanRoom.WrittenSlot
/-! # The transverse derivative on the actual ambient regular chart

The equation of the ordinary regular replacement equates the
stored next-to-top derivative to its fresh independent coordinate.
The equation vanishes throughout the actual completed chart,
before the subsequent restriction to the center.
Source: `05-elimination.tex:710–748,870–898`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y W : Endpoint source} {r l a : ℕ} {z : Fin Y.n}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The nonzero ambient chart reads the next-to-top derivative
exactly as the new independent ordinary coordinate. -/
theorem ambient_derivative_reading (c : Space a) (u : Space 1)
    (start : Y.Earlier W) (dim : Y.n = a+1) (last : z.val=a)
    (stored : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))] ++
      Replacement.regular c u 0 ((PacketFormula.deriv (Fin.last a))^[r-1]
        (PacketFormula.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) :
    ∀ x ∈ W.field.core.realDomain,
      ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
        (Y.inputAt W start x) = (InputPlace.ordinary a).read (n := W.n) (k := W.k) x := by
  let j := Y.instructions.length+4
  let f := Replacement.regularEquation (Y.d+2) a Y.m Y.k
  let ins : Instruction := .solve (Fin.append c (0 : Space 1)) u (fun _ => Fin.last (Y.d+3))
  have wlen : W.path.length = j+2 := by
    have e := congrArg List.length stored
    simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_cons,List.length_nil,
      Replacement.regular,Replacement.withFresh] at e
    dsimp [j]; simp only [Endpoint.instructions,List.length_map]; omega
  have atEquation : W.instructions[j]? = some (.absorb f) := by
    rw [stored,List.append_assoc,List.getElem?_append_right (by dsimp [j]; omega)]
    have e : j-Y.instructions.length = 4 := by dsimp [j]; omega
    rw [e]
    rfl
  have atSolve : W.instructions[j+1]? = some ins := by
    rw [stored,List.append_assoc,List.getElem?_append_right (by dsimp [j]; omega)]
    have e : j+1-Y.instructions.length = 5 := by dsimp [j]; omega
    rw [e]
    rfl
  let U := W.atStep j
  let V := W.atStep (j+1)
  have hu : U.Earlier W := W.atStep_earlier j
  have hv : V.Earlier W := W.atStep_earlier (j+1)
  have hUlen : U.instructions.length = j := by
    simp only [Endpoint.instructions,List.length_map]
    exact W.atStep_path_length (by omega)
  have hVlen : V.instructions.length = j+1 := by
    simp only [Endpoint.instructions,List.length_map]
    exact W.atStep_path_length (by omega)
  obtain ⟨deq,vcount,g,geq,_,_⟩ := W.each_write j _ atEquation (Y.d+3) rfl
  obtain ⟨_,udim,_,_,_⟩ := Instruction.absorb.inj geq
  change a+2 = U.n at udim
  have Vcount : V.d = Y.d+3 := by change V.d = U.d+1 at vcount; change Y.d+3 = U.d+1 at deq; omega
  have wcount : Y.d+3 ≤ W.d := Vcount ▸ hv.d_le
  let eqSlot : Fin (W.d+1) := ⟨Y.d+3,by omega⟩
  let derivSlot : Fin (W.d+1) := ⟨Y.d+2,by omega⟩
  have vRead : W.instructions[V.instructions.length]? = some ins := by rwa [hVlen]
  have uRead : W.instructions[U.instructions.length]? = some (.absorb f) := by rwa [hUlen]
  have changes : W.instructions.drop U.instructions.length = [.absorb f,ins] := by
    rw [hUlen,stored,List.append_assoc]
    change (Y.instructions ++ _).drop (Y.instructions.length+4) = _
    rw [← List.drop_drop]
    simp [Replacement.regular,Replacement.withFresh,f,ins]
  have keep : Follows Instruction.keeps (W.instructions.drop U.instructions.length) (.ordinary a) (.ordinary a) := by
    rw [changes]
    exact ⟨_,rfl,_,⟨by change a < a+1; omega,rfl⟩,rfl⟩
  have valid : (InputPlace.ordinary a).valid U.n U.k := by change a < U.n; omega
  obtain ⟨_,_,positions⟩ := W.retained_suffixes U hu
  have kept := (positions _ _ keep valid).2
  have sumRead : W.instructions[Y.instructions.length]? = some (.absorb
      ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))) := by
    rw [stored,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have derivativeRead : W.instructions[Y.instructions.length+1]? = some (.absorb
      ((PacketFormula.deriv (Fin.last a))^[r-1]
        (PacketFormula.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) := by
    rw [stored,List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rfl
  intro x hx
  have equation := hv.solved_single_slot vRead Vcount eqSlot rfl x hx
  have value := hu.regular_equation_value uRead eqSlot derivSlot rfl rfl x hx
  have derivative := projected_derivative_store start dim last sumRead derivativeRead derivSlot rfl x hx
  rw [equation,kept,derivative] at value
  exact (sub_eq_zero.mp value.symm).symm

#print axioms ambient_derivative_reading

end Hilbert16.CleanRoom.Endpoint
