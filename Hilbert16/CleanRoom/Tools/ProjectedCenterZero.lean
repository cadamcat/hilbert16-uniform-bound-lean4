import Hilbert16.Blueprint.Elimination.PacketCharts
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
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSlots
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ProjectedEquationRead
import Hilbert16.CleanRoom.WrittenSlot
/-! # The solved derivative slot at the actual zero section

The regular replacement keeps the fresh coordinate through its
implicit solve. Restricting that coordinate to zero makes the
stored old derivative vanish. Every later cofinal selection retains
the equation. Source: `05-elimination.tex:710–748,766–780`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y W J Z : Endpoint source} {r l a : ℕ} {z : Fin Y.n}

/-- The selected projected chart has the actual stored derivative
slot identically zero, as a consequence of its solve and section. -/
theorem projected_center_derivative_zero (c : Space a) (u : Space 1)
    (step : W.Earlier J) (pick : J.Earlier Z)
    (stored : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))] ++
      Replacement.regular c u 0 ((PacketFormula.deriv (Fin.last a))^[r-1]
        (PacketFormula.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)))
    (sectionEq : J.instructions = W.instructions ++ [.restrict a]) :
    ∃ i : Fin (Z.d+1), i.val = Y.d+2 ∧
      ∀ x ∈ Z.field.core.realDomain, (Z.slots i).value x = 0 := by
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
  have write := W.each_write j _ atEquation (Y.d+3) rfl
  obtain ⟨deq,vcount,g,geq,_,_⟩ := write
  obtain ⟨_,udim,_,_,_⟩ := Instruction.absorb.inj geq
  change a+2 = U.n at udim
  have Vcount : V.d = Y.d+3 := by change V.d = U.d+1 at vcount; change Y.d+3 = U.d+1 at deq; omega
  have wcount : Y.d+3 ≤ W.d := Vcount ▸ hv.d_le
  let hW := step.trans pick
  have zcount := wcount.trans hW.d_le
  let eqSlot : Fin (Z.d+1) := ⟨Y.d+3,by omega⟩
  let derivSlot : Fin (Z.d+1) := ⟨Y.d+2,by omega⟩
  have vRead : Z.instructions[V.instructions.length]? = some ins := by
    rw [hVlen]
    have e := congrArg (fun xs : List Instruction => xs[j+1]?) hW.instructions_eq
    rw [List.getElem?_take_of_lt (by omega : j+1 < W.path.length),atSolve] at e
    exact e
  have uRead : Z.instructions[U.instructions.length]? = some (.absorb f) := by
    rw [hUlen]
    have e := congrArg (fun xs : List Instruction => xs[j]?) hW.instructions_eq
    rw [List.getElem?_take_of_lt (by omega : j < W.path.length),atEquation] at e
    exact e
  have changes : W.instructions.drop U.instructions.length = [.absorb f,ins] := by
    rw [hUlen,stored,List.append_assoc]
    change (Y.instructions ++ _).drop (Y.instructions.length+4) = _
    rw [← List.drop_drop]
    simp [Replacement.regular,Replacement.withFresh,f,ins]
  have keep : Follows Instruction.keeps (W.instructions.drop U.instructions.length)
      (.ordinary a) (.ordinary a) := by
    rw [changes]
    exact ⟨_,rfl,_,⟨by change a < a+1; omega,rfl⟩,rfl⟩
  have valid : (InputPlace.ordinary a).valid U.n U.k := by change a < U.n; omega
  obtain ⟨h,_,positions⟩ := W.retained_suffixes U hu
  have kept := (positions _ _ keep valid).2
  obtain ⟨wdim,_,_,_,zeroAt⟩ := restrict_inputAt step sectionEq
  refine ⟨derivSlot,rfl,fun x hx => ?_⟩
  have equation := (hv.trans hW).solved_single_slot vRead Vcount eqSlot rfl x hx
  have value := (hu.trans hW).regular_equation_value uRead eqSlot derivSlot rfl rfl x hx
  have zero : (InputPlace.ordinary a).read (U.inputAt Z (hu.trans hW) x) = 0 := by
    rw [inputAt_trans hu hW,Function.comp_apply,kept,inputAt_trans step pick,Function.comp_apply]
    have alt : a < W.n := by omega
    change (if ha : a < W.n then W.inputAt J step (J.inputAt Z pick x) (Fin.castAdd W.k ⟨a,ha⟩) else 0) = 0
    rw [dif_pos alt]
    exact zeroAt _ _ rfl
  rw [equation,zero,zero_sub] at value
  exact neg_eq_zero.mp value.symm

#print axioms projected_center_derivative_zero

end Hilbert16.CleanRoom.Endpoint
