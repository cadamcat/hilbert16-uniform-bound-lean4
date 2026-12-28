import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Transport
/-! # The free slices retained by chronological cuts

The condition on explicit cuts can be checked at the actual endpoints on
the two sides of each instruction. In particular a suffix without any
explicit cut preserves the condition.
Source: `05-elimination.tex:254–262,624–626,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U V E : Endpoint source}

/-- A cut, if there is one, keeps the incoming slices about its anchors. -/
def Endpoint.KeepsSlicesAt (U : Endpoint source) (i : Instruction) : Prop :=
  ∀ (O : Set (Space U.n)) (W : Set (Space U.k)), i = .narrow O W →
    KeepsSlices U.oldFree U.field.core.freeDomain W (fun a => U.field.freeInput (U.anchors.point a))

private theorem keepsSlicesAt_of_noCut {i : Instruction} (h : i.noCut) : U.KeepsSlicesAt i := by
  intro O W eq
  subst i
  exact False.elim h

private theorem move_noCut {n l : ℕ} {b : Space n} {c : Space l} (M : Move b c) :
    M.instruction.noCut := by
  cases M <;> trivial

theorem ActualStep.cutsKeepSlices {i : Instruction} (step : ActualStep U V i)
    (before : U.history.chain.cutsKeepSlices) (kept : U.KeepsSlicesAt i) :
    V.history.chain.cutsKeepSlices := by
  cases step with
  | narrow E O W cut points => exact ⟨before, kept O W rfl⟩
  | absorb | move | solve | adjust | select => exact before

theorem ActualStep.cutsKeepSlices_before {i : Instruction} (step : ActualStep U V i)
    (after : V.history.chain.cutsKeepSlices) :
    U.history.chain.cutsKeepSlices ∧ U.KeepsSlicesAt i := by
  cases step with
  | narrow E O W cut points =>
    refine ⟨after.1, fun O' W' eq => ?_⟩
    cases eq
    exact after.2
  | move U M _ _ =>
    exact ⟨after, keepsSlicesAt_of_noCut (move_noCut M)⟩
  | absorb | solve | adjust | select =>
    exact ⟨after, keepsSlicesAt_of_noCut trivial⟩

theorem Endpoint.cutsKeepSlices_of_nil (E : Endpoint source) (empty : E.path = []) :
    E.history.chain.cutsKeepSlices := by
  rcases E with ⟨Tag, m, k, n, d, G, c, Y, B, ⟨free, H⟩⟩
  change H.path = [] at empty
  change H.cutsKeepSlices
  cases H <;> first | trivial | simp [StageChain.path, Position.append] at empty

/-- An earlier chart retains the condition of a later chart's history. -/
theorem Endpoint.Earlier.cutsKeepSlices_before (anc : U.Earlier E)
    (after : E.history.chain.cutsKeepSlices) : U.history.chain.cutsKeepSlices := by
  have work (j : ℕ) (hj : j ≤ E.path.length) :
      (E.atStep (E.path.length - j)).history.chain.cutsKeepSlices := by
    induction j with
    | zero =>
      rw [Nat.sub_zero, E.atStep_length]
      exact after
    | succ j ih =>
      let i := E.path.length - (j + 1)
      have hi : i < E.instructions.length := by
        simp only [i, Endpoint.instructions, List.length_map]
        omega
      have step := E.each_actual i _ (List.getElem?_eq_getElem hi)
      have tail := ih (by omega)
      have eq : E.path.length - j = i + 1 := by dsimp [i]; omega
      rw [eq] at tail
      exact (step.cutsKeepSlices_before tail).1
  have le : U.path.length ≤ E.path.length := by
    have := congrArg List.length anc.instructions_eq
    simp only [List.length_take, Endpoint.instructions, List.length_map] at this
    omega
  have atU := work (E.path.length - U.path.length) (by omega)
  rwa [show E.path.length - (E.path.length - U.path.length) = U.path.length by omega, anc.atStep_length] at atU

/-- Pay the slice condition through a suffix by checking its cuts. -/
theorem Endpoint.Earlier.cutsKeepSlices_after (anc : U.Earlier E)
    (before : U.history.chain.cutsKeepSlices)
    (kept : ∀ j i, U.path.length ≤ j → E.instructions[j]? = some i →
      (E.atStep j).KeepsSlicesAt i) : E.history.chain.cutsKeepSlices := by
  have work (d : ℕ) (h : U.path.length + d ≤ E.path.length) :
      (E.atStep (U.path.length + d)).history.chain.cutsKeepSlices := by
    induction d with
    | zero =>
      rw [Nat.add_zero, anc.atStep_length]
      exact before
    | succ d ih =>
      let j := U.path.length + d
      have hj : j < E.instructions.length := by
        simp only [j, Endpoint.instructions, List.length_map]
        omega
      exact (E.each_actual j _ (List.getElem?_eq_getElem hj)).cutsKeepSlices
        (ih (by omega)) (kept j _ (Nat.le_add_right _ _) (List.getElem?_eq_getElem hj))
  have le : U.path.length ≤ E.path.length := by
    have := congrArg List.length anc.instructions_eq
    simp only [List.length_take, Endpoint.instructions, List.length_map] at this
    omega
  have endIdx : U.path.length + (E.path.length - U.path.length) = E.path.length := by omega
  have final := work (E.path.length - U.path.length) (by omega)
  rwa [endIdx, E.atStep_length] at final

theorem Endpoint.Earlier.cutsKeepSlices_uncut (anc : U.Earlier E)
    (before : U.history.chain.cutsKeepSlices)
    (uncut : ∀ i ∈ E.instructions.drop U.instructions.length, i.noCut) :
    E.history.chain.cutsKeepSlices := by
  refine anc.cutsKeepSlices_after before fun j i le hi => keepsSlicesAt_of_noCut (uncut i ?_)
  have le' : U.instructions.length ≤ j := by simpa only [Endpoint.instructions, List.length_map] using le
  apply List.mem_of_getElem? (i := j - U.instructions.length)
  simpa only [List.getElem?_drop, Nat.add_sub_of_le le'] using hi

#print axioms ActualStep.cutsKeepSlices
#print axioms ActualStep.cutsKeepSlices_before
#print axioms Endpoint.cutsKeepSlices_of_nil
#print axioms Endpoint.Earlier.cutsKeepSlices_before
#print axioms Endpoint.Earlier.cutsKeepSlices_after
#print axioms Endpoint.Earlier.cutsKeepSlices_uncut

end Hilbert16.CleanRoom
