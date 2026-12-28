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
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.TrialBlock
import Hilbert16.CleanRoom.WrittenSlot
/-! # The recorded equation of the regular derivative coordinate -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U E : Endpoint source}

private def Instruction.solveCount (i : Instruction) (d : ℕ) : Prop :=
  match i with
  | .solve (d := q) .. => q = d
  | _ => True

private theorem Move.solveCount {n l : ℕ} {b : Space n} {c : Space l} (M : Move b c) (d : ℕ) :
    M.instruction.solveCount d := by cases M <;> trivial

private theorem ActualStep.solveCount {V : Endpoint source} {i : Instruction} (h : ActualStep U V i) :
    i.solveCount U.d := by
  cases h
  case move => exact Move.solveCount _ _
  all_goals trivial

/-- A selected last equation is zero throughout the final room. -/
theorem Endpoint.Earlier.last_equation_zero (h : U.Earlier E)
    {l q d : ℕ} {c : Space l} {r : Space q} (hq : 0 < q)
    (read : E.instructions[U.instructions.length]? = some (.solve c r (fun _ => Fin.last d)))
    (j : Fin (E.d+1)) (hj : j.val = d) (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) :
    (E.slots j).value x = 0 := by
  have act := E.each_actual _ _ read
  rw [show U.instructions.length = U.path.length from List.length_map _,h.atStep_length] at act
  have hd : d = U.d := act.solveCount
  let idx : Fin q → Fin (d+1) := fun _ => Fin.last d
  have zero := h.solved (idx := idx) read hd x hx
  let v : Fin (U.d+1) := Fin.cast (congrArg (·+1) hd) (Fin.last d)
  have readSlot := h.slot v j (by exact hj) x hx
  have zz : (U.slots v).value (U.inputAt E h x) = 0 := by
    have e := congrFun zero ⟨0,hq⟩
    exact e
  exact readSlot.trans zz

/-- Reading the regular equation at a later point gives the fresh
ordinary coordinate minus the previously absorbed operand. -/
theorem Endpoint.Earlier.regular_equation_read (h : U.Earlier E)
    {d a M K : ℕ}
    (read : E.instructions[U.instructions.length]? = some (.absorb (Replacement.regularEquation d a M K)))
    (j : Fin (E.d+1)) (hj : j.val = d+1) (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) :
    (E.slots j).value x = (InputPlace.ordinary a).read (U.inputAt E h x) -
      (E.slots ⟨d,by have := j.isLt; omega⟩).value x := by
  have act := E.each_write _ _ read
  rw [show U.instructions.length = U.path.length from List.length_map _,h.atStep_length] at act
  obtain ⟨hd,_,f,eq,_,_,_⟩ := act (d+1) rfl
  obtain ⟨count,hn,hm,hk,hf⟩ := Instruction.absorb.inj eq
  rcases U with ⟨Tag,NUm,NUk,NU,dU,G,c,Y,B,H⟩
  change d+1 = dU+1 at hd
  have hD : dU = d := by omega
  change a+2 = NU at hn
  change M = NUm at hm
  change K = NUk at hk
  subst dU NU NUm NUk
  obtain rfl : Replacement.regularEquation d a M K = f := eq_of_heq hf
  have old := h.stored _ read j hj x hx
  have base := h.slot (Fin.last d) ⟨d,by have := j.isLt; omega⟩ rfl x hx
  rw [old,base]
  simp only [StageHistory.value,PacketFormula.value,Replacement.regularEquation,PacketFormula.diff,
    PacketFormula.eval,InputPlace.read]
  have lt : a < a+2 := by omega
  change _ = (if ha : a < a+2 then _ else 0) - _
  rw [dif_pos lt,show Replacement.fresh a = ⟨a,lt⟩ from Fin.ext rfl]
  ring

#print axioms Endpoint.Earlier.last_equation_zero
#print axioms Endpoint.Earlier.regular_equation_read

end Hilbert16.CleanRoom
