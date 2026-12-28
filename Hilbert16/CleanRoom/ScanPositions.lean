import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.ChargeScan
import Hilbert16.CleanRoom.ChargedFormula
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.WrittenSlot
/-! # Charging the stores of an instruction interval

Locate each factor in the scan at its actual instruction.
The preceding history determines the slot count and the
nonnegative exponents used when expanding the stored scalar.
Source: `05-elimination.tex:264–281,283–317,451–462`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem Factors.scan_position {m k : ℕ} {F : FlagSignature m k} {a : Space m}
    {start rest : List Instruction} (mem : a ∈ scan F start rest) :
    ∃ (j : ℕ) (u : Instruction), start.length ≤ j ∧
      (start ++ rest)[j]? = some u ∧ a ∈ charge F ((start ++ rest).take j) u := by
  induction rest generalizing start with
  | nil => cases mem
  | cons u us ih =>
    rw [scan, List.mem_append] at mem
    rcases mem with now | later
    · refine ⟨_, u, le_rfl, ?_, ?_⟩
      · rw [List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl
      · rw [List.take_left]
        exact now
    obtain ⟨j, v, hj, atj, paid⟩ := ih later
    rw [List.append_assoc, List.singleton_append] at atj paid
    rw [List.length_append] at hj
    exact ⟨j, v, (Nat.le_add_right _ _).trans hj, atj, paid⟩

namespace LiftRequest

variable {T : Type} {m n k e r M K : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {G : FlagSignature M K} {a : Space M}

def chargedInstruction (R : LiftRequest X I L) : Instruction → Prop
  | .absorb f => R.chargedFormula f
  | _ => True

theorem chargedInstruction.locate {j : ℕ} {u : Instruction}
    (atj : E.instructions[j]? = some u) (paid : R.chargedInstruction u)
    (mem : a ∈ Factors.charge G (E.instructions.take j) u) :
    ∃ f : (E.atStep j).Expression, R.chargedFormula f ∧
      a ∈ Factors.charge G (E.atStep j).instructions (.absorb f) := by
  have length := (List.getElem?_eq_some_iff.mp atj).choose
  rw [Endpoint.instructions, List.length_map] at length
  rw [← E.atStep_instructions length.le] at mem
  have slot : ∃ d, u.writesSlot = some d := by
    cases u <;> first | exact ⟨_, rfl⟩ | exact False.elim (List.not_mem_nil mem)
  obtain ⟨d, hd⟩ := slot
  obtain ⟨_, _, g, eq, _⟩ := E.each_write _ _ atj d hd
  rw [eq] at mem paid
  exact ⟨g, paid, mem⟩

theorem chargedInstruction.cost (calculus : Packages.FormulaPacketClosure source)
    {j : ℕ} {u : Instruction} (atj : E.instructions[j]? = some u)
    (paid : R.chargedInstruction u)
    (mem : a ∈ Factors.charge G (E.instructions.take j) u) : R.centerCharge a := by
  obtain ⟨f, ready, seen⟩ := locate atj paid mem
  exact chargedFormula.charge (E := E.atStep j) (g := f) calculus ready G a seen

theorem chargedInstruction.scan (calculus : Packages.FormulaPacketClosure source)
    {start rest : List Instruction} (actual : E.instructions = start ++ rest)
    (paid : ∀ i ∈ rest, R.chargedInstruction i)
    (mem : a ∈ Factors.scan G start rest) : R.centerCharge a := by
  obtain ⟨j, u, le, atj, seen⟩ := Factors.scan_position mem
  have inside := atj
  rw [List.getElem?_append_right le] at inside
  rw [← actual] at atj seen
  exact cost calculus atj (paid u (List.mem_of_getElem? inside)) seen

#print axioms Factors.scan_position
#print axioms chargedInstruction.locate
#print axioms chargedInstruction.cost
#print axioms chargedInstruction.scan

end LiftRequest
end Hilbert16.CleanRoom
