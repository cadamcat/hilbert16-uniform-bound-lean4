import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CollectedNames
import Hilbert16.CleanRoom.CollectedStep
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.KnownOrder
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PersistentNames
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.ScanPositions
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SpanCosts
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.WrittenSlot
/-! # Collected divisors along a chronological suffix

Every initial name belongs to an actual earlier write. Read each
subsequent formula in the table at its own instruction number and
carry the updated names to the next instruction.
Source: `05-elimination.tex:48–58,264–281,419–423,452–461,668–671`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E}

theorem coveredTable.initial (R : LiftRequest X I L) : R.coveredTable I.instructions := by
  intro i γ known
  obtain ⟨j, written, name⟩ := List.mem_filterMap.mp (Factors.named_mem known)
  obtain ⟨u, mem, write⟩ := List.mem_filterMap.mp written
  obtain ⟨t, read⟩ := List.mem_iff_getElem?.mp mem
  have bound := (I.each_write _ _ read j write).2.1
  have le : j ≤ I.d := by
    have := (I.atStep_earlier (t + 1)).d_le
    have := (I.each_write _ _ read j write).1
    omega
  exact coveredOrder.named name (I.named_order ⟨j, Nat.lt_succ_of_le le⟩ γ name)

def coveredSuffix (R : LiftRequest X I L) (E : Endpoint source) : Prop :=
  ∀ j, I.instructions.length ≤ j → ∀ u, E.instructions[j]? = some u →
    R.coveredTable (E.instructions.take j) → R.coveredStep (E.instructions.take j) u

theorem coveredSuffix.before (h : R.coveredSuffix E) (start : I.Earlier E)
    {t : ℕ} (le : I.instructions.length ≤ t) (inside : t ≤ E.instructions.length) :
    R.coveredTable (E.instructions.take t) := by
  induction t, le using Nat.le_induction with
  | base =>
    rw [show I.instructions.length = I.path.length from List.length_map _, start.instructions_eq]
    exact coveredTable.initial R
  | succ j le ih =>
    have lt : j < E.instructions.length := inside
    have get := List.getElem?_eq_getElem lt
    rw [List.take_add_one, get, Option.toList_some]
    exact (h j le _ get (ih lt.le)).1

theorem coveredSuffix.scan (h : R.coveredSuffix E) {γ : Space I.m}
    (mem : γ ∈ Factors.scan I.F I.instructions (V.changes.flatMap Change.instructions)) :
    R.centerCharge γ ∧ R.inSpan γ := by
  obtain ⟨i, u, le, atStep, charged⟩ := Factors.scan_position mem
  rw [V.expands] at atStep charged
  have lt := (List.getElem?_eq_some_iff.mp atStep).choose
  exact (h i le u atStep (h.before V.earlier le lt.le)).2 γ charged

#print axioms coveredTable.initial
#print axioms coveredSuffix.before
#print axioms coveredSuffix.scan

end Hilbert16.CleanRoom.LiftRequest
