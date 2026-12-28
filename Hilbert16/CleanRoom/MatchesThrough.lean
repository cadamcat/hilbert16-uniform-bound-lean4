import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AssignedInstructions
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CorrespondingSites
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaStep
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.InstructionMatch
import Hilbert16.CleanRoom.IntervalCalls
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.MatchedRows
import Hilbert16.CleanRoom.MatchedSublist
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.PrefixProfiles
import Hilbert16.CleanRoom.ProductSites
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The assigned uses along a prefix of changes

The comparison at a store takes place before any subsequent
solve. Its sites are read with the final clock and with the
extension of its slot assignment. A change at the end of the
list contributes to one interval only.
Source: `05-elimination.tex:264–281,310–332,408–435,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r order accuracy pw t offset : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {W : Segment X I Z} {time slot τ : ℕ → ℕ} {dim : I.k = O.k}

def matchesThrough (R : LiftRequest X I L) (V : Segment X I E) (O : Endpoint source)
    (slot : ℕ → ℕ) (pw order accuracy offset t : ℕ) : Prop :=
  V.shape.length = offset + C.structuralIndex t ∧
  ∀ {Z : Endpoint source} (F : Segment X I Z),
    E.Earlier Z → F.changes.take V.changes.length = V.changes →
    (∀ W : Endpoint source, O.Earlier W → W.Earlier E → R.continuation F W pw) →
    ∀ σ : ℕ → ℕ, (∀ l ≤ (C.stage t).d, σ l = slot l) →
    ∀ i, R.matchedRows F σ pw order accuracy (C.prefixProfiles R.mode.baseValue t i)
      ((C.prefixInterval t i).filter Position.storeOrSolve)
      (F.prefixInterval V.changes.length (offset + i))

theorem matchesThrough.start (R : LiftRequest X I L) (V : Segment X I E) (O : Endpoint source)
    (slot : ℕ → ℕ) (pw order accuracy : ℕ) (sites : R.startingSites V) :
    R.matchesThrough V O slot pw order accuracy V.shape.length 0 := by
  refine ⟨by simp [Segment.structuralIndex], ?_⟩
  intro Z F tail initial _ σ _ i
  simp only [Segment.prefixInterval, List.range_zero, List.filter_nil, List.flatMap_nil]
  rw [C.prefixProfiles_zero]
  exact ⟨matchedSublist.nil _ _, fun thick => sites thick F tail initial i⟩

theorem matchesThrough.finish
    (paired : R.matchesThrough V O slot pw order accuracy offset C.changes.length)
    (lift : R.liftedThrough V dim time R.ambientReferenceTransverse pw order accuracy C.changes.length) :
    R.intervalMatch V slot pw order accuracy := by
  obtain ⟨size, all⟩ := paired
  rw [C.structuralIndex_last] at size
  intro i _
  rw [size, Nat.add_sub_cancel]
  exact (all V (.inl rfl) List.take_length (fun _ start tail => lift.continuation start tail)
    slot (fun _ _ => rfl) i).1

theorem matchesThrough.skip (prev : R.matchesThrough V O slot pw order accuracy offset t)
    {c : Change J.m J.k} (hc : C.changes[t]? = some c) (inactive : c.shape = none)
    (none : ∀ i ∈ c.instructions, i.writesSlot = none ∧ ¬ i.solves) :
    R.matchesThrough V O slot pw order accuracy offset (t + 1) := by
  refine ⟨by rw [C.structuralIndex_unchanged hc inactive]; exact prev.1, ?_⟩
  intro Z F tail initial through σ agree i
  have empty : (C.inside t).filter Position.storeOrSolve = [] := by
    refine List.filter_eq_nil_iff.mpr ?_
    intro q hq
    obtain ⟨nw, ns⟩ := C.no_stores_inside hc none q hq
    unfold Position.storeOrSolve
    cases eq : q.instruction <;> rw [eq] at nw ns <;>
      simp [Instruction.writesSlot, Instruction.solves] at nw ns ⊢
  have le := (C.stage_mono (Nat.le_succ t)).d_le
  have prior := prev.2 F tail initial through σ (fun l hl => agree l (hl.trans le)) i
  rw [C.prefixInterval_succ, List.filter_append, Segment.prefixProfiles_skip hc inactive]
  split <;> simp only [empty, List.filter_nil, List.append_nil] <;> exact prior

#print axioms matchesThrough.start
#print axioms matchesThrough.finish
#print axioms matchesThrough.skip

end Hilbert16.CleanRoom.LiftRequest
