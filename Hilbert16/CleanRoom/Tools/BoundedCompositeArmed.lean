import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.ArmedCorrections
import Hilbert16.CleanRoom.Tools.BoundedCompositeCore
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CutPairedReplay
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.PaddedChain
import Hilbert16.CleanRoom.Tools.PaddedEndpoint
import Hilbert16.CleanRoom.Tools.PaddedQuietCopy
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # The corrections of the bounded composite follow selections up to cuts

The fixed prefix of the bounded case ends with a selection and its correction,
and has no other correction. A lift padded with a selection before each
correction after its start has its corrections armed from any record. The
composite replays the prefix on the start of the lift, and then the prefix and
the lift on the start of the smaller block, each through a closed pairing
without quiet stores: its further operations are selections and cuts. So every
correction of the composite after its start follows a selection up to cuts,
and the composite is replayed one for one on its realizations.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:41–48,654–656,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Instruction

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The operations of a segment are those of its end after its start. -/
theorem Segment.flatMap_instructions {Y I E : Endpoint source} (Q : Segment Y I E) :
    Q.changes.flatMap Change.instructions = E.instructions.drop I.path.length := by
  rw [← Q.expands, show I.path.length = I.instructions.length by simp [Endpoint.instructions],
    List.drop_left]

/-- A replay through a closed pairing without quiet stores keeps armed corrections. -/
theorem Retention.ReplayedBy.armed {X I E J K : Endpoint source} {p : Retention E K} {s : ℕ → ℕ}
    {q : Retention I J} {B : Segment X I E} {C : Segment X J K} (rep : p.ReplayedBy s q B C)
    (quiet : p.NoQuietStores) {a b : Bool} (h : a = true → b = true)
    (armed : ArmedCorrections a (B.changes.flatMap Change.instructions)) :
    ArmedCorrections b (C.changes.flatMap Change.instructions) := by
  obtain ⟨σ, along⟩ := rep
  exact ((along.paired quiet).armed (fun _ _ r => r.sameKind) h armed).1

/-- A list padded with a selection before each correction has its corrections
armed from any record. -/
theorem ArmedCorrections.padded : ∀ (a : Bool) (l : List Instruction),
    ArmedCorrections a (l.flatMap (fun i => if i.isAdjust then [.select, i] else [i]))
  | _, [] => trivial
  | a, i :: l => by
    rw [List.flatMap_cons, ArmedCorrections.append]
    cases hi : i.isAdjust
    · have ne : i ≠ .adjust := fun e => by rw [e] at hi; cases hi
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨fun e => absurd e ne, trivial⟩, ArmedCorrections.padded _ l⟩
    · have e : i = .adjust := (Instruction.isAdjust_iff i).mp hi
      subst e
      simp only [↓reduceIte]
      exact ⟨ArmedCorrections.select_adjust a, ArmedCorrections.padded _ l⟩

/-- The end of a calculation padded after a stage has its corrections after
that stage armed from any record. -/
theorem Endpoint.padAfter_armed (E : Endpoint source) (depth : ℕ) (h : depth ≤ E.instructions.length)
    (a : Bool) : ArmedCorrections a ((E.padAfter depth).instructions.drop depth) := by
  rw [Endpoint.padAfter_instructions, padInstructions_drop depth _ h]
  exact ArmedCorrections.padded a _

/-- Every correction of the bounded composite after its start follows a
selection up to cuts, when the prefix has its only correction after a selection
at its end and the corrections of the lift are armed from any record. -/
theorem bounded_composite_upToCuts {X W' X' U' D J I' V' : Endpoint source}
    {C : Segment X X W'} {VV : Segment W' U' D} {q₁ : Retention X X'} {R₁ : Segment X X' U'}
    {B : Segment D I' V'} {q₂ : Retention X' J} {R₂ : Segment X J I'}
    (shapeC : ∃ A : List Instruction, (∀ q ∈ A, q ≠ .adjust) ∧
      W'.instructions.drop X.path.length = A ++ [.select, .adjust])
    (armedV : ∀ a, ArmedCorrections a (D.instructions.drop U'.path.length))
    (rep₁ : VV.retention.ReplayedBy VV.clock q₁ C R₁) (quietV : VV.retention.NoQuietStores)
    (rep₂ : B.retention.ReplayedBy B.clock q₂ (R₁.extend VV.suffix) R₂)
    (quietB : B.retention.NoQuietStores) :
    SelectsBeforeCorrectionsUpToCuts (I'.instructions.drop J.path.length) := by
  obtain ⟨A₀, noAdj, hA⟩ := shapeC
  have armedC : ArmedCorrections false (C.changes.flatMap Change.instructions) := by
    rw [C.flatMap_instructions, hA, ArmedCorrections.append]
    exact ⟨ArmedCorrections.of_no_adjust noAdj, ArmedCorrections.select_adjust _⟩
  have armed₁ := rep₁.armed quietV (fun h => h) armedC
  have le : X'.path.length ≤ U'.instructions.length := by
    have hl : U'.instructions.length = U'.path.length := by simp [Endpoint.instructions]
    rw [hl]
    rcases R₁.earlier with rfl | ⟨r,hr,rfl⟩
    · rfl
    · exact (U'.ordered.length_before hr).le
  have armedW : ArmedCorrections false ((R₁.extend VV.suffix).changes.flatMap Change.instructions) := by
    rw [(R₁.extend VV.suffix).flatMap_instructions, ← VV.expands, List.drop_append_of_le_length le,
      ← R₁.flatMap_instructions, ArmedCorrections.append]
    refine ⟨armed₁, ?_⟩
    rw [VV.flatMap_instructions]
    exact armedV _
  have armed₂ := rep₂.armed quietB (fun h => h) armedW
  rw [R₂.flatMap_instructions] at armed₂
  exact armed₂.upToCuts

#print axioms Segment.flatMap_instructions
#print axioms Retention.ReplayedBy.armed
#print axioms ArmedCorrections.padded
#print axioms Endpoint.padAfter_armed
#print axioms bounded_composite_upToCuts

end Hilbert16.CleanRoom
