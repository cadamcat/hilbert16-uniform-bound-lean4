import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AssignedUses
import Hilbert16.CleanRoom.CallMatch
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.IntervalCover
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MatchSyntax
import Hilbert16.CleanRoom.MatchedSites
import Hilbert16.CleanRoom.MatchedSublist
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OperandPositions
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.WrittenSlot
import Hilbert16.Retest.PrefixSupport
/-! # Corresponding stores and solves in each interval

The equations read their actual assigned indices. Each earlier
store retains the full calculation on the corresponding pair
of charts. The list comparison preserves order and multiplicity
without assigning a store to a mere selection of points.
Source: `05-elimination.tex:254–281,310–332,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw N : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {slot : ℕ → ℕ}
  {q : Position source (D.n + D.k)} {w : Position source (E.n + E.k)}

def Position.storeOrSolve (q : Position source N) : Bool :=
  match q.instruction with
  | .absorb _ | .solve .. => true
  | _ => false

theorem Position.active_store (q : Position source N) {i : ℕ}
    (write : q.instruction.writesSlot = some i) : q.storeOrSolve := by
  unfold storeOrSolve
  cases eq : q.instruction <;> rw [eq] at write <;> first | rfl | skip
  all_goals cases write

theorem Position.active_solve (q : Position source N) (solve : q.instruction.solves) :
    q.storeOrSolve := by
  unfold storeOrSolve
  cases eq : q.instruction <;> rw [eq] at solve <;> first | rfl | exact False.elim solve

namespace LiftRequest

def instructionMatch (R : LiftRequest X I L) (V : Segment X I E) (slot : ℕ → ℕ)
    (pw order accuracy : ℕ) (q : Position source (D.n + D.k)) (w : Position source (E.n + E.k)) : Prop :=
  (∀ f : q.before.Expression, q.instruction = .absorb f →
    slot (q.before.d + 1) = w.before.d + 1 ∧
    ∃ (g : w.before.Expression) (p : CommonInputs q.before w.before R.mode.fresh),
      w.instruction = .absorb g ∧ p.retains ∧
        R.matchedFormula V slot pw order accuracy p f g
          {γ | γ ∈ (f.exposed q.before.instructions).exponents ∧
            exponentOfCoordinates q.before.m γ < 0}) ∧
  ∀ (l d t : ℕ) (b : Space l) (v : Space t) (idx : Fin t → Fin (d + 1)),
    q.instruction = .solve b v idx →
    ∃ (l' d' : ℕ) (b' : Space l') (idx' : Fin t → Fin (d' + 1)),
      w.instruction = .solve b' v idx' ∧ ∀ j, (idx' j).val = slot (idx j).val

def intervalMatch (R : LiftRequest X I L) (V : Segment X I E) (slot : ℕ → ℕ)
    (pw order accuracy : ℕ) : Prop :=
  ∀ a ≤ C.shape.length, matchedSublist (R.instructionMatch V slot pw order accuracy)
    ((C.interval a).filter Position.storeOrSolve) (V.interval (V.shape.length - C.shape.length + a))

theorem instructionMatch.store
    (pair : R.instructionMatch V slot pw order accuracy q w)
    (f : q.before.Expression) (store : q.instruction = .absorb f) :
    R.storeAt V slot R.ambientReferenceTransverse pw order accuracy q w f := by
  obtain ⟨index, g, p, step, keep, matched⟩ := pair.1 f store
  exact ⟨index, g, p, step, keep, matched.1⟩

theorem instructionMatch.assigned_store (pair : R.instructionMatch V slot pw order accuracy q w)
    (path : q ∈ D.path) {i : ℕ} (write : q.instruction.writesSlot = some i) :
    Position.assigned slot q w := by
  obtain ⟨_, _, f, eq, _⟩ := D.write_at_position q path i write
  obtain ⟨set, g, p, new, _, matched⟩ := pair.1 f eq
  unfold Position.assigned
  rw [eq, new]
  refine ⟨?_, matched.2.2.1⟩
  intro j hj
  obtain rfl : q.before.d + 1 = j := Option.some.inj hj
  rw [set]
  rfl

theorem instructionMatch.assigned_solve (pair : R.instructionMatch V slot pw order accuracy q w)
    (solve : q.instruction.solves) : w.instruction.solves ∧ Position.assigned slot q w := by
  cases eq : q.instruction with
  | solve b v idx =>
    obtain ⟨_, _, b', idx', next, same⟩ := pair.2 _ _ _ b v idx eq
    unfold Position.assigned
    rw [eq, next]
    refine ⟨trivial, (fun _ hj => by cases hj), ?_⟩
    rintro j ⟨i, rfl⟩ _
    exact ⟨i, same i⟩
  | _ => rw [eq] at solve; exact False.elim solve

#print axioms instructionMatch.store
#print axioms instructionMatch.assigned_store
#print axioms instructionMatch.assigned_solve

end LiftRequest
end Hilbert16.CleanRoom
