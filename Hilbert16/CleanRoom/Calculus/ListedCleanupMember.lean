import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.SolvedList
/-! # The finite operands of a listed cleanup

Each equation and the selected scalar contribute exactly the zero-prefix
transitions read on their own requests.
Source: `04-calculus.tex:223–241,494–537,839–855,1005–1086`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

open Classical in
/-- The sublist of an old request used by the trimmed reader. -/
def zeroPrefixTransitions (cuts : List (TransitionRequest m)) : List (TransitionRequest m) :=
  cuts.filter fun t => decide (t.prefixValues = 0)

theorem mem_zeroPrefixTransitions {cuts : List (TransitionRequest m)} {t : TransitionRequest m} :
    t ∈ zeroPrefixTransitions cuts ↔ t ∈ cuts ∧ t.prefixValues = 0 := by
  classical
  simp only [zeroPrefixTransitions, List.mem_filter, decide_eq_true_eq]

/-- The cleaned scalar, when read, and the equations of one finite solve. -/
def CleanupMember (q : ℕ) (clean : Bool) :=
  {i : Option (Fin q) // i = none → clean = true}

noncomputable instance (q : ℕ) (clean : Bool) : Fintype (CleanupMember q clean) := by
  classical
  unfold CleanupMember
  infer_instance

namespace CleanupMember

variable {clean : Bool}

/-- The original core whose canonical cleanup is read. -/
def core (S : RealSquarePacketSystem P) (K : PacketCore Tag F (n + q) (Fin.append b u))
    (i : CleanupMember q clean) : PacketCore Tag F (n + q) (Fin.append b u) :=
  i.val.elim K S.tuple.core

/-- Each operand uses the demand addressed to its own list member. -/
def oldIndex (e : Fin v) (equations : Fin q → Fin v) (i : CleanupMember q clean) : Fin v :=
  i.val.elim e equations

/-- The selected cleanup cores can all be read as members of the
actual old list. -/
theorem oldIndex_atlas {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {old : Fin v → FrameAtom Ko}
    (e : Fin v) (equations : Fin q → Fin v)
    (atlas : ∀ r, (old (equations r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (i : CleanupMember q clean) :
    (old (i.oldIndex e equations)).core.toPacketAtlas = (i.core S (old e).core).toPacketAtlas := by
  obtain ⟨index, valid⟩ := i
  cases index with
  | none => rfl
  | some r =>
    change (old (equations r)).core.toPacketAtlas = (S.tuple.core r).toPacketAtlas
    rw [S.equations r]
    exact atlas r

/-- The selected transition list is exactly the zero-prefix part. -/
def cuts (need : Fin v → PacketRequest m (n + q) k (Fin.append b u))
    (e : Fin v) (equations : Fin q → Fin v) (i : CleanupMember q clean) : List (TransitionRequest m) :=
  zeroPrefixTransitions (need (i.oldIndex e equations)).transitions

/-- A cleanup core selected for this proof is positive. -/
theorem positive (K : PacketCore Tag F (n + q) (Fin.append b u))
    (main : clean = true → K.tree.array.IsPositive) (i : CleanupMember q clean) :
    (i.core S K).tree.array.IsPositive := by
  obtain ⟨index, valid⟩ := i
  cases index with
  | none => exact main (valid rfl)
  | some r =>
    change (S.tuple.core r).tree.array.IsPositive
    rw [S.equations r]
    exact P.positive r

end CleanupMember

#print axioms CleanupMember.oldIndex_atlas

end Hilbert16.CleanRoom.Series
