import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AllSites
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AssignedInstructions
import Hilbert16.CleanRoom.CallDepth
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CorrespondingSites
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionMatch
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MatchedSites
import Hilbert16.CleanRoom.MatchedSublist
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PlacedCalls
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
/-! # Simultaneous comparison of instructions and analytic arguments

The required stores and solves form an ordered sublist. The
ordinary argument comparison also accounts for all analytic
operations occurring in the larger list.
Source: `05-elimination.tex:264–281,310–332,408–423,474–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r N order accuracy pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {slot : ℕ → ℕ} {extra next : List AnalyticProfile}
  {xs xs' : List (Position source (D.n + D.k))}
  {ys ys' : List (Position source (E.n + E.k))}
  {q : Position source (D.n + D.k)} {w : Position source (E.n + E.k)}

theorem Position.no_sites (q : Position source N) (none : q.instruction.writesSlot = Option.none) :
    q.sites = [] := by
  unfold sites
  split
  · next h =>
    obtain ⟨f, eq⟩ := h
    rw [eq] at none
    cases none
  · rfl

theorem Position.active_sites (xs : List (Position source N)) :
    (xs.filter Position.storeOrSolve).flatMap Position.sites = xs.flatMap Position.sites := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    by_cases active : q.storeOrSolve
    · simp only [List.filter_cons, active, ite_true, List.flatMap_cons, ih]
    · have none : q.instruction.writesSlot = Option.none := by
        cases eq : q.instruction.writesSlot with
        | none => rfl
        | some => exact False.elim (active (q.active_store eq))
      simp only [List.filter_cons, ite_eq_right active, List.flatMap_cons, ih,
        q.no_sites none, List.nil_append]

namespace LiftRequest

def matchedRows (R : LiftRequest X I L) (V : Segment X I E) (slot : ℕ → ℕ)
    (pw order accuracy : ℕ) (extra : List AnalyticProfile)
    (xs : List (Position source (D.n + D.k))) (ys : List (Position source (E.n + E.k))) : Prop :=
  matchedSublist (R.instructionMatch V slot pw order accuracy) xs ys ∧
  (R.mode.fresh = 1 → AnalyticSite.corresponds R.mode.baseValue extra
    (xs.flatMap Position.sites) (ys.flatMap Position.sites))

namespace matchedRows

theorem empty (none : ys.flatMap Position.sites = []) :
    R.matchedRows V slot pw order accuracy [] [] ys :=
  ⟨matchedSublist.nil _ _, fun _ => by rw [none]; exact AnalyticSite.corresponds.nil⟩

theorem append (one : R.matchedRows V slot pw order accuracy extra xs ys)
    (two : R.matchedRows V slot pw order accuracy next xs' ys') :
    R.matchedRows V slot pw order accuracy (extra ++ next) (xs ++ xs') (ys ++ ys') := by
  refine ⟨one.1.append two.1, fun thick => ?_⟩
  rw [List.flatMap_append, List.flatMap_append]
  exact (one.2 thick).append (two.2 thick)

theorem append_plain (one : R.matchedRows V slot pw order accuracy extra xs ys)
    (two : R.matchedRows V slot pw order accuracy [] xs' ys') :
    R.matchedRows V slot pw order accuracy extra (xs ++ xs') (ys ++ ys') := by
  simpa only [List.append_nil] using one.append two

theorem active (one : R.matchedRows V slot pw order accuracy extra xs ys) :
    R.matchedRows V slot pw order accuracy extra (xs.filter Position.storeOrSolve) ys := by
  refine ⟨one.1.smaller (List.filter_sublist ..), fun thick => ?_⟩
  rw [Position.active_sites]
  exact one.2 thick

theorem solve (link : R.instructionMatch V slot pw order accuracy q w)
    (left : q.instruction.writesSlot = none) (right : w.instruction.writesSlot = none) :
    R.matchedRows V slot pw order accuracy [] [q] [w] := by
  refine ⟨matchedSublist.singleton link, fun _ => ?_⟩
  simp only [List.flatMap_cons, List.flatMap_nil, q.no_sites left, w.no_sites right, List.nil_append]
  exact AnalyticSite.corresponds.nil

theorem store {f : q.before.Expression} {g : W.Expression}
    (link : R.instructionMatch V slot pw order accuracy q w)
    (path : q ∈ D.path) (old : q.instruction = .absorb f)
    (before : w.before = W) (step : w.instruction = .absorb g)
    (calls : R.placedCalls extra f g) :
    R.matchedRows V slot pw order accuracy extra [q] [w] := by
  subst W
  refine ⟨matchedSublist.singleton link, fun thick => ?_⟩
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, (q.store_sites f old).1,
    (w.store_sites g step).1]
  exact calls thick (D.history.chain.valid_stores q path f old).1

#print axioms append
#print axioms active
#print axioms store
#print axioms solve

end matchedRows
end LiftRequest
end Hilbert16.CleanRoom
