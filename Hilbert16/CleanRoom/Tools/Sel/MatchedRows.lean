import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AllSites
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CallDepth
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CorrespondingSites
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionMatch
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MatchedRows
import Hilbert16.CleanRoom.MatchedSites
import Hilbert16.CleanRoom.MatchedSublist
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PlacedCalls
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedInstructions
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.InstructionMatch
import Hilbert16.CleanRoom.Tools.Sel.LogTransport
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.TrialGeometry
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # Simultaneous comparison of instructions and analytic arguments, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,310–332,408–423,474–493`.  -/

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

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

namespace LiftRequest

def matchedRowsSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (V : Segment X I E) (slot : ℕ → ℕ)
    (pw order accuracy : ℕ) (extra : List AnalyticProfile)
    (xs : List (Position source (D.n + D.k))) (ys : List (Position source (E.n + E.k))) : Prop :=
  matchedSublist (R.instructionMatchSel fr V slot pw order accuracy) xs ys ∧
  (R.mode.fresh = 1 → AnalyticSite.corresponds R.mode.baseValue extra
    (xs.flatMap Position.sites) (ys.flatMap Position.sites))

namespace matchedRowsSel

theorem empty (none : ys.flatMap Position.sites = []) :
    R.matchedRowsSel fr V slot pw order accuracy [] [] ys :=
  ⟨matchedSublist.nil _ _, fun _ => by rw [none]; exact AnalyticSite.corresponds.nil⟩

theorem append (one : R.matchedRowsSel fr V slot pw order accuracy extra xs ys)
    (two : R.matchedRowsSel fr V slot pw order accuracy next xs' ys') :
    R.matchedRowsSel fr V slot pw order accuracy (extra ++ next) (xs ++ xs') (ys ++ ys') := by
  refine ⟨one.1.append two.1, fun thick => ?_⟩
  rw [List.flatMap_append, List.flatMap_append]
  exact (one.2 thick).append (two.2 thick)

theorem append_plain (one : R.matchedRowsSel fr V slot pw order accuracy extra xs ys)
    (two : R.matchedRowsSel fr V slot pw order accuracy [] xs' ys') :
    R.matchedRowsSel fr V slot pw order accuracy extra (xs ++ xs') (ys ++ ys') := by
  simpa only [List.append_nil] using one.append two

theorem active (one : R.matchedRowsSel fr V slot pw order accuracy extra xs ys) :
    R.matchedRowsSel fr V slot pw order accuracy extra (xs.filter Position.storeOrSolve) ys := by
  refine ⟨one.1.smaller (List.filter_sublist ..), fun thick => ?_⟩
  rw [Position.active_sites]
  exact one.2 thick

theorem solve (link : R.instructionMatchSel fr V slot pw order accuracy q w)
    (left : q.instruction.writesSlot = none) (right : w.instruction.writesSlot = none) :
    R.matchedRowsSel fr V slot pw order accuracy [] [q] [w] := by
  refine ⟨matchedSublist.singleton link, fun _ => ?_⟩
  simp only [List.flatMap_cons, List.flatMap_nil, q.no_sites left, w.no_sites right, List.nil_append]
  exact AnalyticSite.corresponds.nil

theorem store {f : q.before.Expression} {g : W.Expression}
    (link : R.instructionMatchSel fr V slot pw order accuracy q w)
    (path : q ∈ D.path) (old : q.instruction = .absorb f)
    (before : w.before = W) (step : w.instruction = .absorb g)
    (calls : R.placedCalls extra f g) :
    R.matchedRowsSel fr V slot pw order accuracy extra [q] [w] := by
  subst W
  refine ⟨matchedSublist.singleton link, fun thick => ?_⟩
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, (q.store_sites f old).1,
    (w.store_sites g step).1]
  exact calls thick (D.history.chain.valid_stores q path f old).1

end matchedRowsSel

end LiftRequest

end Hilbert16.CleanRoom

#print axioms Hilbert16.CleanRoom.LiftRequest.matchedRowsSel.empty
#print axioms Hilbert16.CleanRoom.LiftRequest.matchedRowsSel.append
#print axioms Hilbert16.CleanRoom.LiftRequest.matchedRowsSel.append_plain
#print axioms Hilbert16.CleanRoom.LiftRequest.matchedRowsSel.active
#print axioms Hilbert16.CleanRoom.LiftRequest.matchedRowsSel.solve
#print axioms Hilbert16.CleanRoom.LiftRequest.matchedRowsSel.store
