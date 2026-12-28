import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.CallMatch
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.CollectedOrder
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExposedCalls
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MatchSyntax
import Hilbert16.CleanRoom.MatchedSublist
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.CallMatch
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.Retest.PrefixSupport
/-! # The corresponding operands in one replayed store, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–332,452–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {p : CommonInputs U E R.mode.fresh} {V : Segment X I Z} {slot : ℕ → ℕ}
  {f g : U.Expression} {v z : E.Expression} {S T' : Set (Space U.m)}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

namespace LiftRequest

def matchedFormulaSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (V : Segment X I Z)
    (slot : ℕ → ℕ) (pw order accuracy : ℕ) (p : CommonInputs U E R.mode.fresh)
    (f : U.Expression) (g : E.Expression) (S : Set (Space U.m)) : Prop :=
  Nonempty (R.OperandSel fr V slot R.ambientReferenceTransverse pw order accuracy p f g) ∧
  matchedSublist (R.callMatchSel fr V U E pw order accuracy) f.calls g.calls ∧
  (∀ j, f.readsSlot j → Factors.named U.m U.instructions j = none → g.readsSlot (slot j)) ∧
  ∀ γ ∈ S, exponentOfCoordinates U.m γ < 0 →
    ∃ (δ : Space E.m) (H : E.Expression), g.usesFactor δ H ∧
      R.correctsSel fr V R.ambientReferenceTransverse pw order accuracy p γ δ H

theorem matchedFormulaSel.factor (matchF : R.matchedFormulaSel fr V slot pw order accuracy p f v S)
    (sub : v.pieces ⊆ z.pieces) (γ : Space U.m) (mem : γ ∈ S)
    (neg : exponentOfCoordinates U.m γ < 0) :
    ∃ (δ : Space E.m) (H : E.Expression), z.usesFactor δ H ∧
      R.correctsSel fr V R.ambientReferenceTransverse pw order accuracy p γ δ H := by
  obtain ⟨δ, H, seen, correct⟩ := matchF.2.2.2 γ mem neg
  exact ⟨δ, H, seen.of_pieces sub, correct⟩

theorem matchedFormulaSel.distribute
    (many : 2 ≤ ((f.mul g).exposed U.instructions).factorCount)
    (terms : R.matchedFormulaSel fr V slot pw order accuracy p
      ((f.mul g).exposed U.instructions).collected v S) :
    R.matchedFormulaSel fr V slot pw order accuracy p (f.mul g) v S := by
  obtain ⟨⟨op⟩, calls, uses, paid⟩ := terms
  refine ⟨⟨.storedProduct many (.collect many op)⟩, ?_, ?_, paid⟩
  · exact (f.mul g).calls_distributed (Factors.named U.m U.instructions) calls
      (fun a b => callMatchSel.expose a b)
  · intro j read unnamed
    exact uses j (PacketFormula.reads_collected _ _
      ((f.mul g).reads_expose _ j unnamed read)) unnamed

theorem matchedFormulaSel.add (left : R.matchedFormulaSel fr V slot pw order accuracy p f v S)
    (right : R.matchedFormulaSel fr V slot pw order accuracy p g z T') :
    R.matchedFormulaSel fr V slot pw order accuracy p (.add f g) (.add v z) (S ∪ T') := by
  refine ⟨⟨.add left.1.some right.1.some⟩, left.2.1.append right.2.1, ?_, ?_⟩
  · intro j read unnamed
    exact Or.imp (fun h => left.2.2.1 j h unnamed) (fun h => right.2.2.1 j h unnamed) read
  · intro γ mem neg
    rcases mem with l | r
    · exact left.factor (z := .add v z) (fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx)) γ l neg
    · exact right.factor (z := .add v z) (fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _ hx)) γ r neg

theorem matchedFormulaSel.mul (sep : separated f g)
    (left : R.matchedFormulaSel fr V slot pw order accuracy p f v S)
    (right : R.matchedFormulaSel fr V slot pw order accuracy p g z T') :
    R.matchedFormulaSel fr V slot pw order accuracy p (.mul f g) (.mul v z) (S ∪ T') := by
  refine ⟨⟨.mul sep left.1.some right.1.some⟩, left.2.1.append right.2.1, ?_, ?_⟩
  · intro j read unnamed
    exact Or.imp (fun h => left.2.2.1 j h unnamed) (fun h => right.2.2.1 j h unnamed) read
  · intro γ mem neg
    rcases mem with l | r
    · exact left.factor (z := .mul v z) (fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx)) γ l neg
    · exact right.factor (z := .mul v z) (fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _ hx)) γ r neg

theorem matchedFormulaSel.deriv (i : Fin U.n)
    (arg : R.matchedFormulaSel fr V slot pw order accuracy p f v S) :
    R.matchedFormulaSel fr V slot pw order accuracy p (.deriv i f) (.deriv (p.ordinary i) v) S :=
  ⟨⟨.deriv i arg.1.some⟩, arg.2.1, arg.2.2.1, arg.factor (fun _ => List.mem_cons_of_mem _)⟩

theorem matchedFormulaSel.freeDeriv (i : Fin U.k)
    (arg : R.matchedFormulaSel fr V slot pw order accuracy p f v S) :
    R.matchedFormulaSel fr V slot pw order accuracy p (.freeDeriv i f)
      (.freeDeriv (Fin.cast p.free.symm i) v) S :=
  ⟨⟨.freeDeriv i arg.1.some⟩, arg.2.1, arg.2.2.1, arg.factor (fun _ => List.mem_cons_of_mem _)⟩

end LiftRequest

end Hilbert16.CleanRoom

#print axioms Hilbert16.CleanRoom.LiftRequest.matchedFormulaSel.factor
#print axioms Hilbert16.CleanRoom.LiftRequest.matchedFormulaSel.distribute
#print axioms Hilbert16.CleanRoom.LiftRequest.matchedFormulaSel.add
#print axioms Hilbert16.CleanRoom.LiftRequest.matchedFormulaSel.mul
#print axioms Hilbert16.CleanRoom.LiftRequest.matchedFormulaSel.deriv
#print axioms Hilbert16.CleanRoom.LiftRequest.matchedFormulaSel.freeDeriv
