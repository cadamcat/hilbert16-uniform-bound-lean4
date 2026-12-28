import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaStep
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionMatch
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.MatchSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PairedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.Retest.PrefixSupport
/-! # The assigned instructions on an extended history

At the end of the list a preceding pair is tested with the
final assignment. Subsequent steps have changed neither its
stored formula nor the order of its equations.
Source: `05-elimination.tex:264–281,310–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw t : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {slot time : ℕ → ℕ} {dim : I.k = O.k}
  {q : Position source (D.n + D.k)} {w : Position source (E.n + E.k)}

theorem liftedThrough.continuation
    (lift : R.liftedThrough V dim time R.ambientReferenceTransverse pw order accuracy t)
    (start : O.Earlier W) (tail : W.Earlier E) : R.continuation V W pw := by
  obtain ⟨_, _, _, ordered, _, init, _, stable, _⟩ := lift
  refine ⟨⟨t, ordered⟩, tail, O, dim, init, start, ?_⟩
  rw [ordered.1]
  exact stable

theorem instructionMatch.of_store
    {p : CommonInputs q.before W R.mode.fresh} {f : q.before.Expression} {g : W.Expression}
    (keep : p.retains) (store : q.instruction = .absorb f)
    (before : w.before = W) (step : w.instruction = .absorb g)
    (next : slot (q.before.d + 1) = W.d + 1)
    (matched : R.matchedFormula V slot pw order accuracy p f g
      {γ | γ ∈ (f.exposed q.before.instructions).exponents ∧
        exponentOfCoordinates q.before.m γ < 0}) :
    R.instructionMatch V slot pw order accuracy q w := by
  subst W
  constructor
  · intro f' eq
    rw [store] at eq
    obtain rfl : f = f' := by cases eq; rfl
    exact ⟨next, g, p, step, keep, matched⟩
  · intro _ _ _ _ _ _ eq
    rw [store] at eq
    cases eq

theorem instructionMatch.of_solve
    {l d l' d' s : ℕ} {b : Space l} {b' : Space l'} {v : Space s}
    {idx : Fin s → Fin (d + 1)} {idx' : Fin s → Fin (d' + 1)}
    (solve : q.instruction = .solve b v idx) (step : w.instruction = .solve b' v idx')
    (same : ∀ j, (idx' j).val = slot (idx j).val) :
    R.instructionMatch V slot pw order accuracy q w := by
  constructor
  · intro _ eq
    rw [solve] at eq
    cases eq
  · intro a d t c u k eq
    rw [solve] at eq
    cases eq
    exact ⟨_, _, b', idx', step, same⟩

#print axioms liftedThrough.continuation
#print axioms instructionMatch.of_store
#print axioms instructionMatch.of_solve

end Hilbert16.CleanRoom.LiftRequest
