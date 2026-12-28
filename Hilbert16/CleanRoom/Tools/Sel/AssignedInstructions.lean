import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AssignedInstructions
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.InstructionMatch
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.Retest.PrefixSupport
/-! # The assigned instructions on an extended history, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,310–332,425–435`.  -/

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

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem instructionMatchSel.of_store
    {p : CommonInputs q.before W R.mode.fresh} {f : q.before.Expression} {g : W.Expression}
    (keep : p.retains) (store : q.instruction = .absorb f)
    (before : w.before = W) (step : w.instruction = .absorb g)
    (next : slot (q.before.d + 1) = W.d + 1)
    (matched_sel : R.matchedFormulaSel fr V slot pw order accuracy p f g
      {γ | γ ∈ (f.exposed q.before.instructions).exponents ∧
        exponentOfCoordinates q.before.m γ < 0}) :
    R.instructionMatchSel fr V slot pw order accuracy q w := by
  subst W
  constructor
  · intro f' eq
    rw [store] at eq
    obtain rfl : f = f' := by cases eq; rfl
    exact ⟨next, g, p, step, keep, matched_sel⟩
  · intro _ _ _ _ _ _ eq
    rw [store] at eq
    cases eq

theorem instructionMatchSel.of_solve
    {l d l' d' s : ℕ} {b : Space l} {b' : Space l'} {v : Space s}
    {idx : Fin s → Fin (d + 1)} {idx' : Fin s → Fin (d' + 1)}
    (solve : q.instruction = .solve b v idx) (step : w.instruction = .solve b' v idx')
    (same : ∀ j, (idx' j).val = slot (idx j).val) :
    R.instructionMatchSel fr V slot pw order accuracy q w := by
  constructor
  · intro _ eq
    rw [solve] at eq
    cases eq
  · intro a d t c u k eq
    rw [solve] at eq
    cases eq
    exact ⟨_, _, b', idx', step, same⟩

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.instructionMatchSel.of_store
#print axioms Hilbert16.CleanRoom.LiftRequest.instructionMatchSel.of_solve
