import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InstructionMatch
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.Retest.PrefixSupport
/-! # Corresponding stores and solves in each interval, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:254–281,310–332,439–493`.  -/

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

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

namespace LiftRequest

def instructionMatchSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (V : Segment X I E) (slot : ℕ → ℕ)
    (pw order accuracy : ℕ) (q : Position source (D.n + D.k)) (w : Position source (E.n + E.k)) : Prop :=
  (∀ f : q.before.Expression, q.instruction = .absorb f →
    slot (q.before.d + 1) = w.before.d + 1 ∧
    ∃ (g : w.before.Expression) (p : CommonInputs q.before w.before R.mode.fresh),
      w.instruction = .absorb g ∧ p.retains ∧
        R.matchedFormulaSel fr V slot pw order accuracy p f g
          {γ | γ ∈ (f.exposed q.before.instructions).exponents ∧
            exponentOfCoordinates q.before.m γ < 0}) ∧
  ∀ (l d t : ℕ) (b : Space l) (v : Space t) (idx : Fin t → Fin (d + 1)),
    q.instruction = .solve b v idx →
    ∃ (l' d' : ℕ) (b' : Space l') (idx' : Fin t → Fin (d' + 1)),
      w.instruction = .solve b' v idx' ∧ ∀ j, (idx' j).val = slot (idx j).val

end LiftRequest

end Hilbert16.CleanRoom


