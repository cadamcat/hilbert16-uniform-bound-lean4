import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # A single assignment of all replayed store and solve positions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)

/-- A store writes exactly the assigned slot. Its operand tree
is checked on the actual independent inputs before this instruction.
Source: `05-elimination.tex:264–332,452–493`. -/
def storeAt (V : Segment X I E) (slot : ℕ → ℕ)
    (ρ : ℕ → ℝ) (power order accuracy : ℕ)
    (q : Position source (D.n + D.k)) (s : Position source (E.n + E.k))
    (f : q.before.Expression) : Prop :=
  let U := q.before
  let W := s.before
  slot (U.d + 1) = W.d + 1 ∧
  ∃ (g : W.Expression) (p : CommonInputs U W R.mode.fresh),
    s.instruction = .absorb g ∧ p.retains ∧ Nonempty (R.Operand V slot ρ power order accuracy p f g)

/-- All base indices and all stored formulas share one strictly
increasing slot map. It starts with the actual reverse polynomials
of the original slots. Each selected component of a subsequent
square reads its own assigned slot. New helper stores may intervene.
Source: `05-elimination.tex:254–281,310–332,452–493`. -/
def operands (V : Segment X I E) (ρ : ℕ → ℝ) (N : ℕ → ℕ)
    (order accuracy : ℕ) : Prop :=
  ∃ slot : ℕ → ℕ, StrictMono slot ∧
    (∀ i ≤ J.d, slot i = I.d + 1 + i) ∧
    ∀ a ≤ C.shape.length, ∀ q ∈ C.interval a,
      let targets := V.interval (V.shape.length - C.shape.length + a)
      (∀ f : q.before.Expression, q.instruction = .absorb f →
        ∃ s ∈ targets, R.storeAt V slot ρ (N a) order accuracy q s f) ∧
      ∀ (l d t : ℕ) (b : Space l) (v : Space t) (idx : Fin t → Fin (d + 1)),
        q.instruction = .solve b v idx →
        ∃ s ∈ targets, ∃ (l' d' : ℕ) (b' : Space l') (idx' : Fin t → Fin (d' + 1)),
          s.instruction = .solve b' v idx' ∧
          ∀ j, (idx' j).val = slot (idx j).val

#print axioms storeAt
#print axioms operands

end Hilbert16.CleanRoom.LiftRequest
