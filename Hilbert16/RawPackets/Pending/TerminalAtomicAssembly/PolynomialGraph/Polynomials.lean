import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.ExpressionGraphDefs
/-! # Finite polynomials in terminal atoms -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.TerminalAtomicAssembly
open Set Hilbert16.Blueprint Hilbert16.RawPacketCovers

inductive AtomPolynomial {d calls : ℕ} (P : Fin calls → PrimitiveCall d) where
  | constant (c : ℝ)
  | atom (a : TerminalAtom P)
  | add (p q : AtomPolynomial P)
  | mul (p q : AtomPolynomial P)

namespace AtomPolynomial
variable {d calls : ℕ} {P : Fin calls → PrimitiveCall d}
local instance : DecidableEq (TerminalAtom P) := Classical.decEq _

def eval : AtomPolynomial P → Space d → ℝ
  | .constant c => fun _ => c
  | .atom a => a.eval
  | .add p q => fun x => p.eval x + q.eval x
  | .mul p q => fun x => p.eval x * q.eval x

def RegularAt : AtomPolynomial P → Space d → Prop
  | .constant _ => fun _ => True
  | .atom a => a.RegularAt
  | .add p q | .mul p q => fun x => p.RegularAt x ∧ q.RegularAt x

def sub (p q : AtomPolynomial P) : AtomPolynomial P :=
  .add p (.mul (.constant (-1)) q)

@[simp] theorem eval_sub (p q : AtomPolynomial P) (x : Space d) :
    (p.sub q).eval x = p.eval x - q.eval x := by simp [sub, eval]; ring

theorem analyticAt_eval (p : AtomPolynomial P) {x : Space d} (h : p.RegularAt x) :
    AnalyticAt ℝ p.eval x := by
  induction p with
  | constant c => exact analyticAt_const
  | atom a => exact Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval a.expression h
  | add p q hp hq => exact (hp h.1).add (hq h.2)
  | mul p q hp hq => exact (hp h.1).mul (hq h.2)

def support : AtomPolynomial P → Finset (TerminalAtom P)
  | .constant _ => ∅
  | .atom a => {a}
  | .add p q | .mul p q => p.support ∪ q.support

theorem regular_support (p : AtomPolynomial P) {x : Space d} (h : p.RegularAt x) :
    ∀ a ∈ p.support, a.RegularAt x := by
  classical
  induction p with
  | constant c => simp [support]
  | atom a => simpa [support, RegularAt] using h
  | add p q hp hq | mul p q hp hq =>
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hp h.1 a ha
    · exact hq h.2 a ha

def toReal (S : Finset (TerminalAtom P))
    (index : {a // a ∈ S} → Fin (Fintype.card {a // a ∈ S}))
    (p : AtomPolynomial P) (h : p.support ⊆ S) :
    RealPacketPolynomial (Fintype.card {a // a ∈ S}) :=
  match p with
  | .constant c => .constant c
  | .atom a => .input (index ⟨a, h (by simp [support])⟩)
  | .add p q => .add (toReal S index p (Finset.Subset.trans Finset.subset_union_left h))
      (toReal S index q (Finset.Subset.trans Finset.subset_union_right h))
  | .mul p q => .mul (toReal S index p (Finset.Subset.trans Finset.subset_union_left h))
      (toReal S index q (Finset.Subset.trans Finset.subset_union_right h))

theorem toReal_eval (S : Finset (TerminalAtom P))
    (index : {a // a ∈ S} ≃ Fin (Fintype.card {a // a ∈ S}))
    (p : AtomPolynomial P) (h : p.support ⊆ S) (x : Space d) :
    (p.toReal S index h).eval (fun i => (index.symm i).val.eval x) = p.eval x := by
  induction p with
  | constant c => rfl
  | atom a => simp [toReal, RealPacketPolynomial.eval, eval]
  | add p q hp hq => simp only [toReal, RealPacketPolynomial.eval, eval, hp, hq]
  | mul p q hp hq => simp only [toReal, RealPacketPolynomial.eval, eval, hp, hq]

end AtomPolynomial
end Hilbert16.RawPackets.TerminalAtomicAssembly
