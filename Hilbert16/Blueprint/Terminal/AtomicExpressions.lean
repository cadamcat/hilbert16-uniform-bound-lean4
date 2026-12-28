import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
/-! # Polynomial residuals after terminal denominator and root clearing -/

noncomputable section

namespace Hilbert16.Blueprint

/-- After adding argument copies and clearing declared denominators and
roots, each residual is polynomial in these atoms. Analytic operations
have independent bounded coordinate arguments.
Source: 11-counting.tex:704–778,838–879. -/
inductive TerminalAtom {D calls : ℕ} (P : Fin calls → PrimitiveCall D) where
  | coordinate (j : Fin D)
  | primitive (j : Fin calls) (word : List (Fin (P j).argumentCount))
  | affineExponential (constant : ℝ) (coefficient : Space D)
  | ordinaryAnalytic (a : ℕ) (op : BoundedAnalyticOperation a) (slot : Fin a → Fin D)

namespace TerminalAtom

variable {D calls : ℕ} {P : Fin calls → PrimitiveCall D}

def expression : TerminalAtom P → TerminalExpression P
  | .coordinate j => .coordinate j
  | .primitive j word => .primitive j word
  | .affineExponential c a => .affineExponential c a
  | .ordinaryAnalytic a op slot => .analytic a op (fun j => .coordinate (slot j))

def eval (a : TerminalAtom P) : Space D → ℝ := a.expression.eval

def RegularAt (a : TerminalAtom P) : Space D → Prop := a.expression.RegularAt

end TerminalAtom

/-- Real constants make the reality of the finite residual compilation
explicit; no inverse or root remains in this polynomial grammar.
Source: 11-counting.tex:838–879. -/
inductive RealPacketPolynomial (s : ℕ) where
  | constant (c : ℝ)
  | input (i : Fin s)
  | add (p q : RealPacketPolynomial s)
  | mul (p q : RealPacketPolynomial s)

namespace RealPacketPolynomial

def eval {s : ℕ} : RealPacketPolynomial s → Space s → ℝ
  | .constant c => fun _ => c
  | .input i => fun x => x i
  | .add p q => fun x => p.eval x + q.eval x
  | .mul p q => fun x => p.eval x * q.eval x

def complex {s : ℕ} : RealPacketPolynomial s → PacketPolynomial s
  | .constant c => .constant (c : ℂ)
  | .input i => .input i
  | .add p q => .add p.complex q.complex
  | .mul p q => .mul p.complex q.complex

def terminal {D calls s : ℕ} {P : Fin calls → PrimitiveCall D}
    (atoms : Fin s → TerminalAtom P) : RealPacketPolynomial s → TerminalExpression P
  | .constant c => .constant c
  | .input i => (atoms i).expression
  | .add p q => .add (p.terminal atoms) (q.terminal atoms)
  | .mul p q => .mul (p.terminal atoms) (q.terminal atoms)

theorem complex_eval {s : ℕ} (p : RealPacketPolynomial s) (x : Space s) :
    p.complex.eval (fun i => (x i : ℂ)) = (p.eval x : ℂ) := by
  induction p with
  | constant c => rfl
  | input i => rfl
  | add p q hp hq => simp only [complex, PacketPolynomial.eval, hp, hq, eval, Complex.ofReal_add]
  | mul p q hp hq => simp only [complex, PacketPolynomial.eval, hp, hq, eval, Complex.ofReal_mul]

theorem terminal_eval {D calls s : ℕ} {P : Fin calls → PrimitiveCall D}
    (atoms : Fin s → TerminalAtom P) (p : RealPacketPolynomial s) (x : Space D) :
    (p.terminal atoms).eval x = p.eval (fun i => (atoms i).eval x) := by
  induction p with
  | constant c => rfl
  | input i => rfl
  | add p q hp hq => simp only [terminal, TerminalExpression.eval, eval, hp, hq]
  | mul p q hp hq => simp only [terminal, TerminalExpression.eval, eval, hp, hq]

end RealPacketPolynomial

#print axioms RealPacketPolynomial.complex_eval
#print axioms RealPacketPolynomial.terminal_eval

end Hilbert16.Blueprint
