import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.ExpressionGraphDefs
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Polynomials
/-! # Renaming retained coordinates of polynomial atoms -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.TerminalAtomicAssembly
open Set Hilbert16.Blueprint Hilbert16.RawPacketCovers

variable {d calls e f : ℕ} {P : Fin calls → PrimitiveCall d}

def renameAtom (ι : Fin (d + e) → Fin (d + f)) :
    TerminalAtom (fun j => prefixCall e (P j)) →
      TerminalAtom (fun j => prefixCall f (P j))
  | .coordinate j => .coordinate (ι j)
  | .primitive j w => .primitive j w
  | .affineExponential c a => .affineExponential c
      (fun k => ∑ j, if ι j = k then a j else 0)
  | .ordinaryAnalytic a op slot => .ordinaryAnalytic a op (fun j => ι (slot j))

theorem renameAtom_eval (ι : Fin (d + e) → Fin (d + f))
    (hι : ∀ j, ι (Fin.castAdd e j) = Fin.castAdd f j)
    (a : TerminalAtom (fun j => prefixCall e (P j))) (z : Space (d + f)) :
    (renameAtom ι a).eval z = a.eval (fun j => z (ι j)) := by
  cases a with
  | coordinate j => rfl
  | primitive j w =>
    change independentJet w (P j).primitive.kernel.transfer _ =
      independentJet w (P j).primitive.kernel.transfer _
    congr 1
    funext k
    change z (Fin.castAdd f ((P j).slot k)) = z (ι (Fin.castAdd e ((P j).slot k)))
    rw [hι]
  | affineExponential c a =>
    change Real.exp (c + ∑ k, (∑ j, if ι j = k then a j else 0) * z k) = _
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp [TerminalAtom.eval, TerminalAtom.expression, TerminalExpression.eval]
  | ordinaryAnalytic a op slot => rfl

theorem renameAtom_regular (ι : Fin (d + e) → Fin (d + f))
    (hι : ∀ j, ι (Fin.castAdd e j) = Fin.castAdd f j)
    (a : TerminalAtom (fun j => prefixCall e (P j))) (z : Space (d + f)) :
    (renameAtom ι a).RegularAt z ↔ a.RegularAt (fun j => z (ι j)) := by
  cases a with
  | coordinate j => rfl
  | primitive j w =>
    change ((P j).arguments (fun k => z (Fin.castAdd f k))) ∈ _ ↔ _
    have heq : (fun k => z (Fin.castAdd f k)) =
        (fun k => z (ι (Fin.castAdd e k))) := by funext k; rw [hι]
    rw [heq]
    rfl
  | affineExponential c a => rfl
  | ordinaryAnalytic a op slot => rfl

namespace AtomPolynomial

def rename (ι : Fin (d + e) → Fin (d + f)) :
    AtomPolynomial (fun j => prefixCall e (P j)) →
      AtomPolynomial (fun j => prefixCall f (P j))
  | .constant c => .constant c
  | .atom a => .atom (renameAtom ι a)
  | .add p q => .add (rename ι p) (rename ι q)
  | .mul p q => .mul (rename ι p) (rename ι q)

theorem rename_eval (ι : Fin (d + e) → Fin (d + f))
    (hι : ∀ j, ι (Fin.castAdd e j) = Fin.castAdd f j)
    (p : AtomPolynomial (fun j => prefixCall e (P j))) (z : Space (d + f)) :
    (p.rename ι).eval z = p.eval (fun j => z (ι j)) := by
  induction p with
  | constant c => rfl
  | atom a => exact renameAtom_eval ι hι a z
  | add p q hp hq => simp only [rename, eval, hp, hq]
  | mul p q hp hq => simp only [rename, eval, hp, hq]

theorem rename_regular (ι : Fin (d + e) → Fin (d + f))
    (hι : ∀ j, ι (Fin.castAdd e j) = Fin.castAdd f j)
    (p : AtomPolynomial (fun j => prefixCall e (P j))) (z : Space (d + f)) :
    (p.rename ι).RegularAt z ↔ p.RegularAt (fun j => z (ι j)) := by
  induction p with
  | constant c => rfl
  | atom a => exact renameAtom_regular ι hι a z
  | add p q hp hq | mul p q hp hq => simp only [rename, RegularAt, hp, hq]

end AtomPolynomial
end Hilbert16.RawPackets.TerminalAtomicAssembly
