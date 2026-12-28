import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.Tools.RetestedLogUnit
import Hilbert16.Retest.PrefixSupport
/-! # The stores of a retested promotion

The first store keeps the original affine log operation on the
retained arguments. The second keeps the signed transverse
coordinate equation and its first store as the right operand.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:103–115,138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Replacement

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open PacketFormula

variable {d n m k : ℕ}

/-- The stores and solve of a promotion with its actual logarithmic
operation retained on the chart. -/
def promotionOn (d : ℕ) (b : Space n) (p : Promotion n m k) (u : RetestedLogUnit (n+1))
    (c : Option (PacketFormula d (n+1) m k)) : List Instruction :=
  .absorb ((u.width p.exponent p.strict).corrected c).formula :: (promotion d b p c).tail

/-- The original full-arity operation gives the original recipe. -/
theorem promotionOn_original (b : Space n) (p : Promotion n m k)
    (c : Option (PacketFormula d (n+1) m k)) :
    promotionOn d b p (RetestedLogUnit.original p.constant p.remainder) c = promotion d b p c := rfl

/-- The literal width store has the numerical value of the original
promotion width when the affine remainder data agree. -/
theorem promotionOn_value (p : Promotion n m k) (u : RetestedLogUnit (n+1))
    (linear : u.remainder = p.remainder) (constant : u.constant = p.constant)
    (c : Option (PacketFormula d (n+1) m k)) (base : Fin d → Space ((n+1)+k) → ℝ)
    (scale : Space ((n+1)+k) → Space m) :
    ((u.width p.exponent p.strict).corrected c).formula.eval base scale =
      (p.width.corrected c).formula.eval base scale := by
  simpa only [linear,constant,Promotion.width] using
    u.width_formula_eval p.exponent p.strict c base scale

/-- The signed transverse equation is mapped to the same equation
on the enlarged ordinary tuple. The retained physical coordinate
and the first new scalar stay the last entries. -/
theorem promotion_equation_map {N M K : ℕ} (ε : Bool)
    (o : Fin (n+1) → Fin (N+1)) (s : Fin (d+1) → Fin (d+1)) (f : Fin k → Fin K)
    (z : Space m → Space M) (axis : o (Fin.last n) = Fin.last N) (width : s (Fin.last d) = Fin.last d) :
    (PacketFormula.diff (.ordinary (Fin.last n))
      (.mul (.const (lateralSign ε)) (.base (Fin.last d))) :
      PacketFormula (d+1) (n+1) m k).map s o f z =
    .diff (.ordinary (Fin.last N)) (.mul (.const (lateralSign ε)) (.base (Fin.last d))) := by
  simp only [PacketFormula.diff,PacketFormula.map,axis,width]

#print axioms promotionOn_original
#print axioms promotionOn_value
#print axioms promotion_equation_map

end Hilbert16.CleanRoom.Replacement
