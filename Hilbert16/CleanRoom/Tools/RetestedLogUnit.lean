import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.CleanRoom.LogPadding
/-! # The literal affine logarithmic unit of a retested recipe

A retest keeps the old analytic function and reindexes its ordinary
arguments. Its affine remainder is the zero extension into the new
ordinary tuple. These readings agree under further retests.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:103–115`. -/

noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {d n m k : ℕ}

/-- The actual log operation may read only the retained ordinary
arguments. The exponential and its argument count stay literal. -/
structure RetestedLogUnit (n : ℕ) where
  arity : ℕ
  retained : Fin arity ↪ Fin n
  coefficients : Space arity
  constant : ℝ

namespace RetestedLogUnit

/-- The original width store reads the ordinary inputs with nonzero
coefficient, in their order. -/
def original (c : ℝ) (a : Space n) : RetestedLogUnit n :=
  ⟨(logSupport a).card,(logInputs a).toEmbedding,a ∘ logInputs a,c⟩

/-- The actual analytic formula uses the original argument list. -/
def formula (u : RetestedLogUnit n) : PacketFormula d n m k :=
  .analytic u.arity (logOperation u.constant u.coefficients) univ (fun j => .ordinary (u.retained j))

/-- The equal affine remainder as a function of all ordinary inputs. -/
def remainder (u : RetestedLogUnit n) : Space n := pad u.retained u.coefficients

@[simp] theorem original_formula (c : ℝ) (a : Space n) :
    (original c a).formula = logUnit (d := d) (m := m) (k := k) c a := rfl

@[simp] theorem original_remainder (c : ℝ) (a : Space n) : (original c a).remainder = a :=
  pad_logInputs a

end RetestedLogUnit

end Hilbert16.CleanRoom.PacketFormula
