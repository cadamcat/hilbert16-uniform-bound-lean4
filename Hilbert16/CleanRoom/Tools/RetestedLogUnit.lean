import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.Retest.PrefixSupport
/-! # The literal affine logarithmic unit of a retested recipe

A retest keeps the old analytic function and reindexes its ordinary
arguments. Its affine remainder is the zero extension into the new
ordinary tuple. These readings agree under further retests.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:103–115`. -/

set_option autoImplicit false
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

/-- Retest the original analytic formula by composing its argument
embedding with the retained ordinary positions of the next chart. -/
def reindex {N : ℕ} (u : RetestedLogUnit n) (f : Fin n ↪ Fin N) : RetestedLogUnit N :=
  { u with retained := u.retained.trans f }

@[simp] theorem original_formula (c : ℝ) (a : Space n) :
    (original c a).formula = logUnit (d := d) (m := m) (k := k) c a := rfl

@[simp] theorem original_remainder (c : ℝ) (a : Space n) : (original c a).remainder = a :=
  pad_logInputs a

theorem formula_reindex {D N M K : ℕ} (u : RetestedLogUnit n) (f : Fin n ↪ Fin N)
    (s : Fin d → Fin D) (g : Fin k → Fin K) (z : Space m → Space M) :
    (u.formula.map s f g z) = (u.reindex f).formula := rfl

/-- The numeric affine remainder extends by zero at each additional
ordinary position, even after successive passive insertions. -/
theorem remainder_reindex {N : ℕ} (u : RetestedLogUnit n) (f : Fin n ↪ Fin N) :
    (u.reindex f).remainder = pad f u.remainder := by
  funext j
  change pad (u.retained.trans f) u.coefficients j = pad f (pad u.retained u.coefficients) j
  by_cases used : j ∈ range f
  · obtain ⟨i,rfl⟩ := used
    rw [pad_apply]
    by_cases keep : i ∈ range u.retained
    · obtain ⟨a,rfl⟩ := keep
      exact (pad_apply (u.retained.trans f) u.coefficients a).trans (pad_apply u.retained u.coefficients a).symm
    · rw [pad_zero u.retained _ i keep, pad_zero (u.retained.trans f)]
      rintro ⟨a,ha⟩
      exact keep ⟨a,f.injective ha⟩
  · rw [pad_zero f _ j used, pad_zero (u.retained.trans f)]
    rintro ⟨a,ha⟩
    exact used ⟨u.retained a,ha⟩

/-- On the enlarged ordinary chart the literal stored unit reads the
same value as the affine remainder with zero coefficients outside
its retained arguments. -/
theorem formula_eval (u : RetestedLogUnit n) (base : Fin d → Space (n+k) → ℝ)
    (scale : Space (n+k) → Space m) :
    u.formula.eval base scale = (logUnit u.constant u.remainder).eval base scale := by
  funext x
  rw [((logUnit_all_inputs (d := d) (m := m) (k := k) u.constant u.remainder).1 base scale)]
  let y : ComplexSpace n := fun i => (x (Fin.castAdd k i) : ℂ)
  exact congrArg Complex.re (logOperation_pad u.retained u.constant u.coefficients y).symm

/-- The selected width keeps its exact stored analytic formula. -/
def width (u : RetestedLogUnit n) (exponent : Space m)
    (positive : 0 < exponentOfCoordinates m exponent) : Width d n m k :=
  ⟨exponent,positive,u.formula⟩

/-- The old width store, including any correction, is the literal
width store on the retested analytic arguments. -/
theorem width_formula_reindex {D N M K : ℕ} (u : RetestedLogUnit n) (f : Fin n ↪ Fin N)
    (s : Fin d → Fin D) (g : Fin k → Fin K) (z : Space m → Space M) (exponent : Space m)
    (positive : 0 < exponentOfCoordinates m exponent) (lifted : 0 < exponentOfCoordinates M (z exponent))
    (c : Option (PacketFormula d n m k)) :
    (((u.width exponent positive).corrected c).formula.map s f g z) =
      (((u.reindex f).width (z exponent) lifted).corrected (c.map (PacketFormula.map s f g z))).formula := by
  cases c <;> rfl

/-- Its actual value, and hence its derivatives, equal those of the
width whose log coefficients are padded on the enlarged tuple. -/
theorem width_formula_eval (u : RetestedLogUnit n) (exponent : Space m)
    (positive : 0 < exponentOfCoordinates m exponent) (c : Option (PacketFormula d n m k))
    (base : Fin d → Space (n+k) → ℝ) (scale : Space (n+k) → Space m) :
    ((u.width exponent positive).corrected c).formula.eval base scale =
      ((⟨exponent,positive,logUnit u.constant u.remainder⟩ : Width d n m k).corrected c).formula.eval base scale := by
  funext x
  cases c <;> simp only [width,Width.corrected,Width.formula,PacketFormula.eval,congrFun (u.formula_eval base scale) x]

#print axioms original_formula
#print axioms original_remainder
#print axioms formula_reindex
#print axioms remainder_reindex
#print axioms formula_eval
#print axioms width_formula_reindex
#print axioms width_formula_eval

end RetestedLogUnit

end Hilbert16.CleanRoom.PacketFormula
