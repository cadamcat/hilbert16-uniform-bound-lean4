import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
/-!
# Finite scalar formulas on an independent flag chart

The arguments of an ambient primitive jet remain independent until
the jet has been evaluated. The bounded-clock case uses an ordinary
analytic leaf. A polynomial may itself be an operand, as happens
when an affine or exponential factor is compiled before a residual.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Initial library expressions, before the first chart change.
Source: `04-calculus.tex:90–109,185–209,663–694`,
`11-counting.tex:838–894`. -/
inductive RootExpression (C : RealFlagCoordinates F n b) : Type
  | primitive {a : ℕ} {K : ScalarKernel a} (model : PrimitiveCertificate K)
      (input : PrimitiveFlagMap model C) (word : List (Fin a))
  | coordinate (i : Fin n)
  | analytic (g : Space n → ℝ) (G : ComplexSpace n → ℂ) (U : Set (ComplexSpace n))
      (real : AnalyticAt ℝ g b) (op : IsOpen U) (base : (fun i => (b i : ℂ)) ∈ U)
      (hol : AnalyticOnNhd ℂ G U)
      (germ : ∀ᶠ t in 𝓝 b, G (fun i => (t i : ℂ)) = (g t : ℂ))
  | monomial (γ : Space m)
  | polynomial {s : ℕ} (p : PacketPolynomial s) (args : Fin s → RootExpression C)

namespace RootExpression

variable {C : RealFlagCoordinates F n b}

/-- Evaluation uses the chart's current scales. A normalization may
multiply an unbounded term by an opposing exponential before taking a
limit. Source: `04-calculus.tex:185–209,315–354`, `11-counting.tex:863–879`. -/
def eval : RootExpression C → Space (n + k) → ℝ
  | .primitive (K := K) _ input word => fun x => independentJet word K.transfer (input.arguments x)
  | .coordinate i => fun x => x (Fin.castAdd k i)
  | .analytic g _ _ _ _ _ _ _ => fun x => g (fun i => x (Fin.castAdd k i))
  | .monomial γ => fun x => Real.exp (-(∑ i, γ i * C.scale x i))
  | .polynomial p fs => fun x => (p.eval (fun i => (eval (fs i) x : ℂ))).re

/-- A nonzero residual is multiplied by its normalizing monomial.
The other alternative leaves a zero residual in place.
Source: `11-counting.tex:870–879`. -/
def shift (f : RootExpression C) : Option (Space m) → RootExpression C
  | none => f
  | some γ => .polynomial (.mul (.input 0) (.input 1)) ![f,.monomial γ]

def squares (s : ℕ) : PacketPolynomial s :=
  (Finset.univ.toList.map
    (fun j : Fin s => PacketPolynomial.mul (.input j) (.input j))).foldl PacketPolynomial.add
    (.constant 0)

/-- Perform the finite normalization before forming the sum of squares.
Source: `11-counting.tex:863–880`. -/
def assemble {s : ℕ} (f : Fin s → RootExpression C) (γ : Fin s → Option (Space m)) :
    RootExpression C :=
  .polynomial (squares s) (fun j => (f j).shift (γ j))

#print axioms eval
#print axioms assemble

end RootExpression
end Hilbert16.CleanRoom
