import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.FlagSequences.ExponentTransport
/-! # The real values of retested primitive formulas -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.FlagSequences

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {C : RealFlagCoordinates F n b} {D : RealFlagCoordinates F' n' b'}

/-- The retested derivative of a primitive kernel has its old real
evaluation at the recovered ordinary and free input.
Source: `04-calculus.tex:1107–1125`. -/
theorem primitiveRetest_value {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {old : PrimitiveFlagMap model C} {new : PrimitiveFlagMap model D}
    (R : PrimitiveRetest old new) (word : List (Fin a)) {x : Space (n' + k')} (hx : x ∈ R.domain) :
    (RootExpression.primitive model new word).eval x =
      (RootExpression.primitive model old word).eval (R.oldCoordinates x) := by
  change independentJet word K.transfer (new.arguments x) =
    independentJet word K.transfer (old.arguments (R.oldCoordinates x))
  rw [R.arguments_identity x hx]

/-- At the matching real inputs, extending an exponent by zero does
not change its monomial value.
Source: `04-calculus.tex:1107–1129`. -/
theorem extendedMonomial_value (R : RetestCoordinates C D) (γ : Space m)
    {x : Space (n' + k')} (hx : x ∈ R.domain) :
    (RootExpression.monomial (C := D) (extendScaleCoefficient R.oldNode γ)).eval x =
      (RootExpression.monomial (C := C) γ).eval (R.oldCoordinates x) := by
  change Real.exp (-(∑ j, extendScaleCoefficient R.oldNode γ j * D.scale x j)) =
    Real.exp (-(∑ j, γ j * C.scale (R.oldCoordinates x) j))
  rw [extendScaleCoefficient_sum]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by rw [R.exact_scales x hx j]

/-- Retest each operand before forming the displayed normalized sum
of squares. Its actual real value is the old value at the recovered
input. The exponent and every operand stay paired in the sum.
Source: `04-calculus.tex:1107–1137`, `11-counting.tex:863–880`. -/
theorem normalizedSquares_value {s : ℕ} (R : RetestCoordinates C D)
    (f : Fin s → RootExpression C) (g : Fin s → RootExpression D)
    (weights : Fin s → Option (Space m)) {x : Space (n' + k')} (hx : x ∈ R.domain)
    (values : ∀ j, (g j).eval x = (f j).eval (R.oldCoordinates x)) :
    (RootExpression.assemble g (fun j => (weights j).map (extendScaleCoefficient R.oldNode))).eval x =
      (RootExpression.assemble f weights).eval (R.oldCoordinates x) := by
  have shift (j : Fin s) : ((g j).shift ((weights j).map (extendScaleCoefficient R.oldNode))).eval x =
      ((f j).shift (weights j)).eval (R.oldCoordinates x) := by
    cases h : weights j with
    | none => exact values j
    | some γ =>
      simp only [Option.map, RootExpression.shift, RootExpression.eval]
      have inputs :
          (fun i : Fin 2 => ((![g j, RootExpression.monomial (extendScaleCoefficient R.oldNode γ)] i).eval x : ℂ)) =
            fun i : Fin 2 => ((![f j, RootExpression.monomial γ] i).eval (R.oldCoordinates x) : ℂ) := by
        funext i
        fin_cases i
        · exact congrArg Complex.ofReal (values j)
        · exact congrArg Complex.ofReal (extendedMonomial_value R γ hx)
      rw [inputs]
  change ((RootExpression.squares s).eval
    (fun j => (((g j).shift ((weights j).map (extendScaleCoefficient R.oldNode))).eval x : ℂ))).re =
    ((RootExpression.squares s).eval (fun j => (((f j).shift (weights j)).eval (R.oldCoordinates x) : ℂ))).re
  exact congrArg (fun t => ((RootExpression.squares s).eval t).re)
    (funext fun j => congrArg Complex.ofReal (shift j))

#print axioms primitiveRetest_value
#print axioms extendedMonomial_value
#print axioms normalizedSquares_value

end Hilbert16.CleanRoom
