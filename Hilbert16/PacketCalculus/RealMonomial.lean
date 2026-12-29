import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PacketCalculus.MonomialFormula
/-!
# Real values of current monomials

The real scalar expression uses the original current scale functions. Its
complex embedding agrees with the lifted representative at every original
real point and is analytic on the full original real domain.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A real current scale is the complex exponential of its selected real
logarithm. Source: 04-calculus.tex:141–158,315–354. -/
theorem real_scale_complex (C : PacketCore Tag F n b) (x : Space (n + k))
    (hx : x ∈ C.realDomain) (i : Fin m) :
    Complex.exp (C.realLogarithm x hx i).value = (C.realScaleFunction x i : ℂ) := by
  rw [C.realScale_identity x hx i, Complex.ofReal_exp]
  apply congrArg Complex.exp
  apply Complex.ext
  · rfl
  · simpa using C.real_logarithm_values x hx i

/-- The actual real function of a fixed exponential monomial. -/
def realMonomialFunction (C : PacketCore Tag F n b) (γ : Space m)
    (x : Space (n + k)) : ℂ :=
  (Real.exp (-∑ i, γ i * C.realScaleFunction x i) : ℂ)

theorem realMonomialFunction_analytic (C : PacketCore Tag F n b) (γ : Space m) :
    AnalyticOnNhd ℝ (realMonomialFunction C γ) C.realDomain := by
  intro x hx
  apply (Complex.ofRealCLM.analyticAt _).comp
  apply AnalyticAt.rexp'
  apply AnalyticAt.neg
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.mul (((ContinuousLinearMap.proj i : Space m →L[ℝ] ℝ).analyticAt _).comp
    (C.realScale_analytic x hx))

/-- The lifted real representative agrees with the actual analytic real
function without shrinking the original domain. -/
theorem realMonomialAt_realFunction (C : PacketCore Tag F n b) (γ : Space m)
    (x : Space (n + k)) (hx : x ∈ C.realDomain) :
    (realMonomialAt C γ x hx).value = realMonomialFunction C γ x := by
  rw [realMonomialAt_value]
  simp only [real_scale_complex, realMonomialFunction, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul]

end Hilbert16.PacketCalculus
