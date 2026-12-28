import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.CurrentMonomial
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

theorem realMonomialFunction_positive (C : PacketCore Tag F n b) (γ : Space m)
    (x : Space (n + k)) : 0 < (realMonomialFunction C γ x).re :=
  Real.exp_pos _

theorem realMonomialFunction_real (C : PacketCore Tag F n b) (γ : Space m)
    (x : Space (n + k)) : (realMonomialFunction C γ x).im = 0 := rfl

theorem realMonomialFunction_ne_zero (C : PacketCore Tag F n b) (γ : Space m)
    (x : Space (n + k)) : realMonomialFunction C γ x ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  have := realMonomialFunction_positive C γ x
  simp only [Complex.zero_re] at h'
  linarith

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.real_scale_complex
#print axioms Hilbert16.PacketCalculus.realMonomialFunction_analytic
#print axioms Hilbert16.PacketCalculus.realMonomialAt_realFunction
#print axioms Hilbert16.PacketCalculus.realMonomialFunction_positive
#print axioms Hilbert16.PacketCalculus.realMonomialFunction_real
#print axioms Hilbert16.PacketCalculus.realMonomialFunction_ne_zero
