import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.PacketCalculus.FormalExponential
import Hilbert16.PacketCalculus.OrdinaryArithmetic
/-!
# Ordinary representatives of a formal exponential

Each coefficient of `formalExponential` is a finite sum of factorial weights
times products of input coefficients. A holomorphic representative of every
input coefficient therefore determines a representative of every output
coefficient. When that output germ is zero, the representative function is
identically zero.
Source: 04-calculus.tex:325–350.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest
open Set
open scoped BigOperators

variable {m n : ℕ} {b : Space n}

/-- The constant function `1` represents the unit germ. -/
def ordinaryOne : OrdinaryCoefficient n b 1 where
  domain := Set.univ
  domain_open := isOpen_univ
  contains_germ := Set.mem_univ _
  value := fun _ => 1
  analytic := analyticOnNhd_const
  coefficient_germ := rfl

/-- Product of the representatives attached to one Taylor word. -/
def ordinaryListProd (a : CoefficientArray m (ComplexOrdinaryGerm b))
    (A : ∀ g, OrdinaryCoefficient n b (a.coeff g)) :
    (l : List (FlagExponent m)) → OrdinaryCoefficient n b ((l.map a.coeff).prod)
  | [] => ordinaryCoefficientRewrite (by simp) ordinaryOne
  | g :: l =>
    ordinaryCoefficientRewrite (by simp [List.prod_cons])
      (ordinaryCoefficientMul (A g) (ordinaryListProd a A l))

section

open Classical

/-- Replace a representative by the zero function when its germ is zero. -/
def ordinaryVanish {c : ComplexOrdinaryGerm b} (A : OrdinaryCoefficient n b c) :
    OrdinaryCoefficient n b c where
  domain := A.domain
  domain_open := A.domain_open
  contains_germ := A.contains_germ
  value := fun x => if c = 0 then 0 else A.value x
  analytic := by
    intro x hx
    by_cases h : c = 0
    · have hfun : (fun y => if c = 0 then (0 : ℂ) else A.value y) = fun _ => 0 := by
        funext y
        simp only [h, ite_true]
      rw [hfun]
      exact analyticAt_const
    · have hfun : (fun y => if c = 0 then (0 : ℂ) else A.value y) = A.value := by
        funext y
        simp only [h, ite_false]
      rw [hfun]
      exact A.analytic x hx
  coefficient_germ := by
    by_cases h : c = 0
    · subst h
      simp only [ite_true]
      rfl
    · have hfun : (fun t : Space n =>
          if c = 0 then (0 : ℂ) else A.value (fun j => (t j : ℂ))) =
        fun t => A.value (fun j => (t j : ℂ)) := by
        funext t
        simp only [h, ite_false]
      rw [hfun]
      exact A.coefficient_germ

theorem ordinaryVanish_zero {c : ComplexOrdinaryGerm b} (A : OrdinaryCoefficient n b c)
    (h : c = 0) (x : ComplexSpace n) : (ordinaryVanish A).value x = 0 := by
  simp only [ordinaryVanish, h, ite_true]

end

end Hilbert16.ExponentialMonomial
