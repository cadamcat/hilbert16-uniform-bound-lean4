import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.PacketCalculus.FormalExponential
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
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

/-- A constant function represents the constant analytic germ. -/
def ordinaryConstant (c : ℂ) :
    OrdinaryCoefficient n b
      (ComplexOrdinaryGerm.ofFun (fun _ : Space n => c) analyticAt_const) where
  domain := Set.univ
  domain_open := isOpen_univ
  contains_germ := Set.mem_univ _
  value := fun _ => c
  analytic := analyticOnNhd_const
  coefficient_germ := rfl

/-- The reciprocal factorial is the constant function of that value. -/
def exponentialWeightOrdinary (p : ℕ) :
    OrdinaryCoefficient n b (exponentialWeight b p) :=
  ordinaryConstant ((p.factorial : ℂ)⁻¹)

/-- Product of the representatives attached to one Taylor word. -/
def ordinaryListProd (a : CoefficientArray m (ComplexOrdinaryGerm b))
    (A : ∀ g, OrdinaryCoefficient n b (a.coeff g)) :
    (l : List (FlagExponent m)) → OrdinaryCoefficient n b ((l.map a.coeff).prod)
  | [] => ordinaryCoefficientRewrite (by simp) ordinaryOne
  | g :: l =>
    ordinaryCoefficientRewrite (by simp [List.prod_cons])
      (ordinaryCoefficientMul (A g) (ordinaryListProd a A l))

/-- One Taylor contribution: factorial weight times the word product. -/
def taylorWeightOrdinary (a : CoefficientArray m (ComplexOrdinaryGerm b))
    (A : ∀ g, OrdinaryCoefficient n b (a.coeff g))
    (p : FlagExponent m × List (FlagExponent m)) :
    OrdinaryCoefficient n b
      (exponentialWeight b p.2.length * (p.2.map a.coeff).prod) :=
  ordinaryCoefficientMul (exponentialWeightOrdinary p.2.length) (ordinaryListProd a A p.2)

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

/-- The finite Taylor sum representing one coefficient of `formalExponential`. -/
def exponentialTaylorSum (a : CoefficientArray m (ComplexOrdinaryGerm b))
    (hpos : ∀ g, a.coeff g ≠ 0 → 0 < g)
    (A : ∀ g, OrdinaryCoefficient n b (a.coeff g)) (g : FlagExponent m) :
    OrdinaryCoefficient n b ((formalExponential a hpos).coeff g) := by
  classical
  let weight : FlagExponent m × List (FlagExponent m) → ComplexOrdinaryGerm b :=
    fun p => exponentialWeight b p.2.length * (p.2.map a.coeff).prod
  let s := (finite_taylorCoefficientFiber
      (PrefixLeftFinite.of_finite (Set.finite_singleton (0 : FlagExponent m)))
      a.prefixLeftFinite hpos g).toFinset
  refine ordinaryCoefficientRewrite ?_
      (ordinaryCoefficientSum (ι := {p // p ∈ s}) (c := fun p => weight p.val)
        (fun p => taylorWeightOrdinary a A p.val))
  rw [formalExponential_coeff]
  unfold extractTaylorCoefficient
  exact Finset.sum_coe_sort (s := s) (f := weight)

/-- Output representative which is the zero function on a zero germ. -/
def exponentialOrdinary (a : CoefficientArray m (ComplexOrdinaryGerm b))
    (hpos : ∀ g, a.coeff g ≠ 0 → 0 < g)
    (A : ∀ g, OrdinaryCoefficient n b (a.coeff g)) (g : FlagExponent m) :
    OrdinaryCoefficient n b ((formalExponential a hpos).coeff g) :=
  ordinaryVanish (exponentialTaylorSum a hpos A g)

theorem exponentialOrdinary_zero (a : CoefficientArray m (ComplexOrdinaryGerm b))
    (hpos : ∀ g, a.coeff g ≠ 0 → 0 < g)
    (A : ∀ g, OrdinaryCoefficient n b (a.coeff g)) (g : FlagExponent m)
    (hg : (formalExponential a hpos).coeff g = 0) (x : ComplexSpace n) :
    (exponentialOrdinary a hpos A g).value x = 0 :=
  ordinaryVanish_zero (exponentialTaylorSum a hpos A g) hg x

end

#print axioms ordinaryOne
#print axioms ordinaryConstant
#print axioms exponentialWeightOrdinary
#print axioms ordinaryListProd
#print axioms taylorWeightOrdinary
#print axioms ordinaryVanish
#print axioms ordinaryVanish_zero
#print axioms exponentialTaylorSum
#print axioms exponentialOrdinary
#print axioms exponentialOrdinary_zero

end Hilbert16.ExponentialMonomial
