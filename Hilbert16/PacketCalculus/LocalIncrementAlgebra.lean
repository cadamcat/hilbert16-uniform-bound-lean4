import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.PacketCalculus.FormalExponential
import Hilbert16.PacketCalculus.LocalExponentSupport
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.DerivativeSupport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Finite coefficient algebra at an owning transition

Local increments have strictly positive owning order. Finite sums, analytic
scalar weights, exponential correction series and multiplication by outer
shifts retain this order and the full successive-prefix support condition.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.Retest
open scoped BigOperators Pointwise

variable {m n : ℕ} {b : Space n} {j : Fin m}

/-- A fixed full coefficient array of strictly positive local increments.
No sign condition is imposed on later exponent coordinates.
Source: 04-calculus.tex:315–350. -/
structure LocalIncrement (j : Fin m) (b : Space n) where
  array : CoefficientArray m (ComplexOrdinaryGerm b)
  positive : ∀ ν, array.coeff ν ≠ 0 → PositiveAt j ν

namespace LocalIncrement

def zero (j : Fin m) (b : Space n) : LocalIncrement j b where
  array := 0
  positive := fun _ h => (h rfl).elim

def add (a c : LocalIncrement j b) : LocalIncrement j b where
  array := a.array + c.array
  positive := by
    intro ν hν
    rcases Function.support_add a.array.coeff c.array.coeff hν with ha | hc
    · exact a.positive ν ha
    · exact c.positive ν hc

/-- An actual ordinary germ weight introduces no new exponent. -/
def scale (c : ComplexOrdinaryGerm b) (a : LocalIncrement j b) : LocalIncrement j b where
  array := {
    coeff := fun ν => c * a.array.coeff ν
    prefixLeftFinite := a.array.prefixLeftFinite.mono (by
      intro ν hν hz
      exact hν (by simp only [hz, mul_zero])) }
  positive := fun ν hν => a.positive ν (right_ne_zero_of_mul hν)

/-- The finite later-node combination retains the same owning order. -/
def sum {ι : Type} [Fintype ι] (a : ι → LocalIncrement j b) : LocalIncrement j b where
  array := ∑ i, (a i).array
  positive := by
    intro ν hν
    rw [CoefficientArray.coeff_sum] at hν
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
    exact (a i).positive ν hi

/-- Outer scale powers can shift arbitrary later coordinates without
altering strict positive order at this transition. -/
def mulOuter (outer : CoefficientArray m (ComplexOrdinaryGerm b))
    (houter : ∀ ν, outer.coeff ν ≠ 0 → ZeroThrough j ν)
    (a : LocalIncrement j b) : LocalIncrement j b where
  array := outer * a.array
  positive := by
    intro ν hν
    obtain ⟨γ, hγ, μ, hμ, hsum⟩ := CoefficientArray.support_mul_subset outer a.array hν
    change γ + μ = ν at hsum
    rw [← hsum]
    exact (houter γ hγ).add_positiveAt (a.positive μ hμ)

theorem coeff_zero (a : LocalIncrement j b) : a.array.coeff 0 = 0 := by
  by_contra h
  exact (a.positive 0 h).ne_zero rfl

theorem coeff_array_sub (a c : CoefficientArray m (ComplexOrdinaryGerm b))
    (ν : FlagExponent m) : (a - c).coeff ν = a.coeff ν - c.coeff ν := by
  simp only [sub_eq_add_neg, CoefficientArray.coeff_add, CoefficientArray.coeff_neg,
    Pi.add_apply, Pi.neg_apply]

/-- Exponentiating a strict local increment and removing its constant
term gives another strict local increment. Every coefficient uses the
original finite Taylor fiber. Source: 04-calculus.tex:325–350. -/
def exponential (a : LocalIncrement j b) : LocalIncrement j b where
  array := formalExponential a.array (fun ν hν => (a.positive ν hν).pos) - 1
  positive := by
    intro ν hν
    by_cases hz : ν = 0
    · subst ν
      exact (hν (by simp only [coeff_array_sub, formalExponential_constant,
        CoefficientArray.coeff_one, ite_true, sub_self])).elim
    · have hnonzero :
          (formalExponential a.array (fun μ hμ => (a.positive μ hμ).pos)).coeff ν ≠ 0 := by
        intro he
        apply hν
        rw [coeff_array_sub, he, CoefficientArray.coeff_one, ite_eq_right hz, sub_zero]
      exact (closure_positiveAt a.positive
        (formalExponential_support a.array _ hnonzero)).resolve_left hz

theorem exponential_array (a : LocalIncrement j b) :
    a.exponential.array = formalExponential a.array (fun ν hν => (a.positive ν hν).pos) - 1 :=
  rfl

theorem exponential_coefficient (a : LocalIncrement j b) (ν : FlagExponent m) :
    a.exponential.array.coeff ν =
      (formalExponential a.array (fun μ hμ => (a.positive μ hμ).pos)).coeff ν -
        if ν = 0 then 1 else 0 := by
  exact (coeff_array_sub _ _ ν).trans
    (congrArg ((formalExponential a.array _).coeff ν - ·) (CoefficientArray.coeff_one ν))

end LocalIncrement

/-- The actual strictly positive owning part of an original background
coefficient array. This does not discard any raw zero-subtree function.
Source: 04-calculus.tex:141–158,315–329. -/
def positiveBackgroundPart {Tag : Type} {k : ℕ} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (sign : Bool) (j l : Fin m) : LocalIncrement j b := by
  classical
  exact {
    array := {
      coeff := fun ν => if PositiveAt j ν then ((C.backgroundAtlas l).tree.array sign).coeff ν else 0
      prefixLeftFinite := ((C.backgroundAtlas l).tree.array sign).prefixLeftFinite.mono (by
        intro ν hν hz
        exact hν (by dsimp; split <;> simp only [hz])) }
    positive := by
      intro ν hν
      by_cases h : PositiveAt j ν
      · exact h
      · exact (hν (by simp only [ite_eq_right h])).elim }

theorem positiveBackgroundPart_coefficient {Tag : Type} {k : ℕ} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (sign : Bool) (j l : Fin m)
    (ν : FlagExponent m) (hν : PositiveAt j ν) :
    (positiveBackgroundPart C sign j l).array.coeff ν =
      ((C.backgroundAtlas l).tree.array sign).coeff ν := by
  simp only [positiveBackgroundPart, ite_eq_left hν]

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.LocalIncrement.add
#print axioms Hilbert16.PacketCalculus.LocalIncrement.scale
#print axioms Hilbert16.PacketCalculus.LocalIncrement.sum
#print axioms Hilbert16.PacketCalculus.LocalIncrement.mulOuter
#print axioms Hilbert16.PacketCalculus.LocalIncrement.exponential
#print axioms Hilbert16.PacketCalculus.LocalIncrement.exponential_coefficient
#print axioms Hilbert16.PacketCalculus.positiveBackgroundPart
#print axioms Hilbert16.PacketCalculus.positiveBackgroundPart_coefficient
