import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.ArrayTransport
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-!
# Finite coefficients of formal exponential corrections

An exponential of a strict-positive increment array is extracted by actual
finite Taylor fibers. Its support lies in the positive increment semigroup,
its constant coefficient is one, and its full prefix support is retained.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.Retest Set
open scoped BigOperators Pointwise

variable {m n : ℕ} {b : Space n}

/-- The reciprocal factorial is computed in the complex field before taking
its analytic constant germ. Source: 04-calculus.tex:325–350. -/
def exponentialWeight (b : Space n) (p : ℕ) : ComplexOrdinaryGerm b :=
  ComplexOrdinaryGerm.ofFun (fun _ => (p.factorial : ℂ)⁻¹) analyticAt_const

@[simp] theorem exponentialWeight_zero (b : Space n) : exponentialWeight b 0 = 1 := by
  simp only [exponentialWeight, Nat.factorial_zero, Nat.cast_one, inv_one]
  rfl

/-- The actual finite collision sum for the formal exponential of a
strict-positive increment array. Source: 04-calculus.tex:325–350. -/
def formalExponential (a : Retest.CoefficientArray m (ComplexOrdinaryGerm b))
    (hpos : ∀ g, a.coeff g ≠ 0 → 0 < g) :
    Retest.CoefficientArray m (ComplexOrdinaryGerm b) where
  coeff := extractTaylorCoefficient
    (PrefixLeftFinite.of_finite (Set.finite_singleton (0 : FlagExponent m)))
    a.prefixLeftFinite hpos
    (fun p => exponentialWeight b p.2.length * (p.2.map a.coeff).prod)
  prefixLeftFinite := prefixLeftFinite_extractTaylorCoefficient
    (PrefixLeftFinite.of_finite (Set.finite_singleton (0 : FlagExponent m)))
    a.prefixLeftFinite hpos _

/-- Every output coefficient is the finite Taylor collision sum, with the
original analytic germs and the complex reciprocal factorial. -/
theorem formalExponential_coeff (a : Retest.CoefficientArray m (ComplexOrdinaryGerm b))
    (hpos : ∀ g, a.coeff g ≠ 0 → 0 < g) (g : FlagExponent m) :
    (formalExponential a hpos).coeff g =
      extractTaylorCoefficient
        (PrefixLeftFinite.of_finite (Set.finite_singleton (0 : FlagExponent m)))
        a.prefixLeftFinite hpos
        (fun p => exponentialWeight b p.2.length * (p.2.map a.coeff).prod) g := rfl

/-- Exponent zero has only its empty Taylor word. -/
theorem zero_raw_taylor_fiber {B : Set (FlagExponent m)}
    (hpos : ∀ g ∈ B, 0 < g) :
    taylorCoefficientFiber ({0} : Set (FlagExponent m)) B 0 = {(0, [])} := by
  ext p
  constructor
  · intro hp
    have hz : p.1 = 0 := hp.1
    have hw : p.2 ∈ coefficientWords B 0 :=
      ⟨hp.2.1, by simpa only [hz, zero_add] using hp.2.2⟩
    have hnil : p.2 = [] := by
      simpa only [coefficientWords_zero hpos, Set.mem_singleton_iff] using hw
    exact Prod.ext hz hnil
  · intro hp
    have hp' : p = (0, []) := hp
    subst p
    exact ⟨rfl, by simp, by simp⟩

theorem formalExponential_constant (a : Retest.CoefficientArray m (ComplexOrdinaryGerm b))
    (hpos : ∀ g, a.coeff g ≠ 0 → 0 < g) : (formalExponential a hpos).coeff 0 = 1 := by
  classical
  change (∑ p ∈ (finite_taylorCoefficientFiber
    (PrefixLeftFinite.of_finite (Set.finite_singleton (0 : FlagExponent m)))
    a.prefixLeftFinite hpos 0).toFinset,
      exponentialWeight b p.2.length * (p.2.map a.coeff).prod) = 1
  have hf : (finite_taylorCoefficientFiber
      (PrefixLeftFinite.of_finite (Set.finite_singleton (0 : FlagExponent m)))
      a.prefixLeftFinite hpos 0).toFinset = {(0, [])} := by
    ext p
    simp only [Set.Finite.mem_toFinset,
      zero_raw_taylor_fiber (B := Function.support a.coeff) hpos,
      Set.mem_singleton_iff, Finset.mem_singleton]
  rw [hf]
  simp

/-- The exponential support is contained in the actual increment semigroup,
with the stronger successive-prefix support supplied by finite extraction. -/
theorem formalExponential_support (a : Retest.CoefficientArray m (ComplexOrdinaryGerm b))
    (hpos : ∀ g, a.coeff g ≠ 0 → 0 < g) :
    Function.support (formalExponential a hpos).coeff ⊆
      (AddSubmonoid.closure (Function.support a.coeff) : Set (FlagExponent m)) := by
  intro g hg
  have hs := support_extractTaylorCoefficient_subset
    (PrefixLeftFinite.of_finite (Set.finite_singleton (0 : FlagExponent m)))
    a.prefixLeftFinite hpos
    (fun p => exponentialWeight b p.2.length * (p.2.map a.coeff).prod) hg
  obtain ⟨z, hz, t, ht, heq⟩ := hs
  have hz0 : z = 0 := hz
  change z + t = g at heq
  rw [← heq, hz0, zero_add]
  exact ht

theorem formalExponential_positive (a : Retest.CoefficientArray m (ComplexOrdinaryGerm b))
    (hpos : ∀ g, a.coeff g ≠ 0 → 0 < g) (g : FlagExponent m) (hg : g < 0) :
    (formalExponential a hpos).coeff g = 0 := by
  by_contra hne
  have hmem := formalExponential_support a hpos hne
  have all_nonneg : ∀ x ∈ AddSubmonoid.closure (Function.support a.coeff), 0 ≤ x := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx => exact (hpos x hx).le
    | zero => exact le_rfl
    | add x y _ _ hx hy => exact add_nonneg hx hy
  exact (not_lt_of_ge (all_nonneg g hmem)) hg

/-- A pair of strict-positive increments supplies the positive exponential
unit and its exact unit constant for a monomial correction. -/
def pairedFormalExponential (a : PairedArray m n b)
    (hpos : ∀ sign g, (a sign).coeff g ≠ 0 → 0 < g) : PairedArray m n b :=
  fun sign => formalExponential (a sign) (hpos sign)

theorem pairedFormalExponential_positive (a : PairedArray m n b)
    (hpos : ∀ sign g, (a sign).coeff g ≠ 0 → 0 < g) :
    (pairedFormalExponential a hpos).IsPositive :=
  fun sign g hg => formalExponential_positive (a sign) (hpos sign) g hg

theorem pairedFormalExponential_constant (a : PairedArray m n b)
    (hpos : ∀ sign g, (a sign).coeff g ≠ 0 → 0 < g) (sign : Bool) :
    (pairedFormalExponential a hpos sign).coeff 0 = 1 :=
  formalExponential_constant (a sign) (hpos sign)

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.formalExponential
#print axioms Hilbert16.PacketCalculus.zero_raw_taylor_fiber
#print axioms Hilbert16.PacketCalculus.formalExponential_constant
#print axioms Hilbert16.PacketCalculus.formalExponential_support
#print axioms Hilbert16.PacketCalculus.formalExponential_positive
#print axioms Hilbert16.PacketCalculus.pairedFormalExponential_positive
#print axioms Hilbert16.PacketCalculus.pairedFormalExponential_constant
