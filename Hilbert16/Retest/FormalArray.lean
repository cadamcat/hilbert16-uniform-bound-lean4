import Mathlib.RingTheory.HahnSeries.Multiplication
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.InsertionTransport
import Hilbert16.Retest.PrefixSupport
/-!
# Formal coefficient arrays and insertion algebra

Successive-prefix coefficient arrays embed in the Hahn series algebra.
An unused flag insertion acts by a ring homomorphism, and its coefficients
are exactly the previously defined extension by zero.
-/

namespace Hilbert16.Retest

universe u

variable {m n : ℕ}

/-- One ordinary-germ coefficient at each exponent, with the packet support
condition imposed separately at every fixed prefix. -/
structure CoefficientArray (n : ℕ) (R : Type u) [Zero R] where
  coeff : FlagExponent n → R
  prefixLeftFinite : PrefixLeftFinite (Function.support coeff)

/-- Regard a prefix-left-finite array as a formal series with well-partially-
ordered support. This does not strengthen its prefix condition. -/
def CoefficientArray.toHahnSeries {R : Type u} [Zero R] (c : CoefficientArray n R) :
    HahnSeries (FlagExponent n) R where
  coeff := c.coeff
  isPWO_support' := c.prefixLeftFinite.isPWO

/-- The array on an enlarged flag, with zero leaves outside old exponents. -/
noncomputable def CoefficientArray.refine {R : Type u} [AddCommMonoid R]
    (c : CoefficientArray m R) (e : FlagInsertion m n) : CoefficientArray n R where
  coeff := e.extendCoefficients c.coeff
  prefixLeftFinite := by
    rw [e.support_extendCoefficients]
    exact e.prefixLeftFinite c.prefixLeftFinite

/-- Insertion transport preserves formal addition, multiplication, zero and
one because its exponent embedding also preserves exponent addition. -/
noncomputable def FlagInsertion.seriesRingHom {R : Type u} [Semiring R]
    (e : FlagInsertion m n) :
    HahnSeries (FlagExponent m) R →+* HahnSeries (FlagExponent n) R :=
  HahnSeries.embDomainRingHom e.addMonoidHom
    (show Function.Injective e.addMonoidHom from e.orderEmbedding.injective)
    (fun _ _ => e.orderEmbedding.le_iff_le)

/-- The formal algebra embedding uses exactly the same coefficients as the
explicit old-leaf extension, including at exponents outside the old image. -/
theorem FlagInsertion.coeff_seriesRingHom {R : Type u} [Semiring R]
    (e : FlagInsertion m n) (x : HahnSeries (FlagExponent m) R) :
    (e.seriesRingHom x).coeff = e.extendCoefficients x.coeff := by
  classical
  have hinj : Function.Injective e.map := e.orderEmbedding.injective
  funext g
  by_cases hg : ∃ a, e.map a = g
  · rcases hg with ⟨a, rfl⟩
    have hc : (e.seriesRingHom x).coeff (e.map a) = x.coeff a :=
      HahnSeries.embDomain_coeff
    rw [hc]
    change x.coeff a = Function.extend e.map x.coeff 0 (e.map a)
    exact (hinj.extend_apply x.coeff 0 a).symm
  · have hc : (e.seriesRingHom x).coeff g = 0 :=
      HahnSeries.embDomain_of_notMem_range hg
    rw [hc]
    change 0 = Function.extend e.map x.coeff 0 g
    exact
      (Function.extend_apply' (f := e.map) x.coeff (0 : FlagExponent n → R) g hg).symm

#print axioms CoefficientArray.toHahnSeries
#print axioms CoefficientArray.refine
#print axioms FlagInsertion.seriesRingHom
#print axioms FlagInsertion.coeff_seriesRingHom

end Hilbert16.Retest
