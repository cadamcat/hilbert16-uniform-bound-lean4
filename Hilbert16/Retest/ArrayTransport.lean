import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.CoefficientTransport
import Hilbert16.Retest.FiniteJet
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Support-preserving coefficient extraction

Finite Taylor extraction has support in the raw support plus the additive
closure of the strict-positive increment support. That set is prefix left
finite, so extraction produces a valid coefficient array. Weighted ambient
germ jets give the corresponding chart-indexed array transport.
-/

namespace Hilbert16.Retest

open scoped Pointwise

universe u v w

variable {n : ℕ} {R : Type u} {S : Type v}
variable [AddCommMonoid R] [AddCommMonoid S]

/-- Outside the raw support plus the increment semigroup, the actual
Taylor collision sum has no summands, irrespective of their weights. -/
theorem support_extractTaylorCoefficient_subset {A B : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (weight : FlagExponent n × List (FlagExponent n) → S) :
    Function.support (extractTaylorCoefficient hA hB hpos weight) ⊆
      A + (AddSubmonoid.closure B : Set (FlagExponent n)) := by
  classical
  intro g hg
  by_contra hout
  apply hg
  unfold extractTaylorCoefficient
  apply Finset.sum_eq_zero
  intro p hp
  have hfiber : p ∈ taylorCoefficientFiber A B g := by simpa using hp
  have hsum : p.2.sum ∈ (AddSubmonoid.closure B : Set (FlagExponent n)) := by
    rw [AddSubmonoid.closure_eq_image_sum]
    exact ⟨p.2, hfiber.2.1, rfl⟩
  exact False.elim (hout ⟨p.1, hfiber.1, p.2.sum, hsum, hfiber.2.2⟩)

/-- Taylor extraction satisfies the successive-prefix support condition,
not just the weaker well-partial-order condition. -/
theorem prefixLeftFinite_extractTaylorCoefficient {A B : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (weight : FlagExponent n × List (FlagExponent n) → S) :
    PrefixLeftFinite (Function.support (extractTaylorCoefficient hA hB hpos weight)) :=
  (hA.add (hB.addSubmonoid_closure hpos)).mono
    (support_extractTaylorCoefficient_subset hA hB hpos weight)

/-- In particular, the constructed additive transport returns valid
prefix-left-finite coefficient functions. -/
theorem prefixLeftFinite_coefficientTransport {A B : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (jet : FlagExponent n × List (FlagExponent n) → R →+ S)
    (a : FlagExponent n → R) :
    PrefixLeftFinite (Function.support (coefficientTransport hA hB hpos jet a)) :=
  prefixLeftFinite_extractTaylorCoefficient hA hB hpos (fun p => jet p (a p.1))

namespace CoefficientArray

/-- Extract from the array's actual nonzero support, keeping the proved
prefix support condition on the result. -/
noncomputable def transport (a : CoefficientArray n R)
    {B : Set (FlagExponent n)} (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (jet : FlagExponent n × List (FlagExponent n) → R →+ S) : CoefficientArray n S where
  coeff := coefficientTransport a.prefixLeftFinite hB hpos jet a.coeff
  prefixLeftFinite :=
    prefixLeftFinite_coefficientTransport a.prefixLeftFinite hB hpos jet a.coeff

/-- The output support is controlled by the actual source support and the
strict-positive increment semigroup; no extra support bound is selected. -/
theorem support_transport_subset (a : CoefficientArray n R)
    {B : Set (FlagExponent n)} (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (jet : FlagExponent n × List (FlagExponent n) → R →+ S) :
    Function.support (a.transport hB hpos jet).coeff ⊆
      Function.support a.coeff + (AddSubmonoid.closure B : Set (FlagExponent n)) :=
  support_extractTaylorCoefficient_subset a.prefixLeftFinite hB hpos
    (fun p => jet p (a.coeff p.1))

/-- Vanishing source coefficients give vanishing output coefficients for
the array-valued extraction. -/
theorem transport_coeff_eq_zero (a : CoefficientArray n R)
    {B : Set (FlagExponent n)} (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (jet : FlagExponent n × List (FlagExponent n) → R →+ S)
    (hzero : a.coeff = 0) : (a.transport hB hpos jet).coeff = 0 := by
  change coefficientTransport a.prefixLeftFinite hB hpos jet a.coeff = 0
  calc
    coefficientTransport a.prefixLeftFinite hB hpos jet a.coeff =
        coefficientTransport a.prefixLeftFinite hB hpos jet 0 :=
      coefficientTransport_congr a.prefixLeftFinite hB hpos jet
        (fun g _ => congrFun hzero g)
    _ = 0 := map_zero _

variable {Context : Type w} {c d : OrdinaryChart Context}

/-- Chart-tagged weighted ambient jets and analytic pullback now extract
an array, with the full prefix support condition proved. -/
noncomputable def jetTransport (a : CoefficientArray n (ChartGerm d))
    {B : Set (FlagExponent n)} (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (φ : OrdinaryChartMap c d)
    (word : FlagExponent n × List (FlagExponent n) → List (Fin d.dimension))
    (weight : FlagExponent n × List (FlagExponent n) → ChartGerm c) :
    CoefficientArray n (ChartGerm c) :=
  a.transport hB hpos (fun p => φ.weightedJet (word p) (weight p))

/-- Its coefficients are exactly the finite germ-jet extraction sums,
including all exponent collisions. -/
theorem jetTransport_coeff (a : CoefficientArray n (ChartGerm d))
    {B : Set (FlagExponent n)} (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (φ : OrdinaryChartMap c d)
    (word : FlagExponent n × List (FlagExponent n) → List (Fin d.dimension))
    (weight : FlagExponent n × List (FlagExponent n) → ChartGerm c) (g : FlagExponent n) :
    (a.jetTransport hB hpos φ word weight).coeff g =
      extractTaylorCoefficient a.prefixLeftFinite hB hpos
        (fun p => weight p * φ.pullback (ChartGerm.iteratedJet (word p) (a.coeff p.1))) g := rfl

/-- Zero ordinary coefficient germs remain zero through array extraction. -/
theorem jetTransport_coeff_eq_zero (a : CoefficientArray n (ChartGerm d))
    {B : Set (FlagExponent n)} (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (φ : OrdinaryChartMap c d)
    (word : FlagExponent n × List (FlagExponent n) → List (Fin d.dimension))
    (weight : FlagExponent n × List (FlagExponent n) → ChartGerm c)
    (hzero : a.coeff = 0) : (a.jetTransport hB hpos φ word weight).coeff = 0 :=
  a.transport_coeff_eq_zero hB hpos (fun p => φ.weightedJet (word p) (weight p)) hzero

end CoefficientArray

#print axioms support_extractTaylorCoefficient_subset
#print axioms prefixLeftFinite_extractTaylorCoefficient
#print axioms prefixLeftFinite_coefficientTransport
#print axioms CoefficientArray.transport
#print axioms CoefficientArray.support_transport_subset
#print axioms CoefficientArray.transport_coeff_eq_zero
#print axioms CoefficientArray.jetTransport
#print axioms CoefficientArray.jetTransport_coeff
#print axioms CoefficientArray.jetTransport_coeff_eq_zero

end Hilbert16.Retest
