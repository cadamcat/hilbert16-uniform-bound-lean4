import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.TaylorGerm
/-!
# Ordinary chart composition and induced positive increments

Ordinary analytic coordinate maps compose with their original chart tags.
Removing the exponent-zero coefficient of a Taylor image leaves a
strict-positive increment array. Applying this construction to the next
chart's coordinate germs gives the actual increments for a composed
analytic substitution.
-/

noncomputable section

open scoped Topology

namespace Hilbert16.Retest

universe u v

/-- Every element of the additive closure of strict-positive exponents
is nonnegative, including the empty sum. -/
theorem nonneg_of_mem_positiveClosure {Γ : Type u} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {B : Set Γ} (hpos : ∀ b ∈ B, 0 < b)
    {g : Γ} (hg : g ∈ AddSubmonoid.closure B) : 0 ≤ g := by
  change g ∈ (AddSubmonoid.closure B : Set Γ) at hg
  rw [AddSubmonoid.closure_eq_image_sum] at hg
  rcases hg with ⟨word, hword, rfl⟩
  exact List.sum_nonneg (fun b hb => (hpos b (hword b hb)).le)

namespace CoefficientArray

variable {n : ℕ} {R : Type u} [Ring R]

/-- Remove exactly the ordinary exponent-zero coefficient of an array. -/
def removeConstant (a : CoefficientArray n R) : CoefficientArray n R :=
  a - constantHom n R (a.coeff 0)

/-- The removal changes only the exponent-zero coefficient. -/
theorem coeff_removeConstant (a : CoefficientArray n R) (g : FlagExponent n) :
    a.removeConstant.coeff g = if g = 0 then 0 else a.coeff g := by
  classical
  by_cases hg : g = 0 <;>
    simp [removeConstant, sub_eq_add_neg, coeff_add, coeff_neg, hg]

/-- The remaining support is exactly the original support without zero. -/
theorem support_removeConstant (a : CoefficientArray n R) :
    Function.support a.removeConstant.coeff = Function.support a.coeff \ {0} := by
  ext g
  by_cases hg : g = 0 <;> simp [Function.support, coeff_removeConstant, hg]

/-- An array supported in a positive semigroup has strict-positive support
after its exponent-zero coefficient is removed. -/
theorem removeConstant_positive {B : Set (FlagExponent n)}
    (hpos : ∀ b ∈ B, 0 < b) (a : CoefficientArray n R)
    (ha : Function.support a.coeff ⊆ (AddSubmonoid.closure B : Set (FlagExponent n)))
    (g : FlagExponent n) (hg : a.removeConstant.coeff g ≠ 0) : 0 < g := by
  have hs : g ∈ Function.support a.coeff \ {0} := by
    rw [← support_removeConstant]
    exact hg
  have hn : g ≠ 0 := hs.2
  exact lt_of_le_of_ne (nonneg_of_mem_positiveClosure hpos (ha hs.1)) hn.symm

end CoefficientArray

variable {Context : Type v} {c d e : OrdinaryChart Context} {n : ℕ}

namespace PositiveChartIncrements

/-- The coefficient arrays determine the increment data; positivity is
a property of those arrays. -/
@[ext]
theorem ext {Δ Γ : PositiveChartIncrements n c d} (h : Δ.value = Γ.value) : Δ = Γ := by
  cases Δ
  cases Γ
  cases h
  rfl

end PositiveChartIncrements

namespace OrdinaryChartMap

/-- The identity retains the entire ordinary chart and every independent slot. -/
def id (c : OrdinaryChart Context) : OrdinaryChartMap c c where
  toFun := _root_.id
  analytic := analyticAt_id
  map_point := rfl

/-- Ordinary pullback by the identity fixes each analytic germ. -/
@[simp]
theorem pullback_id (c : OrdinaryChart Context) : (id c).pullback = RingHom.id (ChartGerm c) := by
  apply RingHom.ext
  intro f
  rcases f.germ.property with ⟨g, hg, hga⟩
  have hf : f = ChartGerm.ofFun g hga := ChartGerm.ext (Subtype.ext hg.symm)
  rw [hf]
  rfl

/-- Induced increments are the actual coordinate Taylor images with their
ordinary exponent-zero parts removed. Their strict positivity is proved
from the original positive semigroup support. -/
def taylorIncrements (φ : OrdinaryChartMap c d) (Δ : PositiveChartIncrements n c d)
    (χ : OrdinaryChartMap d e) : PositiveChartIncrements n c e where
  value i := (φ.taylorGermRingHom Δ (χ.pullback (ChartGerm.coordinate i))).removeConstant
  positive i g hg := CoefficientArray.removeConstant_positive Δ.support_positive
    (φ.taylorGermRingHom Δ (χ.pullback (ChartGerm.coordinate i)))
    (φ.support_taylorGermRingHom_subset Δ (χ.pullback (ChartGerm.coordinate i))) g hg

/-- The removed constant is precisely the retained ordinary pullback of
the next chart coordinate, rather than a newly selected base value. -/
theorem taylorIncrements_value (φ : OrdinaryChartMap c d) (Δ : PositiveChartIncrements n c d)
    (χ : OrdinaryChartMap d e) (i : Fin e.dimension) :
    (φ.taylorIncrements Δ χ).value i =
      φ.taylorGermRingHom Δ (χ.pullback (ChartGerm.coordinate i)) -
        CoefficientArray.constantHom n (ChartGerm c)
          (φ.pullback (χ.pullback (ChartGerm.coordinate i))) := by
  change _ - CoefficientArray.constantHom n (ChartGerm c)
    ((φ.taylorGermRingHom Δ (χ.pullback (ChartGerm.coordinate i))).coeff 0) = _
  rw [taylorGermRingHom_coeff_zero]

/-- Passing through the identity chart leaves the existing increment arrays
unchanged, including their zero coefficients. -/
@[simp]
theorem taylorIncrements_id (φ : OrdinaryChartMap c d) (Δ : PositiveChartIncrements n c d) :
    φ.taylorIncrements Δ (id d) = Δ := by
  apply PositiveChartIncrements.ext
  funext i
  simp [taylorIncrements_value, taylorGermRingHom_coordinate]

end OrdinaryChartMap
end Hilbert16.Retest
