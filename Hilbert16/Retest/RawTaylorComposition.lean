import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ArrayDerivation
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.ChartComposition
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.ImplicitEquation
import Hilbert16.Retest.IncrementAlphabet
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.ProductFiber
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.TaylorAlgebra
import Hilbert16.Retest.TaylorComposition
import Hilbert16.Retest.TaylorExtraction
import Hilbert16.Retest.TaylorGerm
/-!
# Ordinary analytic chart composition on raw coefficient arrays

Full Taylor extraction groups into raw coefficients and ordinary analytic
Taylor coefficients over a common finite antidiagonal. The genuine analytic
germ composition identity then proves the full-array composition diagram,
including negative raw exponents and infinite prefix-left-finite support.
-/

noncomputable section

open scoped BigOperators

namespace Hilbert16.Retest

universe u v

/-- Passing to the positive closure alphabet preserves the entire
generated additive semigroup, including its zero element. -/
theorem closure_positiveClosureAlphabet {Γ : Type u} [AddCommMonoid Γ]
    [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] {B : Set Γ}
    (hpos : ∀ b ∈ B, 0 < b) :
    AddSubmonoid.closure (positiveClosureAlphabet B) = AddSubmonoid.closure B := by
  apply le_antisymm
  · exact AddSubmonoid.closure_le.mpr (fun _ hb => hb.1)
  · exact AddSubmonoid.closure_mono (subset_positiveClosureAlphabet hpos)

variable {Context : Type v} {c d e : OrdinaryChart Context} {n : ℕ}

namespace OrdinaryChartMap

/-- Each raw-array coefficient is a complete finite convolution of the
raw coefficients with their actual ordinary-germ Taylor images. -/
theorem taylorTransportHom_coeff_grouped (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) {A H : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hH : PrefixLeftFinite H) (hposH : ∀ b ∈ H, 0 < b)
    (hΔ : Δ.support ⊆ H) (a : CoefficientArray n (ChartGerm d))
    (ha : Function.support a.coeff ⊆ A) (g : FlagExponent n) :
    (φ.taylorTransportHom Δ a).coeff g =
      ∑ p ∈ Finset.antidiagonal hA.isPWO (hH.addSubmonoid_closure hposH).isPWO g,
        (φ.taylorGermRingHom Δ (a.coeff p.1)).coeff p.2 := by
  classical
  rw [φ.taylorTransportHom_coeff_bounds Δ hA hH hposH hΔ a ha g,
    extractTaylorCoefficient_grouped hA hH hposH]
  apply Finset.sum_congr rfl
  intro p _
  exact (φ.taylorGermRingHom_coeff_upperAlphabet Δ hH hposH hΔ (a.coeff p.1) p.2).symm

/-- The zero-increment array map is exactly coefficientwise ordinary
pullback, so it can only shrink the original raw support. -/
theorem taylorTransportHom_zero_increments_eq_coefficientMap (χ : OrdinaryChartMap d e)
    (a : CoefficientArray n (ChartGerm e)) :
    χ.taylorTransportHom 0 a = CoefficientArray.coefficientMap χ.pullback.toAddMonoidHom a := by
  apply CoefficientArray.ext
  funext g
  exact χ.taylorTransportHom_zero_increments_coeff a g

/-- Ordinary analytic chart composition commutes with actual extraction
of every raw array. Both extractions use one common finite collision sum. -/
theorem taylorTransportHom_comp_pullback (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (χ : OrdinaryChartMap d e)
    (a : CoefficientArray n (ChartGerm e)) :
    (χ.comp φ).taylorTransportHom (φ.taylorIncrements Δ χ) a =
      φ.taylorTransportHom Δ (CoefficientArray.coefficientMap χ.pullback.toAddMonoidHom a) := by
  classical
  let H := positiveClosureAlphabet Δ.support
  have hH : PrefixLeftFinite H := Δ.prefixLeftFinite.positiveClosureAlphabet Δ.support_positive
  have hposH : ∀ b ∈ H, 0 < b := positiveClosureAlphabet_positive Δ.support_positive
  have hΔ : Δ.support ⊆ H := subset_positiveClosureAlphabet Δ.support_positive
  have hΓ : (φ.taylorIncrements Δ χ).support ⊆ H := φ.support_taylorIncrements_subset Δ χ
  apply CoefficientArray.ext
  funext g
  rw [(χ.comp φ).taylorTransportHom_coeff_grouped (φ.taylorIncrements Δ χ)
      a.prefixLeftFinite hH hposH hΓ a Set.Subset.rfl g,
    φ.taylorTransportHom_coeff_grouped Δ a.prefixLeftFinite hH hposH hΔ
      (CoefficientArray.coefficientMap χ.pullback.toAddMonoidHom a)
      (CoefficientArray.support_coefficientMap_subset χ.pullback.toAddMonoidHom a) g]
  apply Finset.sum_congr rfl
  intro p _
  have hcomp := congrArg (fun T => (T (a.coeff p.1)).coeff p.2)
    (φ.taylorGermRingHom_comp Δ χ)
  simpa only [RingHom.comp_apply, CoefficientArray.coeff_coefficientMap,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe] using hcomp

/-- The full-array diagram is an identity of the constructed ring maps,
with coefficientwise ordinary pullback represented by zero increments. -/
theorem taylorTransportRingHom_comp_pullback (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (χ : OrdinaryChartMap d e) :
    (χ.comp φ).taylorTransportRingHom (φ.taylorIncrements Δ χ) =
      (φ.taylorTransportRingHom Δ).comp
        (χ.taylorTransportRingHom (0 : PositiveChartIncrements n d e)) := by
  apply RingHom.ext
  intro a
  change (χ.comp φ).taylorTransportHom (φ.taylorIncrements Δ χ) a =
    φ.taylorTransportHom Δ (χ.taylorTransportHom 0 a)
  rw [χ.taylorTransportHom_zero_increments_eq_coefficientMap]
  exact φ.taylorTransportHom_comp_pullback Δ χ a

/-- Coefficient identities already obtained after ordinary pullback
descend through the actual composed analytic extraction. -/
theorem taylorTransportHom_comp_pullback_congr (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (χ : OrdinaryChartMap d e)
    {a b : CoefficientArray n (ChartGerm e)}
    (hab : χ.taylorTransportHom 0 a = χ.taylorTransportHom 0 b) :
    (χ.comp φ).taylorTransportHom (φ.taylorIncrements Δ χ) a =
      (χ.comp φ).taylorTransportHom (φ.taylorIncrements Δ χ) b := by
  have hmap (x : CoefficientArray n (ChartGerm e)) :
      (χ.comp φ).taylorTransportHom (φ.taylorIncrements Δ χ) x =
        φ.taylorTransportHom Δ (χ.taylorTransportHom 0 x) := by
    rw [χ.taylorTransportHom_zero_increments_eq_coefficientMap]
    exact φ.taylorTransportHom_comp_pullback Δ χ x
  rw [hmap a, hmap b, hab]

end OrdinaryChartMap

#print axioms closure_positiveClosureAlphabet
#print axioms OrdinaryChartMap.taylorTransportHom_coeff_grouped
#print axioms OrdinaryChartMap.taylorTransportHom_zero_increments_eq_coefficientMap
#print axioms OrdinaryChartMap.taylorTransportHom_comp_pullback
#print axioms OrdinaryChartMap.taylorTransportRingHom_comp_pullback
#print axioms OrdinaryChartMap.taylorTransportHom_comp_pullback_congr

end Hilbert16.Retest
