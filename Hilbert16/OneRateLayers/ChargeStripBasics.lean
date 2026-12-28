import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRightCharge
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Endpoint monomials and omitted charges of the reduced systems

At the two endpoints a fast monomial is the amplitude monomial times the layer exponential to the
power of the right (slow time zero) or left (slow time one) charge; a multi-index omitted at budget
`K` has both charges above `K`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- A product of powers of powers of one number is a power with the weighted exponent sum. -/
theorem pow_sum_mul_eq (ζ : ℂ) {n : ℕ} (w μ : Fin n → ℕ) :
    (∏ i : Fin n, (ζ ^ w i) ^ μ i) = ζ ^ (∑ i : Fin n, w i * μ i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  congr 1 with i
  exact (pow_mul ζ (w i) (μ i)).symm

/-- At slow time zero a fast monomial is the amplitude monomial times `ζ` to the right charge. -/
theorem fastMonomial_layerEndpointRight {S : LayerSpec} (w : LayerBoundedPoint S)
    (ζ : ℂ) (μ : Fin (S.left.count + S.right.count) → ℕ) :
    fastMonomial (layerEndpointRight S w ζ) μ =
      fastMonomial (Fin.append w.1 w.2.1) μ * ζ ^ layerRightCharge S μ := by
  unfold layerEndpointRight fastMonomial layerRightCharge
  change (∏ i : Fin (S.left.count + S.right.count),
      (Fin.append w.1 (fun i => w.2.1 i * ζ ^ S.right.weight i) i) ^ μ i) =
    (∏ i : Fin (S.left.count + S.right.count),
      (Fin.append w.1 w.2.1 i) ^ μ i) *
        ζ ^ (∑ i : Fin S.right.count, S.right.weight i * μ (Fin.natAdd S.left.count i))
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib]
  have hpow : (∏ i : Fin S.right.count, (ζ ^ S.right.weight i) ^ μ (Fin.natAdd S.left.count i)) =
      ζ ^ (∑ i : Fin S.right.count, S.right.weight i * μ (Fin.natAdd S.left.count i)) := by
    exact pow_sum_mul_eq ζ S.right.weight (fun i => μ (Fin.natAdd S.left.count i))
  rw [hpow]
  ring

/-- At slow time one a fast monomial is the amplitude monomial times `ζ` to the left charge. -/
theorem fastMonomial_layerEndpointLeft {S : LayerSpec} (w : LayerBoundedPoint S)
    (ζ : ℂ) (μ : Fin (S.left.count + S.right.count) → ℕ) :
    fastMonomial (layerEndpointLeft S w ζ) μ =
      fastMonomial (Fin.append w.1 w.2.1) μ * ζ ^ layerLeftCharge S μ := by
  unfold layerEndpointLeft fastMonomial layerLeftCharge
  change (∏ i : Fin (S.left.count + S.right.count),
      (Fin.append (fun i => w.1 i * ζ ^ S.left.weight i) w.2.1 i) ^ μ i) =
    (∏ i : Fin (S.left.count + S.right.count),
      (Fin.append w.1 w.2.1 i) ^ μ i) *
        ζ ^ (∑ i : Fin S.left.count, S.left.weight i * μ (Fin.castAdd S.right.count i))
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib]
  have hpow : (∏ i : Fin S.left.count, (ζ ^ S.left.weight i) ^ μ (Fin.castAdd S.right.count i)) =
      ζ ^ (∑ i : Fin S.left.count, S.left.weight i * μ (Fin.castAdd S.right.count i)) := by
    exact pow_sum_mul_eq ζ S.left.weight (fun i => μ (Fin.castAdd S.right.count i))
  rw [hpow]
  ring

/-- A multi-index omitted at budget `K` has both charges above `K`. -/
theorem omitted_charge_lower_bounds {S : LayerSpec} {K : ℕ}
    {μ : LayerFastIndex S} (h : ¬ chargeRetained S K μ) :
    K + 1 ≤ layerLeftCharge S μ ∧ K + 1 ≤ layerRightCharge S μ := by
  simp only [chargeRetained, not_or] at h
  omega

end Hilbert16.OneRateLayers
