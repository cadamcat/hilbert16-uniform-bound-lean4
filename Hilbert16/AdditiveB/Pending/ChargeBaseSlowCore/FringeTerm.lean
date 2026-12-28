import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.Blueprint.Controls
/-! # The fringe term of a slow expansion as a sum over its terms -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner chargeArguments chargeSeries
  chargeProfileSum)
open Hilbert16.OneRateLayers (smallTaylorCoeff)
open scoped BigOperators

namespace SlowChargeExpansion

variable {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}

/-- The fringe term of an expansion is the sum over its terms of the prefactor times the truncated outer series at
the inner kernels.
Proof sketch: unfold `chargeFringeTerm`, `prefactors`, `fringe`, `termsOf`; `Finset.mul_sum`, `Finset.sum_comm` for the
`j`-sum and `Finset.sum_fiberwise_of_maps_to` (or `Finset.sum_image'`) for the regrouping of the terms by their
prefactor (`(E.term t).prefactor ∈ prefactors` by `Finset.mem_image_of_mem`). Source: `06-additive.tex:1173–1183`. -/
theorem chargeFringeTerm_eq (E : SlowChargeExpansion d r θ₀ α₀ room upper) (J : ℕ) (R : ℝ) (q Q : ℂ)
    (w : ComplexSpace a) :
    Hilbert16.AdditiveA.chargeFringeTerm d E.prefactors E.fringe J R q Q w =
      ∑ t : Fin E.count, Hilbert16.AdditiveA.chargePrefactor d (E.term t).prefactor q Q *
        ∑ j ∈ Finset.range J, (E.term t).fringeCoeff j R q (chargeArguments d q Q) w * Q⁻¹ ^ j := by
  unfold Hilbert16.AdditiveA.chargeFringeTerm Hilbert16.AdditiveB.SlowChargeExpansion.prefactors
    Hilbert16.AdditiveB.SlowChargeExpansion.fringe Hilbert16.AdditiveB.SlowChargeExpansion.termsOf
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ.image fun t : Fin E.count => (E.term t).prefactor)
    (g := fun t : Fin E.count => (E.term t).prefactor)
    (fun t _ => Finset.mem_image_of_mem _ (Finset.mem_univ t))]
  apply Finset.sum_congr rfl
  intro π _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [(Finset.mem_filter.mp ht).2]

end SlowChargeExpansion

end Hilbert16.AdditiveB
