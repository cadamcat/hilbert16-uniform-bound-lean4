import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # One finite support shift for both terminal residual signs -/

noncomputable section

namespace Hilbert16.Blueprint

open Set
open scoped Pointwise

/-- Both sign arrays have one common lower exponent, including zero arrays.
No coefficient germ is divided by its value at the ordinary base point.
Source: 11-counting.tex:872–875. -/
theorem PairedArray.common_lower_bound {m n : ℕ} {b : Space n} (A : PairedArray m n b) :
    ∃ δ : Retest.FlagExponent m, ∀ sign ν, ν < δ → (A sign).coeff ν = 0 := by
  let δ := min (A false).toHahnSeries.order (A true).toHahnSeries.order
  refine ⟨δ, ?_⟩
  intro sign ν hν
  cases sign with
  | false => exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hν (min_le_left _ _))
  | true => exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hν (min_le_right _ _))

/-- Multiplying a lower-bounded series by the opposite shift and a positive
unit gives no negative coefficients. Source: 04-calculus.tex:315–354. -/
theorem shifted_series_positive {m n : ℕ} {b : Space n}
    (A U : HahnSeries (Retest.FlagExponent m) (ComplexOrdinaryGerm b))
    (δ : Retest.FlagExponent m)
    (lower : ∀ ν, ν < δ → A.coeff ν = 0)
    (positive : ∀ ν, ν < 0 → U.coeff ν = 0) :
    ∀ ν, ν < 0 → ((HahnSeries.single (-δ) 1 * A) * U).coeff ν = 0 := by
  intro ν hν
  by_contra hcoeff
  have hsupport : ν ∈ ((HahnSeries.single (-δ) 1 * A) * U).support := hcoeff
  obtain ⟨s, hs, t, ht, hst⟩ := HahnSeries.support_mul_subset hsupport
  obtain ⟨r, hr, a, ha, hra⟩ := HahnSeries.support_mul_subset hs
  have hrvalue : r = -δ := HahnSeries.support_single_subset hr
  have hδa : δ ≤ a := le_of_not_gt (fun hlt => ha (lower a hlt))
  have htzero : 0 ≤ t := le_of_not_gt (fun hlt => ht (positive t hlt))
  have hszero : 0 ≤ s := by
    rw [← hra, hrvalue]
    simpa [add_comm] using add_le_add_left hδa (-δ)
  have hνzero : 0 ≤ ν := by rw [← hst]; exact add_nonneg hszero htzero
  exact (not_le_of_gt hν) hνzero

#print axioms PairedArray.common_lower_bound
#print axioms shifted_series_positive

end Hilbert16.Blueprint
