import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRationalDataIdentity
import Hilbert16.ScalarSubdivision.PreparedRationalProfileData
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalScalarData
/-! # Bounded ordinary arguments from bounded prepared coefficient data -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily parameterBase argumentCube)

/-- Bounded selected data give bounded zero-exponent ordinary arguments.
The old clock need not be among the bounded selected slots.
Source: 09-subdivision.tex:384–401. -/
theorem PreparedFamily.bounded_ordinary_data {a N n : ℕ}
    {C : Set (Space (a + 1))} {f : Fin N → Space (a + 1) → ℝ}
    (Q : PreparedFamily C f) (ι : Fin n → Fin N) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ z ∈ C, ∀ k, |f (ι k) z| ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ p ∈ parameterBase C,
      ‖ordinaryPureData (Fin.append Q.argumentCoefficient (fun k => Q.coefficient (ι k)))
        (Fin.append Q.argumentExponent (fun k => Q.exponent (ι k))) p‖ ≤ L := by
  obtain ⟨K, hK, hunit⟩ := PreparedFamily.unit_bounds Q
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  let L := max 1 (B * K)
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨L, hL, fun p hp => ?_⟩
  obtain ⟨t, ht⟩ := hp
  let v : Space (a + 1) := Fin.snoc p t
  let y : Space Q.argumentCount := fun j => Q.argumentCoefficient j p *
    Real.rpow |t - Q.center p| (Q.argumentExponent j : ℝ)
  have hy : y ∈ argumentCube Q.argumentCount := by
    simpa only [v, y, Fin.init_snoc, Fin.snoc_last] using Q.boundedArguments v ht
  apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hL)).mpr
  intro j
  rw [Real.norm_eq_abs]
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [ordinaryPureData, Fin.append_left]
    split_ifs with h
    · have hk : |Q.argumentCoefficient k p| ≤ 1 := by
        simpa [y, h, Real.rpow_eq_pow] using hy k
      exact hk.trans hL
    · simpa only [abs_zero] using zero_le_one.trans hL
  · simp only [ordinaryPureData, Fin.append_right]
    split_ifs with h
    · have hrepr := Q.representation (ι k) v ht
      simp only [v, Fin.init_snoc, Fin.snoc_last] at hrepr
      change f (ι k) v = Q.coefficient (ι k) p *
        Real.rpow |t - Q.center p| (Q.exponent (ι k) : ℝ) * Q.unit (ι k) y at hrepr
      simp only [h, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero, mul_one] at hrepr
      have hu : 0 < Q.unit (ι k) y :=
        (inv_pos.mpr hKpos).trans_le (hunit (ι k) y hy).1
      have habs : |Q.coefficient (ι k) p| * Q.unit (ι k) y ≤ B := by
        simpa only [hrepr, abs_mul, abs_of_pos hu] using hbound v ht k
      have hmul : |Q.coefficient (ι k) p| * K⁻¹ ≤ B :=
        (mul_le_mul_of_nonneg_left (hunit (ι k) y hy).1 (abs_nonneg _)).trans habs
      calc
        |Q.coefficient (ι k) p| = (|Q.coefficient (ι k) p| * K⁻¹) * K := by
          rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hKpos), mul_one]
        _ ≤ B * K := mul_le_mul_of_nonneg_right hmul hKpos.le
        _ ≤ L := le_max_right _ _
    · simpa only [abs_zero] using zero_le_one.trans hL

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

theorem preparedRationalOrdinary_bounded {C : Set (Space (a + 1))}
    (R : RationalScalarData P M q) (Q : PreparedFamily C R.clockPreparationData)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ p ∈ parameterBase C, ‖preparedRationalOrdinary R Q p‖ ≤ L := by
  apply PreparedFamily.bounded_ordinary_data Q (fun k : Fin ((M + 1) + (q + 1)) => k.castSucc) hB
  intro v hv k
  simpa only [RationalScalarData.clockPreparationData, Fin.snoc_castSucc,
    RationalScalarData.preparationData] using hbound v hv k

/-- The actual paired ordinary-state image has a compact closure once
the original coefficient data and physical state are uniformly bounded.
Source: 09-subdivision.tex:384–401. -/
theorem preparedRationalOrdinaryState_isCompact {C : Set (Space (a + 1))}
    (R : RationalScalarData P M q) (Q : PreparedFamily C R.clockPreparationData)
    {B ρ : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    (hstate : ∀ x ∈ preparedClockRegion P C, |(P.coordinate x).2| ≤ ρ) :
    IsCompact (closure ((fun x : Space (a + 2) =>
      (preparedRationalOrdinary R Q (fun j => x (Fin.castAdd 2 j)), (P.coordinate x).2)) ''
        preparedClockRegion P C)) := by
  obtain ⟨L, _, hL⟩ := preparedRationalOrdinary_bounded R Q hB hbound
  apply ((isCompact_closedBall (0 : Space (Q.argumentCount + ((M + 1) + (q + 1)))) L).prod
    (isCompact_Icc : IsCompact (Icc (-ρ) ρ))).of_isClosed_subset isClosed_closure
  apply (Metric.isClosed_closedBall.prod isClosed_Icc).closure_subset_iff.mpr
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨?_, abs_le.mp (hstate x hx)⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply hL
  exact ⟨(P.coordinate x).1, by simpa only [clockBasePoint_eq] using hx.2⟩

#print axioms PreparedFamily.bounded_ordinary_data
#print axioms preparedRationalOrdinary_bounded
#print axioms preparedRationalOrdinaryState_isCompact

end Hilbert16.ScalarSubdivision
