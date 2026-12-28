import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.PreparedRationalDataIdentity
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
/-! # Positive amplitude and exact Euler multiplier of prepared rational data -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic argumentCube)

theorem rational_prepared_clock_factor {τ B U t : ℝ} (hτ : 0 < τ) (hB : 0 < B) (hU : 0 < U)
    (e : ℚ) (σ f : ℝ) (ht : t = B * Real.rpow τ (e : ℝ) * U) :
    σ * τ / t * f = B⁻¹ * Real.rpow τ ((1 - e : ℚ) : ℝ) * (σ / U * f) := by
  rw [ht, Rat.cast_sub, Rat.cast_one]
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_sub hτ, Real.rpow_one]
  field_simp [ne_of_gt hB, ne_of_gt hU, ne_of_gt (Real.rpow_pos_of_pos hτ (e : ℝ))]

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Preparing the old positive clock extracts a positive coefficient
amplitude and a rational time power while retaining its reciprocal
strong unit in the joint field. Source: 09-subdivision.tex:78–105,384–401. -/
theorem preparedRationalClock_identity {C : Set (Space (a + 1))}
    (R : RationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.clockPreparationData) (E : RealComplexStrongUnits Q.unit)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := ((preparedClockPiece P hC hopen Q).coordinate x).1
    let k := Fin.last ((M + 1) + (q + 1))
    0 < (Q.coefficient k p)⁻¹ ∧
      (preparedClockPiece P hC hopen Q).scalar p ((preparedClockPiece P hC hopen Q).coordinate x) =
        (Q.coefficient k p)⁻¹ * Real.rpow τ ((1 - Q.exponent k : ℚ) : ℝ) *
          (rationalStateFunction M q (preparedRationalCoefficientMap E Q.side
            (complexify (preparedCoefficientInput R Q p τ (P.coordinate x).2)))).re := by
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let τ := ((preparedClockPiece P hC hopen Q).coordinate x).1
  let y := preparationArguments Q p τ
  let k := Fin.last ((M + 1) + (q + 1))
  have hτ : 0 < τ := (preparedClockPiece P hC hopen Q).positive_clock x hx
  have hy : y ∈ argumentCube Q.argumentCount := preparedClockPiece_bounded_arguments P hC hopen Q x hx
  obtain ⟨W, _, hcube, hu⟩ := Q.unitNeighborhood
  have hU : 0 < Q.unit k y := (hu k).2 y (hcube hy)
  have hclock : (P.coordinate x).1 = Q.coefficient k p * Real.rpow τ (Q.exponent k : ℝ) * Q.unit k y := by
    have h := preparedClockPiece_representation P hC hopen Q k x hx
    simp only [k, RationalScalarData.clockPreparationData, Fin.snoc_last,
      clockBasePoint_eq, Fin.snoc_last] at h
    dsimp only [y, preparationArguments, p, τ, k]
    exact h
  have hB : 0 < Q.coefficient k p := by
    have hold := P.positive_clock x hx.1
    rw [hclock] at hold
    exact pos_of_mul_pos_left (pos_of_mul_pos_left hold hU.le)
      (Real.rpow_pos_of_pos hτ (Q.exponent k : ℝ)).le
  refine ⟨inv_pos.mpr hB, ?_⟩
  have hmap := congrArg Complex.re (preparedRationalCoefficientMap_actual R hC hopen Q E hx)
  simp only [Complex.ofReal_re] at hmap
  rw [hmap]
  have hfield : (preparedClockPiece P hC hopen Q).scalar p
      ((preparedClockPiece P hC hopen Q).coordinate x) =
      ((P.coordinate x).1 - Q.center p) / (P.coordinate x).1 * P.scalar p (P.coordinate x) :=
    clockChangePiece_scalar P Q.center Q.sideSign (preparedClockDomain P hC hopen Q) p (P.coordinate x)
  have hratio : (P.coordinate x).1 - Q.center p = Q.side * τ := by
    dsimp only [τ, preparedClockPiece, clockChangePiece, clockChangeCoordinate, signedClock]
    rcases Q.sideSign with hs | hs <;> rw [hs] <;> dsimp only [p] <;> ring
  rw [hfield, hratio]
  exact rational_prepared_clock_factor hτ hB hU (Q.exponent k) Q.side
    (P.scalar p (P.coordinate x)) hclock

#print axioms rational_prepared_clock_factor
#print axioms preparedRationalClock_identity

end Hilbert16.ScalarSubdivision
