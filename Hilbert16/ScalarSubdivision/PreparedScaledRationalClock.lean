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
import Hilbert16.ScalarSubdivision.PreparedRationalClockFactor
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.PreparedScaledRationalIdentity
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaleClockStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Positive prepared scale-to-clock amplitude and exact time power -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic argumentCube)

theorem scaled_rational_prepared_clock_factor {τ A B U V L t : ℝ}
    (hτ : 0 < τ) (hB : 0 < B) (hU : 0 < U) (hV : 0 < V)
    (eL eT : ℚ) (σ f : ℝ)
    (hL : L = A * Real.rpow τ (eL : ℝ) * U)
    (ht : t = B * Real.rpow τ (eT : ℝ) * V) :
    σ * τ / t * (L * f) =
      (A / B) * Real.rpow τ ((1 + eL - eT : ℚ) : ℝ) * (σ / (V / U) * f) := by
  have hp : Real.rpow τ ((1 + eL - eT : ℚ) : ℝ) =
      Real.rpow τ ((1 - eT : ℚ) : ℝ) * Real.rpow τ (eL : ℝ) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_add hτ]
    congr 1
    push_cast
    ring
  rw [hL, rational_prepared_clock_factor hτ hB hV eT σ _ ht, hp]
  field_simp [ne_of_gt hB, ne_of_gt hU, ne_of_gt hV]
  <;> ring

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The positive normalization scale and old clock supply the exact
positive amplitude and rational time exponent; their unit quotient stays
inside the analytic field. Source: 09-subdivision.tex:384–401. -/
theorem preparedScaledRationalClock_identity {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let T := preparedClockPiece P hC hopen Q
    let τ := (T.coordinate x).1
    let kL := scaledScaleSlot M q
    let kT := scaledClockSlot M q
    0 < Q.coefficient kL p / Q.coefficient kT p ∧ T.scalar p (T.coordinate x) =
      (Q.coefficient kL p / Q.coefficient kT p) *
        Real.rpow τ ((1 + Q.exponent kL - Q.exponent kT : ℚ) : ℝ) *
          (rationalStateFunction M q (preparedRationalCoefficientMap E.scaleClockQuotient Q.side
            (complexify (preparedScaledCoefficientInput R Q p τ (P.coordinate x).2)))).re := by
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let T := preparedClockPiece P hC hopen Q
  let τ := (T.coordinate x).1
  let y := preparationArguments Q p τ
  let kL := scaledScaleSlot M q
  let kT := scaledClockSlot M q
  have hτ : 0 < τ := T.positive_clock x hx
  have hy : y ∈ argumentCube Q.argumentCount := preparedClockPiece_bounded_arguments P hC hopen Q x hx
  obtain ⟨W, _, hcube, hu⟩ := Q.unitNeighborhood
  have hUL : 0 < Q.unit kL y := (hu kL).2 y (hcube hy)
  have hUT : 0 < Q.unit kT y := (hu kT).2 y (hcube hy)
  have hscale : R.scale (clockBasePoint P x) =
      Q.coefficient kL p * Real.rpow τ (Q.exponent kL : ℝ) * Q.unit kL y := by
    have h := preparedClockPiece_representation P hC hopen Q kL x hx
    rw [ScaledRationalScalarData.preparationData_scale] at h
    exact h
  have hclock : (P.coordinate x).1 =
      Q.coefficient kT p * Real.rpow τ (Q.exponent kT : ℝ) * Q.unit kT y := by
    have h := preparedClockPiece_representation P hC hopen Q kT x hx
    rw [ScaledRationalScalarData.preparationData_clock, clockBasePoint_eq, Fin.snoc_last] at h
    exact h
  have hBL : 0 < Q.coefficient kL p := by
    have h := R.scale_positive x hx.1
    rw [hscale] at h
    exact pos_of_mul_pos_left (pos_of_mul_pos_left h hUL.le)
      (Real.rpow_pos_of_pos hτ (Q.exponent kL : ℝ)).le
  have hBT : 0 < Q.coefficient kT p := by
    have h := P.positive_clock x hx.1
    rw [hclock] at h
    exact pos_of_mul_pos_left (pos_of_mul_pos_left h hUT.le)
      (Real.rpow_pos_of_pos hτ (Q.exponent kT : ℝ)).le
  refine ⟨div_pos hBL hBT, ?_⟩
  have hmap := congrArg Complex.re (preparedScaledRationalCoefficientMap_actual R hC hopen Q E hx)
  simp only [Complex.ofReal_re] at hmap
  rw [hmap]
  have hfield : T.scalar p (T.coordinate x) =
      ((P.coordinate x).1 - Q.center p) / (P.coordinate x).1 * P.scalar p (P.coordinate x) :=
    clockChangePiece_scalar P Q.center Q.sideSign (preparedClockDomain P hC hopen Q) p (P.coordinate x)
  have hratio : (P.coordinate x).1 - Q.center p = Q.side * τ := by
    dsimp only [τ, T, preparedClockPiece, clockChangePiece, clockChangeCoordinate, signedClock]
    rcases Q.sideSign with hs | hs <;> rw [hs] <;> dsimp only [p] <;> ring
  rw [hfield, hratio, R.actual x hx.1]
  exact scaled_rational_prepared_clock_factor hτ hBT hUL hUT
    (Q.exponent kL) (Q.exponent kT) Q.side _ hscale hclock

#print axioms scaled_rational_prepared_clock_factor
#print axioms preparedScaledRationalClock_identity

end Hilbert16.ScalarSubdivision
