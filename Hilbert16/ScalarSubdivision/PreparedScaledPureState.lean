import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.PreparedScaledContactInput
import Hilbert16.ScalarSubdivision.PreparedScaledMonomialBounds
import Hilbert16.ScalarSubdivision.PreparedScaledRationalIdentity
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaleClockStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SmallTimeArguments
/-! # Compact paired pure-time coefficient and state data -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic argumentCube)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

def preparedScaledPureState {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (x : Space (a + 2)) :
    Space (Q.argumentCount + ((M + 1) + (q + 1))) × ℝ :=
  ((fun j => scaledPreparedMonomials R Q j (fun k => x (Fin.castAdd 2 k)) *
    Real.rpow ((preparedClockPiece P hC hopen Q).coordinate x).1 (scaledPreparedPowers R Q j : ℝ)),
    (P.coordinate x).2)

theorem preparedScaledPureState_input {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (x : Space (a + 2)) :
    Fin.append (preparedScaledPureState R hC hopen Q x).1
      (fun _ : Fin 1 => (preparedScaledPureState R hC hopen Q x).2) =
      preparedScaledCoefficientInput R Q (fun k => x (Fin.castAdd 2 k))
        ((preparedClockPiece P hC hopen Q).coordinate x).1 (P.coordinate x).2 :=
  (preparedScaledCoefficientInput_pure R Q _ _ _).symm

/-- The full pure-time tuple, including nonzero coefficient powers, has
a compact paired state closure. Source: 09-subdivision.tex:130–146,384–401. -/
theorem preparedScaledPureState_isCompact {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData)
    {B ρ : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    (hs : ∀ x ∈ preparedClockRegion P C, |(P.coordinate x).2| ≤ ρ) :
    IsCompact (closure (preparedScaledPureState R hC hopen Q '' preparedClockRegion P C)) := by
  obtain ⟨L, hL, hbound⟩ := scaledPreparedMonomials_bounded R hC hopen Q hB hb
  apply ((isCompact_closedBall (0 : Space (Q.argumentCount + ((M + 1) + (q + 1)))) L).prod
    (isCompact_Icc : IsCompact (Icc (-ρ) ρ))).of_isClosed_subset isClosed_closure
  apply (Metric.isClosed_closedBall.prod isClosed_Icc).closure_subset_iff.mpr
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨?_, abs_le.mp (hs x hx)⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hL)).mpr
  intro j
  have hp : 0 < Real.rpow ((preparedClockPiece P hC hopen Q).coordinate x).1
      (scaledPreparedPowers R Q j : ℝ) :=
    Real.rpow_pos_of_pos ((preparedClockPiece P hC hopen Q).positive_clock x hx) _
  change |scaledPreparedMonomials R Q j (fun k => x (Fin.castAdd 2 k)) *
    Real.rpow ((preparedClockPiece P hC hopen Q).coordinate x).1 (scaledPreparedPowers R Q j : ℝ)| ≤ L
  rw [abs_mul, abs_of_pos hp]
  exact hbound j x hx

/-- The common unit arguments remain in their original closed cube on
the entire paired pure-state closure. Source: 09-subdivision.tex:138–146. -/
theorem preparedScaledPureState_unit_domain {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {v : Space (Q.argumentCount + ((M + 1) + (q + 1))) × ℝ}
    (hv : v ∈ closure (preparedScaledPureState R hC hopen Q '' preparedClockRegion P C)) :
    preparedRationalUnitArguments
      (complexify (Fin.append v.1 (fun _ : Fin 1 => v.2))) ∈ E.scaleClockQuotient.domain := by
  let Y := fun w : Space (Q.argumentCount + ((M + 1) + (q + 1))) × ℝ =>
    fun k : Fin Q.argumentCount => w.1 (Fin.castAdd ((M + 1) + (q + 1)) k)
  have hY : Continuous Y := continuous_pi (fun _ => (continuous_apply _).comp continuous_fst)
  have hmaps : MapsTo Y
      (preparedScaledPureState R hC hopen Q '' preparedClockRegion P C) (argumentCube Q.argumentCount) := by
    rintro _ ⟨x, hx, rfl⟩
    intro k
    simpa only [Y, preparedScaledPureState, scaledPreparedMonomials, scaledPreparedPowers,
      Fin.append_left] using preparedClockPiece_bounded_arguments P hC hopen Q x hx k
  have hlim := hmaps.closure_of_continuousOn hY.continuousOn
  rw [(argumentCube_isCompact Q.argumentCount).isClosed.closure_eq] at hlim
  apply E.scaleClockQuotient.cube
  refine ⟨Y v, hlim hv, ?_⟩
  funext k
  simp only [Y, complexify, preparedRationalUnitArguments, Fin.append_left]

#print axioms preparedScaledPureState_input
#print axioms preparedScaledPureState_isCompact
#print axioms preparedScaledPureState_unit_domain

end Hilbert16.ScalarSubdivision
