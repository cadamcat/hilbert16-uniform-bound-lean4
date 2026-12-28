import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientStrata
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.FarRationalCorrection
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedNumerator
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleExtraction
import Hilbert16.ScalarSubdivision.PolePrefactorData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedLeadingPrefactor
import Hilbert16.ScalarSubdivision.PreparedPrefactorData
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalCorrection
import Hilbert16.ScalarSubdivision.RationalCorrectionArguments
import Hilbert16.ScalarSubdivision.RationalCorrectionField
import Hilbert16.ScalarSubdivision.RationalCorrectionFormula
import Hilbert16.ScalarSubdivision.RationalPrefactorField
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Exact rational scalar fields with all prepared clock units -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

theorem prepared_complex_rational_clock_factorization {τ : ℝ} (hτ : 0 < τ)
    (σ a b c U V W oldClock lead denominator : ℝ) (u correction : ℂ)
    (α β γ : ℚ) (m : ℤ)
    (hLead : lead = a * Real.rpow τ (α : ℝ) * U)
    (hDen : denominator = b * Real.rpow τ (β : ℝ) * V)
    (hOld : oldClock = c * Real.rpow τ (γ : ℝ) * W) :
    (σ * τ / oldClock : ℂ) * (lead : ℂ) * (denominator : ℂ)⁻¹ * u ^ m * correction =
      (σ * a / b / c : ℝ) * (Real.rpow τ ((1 + α - β - γ : ℚ) : ℝ) : ℂ) * u ^ m *
        ((U / V / W : ℝ) * correction) := by
  have h := prepared_rational_clock_factorization hτ σ a b c U V W oldClock lead denominator
    1 1 α β γ 0 hLead hDen hOld
  simp only [zpow_zero, mul_one] at h
  calc
    _ = ((σ * τ / oldClock * (lead / denominator) : ℝ) : ℂ) * u ^ m * correction := by
      push_cast
      ring
    _ = _ := by rw [h]; push_cast; ring

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

def PreparedPoleBand.rationalAmplitude
    (E : PreparedPoleBand f F j i (poleBandRetainedData F j i earlier))
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool) (p : Space a) : ℝ :=
  let Q := E.preparation.prepared c
  Q.side * Q.coefficient (poleBandCoefficientSlot f F j _ r) p /
    Q.coefficient (poleBandDenominatorSlot f F j m large) p /
      Q.coefficient (poleBandOldClockSlot f F j m) p

def PreparedPoleBand.rationalClockPower
    (E : PreparedPoleBand f F j i (poleBandRetainedData F j i earlier))
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool) : ℚ :=
  let Q := E.preparation.prepared c
  1 + Q.exponent (poleBandCoefficientSlot f F j _ r) -
    Q.exponent (poleBandDenominatorSlot f F j m large) - Q.exponent (poleBandOldClockSlot f F j m)

/-- The full physical scalar, after recentering the Euler clock, has
an exact independent analytic prefactor. The denominator and old-clock
units remain in that prefactor. Source: 09-subdivision.tex:78–105,233–254. -/
theorem PreparedPoleBand.rational_scalar_identity
    (E : PreparedPoleBand f F j i (poleBandRetainedData F j i earlier))
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (V : RealComplexStrongUnits (E.preparation.prepared c.val).unit)
    (r : Fin (max f.totalDegree g.totalDegree + 1)) (large : Fin (F.degree j.val) → Bool)
    (R T : Finset (Fin (F.degree j.val))) (x : Space (a + 2))
    (hx : x ∈ preparedClockRegion P (E.preparation.cell c.val))
    (hu : (P.coordinate x).2 ≠ 0)
    (hr : poleBandCoefficients f F j i r (clockBasePoint P x) ≠ 0)
    (hp : ∀ k, large k = false → poleBandDisplacement F j i k (clockBasePoint P x) ≠ 0)
    (hB : poleBandPrefactor F j i large (clockBasePoint P x) =
      ((poleBandPrefactor F j i large (clockBasePoint P x)).re : ℂ))
    (hscalar : P.scalar (fun l => x (Fin.castAdd 2 l)) (P.coordinate x) =
      (poleBandNumerator f F j i (clockBasePoint P x)).eval (P.coordinate x).2 /
        (translatedPolynomial (fiberPolynomial g (clockBasePoint P x))
          ((regularPoleBandCenters F j).center i.1 (clockBasePoint P x)) (stateSign i.2)).eval
            (P.coordinate x).2)
    (hcorr : let Q := E.preparation.prepared c.val
      let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
      rationalCorrectionFunction V (poleBandCorrectionData f F j _ r large R T)
        (complexify (E.correctionInput c.val r large (fun l => x (Fin.castAdd 2 l)) τ
          (P.coordinate x).2)) =
        (1 + (numeratorCorrection (fun k => poleBandCoefficients f F j i k (clockBasePoint P x))
          r (P.coordinate x).2 : ℂ)) *
          poleReciprocalUnit (fun k => poleBandDisplacement F j i k (clockBasePoint P x))
            large ((P.coordinate x).2 : ℂ)) :
    let Q := E.preparation.prepared c.val
    let p := fun l => x (Fin.castAdd 2 l)
    let P' := preparedClockPiece P (E.preparation.definableCell c.val) c.property Q
    let τ := (P'.coordinate x).1
    (P'.scalar p (P'.coordinate x) : ℂ) =
      (E.rationalAmplitude c.val r large p : ℂ) *
        (Real.rpow τ (E.rationalClockPower c.val r large : ℝ) : ℂ) *
        ((P.coordinate x).2 : ℂ) ^ ((r.val : ℤ) - poleStatePower large) *
        rationalPrefactorFunction V (poleBandCorrectionData f F j _ r large R T)
          (poleBandDenominatorSlot f F j m large) (poleBandOldClockSlot f F j m)
          (complexify (E.correctionInput c.val r large p τ (P.coordinate x).2)) := by
  let Q := E.preparation.prepared c.val
  let p : Space a := fun l => x (Fin.castAdd 2 l)
  let P' := preparedClockPiece P (E.preparation.definableCell c.val) c.property Q
  let τ := (P'.coordinate x).1
  let Y := preparationArguments Q p τ
  let Z := E.correctionInput c.val r large p τ (P.coordinate x).2
  let C := poleBandCorrectionData f F j (poleBandPrefactorCount F j + (1 + m)) r large R T
  let den := poleBandDenominatorSlot f F j m large
  let old := poleBandOldClockSlot f F j m
  let lead := poleBandCoefficientSlot f F j (poleBandPrefactorCount F j + (1 + m)) r
  have hv : clockBasePoint P x ∈ F.base j.val :=
    E.strata.subset _ (E.preparation.subset c.val hx.2)
  have hrat := poleBand_rational_independent_factorization E P c V r large R T x hx hv hu hr hp hcorr
  dsimp only at hrat
  rw [← poleBandPrefactor_eq F j i large (clockBasePoint P x) hv, hB] at hrat
  have hY : correctionUnitArguments (complexify Z) = complexify Y := by
    ext k
    simp only [Z, PreparedPoleBand.correctionInput, correctionArguments, correctionUnitArguments,
      complexify, Fin.append_left]
    rfl
  have hYdom : correctionUnitArguments (complexify Z) ∈ V.domain := by
    rw [hY]
    exact V.cube ⟨Y, preparedClockPiece_bounded_arguments P
      (E.preparation.definableCell c.val) c.property Q x hx, rfl⟩
  have hunit (k : Fin (poleBandDataCount f F j (poleBandPrefactorCount F j + (1 + m)))) :
      V.value k (correctionUnitArguments (complexify Z)) = (Q.unit k Y : ℂ) := by
    rw [hY]
    exact V.all_real_eq k Y (hY ▸ hYdom)
  have hmul := preparedClockPiece_scalar_multiplier P (E.preparation.definableCell c.val)
    c.property Q x
  change (P'.scalar p (P'.coordinate x) : ℂ) = _
  rw [hmul, hscalar, Complex.ofReal_mul, hrat]
  have h := prepared_complex_rational_clock_factorization (P'.positive_clock x hx)
    Q.side (Q.coefficient lead p) (Q.coefficient den p) (Q.coefficient old p)
    (Q.unit lead Y) (Q.unit den Y) (Q.unit old Y) (P.coordinate x).1
    (poleBandCoefficients f F j i r (clockBasePoint P x))
    (poleBandPrefactor F j i large (clockBasePoint P x)).re
    ((P.coordinate x).2 : ℂ) (rationalCorrectionFunction V C (complexify Z))
    (Q.exponent lead) (Q.exponent den) (Q.exponent old) ((r.val : ℤ) - poleStatePower large)
    (E.coefficient_representation P c r x hx) (E.denominator_representation P c large x hx)
    (E.oldClock_representation P c x hx)
  change _ = (E.rationalAmplitude c.val r large p : ℂ) *
    (Real.rpow τ (E.rationalClockPower c.val r large : ℝ) : ℂ) *
    ((P.coordinate x).2 : ℂ) ^ ((r.val : ℤ) - poleStatePower large) *
    rationalPrefactorFunction V C den old (complexify Z)
  rw [rationalPrefactorFunction, hunit, hunit, hunit]
  rw [show C.leading = lead from rfl]
  push_cast at h
  dsimp only [PreparedPoleBand.rationalAmplitude, PreparedPoleBand.rationalClockPower]
  push_cast
  dsimp only [Q, P', τ, lead, den, old] at h ⊢
  convert h using 1 <;> ring

#print axioms prepared_complex_rational_clock_factorization
#print axioms PreparedPoleBand.rational_scalar_identity

end Hilbert16.ScalarSubdivision
