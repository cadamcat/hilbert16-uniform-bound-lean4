import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientStrata
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PhysicalRealPoleFactors
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleExtraction
import Hilbert16.ScalarSubdivision.PolePrefactorData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedEarlierData
import Hilbert16.ScalarSubdivision.PreparedPoleExtraction
import Hilbert16.ScalarSubdivision.PreparedPoleFactors
import Hilbert16.ScalarSubdivision.PreparedRadiusCuts
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Exact prepared real denominator and old-clock data -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {a : ℕ} {g : MvPolynomial (Fin (a + 1 + 1)) ℝ}

def poleBandDenominatorSlot (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F) (m : ℕ)
    (large : Fin (F.degree j.val) → Bool) :
    Fin (poleBandDataCount f F j (poleBandPrefactorCount F j + (1 + m))) :=
  poleBandEarlierSlot f F j _ (poleBandRetainedDenominatorSlot F j m large)

def poleBandOldClockSlot (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F) (m : ℕ) :
    Fin (poleBandDataCount f F j (poleBandPrefactorCount F j + (1 + m))) :=
  poleBandEarlierSlot f F j _ (poleBandRetainedClockSlot F j m)

variable {d m : ℕ} {A : PolynomialFieldFamily d a}
    {f : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem poleBandJointData_denominator (large : Fin (F.degree j.val) → Bool)
    (v : Space (a + 1)) :
    poleBandJointData f F j i (poleBandRetainedData F j i earlier)
      (poleBandDenominatorSlot f F j m large) v = (poleBandPrefactor F j i large v).re := by
  rw [poleBandDenominatorSlot, poleBandJointData_earlier, poleBandRetainedData_denominator]

theorem poleBandJointData_oldClock (v : Space (a + 1)) :
    poleBandJointData f F j i (poleBandRetainedData F j i earlier)
      (poleBandOldClockSlot f F j m) v = v (Fin.last a) := by
  rw [poleBandOldClockSlot, poleBandJointData_earlier, poleBandRetainedData_clock]

theorem PreparedPoleBand.denominator_representation
    (E : PreparedPoleBand f F j i (poleBandRetainedData F j i earlier))
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (large : Fin (F.degree j.val) → Bool) (x : Space (a + 2))
    (hx : x ∈ preparedClockRegion P (E.preparation.cell c.val)) :
    let Q := E.preparation.prepared c.val
    let p := fun l => x (Fin.castAdd 2 l)
    let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
    let slot := poleBandDenominatorSlot f F j m large
    (poleBandPrefactor F j i large (clockBasePoint P x)).re =
      Q.coefficient slot p * Real.rpow τ (Q.exponent slot : ℝ) *
        Q.unit slot (preparationArguments Q p τ) := by
  have h := E.earlier_representation P c (poleBandRetainedDenominatorSlot F j m large) x hx
  rw [poleBandRetainedData_denominator] at h
  exact h

theorem PreparedPoleBand.oldClock_representation
    (E : PreparedPoleBand f F j i (poleBandRetainedData F j i earlier))
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (x : Space (a + 2)) (hx : x ∈ preparedClockRegion P (E.preparation.cell c.val)) :
    let Q := E.preparation.prepared c.val
    let p := fun l => x (Fin.castAdd 2 l)
    let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property Q).coordinate x).1
    let slot := poleBandOldClockSlot f F j m
    (P.coordinate x).1 = Q.coefficient slot p * Real.rpow τ (Q.exponent slot : ℝ) *
      Q.unit slot (preparationArguments Q p τ) := by
  have h := E.earlier_representation P c (poleBandRetainedClockSlot F j m) x hx
  rw [poleBandRetainedData_clock] at h
  simpa only [poleBandOldClockSlot, clockBasePoint_eq, Fin.snoc_last] using h

/-- The selected real prefactor agrees with the entire complex prefactor
and is nonzero on every sufficiently far physical piece. Other label
patterns may still have zero retained data.
Source: 09-subdivision.tex:223–254. -/
theorem PreparedPoleBand.far_retained_denominator
    (E : PreparedPoleBand f F j i (poleBandRetainedData F j i earlier))
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : OpenStratifiedClockCell E.preparation) (H : ℝ), K < H →
      ∀ (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool) x,
      x ∈ (farRadiusPiece _ (E.physicalRadiusFamily P c) H b).region →
      let v := clockBasePoint P x
      let large := poleFarLabel (F.degree j.val) (max f.totalDegree g.totalDegree) b
      poleBandPrefactor F j i large v = ((poleBandPrefactor F j i large v).re : ℂ) ∧
        (poleBandPrefactor F j i large v).re ≠ 0 := by
  obtain ⟨K₁, hK₁, hreal⟩ := E.far_pole_factors_real P hpos
  obtain ⟨K₂, hK₂, hnonzero⟩ := E.far_denominator_normalization P hpos
  refine ⟨max K₁ (2 * K₂), hK₁.trans (le_max_left _ _), fun c H hH b x hx => ?_⟩
  have hv : clockBasePoint P x ∈ F.base j.val :=
    E.strata.subset _ (E.preparation.subset c.val hx.1.2)
  have hr := (hreal c H ((le_max_left _ _).trans_lt hH) b x hx).1
  have hn := (hnonzero c H ((le_max_right _ _).trans hH.le) b x hx).1
  let large := poleFarLabel (F.degree j.val) (max f.totalDegree g.totalDegree) b
  have heq := poleBandPrefactor_eq F j i large (clockBasePoint P x) hv
  have him : (poleBandPrefactor F j i large (clockBasePoint P x)).im = 0 := by
    rw [heq]
    exact hr
  have hc : poleBandPrefactor F j i large (clockBasePoint P x) =
      ((poleBandPrefactor F j i large (clockBasePoint P x)).re : ℂ) := by
    apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im, him]
  refine ⟨hc, ?_⟩
  intro hz
  apply hn
  rw [← heq, hc, hz, Complex.ofReal_zero]

#print axioms PreparedPoleBand.denominator_representation
#print axioms PreparedPoleBand.oldClock_representation
#print axioms PreparedPoleBand.far_retained_denominator

end Hilbert16.ScalarSubdivision
