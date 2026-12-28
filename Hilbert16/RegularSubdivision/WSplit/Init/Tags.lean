import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.RegularSubdivision.Init.Tags
import Hilbert16.RegularSubdivision.WSplit.ConjugatePoleMultisets
import Hilbert16.RegularSubdivision.WSplit.DirectionalContactSubdivision
import Hilbert16.RegularSubdivision.WSplit.PhysicalRealPoleFactors
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedAllSmallProfiles
import Hilbert16.RegularSubdivision.WSplit.PreparedFarEstimates
import Hilbert16.RegularSubdivision.WSplit.PreparedNumerators
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleDirections
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleExtraction
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.PreparedRatioProfiles
import Hilbert16.RegularSubdivision.WSplit.PreparedRationalCorrection
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.RegularSubdivision.WSplit.ZeroNumerator
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PhysicalPoleRational
import Hilbert16.ScalarSubdivision.PhysicalRationalIdentity
import Hilbert16.ScalarSubdivision.PhysicalScalarData
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedAllSmallProfiles
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ShiftedDenominators
import Hilbert16.ScalarSubdivision.SignedPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Prepared pole-band pieces and the exponents of their linear annuli

The prepared clock pieces of a pole band and the exponent pairs of its
all-small profiles are fixed by the preparation, before any tolerance.
Source: 09-subdivision.tex:207–269.
-/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- The prepared clock pieces of all open cells of a prepared pole band. -/
def PreparedPoleBand_w.cellPieces (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) : Set (ScalarIdentityPiece A) :=
  Set.range fun c : OpenStratifiedClockCell E.preparation =>
    preparedClockPiece P (E.preparation.definableCell c.val) c.property
      (E.preparation.prepared c.val)

/-- The exponent pairs of all all-small profiles of a prepared pole band. -/
def PreparedPoleBand_w.linearExponents (E : PreparedPoleBand_w f F j i earlier) : Set (ℚ × ℚ) :=
  {e | ∃ (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
      (large : Fin (F.degree j.val) → Bool) (k : Fin (E.allSmallProfiles c r large).count),
      e = ((E.allSmallProfiles c r large).clockPower k, (E.allSmallProfiles c r large).statePower k)}

theorem PreparedPoleBand_w.cellPieces_finite (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) : (E.cellPieces P).Finite :=
  Set.finite_range _

theorem PreparedPoleBand_w.linearExponents_finite (E : PreparedPoleBand_w f F j i earlier) :
    E.linearExponents.Finite := by
  classical
  have h : E.linearExponents = ⋃ (c : Fin E.preparation.count)
      (r : Fin (max f.totalDegree g.totalDegree + 1)) (large : Fin (F.degree j.val) → Bool),
      Set.range (fun k : Fin (E.allSmallProfiles c r large).count =>
        ((E.allSmallProfiles c r large).clockPower k, (E.allSmallProfiles c r large).statePower k)) := by
    ext e
    simp only [PreparedPoleBand_w.linearExponents, mem_setOf_eq, mem_iUnion, mem_range]
    constructor
    · rintro ⟨c, r, large, k, rfl⟩
      exact ⟨c, r, large, k, rfl⟩
    · rintro ⟨c, r, large, k, hk⟩
      exact ⟨c, r, large, k, hk.symm⟩
  rw [h]
  exact Set.finite_iUnion fun c => Set.finite_iUnion fun r => Set.finite_iUnion fun _ =>
    Set.finite_range _

end Hilbert16.ScalarSubdivision
