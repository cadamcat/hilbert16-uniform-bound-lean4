import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PreparedAllSmallProfiles
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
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
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- The prepared clock pieces of all open cells of a prepared pole band. -/
def PreparedPoleBand.cellPieces (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) : Set (ScalarIdentityPiece A) :=
  Set.range fun c : OpenStratifiedClockCell E.preparation =>
    preparedClockPiece P (E.preparation.definableCell c.val) c.property
      (E.preparation.prepared c.val)

/-- The exponent pairs of all all-small profiles of a prepared pole band. -/
def PreparedPoleBand.linearExponents (E : PreparedPoleBand f F j i earlier) : Set (ℚ × ℚ) :=
  {e | ∃ (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
      (large : Fin (F.degree j.val) → Bool) (k : Fin (E.allSmallProfiles c r large).count),
      e = ((E.allSmallProfiles c r large).clockPower k, (E.allSmallProfiles c r large).statePower k)}

theorem PreparedPoleBand.cellPieces_finite (E : PreparedPoleBand f F j i earlier)
    (P : ScalarIdentityPiece A) : (E.cellPieces P).Finite :=
  Set.finite_range _

theorem PreparedPoleBand.linearExponents_finite (E : PreparedPoleBand f F j i earlier) :
    E.linearExponents.Finite := by
  classical
  have h : E.linearExponents = ⋃ (c : Fin E.preparation.count)
      (r : Fin (max f.totalDegree g.totalDegree + 1)) (large : Fin (F.degree j.val) → Bool),
      Set.range (fun k : Fin (E.allSmallProfiles c r large).count =>
        ((E.allSmallProfiles c r large).clockPower k, (E.allSmallProfiles c r large).statePower k)) := by
    ext e
    simp only [PreparedPoleBand.linearExponents, mem_setOf_eq, mem_iUnion, mem_range]
    constructor
    · rintro ⟨c, r, large, k, rfl⟩
      exact ⟨c, r, large, k, rfl⟩
    · rintro ⟨c, r, large, k, hk⟩
      exact ⟨c, r, large, k, hk.symm⟩
  rw [h]
  exact Set.finite_iUnion fun c => Set.finite_iUnion fun r => Set.finite_iUnion fun _ =>
    Set.finite_range _

end Hilbert16.ScalarSubdivision
