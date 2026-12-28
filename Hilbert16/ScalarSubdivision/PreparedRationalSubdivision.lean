import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinablePolynomialCalculus
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockRationalDisks
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ReclockedRationalData
/-! # Finite prepared clock subdivisions with rational certificates -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (AnalyticCellPartition PreparedFamily)

variable {d a N M q : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {B : Set (Space (a + 1))}
    {f : Fin N → Space (a + 1) → ℝ}

theorem preparedClockSubdivision_piece (E : AnalyticCellPartition B)
    (Q : ∀ j, PreparedFamily (E.cell j) f)
    (hbase : ∀ x ∈ P.region, clockBasePoint P x ∈ B)
    (l : Fin (preparedClockSubdivision P E Q hbase).count) :
    ∃ j : OpenClockCell E,
      (preparedClockSubdivision P E Q hbase).piece l =
        preparedClockPiece P (E.definableCell j.val) j.property (Q j.val) := by
  let k := Fin.cast (preparedClockSubdivision_count P E Q hbase) l
  refine ⟨(clockCellEnumeration E).symm k, ?_⟩
  have h := preparedClockSubdivision_piece_cast P E Q hbase k
  have hk : Fin.cast (preparedClockSubdivision_count P E Q hbase).symm k = l := Fin.ext rfl
  rw [hk] at h
  exact h

/-- The same fixed cell preparations give an actual finite physical
subdivision and exact rational disks for every child. Graph clock cells
are retained on actual frontiers by density.
Source: 09-subdivision.tex:78–105,466–470,566–573. -/
theorem RationalDiskData.exists_preparedSubdivision {R : RationalScalarData P M q} {ρ : ℝ}
    (D : RationalDiskData R ρ) (E : AnalyticCellPartition B)
    (Q : ∀ j, PreparedFamily (E.cell j) f)
    (hbase : ∀ x ∈ P.region, clockBasePoint P x ∈ B)
    (hsub : B ⊆ D.base) (hR : R.DefinableOn D.base) :
    ∃ T : ScalarPieceSubdivision P, ∀ l, ∃ j : OpenClockCell E,
      T.piece l = preparedClockPiece P (E.definableCell j.val) j.property (Q j.val) ∧
      ∃ Rl : RationalScalarData (T.piece l) M q,
        ∃ Dl : RationalDiskData Rl ρ,
          Dl.base = previousClockBase (Q j.val).center (Q j.val).side ⁻¹' E.cell j.val ∧
          Rl.DefinableOn Dl.base := by
  refine ⟨preparedClockSubdivision P E Q hbase, fun l => ?_⟩
  obtain ⟨j, hj⟩ := preparedClockSubdivision_piece E Q hbase l
  refine ⟨j, hj, ?_⟩
  rw [hj]
  have hcell : E.cell j.val ⊆ D.base := by
    intro v hv
    exact hsub ((E.cover v).mpr ⟨j.val, hv⟩)
  refine ⟨R.preparedClock (E.definableCell j.val) j.property (Q j.val),
    D.preparedClock (E.definableCell j.val) j.property (Q j.val) hcell, rfl, ?_⟩
  exact R.preparedClock_definable (E.definableCell j.val) j.property (Q j.val)
    ⟨hR.1.mono (E.definableCell j.val) hcell, hR.2.mono (E.definableCell j.val) hcell⟩

#print axioms preparedClockSubdivision_piece
#print axioms RationalDiskData.exists_preparedSubdivision

end Hilbert16.ScalarSubdivision
