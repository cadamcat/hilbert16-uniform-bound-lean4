import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedInverseClockDomains
import Hilbert16.ScalarSubdivision.RationalClockCoefficientDefinability
import Hilbert16.ScalarSubdivision.RationalDiskTransforms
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

end Hilbert16.ScalarSubdivision
