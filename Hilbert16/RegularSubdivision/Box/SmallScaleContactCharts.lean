import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.SmallScaleSignedNear
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.PreparedContactSubdivision
import Hilbert16.ScalarSubdivision.PureTimeContact
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.RestrictedSubdivision
/-! # Pure-time contact charts on the far small-scale overlap -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalyticOn parameterBase)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The overlap of a pure-time contact chart with an outer piece keeps
the contact coordinate and scalar. Its baseline is the selected contact
scale of that argument slot. Source: 09-subdivision.tex:115–146,540–571. -/
theorem smallScaleOuter_pureTime_contact_chart_reg
    (T O : ScalarIdentityPiece A)
    {M : ℕ} {V : Set (Space (a + 1))} {data : Fin M → Space (a + 1) → ℝ}
    (S : PreparedFamily V data) (j : Fin S.argumentCount) (c η : ℝ)
    (E : ScalarIdentityPiece A)
    (hE : E = intersectScalarPiece
      (pureTimeContactPiece T (S.argumentDefinable j) (S.argumentExponent j) c η) O) :
    let Ck := contactClockPiece T
      (contactBaseline_definable (S.argumentDefinable j) (S.argumentExponent j) c) η
    E.region ⊆ Ck.region ∧ E.coordinate = Ck.coordinate ∧
      E.scalar = Ck.scalar ∧ E.region ⊆ O.region := by
  dsimp only
  let Ck := contactClockPiece T
    (contactBaseline_definable (S.argumentDefinable j) (S.argumentExponent j) c) η
  have hpiece : Ck =
      pureTimeContactPiece T (S.argumentDefinable j) (S.argumentExponent j) c η := rfl
  rw [hE, ← hpiece]
  dsimp only [intersectScalarPiece, restrictScalarPiece]
  exact ⟨fun x hx => hx.2, rfl, rfl, fun x hx => hx.1⟩

#print axioms smallScaleOuter_pureTime_contact_chart_reg

end Hilbert16.ScalarSubdivision
