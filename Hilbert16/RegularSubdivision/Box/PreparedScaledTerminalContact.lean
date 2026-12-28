import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.TerminalBoxRestriction
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedScaledContactSubdivision
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Completing small-profile terminal cuts by contact charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- A terminal cut containing every small profile extends to a finite
subdivision of the entire prepared piece. The remaining children are
actual contact charts selected from the complete coefficient and unit
argument tuple. Source: 09-subdivision.tex:115–146,384–401. -/
theorem preparedScaledTerminal_or_contact_of_cut_reg {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    {δ η ε : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (S : ScalarIdentityPiece A)
    (hcover : ∀ x ∈ preparedClockRegion P C,
      ‖(preparedScaledProfiles R Q).value (fun j => x (Fin.castAdd 2 j))
        ((preparedClockPiece P hC hopen Q).coordinate x).1 1‖ < δ → x ∈ S.region)
    (E : ScalarPieceSubdivision S) (hE : ∀ k, RegBox (E.piece k) ε) :
    let T := preparedClockPiece P hC hopen Q
    ∃ D : ScalarPieceSubdivision T, ∀ k,
      RegBox (D.piece k) ε ∨
      ∃ j c, scaledPreparedPowers R Q j ≠ 0 ∧ 0 < c ∧
        D.piece k = pureTimeContactPiece T (scaledPreparedMonomials_definable R Q j)
          (scaledPreparedPowers R Q j) c η := by
  classical
  dsimp only
  let T := preparedClockPiece P hC hopen Q
  let property := fun V : ScalarIdentityPiece A =>
    RegBox V ε ∨
      ∃ j c, scaledPreparedPowers R Q j ≠ 0 ∧ 0 < c ∧
        V = pureTimeContactPiece T (scaledPreparedMonomials_definable R Q j)
          (scaledPreparedPowers R Q j) c η
  obtain ⟨D, hD⟩ := preparedScaledContactSubdivision R hC hopen Q hB hb hδ hη
  have hchildren (k : Fin D.count) :
      ∃ F : ScalarPieceSubdivision (D.piece k), ∀ l, property (F.piece l) := by
    rcases hD k with hs | hc
    · obtain ⟨F, hF⟩ := E.exists_restrict_terminal_reg hE (D.piece k)
        (fun x hx => hcover x (D.subset k hx) (hs.2.2 x hx))
      exact ⟨F, fun l => Or.inl (hF l)⟩
    · exact ⟨identityPieceSubdivision_reg _, fun _ => Or.inr hc⟩
  choose F hF using hchildren
  obtain ⟨G, hG⟩ := D.exists_compose_reg F
  refine ⟨G, fun k => ?_⟩
  obtain ⟨j, l, hk⟩ := hG k
  rw [hk]
  exact hF j l

#print axioms preparedScaledTerminal_or_contact_of_cut_reg

end Hilbert16.ScalarSubdivision
