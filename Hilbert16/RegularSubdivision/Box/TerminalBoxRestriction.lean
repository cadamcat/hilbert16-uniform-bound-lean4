import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.RestrictedSubdivision
/-! # Terminal forms on open physical subregions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P Q : ScalarIdentityPiece A} {ε : ℝ}

/-- A finite terminal subdivision restricts to any open physical
subpiece. Every child retains its original terminal chart.
Source: 09-subdivision.tex:384–401,543–555. -/
theorem ScalarPieceSubdivision.exists_restrict_terminal_reg
    (D : ScalarPieceSubdivision P) (hD : ∀ k, RegBox (D.piece k) ε)
    (Q : ScalarIdentityPiece A) (hsub : Q.region ⊆ P.region) :
    ∃ E : ScalarPieceSubdivision Q, ∀ k, RegBox (E.piece k) ε := by
  obtain ⟨E, hE⟩ := D.exists_restrict Q hsub
  refine ⟨E, fun k => ?_⟩
  obtain ⟨l, hl⟩ := hE k
  rw [hl]
  exact (hD l).restrictTo (fun _ hx => hx.2) rfl rfl

#print axioms ScalarPieceSubdivision.exists_restrict_terminal_reg

end Hilbert16.ScalarSubdivision
