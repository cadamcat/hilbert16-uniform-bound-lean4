import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.BoxRecursion
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.TerminalBoxRestriction
/-! # A terminal subdivision restricts to a terminal child -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Cutting a terminal subdivision to an open subpiece leaves every child
terminal. The subpiece keeps no new coordinate: `exists_restrict_terminal`
retains the original terminal charts.
Source: 09-subdivision.tex:384–401,540–583. -/
theorem exists_terminal_of_terminal_subdivision
    {T : ScalarIdentityPiece A} (ε : ℝ) (D : ScalarPieceSubdivision T)
    (hD : ∀ k, Nonempty (TerminalBoxForm (D.piece k) ε))
    (Q : ScalarIdentityPiece A) (hsub : Q.region ⊆ T.region) :
    ∃ E : ScalarPieceSubdivision Q, ∀ l, terminalScalarPiece (E.piece l) ε := by
  obtain ⟨E, hE⟩ := D.exists_restrict_terminal hD Q hsub
  exact ⟨E, fun l => Or.inr (Or.inl (hE l))⟩

#print axioms exists_terminal_of_terminal_subdivision

end Hilbert16.ScalarSubdivision
