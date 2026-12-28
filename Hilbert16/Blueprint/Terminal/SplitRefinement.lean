import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCoverRefinement
import Hilbert16.Blueprint.Subdivision.Covers.TerminalForms
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceSplit
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.ScalarSubdivision.CoverAssembly
/-! # Refining a scalar cover by finite splits of its pieces -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Hilbert16.ScalarSubdivision

/-- The physical subdivision underlying a terminal split. -/
def TerminalPieceSplit.subdivision {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} (T : TerminalPieceSplit P ε) :
    ScalarPieceSubdivision P :=
  ⟨T.count, T.piece, T.subset, T.dense⟩

/-- Refinements of scalar covers compose. -/
def ScalarCoverRefinement.trans {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S S' S'' : ScalarCover A} (h : ScalarCoverRefinement S S')
    (h' : ScalarCoverRefinement S' S'') : ScalarCoverRefinement S S'' where
  parent := fun j => h.parent (h'.parent j)
  subset := fun j => (h'.subset j).trans (h.subset (h'.parent j))
  old_boundary := h.old_boundary.trans h'.old_boundary

/-- Replacing every piece of a scalar cover by its finite split gives a refined
scalar cover with terminal forms and a catalog on each new piece.
Source: 10-terminal.tex:9–19,1135–1145; 09-subdivision.tex:657–681. -/
theorem ScalarCover.exists_split_refinement {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) (ε : ℝ) (splits : ∀ j, TerminalPieceSplit (S.piece j) ε) :
    ∃ S' : ScalarCover A, Nonempty (ScalarCoverRefinement S S') ∧ S'.TerminalForms ε ∧
      Nonempty (∀ i, TerminalPieceCatalog (S'.piece i)) := by
  classical
  refine ⟨assembledCover S (fun j => (splits j).subdivision),
    ⟨assembledRefinement S (fun j => (splits j).subdivision)⟩, ?_, ?_⟩
  · intro k
    exact (splits _).forms _
  · exact ⟨fun k => (splits _).catalog _⟩

#print axioms ScalarCoverRefinement.trans
#print axioms ScalarCover.exists_split_refinement

end Hilbert16.Blueprint
