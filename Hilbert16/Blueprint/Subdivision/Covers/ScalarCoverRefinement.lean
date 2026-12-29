import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover

/-!
# `ScalarCoverRefinement`

One declaration of `Hilbert16.Blueprint.Subdivision.Covers`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Hilbert16.Graphs

/-- A refinement retains physical pieces and their original parameter tuple.
Its charts may use new moving centers and powers, with their full field
identities in ScalarIdentityPiece. Source: 09-subdivision.tex:343–595. -/
structure ScalarCoverRefinement {d a : ℕ} {A : PolynomialFieldFamily d a}
    (old new : ScalarCover A) where
  parent : Fin new.count → Fin old.count
  subset : ∀ j, (new.piece j).region ⊆ (old.piece (parent j)).region
  old_boundary : old.boundary ⊆ new.boundary
