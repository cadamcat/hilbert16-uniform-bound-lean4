import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge

/-!
# `TerminalPieceCatalog`

One declaration of `Hilbert16.Blueprint.Terminal.Cases`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Finite alternatives for one prepared identity piece. Each alternative is
an independent kernel with finite strict domains and exact nearby endpoint
identities, not only an identity at a matched endpoint pair. -/
structure TerminalPieceCatalog {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) where
  count : ℕ
  letter : Fin count → TerminalLetter
  complete : ∀ V curve start finish, ScalarSubarc P V curve start finish →
    ∃ j, Nonempty (TerminalSubarc (letter j) V curve start finish)
