import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceSplit
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge

/-!
# `TerminalPieceSplit.single`

One declaration of `Hilbert16.Blueprint.Terminal.Cases`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- The trivial refinement: the piece itself, with its own form and catalog. -/
def TerminalPieceSplit.single {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (hform : (∀ x ∈ P.region, P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) = 0) ∨
      Nonempty (TerminalBoxForm P ε) ∨ Nonempty (AnnulusForm P ε))
    (C : TerminalPieceCatalog P) : TerminalPieceSplit P ε where
  count := 1
  piece := fun _ => P
  subset := fun _ => subset_rfl
  dense := fun p => by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨0, subset_closure hz⟩
  forms := fun _ => hform
  catalog := fun _ => C
