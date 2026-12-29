import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover

/-!
# `ScalarCover.TerminalForms`

One declaration of `Hilbert16.Blueprint.Subdivision.Covers`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Hilbert16.Graphs

def ScalarCover.TerminalForms {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) (ε : ℝ) : Prop :=
  ∀ j, (∀ x ∈ (S.piece j).region,
    (S.piece j).scalar (fun i => x (Fin.castAdd 2 i)) ((S.piece j).coordinate x) = 0) ∨
      Nonempty (TerminalBoxForm (S.piece j) ε) ∨ Nonempty (AnnulusForm (S.piece j) ε)
