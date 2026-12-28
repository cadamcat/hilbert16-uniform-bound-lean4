import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Graphs.FiniteJetGraphs

/-!
# `ScalarCover.InitialForms`

One declaration of `Hilbert16.Blueprint.Subdivision.Covers`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Hilbert16.Graphs

def ScalarCover.InitialForms {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) (ε : ℝ) : Prop :=
  ∀ j, (∀ x ∈ (S.piece j).region,
    (S.piece j).scalar (fun i => x (Fin.castAdd 2 i)) ((S.piece j).coordinate x) = 0) ∨
      (∃ B : UniformBoxForm (S.piece j), B.Certified) ∨ Nonempty (AnnulusForm (S.piece j) ε)
