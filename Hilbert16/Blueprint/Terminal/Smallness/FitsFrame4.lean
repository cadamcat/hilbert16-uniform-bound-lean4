import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame

/-!
# `TerminalBoxForm.FitsFrame`

One declaration of `Hilbert16.Blueprint.Terminal.Smallness`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

def TerminalBoxForm.FitsFrame {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (F : TerminalAnalyticFrame) : Prop :=
  N.profiles.FitsFrame F ∧ N.factor.FitsFrame F ∧ N.clockPower ∈ F.clockPowers ∧
    ((∃ center : Space a → ℝ, ∀ x ∈ P.region,
        |(P.coordinate x).2 - center (fun i => x (Fin.castAdd 2 i))| < ε ∧
        F.regularMargin ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
          (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
          (P.coordinate x).2|) ∨
      (∃ root : Space a → Space N.profiles.count → ℝ, (∀ x ∈ P.region,
        let p := fun j : Fin a => x (Fin.castAdd 2 j)
        let X := N.profiles.value p (P.coordinate x).1 1
        N.factor.value p X (root p X) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p X) (root p X)| ∧
        |(P.coordinate x).2 - root p X| < ε ∧
        N.factor.value p 0 (root p 0) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p 0) (root p 0)|) ∧
        ScalarRootProfileRoom P N.profiles N.factor root F.regularMargin))
