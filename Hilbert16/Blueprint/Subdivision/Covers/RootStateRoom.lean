import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Graphs.FiniteJetGraphs

/-!
# `TerminalBoxForm.RootStateRoom`

One declaration of `Hilbert16.Blueprint.Subdivision.Covers`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Hilbert16.Graphs

/-- In the simple-root branch of a terminal box, the realized state interval
between the root and the state coordinate lies inside the complex factor ball
and retains half the derivative lower bound.
Source: 09-subdivision.tex:370–378. -/
def TerminalBoxForm.RootStateRoom {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (root : Space a → Space N.profiles.count → ℝ) (c : ℝ) : Prop :=
  ∀ x ∈ P.region,
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let X := N.profiles.value p (P.coordinate x).1 1
    ∀ w ∈ Set.uIcc (root p X) (P.coordinate x).2,
      complexify (N.factor.arguments p X w) ∈
          Metric.ball N.factor.center N.factor.radius ∧
        c / 2 ≤ |deriv (N.factor.value p X) w|
