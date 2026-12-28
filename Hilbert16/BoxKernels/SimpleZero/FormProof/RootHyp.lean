import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
/-!
# Simple-root data of a terminal box

The realized root hypothesis of a simple-root box, and the realized
ordinary block and state of a physical point.
Source: 09-subdivision.tex:365–401.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/-- The simple-root data of a box: a realized root with the frame margin,
within the tolerance of the state, persisting at zero profiles and on a
fixed profile neighbourhood. -/
def SimpleRootHyp (F : TerminalAnalyticFrame) (N : TerminalBoxForm P ε) : Prop :=
  ∃ root : Space a → Space N.profiles.count → ℝ, (∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (P.coordinate x).1 1
      N.factor.value p X (root p X) = 0 ∧
      F.regularMargin ≤ |deriv (N.factor.value p X) (root p X)| ∧
      |(P.coordinate x).2 - root p X| < ε ∧
      N.factor.value p 0 (root p 0) = 0 ∧
      F.regularMargin ≤ |deriv (N.factor.value p 0) (root p 0)|) ∧
    ScalarRootProfileRoom P N.profiles N.factor root F.regularMargin

/-- The realized ordinary block and state of a physical point. -/
def ordState (N : TerminalBoxForm P ε) (x : Space (a + 2)) : Space N.factor.ordinaryCount × ℝ :=
  (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)), (P.coordinate x).2)

end Hilbert16.BoxKernels
