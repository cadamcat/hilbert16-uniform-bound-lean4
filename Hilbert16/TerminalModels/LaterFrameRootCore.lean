import Hilbert16.Blueprint.Subdivision.Covers.RootStateRoom
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.Preparation.Statements
import Hilbert16.TerminalModels.BoxDataChoice
import Hilbert16.TerminalModels.LaterFrameBasic
import Hilbert16.TerminalModels.Pending.HolomorphicRoot
/-! # Later frames for simple-root boxes with state room

In the source the realized states of a simple-root box lie in a fixed
monotone neighborhood of the root, inside the analytic room of the factor:
the derivative changes by at most half its lower bound there. With this state
room, the root box is first given definable data, and then, for a later
tolerance, cut into a thin simple-root core around the root and state shells
measured on the scale of their distance from the root, where the factor is a
nozero factor after rescaling the state and the profiles by that scale.
Source: 09-subdivision.tex:115–145,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The root clause of a simple-root terminal box. (The state room uses the
frozen `TerminalBoxForm.RootStateRoom`, Tr225, which matches the repair design
verbatim.) -/
def RootBounds {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (root : Space a → Space N.profiles.count → ℝ) (c : ℝ) : Prop :=
  ∀ x ∈ P.region,
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let X := N.profiles.value p (P.coordinate x).1 1
    N.factor.value p X (root p X) = 0 ∧
      c ≤ |deriv (N.factor.value p X) (root p X)| ∧
      |(P.coordinate x).2 - root p X| < ε ∧
      N.factor.value p 0 (root p 0) = 0 ∧
      c ≤ |deriv (N.factor.value p 0) (root p 0)|

/-- A simple-root box with state room whose parameter-only data, including the
root at zero profile, are globally subanalytic. -/
structure PreparedRootBox (P : ScalarIdentityPiece A) (ε : ℝ) where
  box : TerminalBoxForm P ε
  atlas : P.HasLiteralChartAtlas
  root : Space a → Space box.profiles.count → ℝ
  margin : ℝ
  margin_positive : 0 < margin
  bounds : RootBounds box root margin
  profileRoom : ScalarRootProfileRoom P box.profiles box.factor root margin
  stateRoom : box.RootStateRoom root margin
  ordinary_definable : ∀ k, GloballySubanalyticOn univ (fun p => box.factor.ordinary p k)
  coefficient_definable :
    ∀ j, GloballySubanalyticOn univ (fun p => box.profiles.coefficient j p)
  zeroRoot_definable : GloballySubanalyticOn univ (fun p => root p 0)

end Hilbert16.TerminalModels
