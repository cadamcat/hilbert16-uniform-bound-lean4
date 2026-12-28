import Hilbert16.Blueprint.Subdivision.Covers.RootStateRoom
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.Preparation.Statements

/-!
# `TerminalBoxForm.Regular`

One declaration of `Hilbert16.Blueprint.Subdivision.Covers`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Hilbert16.Graphs

/-- A terminal box form is regular when its ordinary inputs and profile
coefficients are globally subanalytic on `univ`, and either its nozero lower
bound holds or its simple-root branch additionally satisfies `RootStateRoom`
and has a globally subanalytic zero-profile root `fun p => root p 0`.
Source: 09-subdivision.tex:50–67,365–401. -/
def TerminalBoxForm.Regular {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε) : Prop :=
  (∀ k, Preparation.GloballySubanalyticOn Set.univ (fun p => N.factor.ordinary p k)) ∧
  (∀ j, Preparation.GloballySubanalyticOn Set.univ (fun p => N.profiles.coefficient j p)) ∧
  ((∃ c : ℝ, 0 < c ∧ ∀ x ∈ P.region,
    c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
      (P.coordinate x).2|) ∨
  (∃ (root : Space a → Space N.profiles.count → ℝ) (c : ℝ), 0 < c ∧
    (∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (P.coordinate x).1 1
      N.factor.value p X (root p X) = 0 ∧
      c ≤ |deriv (N.factor.value p X) (root p X)| ∧
      |(P.coordinate x).2 - root p X| < ε ∧
      N.factor.value p 0 (root p 0) = 0 ∧ c ≤ |deriv (N.factor.value p 0) (root p 0)|) ∧
    ScalarRootProfileRoom P N.profiles N.factor root c ∧
    N.RootStateRoom root c ∧
    Preparation.GloballySubanalyticOn Set.univ (fun p => root p 0)))
