import Hilbert16.Blueprint.Systems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.TerminalModels.TriangularGraph
/-! # Successive scalar and vector analytic graph coordinates -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.Graphs Set

def scalarStageInput (n q : ℕ) : Space (n + (1 + q)) →L[ℝ] Space (n + 1) :=
  ContinuousLinearMap.pi (Fin.lastCases
    (ContinuousLinearMap.proj (Fin.natAdd n (0 : Fin (1 + q))))
    (fun j => ContinuousLinearMap.proj (Fin.castAdd (1 + q) j)))

/-- A scalar coordinate may feed an arbitrary finite vector of later
coordinates, retaining the actual triangular equations off the graph.
Source: 11-counting.tex:315–338. -/
def vectorTriangularGraphClaim : Prop :=
  ∀ (n q : ℕ) (U : Set (Space n)) (_ : IsOpen U)
    (f : Space n → ℝ) (_ : AnalyticOnNhd ℝ f U)
    (D : Set (Space (n + 1))) (_ : IsOpen D)
    (g : Space (n + 1) → Space q) (_ : AnalyticOnNhd ℝ g D),
    (∀ x ∈ U, Fin.snoc x (f x) ∈ D) →
    ∃ G : RegularGraph n (1 + q), G.base = U ∧
      (∀ x, G.branch x = Fin.append (fun _ : Fin 1 => f x) (g (Fin.snoc x (f x)))) ∧
      G.ambient = {z | firstBlockCLM n (1 + q) z ∈ U ∧ scalarStageInput n q z ∈ D} ∧
      ∀ z, G.equation z = Fin.append
        (fun _ : Fin 1 => lastBlockCLM n (1 + q) z 0 - f (firstBlockCLM n (1 + q) z))
        (fun j : Fin q => lastBlockCLM n (1 + q) z (Fin.natAdd 1 j) - g (scalarStageInput n q z) j)

end Hilbert16.TerminalModels
