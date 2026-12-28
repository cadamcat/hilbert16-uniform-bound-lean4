import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalModels.ConstantStateIdentities
/-! # Finite bounded analytic operations on a compact argument set -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set

/-- A single fixed analytic function on a compact set has finitely many
smaller operation balls, with the SAME function on every larger ball.
Empty compact sets are permitted.
Source: 09-subdivision.tex:69–76; 11-counting.tex:315–338. -/
def compactAnalyticOperationCoverClaim : Prop :=
  ∀ (n : ℕ) (K : Set (Space n)) (f : Space n → ℝ),
    IsCompact K → AnalyticOnNhd ℝ f K →
      ∃ (count : ℕ) (op : Fin count → BoundedAnalyticOperation n),
        (∀ j, (op j).value = f) ∧
        ∀ x ∈ K, ∃ j, x ∈ Metric.ball (op j).center (op j).radius

end Hilbert16.TerminalModels
