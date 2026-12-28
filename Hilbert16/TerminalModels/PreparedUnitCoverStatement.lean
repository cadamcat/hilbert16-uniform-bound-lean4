import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Preparation.Statements
import Hilbert16.TerminalModels.PreparedExpressions
/-! # Finite operation balls for the actual prepared units -/

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set

/-- Fixed finite operation lists retain the SAME actual unit functions on
their larger balls and cover all original bounded argument tuples.
Source: 09-subdivision.tex:69–76; 11-counting.tex:315–338. -/
def preparedUnitOperationCoverClaim : Prop :=
  ∀ (n N : ℕ) (cell : Set (Space (n + 1))) (f : Fin N → Space (n + 1) → ℝ)
    (C : Preparation.PreparedFamily cell f),
    ∃ (count : Fin N → ℕ)
      (op : ∀ i, Fin (count i) → BoundedAnalyticOperation C.argumentCount),
      (∀ i j, (op i j).value = C.unit i) ∧
      ∀ i z, z ∈ cell → ∃ j,
        (fun k => C.argumentCoefficient k (Fin.init z) *
          Real.rpow |z (Fin.last n) - C.center (Fin.init z)| (C.argumentExponent k : ℝ)) ∈
            Metric.ball (op i j).center (op i j).radius

end Hilbert16.TerminalModels
