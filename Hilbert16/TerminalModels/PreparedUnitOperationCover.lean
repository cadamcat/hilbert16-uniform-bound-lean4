import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.Preparation.Statements
import Hilbert16.TerminalModels.CompactOperationCover
import Hilbert16.TerminalModels.PreparedUnitCoverStatement
/-! # Finite actual operation covers for prepared strong units -/

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set

theorem prepared_unit_operation_cover_proof : preparedUnitOperationCoverClaim := by
  intro n N cell f C
  have hunit : ∀ i, AnalyticOnNhd ℝ (C.unit i)
      (Preparation.argumentCube C.argumentCount) := by
    obtain ⟨W, _, hcube, hU⟩ := C.unitNeighborhood
    exact fun i => (hU i).1.mono hcube
  have hcover := fun i => compact_analytic_operation_cover_proof C.argumentCount
    (Preparation.argumentCube C.argumentCount) (C.unit i)
    (Hilbert16.ComplexExtension.isCompact_argumentCube C.argumentCount) (hunit i)
  choose count op hsame hroom using hcover
  exact ⟨count, op, hsame, fun i z hz => hroom i _ (C.boundedArguments z hz)⟩

example : preparedUnitOperationCoverClaim := prepared_unit_operation_cover_proof

#print axioms prepared_unit_operation_cover_proof

end Hilbert16.TerminalModels
