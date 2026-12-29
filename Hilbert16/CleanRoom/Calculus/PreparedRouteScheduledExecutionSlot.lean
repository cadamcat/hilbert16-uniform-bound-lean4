import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayCompletion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixSlot
/-! # The original scalar after the transverse replay -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {w : Fin (D.d + 1)}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {v : Fin t → Space (D.n + D.k) → ℝ}

variable {U E : ScheduledPreparedEndpoint source} {used : ∀ l : ℕ, Set (Space l)}

variable {L : ScheduledTaylorLeaves U D ν (used U.m)}
  {axis : Fin D.n} {extra : ℕ} [Finite ↥(used U.m)]

namespace ScheduledTaylorExecution

variable {A₀ : ScheduledTaylorLine L axis extra}
  {old : Space (E.n+E.k) → Space (U.n+U.k)} {s : ℕ → ℕ} {requested : ℕ}
  (X : ScheduledTaylorExecution (used := used) (E := E) A₀ w r old s requested)


/-- The receiving chart keeps every original slot, including
the scalar to be normalized in the new transverse coordinate.
Source: `05-elimination.tex:233–269,750–802`. -/
theorem keeps (i : Fin (D.d+1)) :
    ∃ j : Fin (X.result.d+1), ∀ x ∈ X.result.field.core.realDomain,
      (X.result.slots j).value x = (D.slots i).value (X.complete.map x) := by
  obtain ⟨a, ha⟩ := X.graph.position
  obtain ⟨j, read⟩ := X.result.chain.suffix_slot _ (X.span.prior _ ha) (X.batch.kept i)
  refine ⟨j, fun x hx => (read x hx).trans ?_⟩
  have inside := X.graph.chart.admissible _ (X.span.pull.admissible x hx)
  refine (X.batch.oldValues i inside).trans ?_
  change _ = (D.slots i).value ((X.batch.composite X.graph).map (X.span.pull.map x))
  rw [X.batch.composite_map]

end ScheduledTaylorExecution
end Hilbert16.CleanRoom.Route
