import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayCompletion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayReadout
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySpan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorAlignment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorExecution
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLeaves
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLineAfter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Preservation of the earlier history and its denominator estimates -/

set_option autoImplicit false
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

private theorem width_order {m l : ℕ} (e : Fin m ↪o Fin l) (count : l = m)
    (keep : ∀ i, (e i).val = i.val) (β : Space m) : HEq β (extendScaleCoefficient e β) := by
  subst l
  exact heq_of_eq (funext fun j => by
    have old := extendScaleCoefficient_old e β j
    rw [show e j = j from Fin.ext (keep j)] at old
    exact old.symm)

/-- The complete replay preserves the actual earlier positions,
with each input read through the complete map.
Source: `05-elimination.tex:233–269,387–400,649–673`. -/
theorem prior (p : ScheduledPreparedPosition source (D.n+D.k)) (hp : p ∈ D.path) :
    (⟨p.before, p.instruction, p.input ∘ X.complete.map, p.index ∘ X.clock,
      p.strict.comp X.strict⟩ : ScheduledPreparedPosition source (X.result.n+X.result.k)) ∈ X.result.path :=
  X.span.prior _ (X.graph.plain.prior _ (X.batch.plain.prior _ hp))

/-- The stores of the ambient polynomials and the transverse
equation require no negative occurrences. Every subsequent
negative occurrence is bounded at the position that uses it.
Source: `05-elimination.tex:283–317,436–461,649–673`. -/
theorem charges {start : ℕ} (h : ChargedSince D start (exponentCoordinates D.m ν)) :
    ChargedSince X.result start X.final.width := by
  have hh : ChargedSince X.graph.result start (exponentCoordinates D.m ν) :=
    (h.plain X.batch.plain).plain X.graph.plain
  refine X.span.charges start (hh.change ?_)
  exact width_order (X.batch.composite X.graph).oldNode X.graph.scale
    (fun j => (X.graph.node _).trans (congrArg Fin.val (X.batch.nodes j))) _

#print axioms prior
#print axioms charges

end ScheduledTaylorExecution
end Hilbert16.CleanRoom.Route
