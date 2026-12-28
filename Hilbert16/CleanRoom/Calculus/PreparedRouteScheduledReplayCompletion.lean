import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayReadout
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySpan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorAlignment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorExecution
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLeaves
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLineAfter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Initial positions and independent coordinates after replay -/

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

theorem initial : X.result.chain.initial = D.chain.initial :=
  X.span.initial.trans (X.graph.initial.trans X.batch.initial)

theorem fixed (h : D.chain.FixedFreeAlong id) : X.result.chain.FixedFreeAlong id :=
  X.span.fixed (X.graph.fixed (X.batch.fixed h))

theorem sends : X.result.SendsBalls D X.complete.map X.clock := by
  obtain ⟨i, mem⟩ := X.graph.position
  have good := X.graph.uncut (X.batch.uncut A₀.uncut)
  have before := X.graph.result.chain.suffix_balls good
    ⟨_, i, X.graph.chart.map, X.graph.chart.subsequence, X.graph.chart.strictMono⟩ mem
  exact (X.batch.sends.comp before X.graph.chart.strictMono).comp X.span.maps X.span.strict

theorem node (j : Fin D.m) : (X.complete.oldNode j).val = j.val :=
  (X.span.node _).trans ((X.graph.node _).trans (congrArg Fin.val (X.batch.nodes j)))

theorem free (j : Fin D.k) : (X.complete.oldFree j).val = j.val :=
  (X.span.original _).trans ((X.graph.free _).trans (congrArg Fin.val (X.batch.frees j)))

theorem free_sample (a : ℕ) (i : Fin D.k) :
    X.result.anchors.point a (Fin.natAdd X.result.n (X.complete.oldFree i)) =
      D.anchors.point (X.clock a) (Fin.natAdd D.n i) := by
  let M := X.batch.composite X.graph
  have eq := X.span.samples a (M.oldFree i) (X.complete.oldFree i) (X.span.original _).symm
  have point : X.graph.result.anchors = M.anchors := X.graph.anchors
  refine eq.trans ?_
  rw [point]
  exact (M.free_input _ (M.anchors.admissible _) i).symm.trans (congrFun (M.exact_hit _) _)

/-- The extra ordinary coordinates are preserved by the entire
calculation, including on the actual reference sequence.
Source: `05-elimination.tex:233–245,319–337,345–378`. -/
theorem extra_coordinates (i : Fin D.n) (j : Fin X.result.n) (eq : i.val = j.val) (lt : i.val < extra) :
    (∀ x, X.complete.map x (Fin.castAdd D.k i) = x (Fin.castAdd X.result.k j)) ∧
    ∀ a, X.result.anchors.point a (Fin.castAdd X.result.k j) =
      D.anchors.point (X.clock a) (Fin.castAdd D.k i) := by
  have size := A₀.size_after X.batch X.graph
  let l : Fin X.graph.result.n := ⟨i.val, by omega⟩
  let M := X.batch.composite X.graph
  have coord (y) : M.map y (Fin.castAdd D.k i) = y (Fin.castAdd X.graph.result.k l) := by
    unfold M
    rw [X.batch.composite_map]
    exact X.graph.ordinary y l i rfl
  refine ⟨fun x => (coord (X.span.pull.map x)).trans (X.span.extra_input x l j eq lt), ?_⟩
  intro a
  refine (X.span.extra_sample a l j eq lt).trans ?_
  have point : X.graph.result.anchors = M.anchors := X.graph.anchors
  rw [point]
  exact (coord _).symm.trans (congrFun (M.exact_hit _) _)

#print axioms initial
#print axioms fixed
#print axioms sends
#print axioms node
#print axioms free
#print axioms free_sample
#print axioms extra_coordinates

end ScheduledTaylorExecution
end Hilbert16.CleanRoom.Route
