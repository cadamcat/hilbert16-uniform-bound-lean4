import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayParameter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Independent directions after a one-coordinate substitution -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest

namespace ScheduledRatioGraph

variable {w : Fin (D.d+1)} {ν : FlagExponent D.m} {r : Space D.n → ℝ}
  (G : ScheduledRatioGraph D w ν r)

/-- Ordinary inputs before the last and all the free inputs have
the same position in the graph, allowing for the removed scalar.
Source: `05-elimination.tex:103–135,710–729`. -/
def retainedIndex (i : Fin (G.result.n + G.result.k)) : Fin (D.n+D.k) :=
  Fin.addCases
    (fun j => Fin.castAdd D.k (⟨j.val, by have := G.size; omega⟩ : Fin D.n))
    (fun j => Fin.natAdd D.n (Fin.cast G.count j)) i

theorem retained (x : Space (G.result.n+G.result.k)) (hx : x ∈ G.result.field.core.realDomain)
    (i : Fin (G.result.n+G.result.k)) : G.chart.map x (G.retainedIndex i) = x i := by
  induction i using Fin.addCases with
  | left i =>
    rw [retainedIndex, Fin.addCases_left]
    exact G.ordinary x i _ rfl
  | right i =>
    rw [retainedIndex, Fin.addCases_right, G.chart.free_input x hx]
    have eq : G.chart.oldFree (Fin.cast G.count i) = i := Fin.ext (G.free _)
    rw [eq]

theorem retained_injective : Function.Injective G.retainedIndex := by
  have size := G.size
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [retainedIndex, Fin.addCases_left, Fin.addCases_right, Fin.ext_iff,
      Fin.val_castAdd, Fin.val_natAdd, Fin.val_cast] <;> omega

theorem retained_range (l : Fin D.n) (last : l.val + 1 = D.n) (i : Fin (D.n+D.k)) :
    i ∈ range G.retainedIndex ↔ i ≠ Fin.castAdd D.k l := by
  have count := G.size
  constructor
  · rintro ⟨j, rfl⟩
    induction j using Fin.addCases <;>
      simp only [retainedIndex, Fin.addCases_left, Fin.addCases_right, Ne, Fin.ext_iff,
        Fin.val_castAdd, Fin.val_natAdd, Fin.val_cast] <;> omega
  · intro neq
    induction i using Fin.addCases with
    | left j =>
      have ne : j.val ≠ l.val := fun h => neq (congrArg (Fin.castAdd D.k) (Fin.ext h))
      exact ⟨Fin.castAdd G.result.k (⟨j.val, by omega⟩ : Fin G.result.n), by rw [retainedIndex, Fin.addCases_left]⟩
    | right j =>
      refine ⟨Fin.natAdd G.result.n (Fin.cast G.count.symm j), ?_⟩
      rw [retainedIndex, Fin.addCases_right]
      rfl

#print axioms retained
#print axioms retained_injective
#print axioms retained_range

end ScheduledRatioGraph

end Hilbert16.CleanRoom.Route
