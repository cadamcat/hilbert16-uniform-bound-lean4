import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonParameter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
/-! # Transport of the passive parameter to the earlier chart -/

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

open Hilbert16.CleanRoom.ScheduledPreparedRetention

variable {J : ScheduledPreparedEndpoint source} {ξ : Fin (E.n+E.k)} {η : Fin (J.n+J.k)}
    {ζ : Fin (D.n+D.k)}

theorem ScheduledSameInput.symm (h : ScheduledSameInput E J ξ η) : ScheduledSameInput J E η ξ := by
  rcases h with ⟨i, j, eq, rfl, rfl⟩ | ⟨i, j, eq, rfl, rfl⟩
  · exact Or.inl ⟨j, i, eq.symm, rfl, rfl⟩
  · exact Or.inr ⟨j, i, eq.symm, rfl, rfl⟩

theorem ScheduledSameInput.trans (h : ScheduledSameInput E J ξ η) (k : ScheduledSameInput J D η ζ) :
    ScheduledSameInput E D ξ ζ := by
  rcases h with ⟨i, j, eq, rfl, rfl⟩ | ⟨i, j, eq, rfl, rfl⟩ <;>
    rcases k with ⟨u, v, same, a, rfl⟩ | ⟨u, v, same, a, rfl⟩
  · exact Or.inl ⟨i, v, eq.trans ((congrArg Fin.val (Fin.castAdd_inj.mp a)).trans same), rfl, rfl⟩
  · have := congrArg Fin.val a
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  · have := congrArg Fin.val a
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  · exact Or.inr ⟨i, v, eq.trans ((congrArg Fin.val (Fin.natAdd_injective _ _ a)).trans same), rfl, rfl⟩

variable {p : ScheduledPreparedRetention D E} {s : ℕ → ℕ} {compare : SlotComparison source}
  {q : ScheduledPreparedPosition source (E.n+E.k)} {i : ScheduledPreparedPosition source (D.n+D.k)}
  {g : ScheduledPreparedRetention i.before q.before}

theorem scheduled_earlier_parameter (whole : p.Chronological s compare) (fresh : ξ ∉ range p.position)
    (member : q ∈ E.path) (prior : i ∈ D.path) (ins : p.sameInsertion g) :
    ∃ η, ScheduledSameInput E q.before ξ η ∧ η ∉ range g.position := by
  have reverse : g.sameInsertion p :=
    ⟨ins.1.symm, ins.2.1.symm, whole.2.1, ins.2.2.2.symm⟩
  exact scheduled_matching_parameter reverse (scheduled_suffix_free prior).1
    (scheduled_suffix_free member).1 ins.2.2.1 fresh


#print axioms ScheduledSameInput.symm
#print axioms ScheduledSameInput.trans
#print axioms scheduled_earlier_parameter

end Hilbert16.CleanRoom.Route
