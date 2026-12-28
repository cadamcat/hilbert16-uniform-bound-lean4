import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalStep
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # Selection after a completed physical change -/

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

namespace ScheduledPhysicalStep

variable {f : Space (D.n+D.k) → Space (E.n+E.k)}
  {s : ℕ → ℕ} {ρ : ℕ → ℝ} {N : ℕ}

theorem select (h : ScheduledPhysicalStep D E f s ρ N) (t : ℕ → ℕ) (ht : StrictMono t) :
    ScheduledPhysicalStep (D.selectAnchors t ht) E f (s ∘ t) (ρ ∘ t) N := by
  obtain ⟨K, hK, bound⟩ := h.cost
  exact ⟨h.size, h.strict.comp ht, fun j => h.point (t j), ht.tendsto_atTop.eventually h.smooth,
    K, hK, ht.tendsto_atTop.eventually bound⟩

end ScheduledPhysicalStep

#print axioms ScheduledPhysicalStep.select

end Hilbert16.CleanRoom.Route
