import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRouteGraphMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.Square
/-! # Recognizing the center chart on an independent product -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledCenterInputs

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

variable {Tag : Type} {M K N d q : ℕ} {G : FlagSignature M K} {free : Fin k ↪o Fin K}
  {c : Space N} {u : Space q}
  {Y : Fin (d+1) → RealPacketField Tag G (N+q) (Fin.append c u)}
  {C : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y C}
  {idx : Fin q → Fin (d+1)} {reg : Stage.Regular Y idx}
  (step : ScheduledPreparedRegularStep (Stage.system Y idx H.solverReady reg) Y C)

private theorem state_limit (H : ScheduledPreparedChain source free Y C) :
    Tendsto (Stage.graphState (n := N) (q := q) (k := K)) H.endpoint.sourceFilter (𝓝 u) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have limit := tendsto_pi_nhds.mp H.endpoint.source_ordinary (Fin.natAdd N i)
  change Tendsto _ _ (𝓝 (Fin.append c u (Fin.natAdd N i))) at limit
  rw [Fin.append_right] at limit
  exact limit

/-- An independent family of actual zeros is read by the old
regular branch on a whole neighborhood. It is enough to know
convergence in the unsolved product, the projected positions on
the solved product, and the zero identities as real germs.
Source: `05-elimination.tex:233–245,254–269,319–332`. -/
theorem recognize (uncut : H.endpoint.NoCut)
    (σ : Fin N → Fin D.n) (τ : Fin K → Fin D.k) {s : ℕ → ℕ} (strict : StrictMono s)
    (maps : D.SendsBalls (H.implicit idx H.solverReady reg step).endpoint (select σ τ) s)
    (z : Space (D.n+D.k) → Space ((N+q)+K)) (limit : Tendsto z D.sourceFilter H.endpoint.sourceFilter)
    (smooth : ∀ᶠ x in D.sourceFilter, ContinuousAt z x)
    (equations : ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x,
      eraseGraphState (n := N) (q := q) (k := K) (z y) = select σ τ y ∧
        ∀ j, (Y (idx j)).value (z y) = 0) :
    ∀ᶠ x in D.sourceFilter, z =ᶠ[𝓝 x] (step.scalarMap 0).map ∘ select σ τ := by
  have solved := ScheduledRoots.uncut H step uncut
  have near := (state_limit H).comp limit
  have small := near.eventually (ball_mem_nhds _ step.room.problem.radius_positive)
  have on := (maps.tendsto_source strict).eventually solved.source_inside
  filter_upwards [limit.eventually uncut.source_inside, small, on, smooth, equations]
    with x hx short source cont eq
  have inside := (step.pulled 0).room source
  have hroom := step.graph.source_room _ inside.1 inside.2
  have nearby := ((step.room.problem.source_open.preimage (select σ τ).continuous).mem_nhds hroom)
  have domain := cont (H.endpoint.field.core.realDomain_open.mem_nhds hx)
  have state : ContinuousAt (Stage.graphState (n := N) (k := K) (q := q) ∘ z) x :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mp cont (Fin.castAdd K (Fin.natAdd N i))
  filter_upwards [eq, nearby, domain, state (isOpen_ball.mem_nhds short)] with y h room hy dist
  have input : eraseGraphState (n := N) (q := q) (k := K) (z y) ∈ step.room.problem.sourceDomain :=
    h.1.symm ▸ (show select σ τ y ∈ _ from room)
  have read := Stage.graphInput_of_equation_zero (branch := step.branch)
    input (ball_subset_closedBall dist) hy h.2
  rw [h.1] at read
  exact read.symm

#print axioms recognize

end Hilbert16.CleanRoom.Route.ScheduledCenterInputs
