import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayZeroSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLeaves
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLine
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.PrefixSupport
/-! # Reading the solved fields and powers on the center product -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledCenterInputs

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest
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

variable {used : Set (Space M)} {ν : FlagExponent D.m}

/-- The center equation identifies the entire chart on the
zero section. Every stored field and current monomial there
agrees with its counterpart on the old solved chart.
Source: `05-elimination.tex:233–245,254–269,307–332`. -/
def line (L : ScheduledTaylorLeaves (H.implicit idx H.solverReady reg step).endpoint D ν used)
    (uncut : H.endpoint.NoCut) (good : D.NoCut) (positive : 0 < ν)
    (axis : Fin D.n) (extra : ℕ) (σ : Fin N ↪ Fin D.n) (τ : Fin K ↪o Fin D.k)
    (size : D.n = extra + N + 1) (shift : ∀ i, (σ i).val = extra + i.val)
    (s : ℕ → ℕ) (strict : StrictMono s)
    (maps : D.SendsBalls (H.implicit idx H.solverReady reg step).endpoint (select σ τ) s)
    (z : Space (D.n+D.k) → Space ((N+q)+K)) (limit : Tendsto z D.sourceFilter H.endpoint.sourceFilter)
    (smooth : ∀ᶠ x in D.sourceFilter, ContinuousAt z x)
    (equations : ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x,
      eraseGraphState (n := N) (q := q) (k := K) (z y) = select σ τ y ∧
        ∀ j, (Y (idx j)).value (z y) = 0)
    (slots : ∀ i, ∀ᶠ x in D.sourceFilter,
      (D.slots (L.slot i)).value ∘ transverseCenter (Fin.castAdd D.k axis) =ᶠ[𝓝 x]
        (Y i).value ∘ z)
    (powers : ∀ γ ∈ used, ∀ᶠ x in D.sourceFilter,
      monomialValue D.field (L.power γ) ∘ transverseCenter (Fin.castAdd D.k axis) =ᶠ[𝓝 x]
        monomialValue (Y 0) γ ∘ z) :
    ScheduledTaylorLine L axis extra := by
  let U := (H.implicit idx H.solverReady reg step).endpoint
  have center : U.NoCut := ScheduledRoots.uncut H step uncut
  have projected := (maps.tendsto_source strict).eventually center.source_inside
  have inputs := recognize step uncut σ τ strict maps z limit smooth equations
  refine ⟨σ, τ, size, shift, s, strict, maps, center, good, positive, ?_, ?_⟩
  · intro i
    filter_upwards [projected, inputs, slots i] with x hx h1 h2
    filter_upwards [h1, h2, (U.field.core.realDomain_open.preimage (select σ τ).continuous).mem_nhds hx]
      with y point read hy
    exact read.trans ((congrArg (Y i).value point).trans (step.slot_value i _ hy).symm)
  · intro γ mem
    filter_upwards [projected, inputs, powers γ mem] with x hx h1 h2
    filter_upwards [h1, h2, (U.field.core.realDomain_open.preimage (select σ τ).continuous).mem_nhds hx]
      with y point read hy
    have eq : U.field.scale (select σ τ y) = (Y 0).scale (z y) :=
      (funext fun j => (step.scalarMap 0).current_scale _ hy j).trans (congrArg (Y 0).scale point.symm)
    exact read.trans (congrArg (fun x : Space M => Real.exp (-(∑ j, γ j * x j))) eq.symm)

#print axioms line

end Hilbert16.CleanRoom.Route.ScheduledCenterInputs
