import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Fresh directions at a projected transverse equation -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.OneRateLayers

variable (p : ScheduledPreparedRetention E D) {ξ : Fin (D.n+D.k)} {s : ℕ → ℕ}
  {compare : Fin (E.d+1) → Prop}

theorem fresh_partial {f : Space (E.n+E.k) → ℝ} {g : Space (D.n+D.k) → ℝ}
    (fresh : ξ ∉ range p.position) {x : Space (D.n+D.k)}
    (smooth : DifferentiableAt ℝ f (p.project x))
    (reads : g =ᶠ[𝓝 x] f ∘ p.project) :
    fderiv ℝ g x (Pi.single ξ 1) = 0 := by
  let L : Space (D.n+D.k) →L[ℝ] Space (E.n+E.k) := coordinateSelector p.position
  have zero : L (Pi.single ξ 1) = 0 := by
    funext j
    exact Pi.single_eq_of_ne (show p.position j ≠ ξ from fun eq => fresh ⟨j, eq⟩) _
  rw [p.project_eq] at smooth reads
  rw [reads.fderiv_eq, fderiv_comp _ smooth L.differentiableAt, L.fderiv,
    ContinuousLinearMap.comp_apply, zero, map_zero]

theorem fresh_slot (same : p.SameStage s compare) (uncut : E.NoCut) (refined : D.NoCut)
    (fresh : ξ ∉ range p.position) (i : Fin (E.d+1)) :
    ∀ᶠ x in D.sourceFilter, fderiv ℝ (D.slots (p.slot i)).value x (Pi.single ξ 1) = 0 := by
  filter_upwards [p.source_readings same uncut refined] with x reads
  have domain := (E.chain.rawReady.2.2.2 i).symm.subset reads.self_of_nhds.original
  exact p.fresh_partial fresh ((E.slots i).analytic _ domain).differentiableAt
    (reads.mono fun _ h => h.value i)

theorem fresh_monomial (same : p.SameStage s compare) (uncut : E.NoCut) (refined : D.NoCut)
    (fresh : ξ ∉ range p.position) (ν : FlagExponent E.m) :
    ∀ᶠ x in D.sourceFilter,
      fderiv ℝ (D.field.monomial (raiseExponent p.node ν)) x (Pi.single ξ 1) = 0 := by
  have an := E.affineWidth_analytic ν 0 0
  rw [ScheduledPreparedEndpoint.affineWidth_zero] at an
  filter_upwards [p.source_readings same uncut refined] with x reads
  exact p.fresh_partial fresh (an _ reads.self_of_nhds.original).differentiableAt
    (reads.mono fun _ h => h.monomial ν)

#print axioms fresh_partial
#print axioms fresh_slot
#print axioms fresh_monomial

end Hilbert16.CleanRoom.ScheduledPreparedRetention
