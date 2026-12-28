import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Root
/-! # The transverse argument through a retained chart -/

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

open Hilbert16.EliminationCharts Hilbert16.FlagSequences

variable {J : ScheduledPreparedEndpoint source} {w : Fin (E.d+1)} {extra : ℕ}
  {s : ℕ → ℕ} {compare : Fin (E.d+1) → Prop}

theorem projection_sends (p : ScheduledPreparedRetention E D) (same : p.SameStage s compare) :
    D.SendsBalls E p.project s := by
  intro ε pos
  refine ⟨ε, pos, ?_⟩
  filter_upwards [same.anchors] with a on x hx
  refine ⟨mem_ball.mpr ?_, fun i => ?_⟩
  · rw [← on]
    exact (p.project_dist x _).trans_lt (mem_ball.mp hx.1)
  · rw [← on]
    simp only [ScheduledPreparedRetention.project, Fin.append_right, p.originalFree]
    exact hx.2 i

namespace ScheduledTransverseInput

/-- The projections of successive retests may be taken before the
transverse argument is exposed. Their new parameters all precede
the coordinates of the old calculation.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,345–378`. -/
def retain (p : ScheduledPreparedRetention E D) (same : p.SameStage s compare) (pass : p.Passive)
    (uncut : E.NoCut) (refined : D.NoCut)
    (X : ScheduledTransverseInput D J (p.slot w) extra) :
    ScheduledTransverseInput E J w (extra + (D.n - E.n)) where
  input := p.project ∘ X.input
  clock := s ∘ X.clock
  strict := same.strict.comp X.strict
  maps := (projection_sends p same).comp X.maps X.strict
  uncut := X.uncut
  graph := X.graph
  size := by
    have le : E.n ≤ D.n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
    have := X.size
    omega
  axis := X.axis
  last := X.last
  center := X.center
  slot := X.slot ∘ p.slot
  node := p.node.trans X.node
  free := p.free.trans X.free
  coordinate := X.coordinate
  smooth := by
    rw [p.project_eq]
    exact X.smooth.mono fun _ h => ((coordinateSelector p.position).analyticAt _).comp h
  ordinary := by
    intro x hx i j lt eq
    have le : E.n ≤ D.n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
    have hi := pass.1 i
    simp only [Function.comp_apply, ScheduledPreparedRetention.project, Fin.append_left]
    exact X.ordinary x hx (p.ordinary i) j (by omega) (by omega)
  free_input := by
    intro x hx i
    simp only [Function.comp_apply, ScheduledPreparedRetention.project, Fin.append_right]
    exact X.free_input x hx (p.free i)
  reads := by
    have old := (X.maps.tendsto_source X.strict).eventually (p.source_readings same uncut refined)
    filter_upwards [old, X.reads, X.smooth] with x test reads smooth
    filter_upwards [smooth.continuousAt.eventually test, reads] with y on h
    exact ⟨fun i => (h.1 _).trans (on.value i), fun j => (h.2.1 _).trans (on.scale j),
      h.2.2.trans on.map⟩

/-- A vanishing reference correction has no effect on the
independent functions.
Source: `05-elimination.tex:233–245,387–400`. -/
def before_correction (C : E.Correction) (uncut : E.NoCut)
    (X : ScheduledTransverseInput C.result J w extra) :
    ScheduledTransverseInput E J w extra where
  input := X.input
  clock := C.index ∘ X.clock
  strict := C.strict.comp X.strict
  maps := by
    let pos : ScheduledPreparedPosition source (C.result.n+C.result.k) :=
      ⟨E, .select, id, C.index, C.strict⟩
    have mem : pos ∈ C.result.path :=
      List.mem_append_left _ (List.mem_map.mpr
        ⟨⟨E, .select, id, C.index, C.strict⟩, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)
    exact (C.result.chain.suffix_balls (C.uncut uncut) pos mem).comp X.maps X.strict
  uncut := X.uncut
  graph := X.graph
  size := X.size
  axis := X.axis
  last := X.last
  center := X.center
  slot := X.slot
  node := X.node
  free := X.free
  coordinate := X.coordinate
  smooth := X.smooth
  ordinary := X.ordinary
  free_input := X.free_input
  reads := X.reads

#print axioms retain
#print axioms before_correction

end ScheduledTransverseInput

#print axioms projection_sends

end Hilbert16.CleanRoom.Route
