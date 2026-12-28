import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ActualJetBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.BoundedSeedFamily
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.PlanContinuation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RequestGrowth
import Hilbert16.TerminalAtlas.Pending.InitialChartData.StateContinuation
/-! # Selected histories and retained-path availability on a bare chart -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A selected history records an actual bounded chart state and the fitted
request for which it was selected. -/
def FittedSelectedState (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain)
    (s : PacketPathState (initialChartCore C hm E V hV hVsub)) : Prop :=
  SuppliedTest E (s.family.test ()) (s.evaluation ()).lift ∧
    ChartTestRooms E (s.family.test ()) ∧
    ∃ R, s.request = (initialChartFittedPlan C E hm hV hVsub R).working

/-- Selected fitted states form a class closed under full retained continuation. -/
theorem fittedSelectedState_continue (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain)
    (s : PacketPathState (initialChartCore C hm E V hV hVsub))
    (hs : FittedSelectedState C hm E hV hVsub s)
    (R' : PacketRequest m n k b) (hr : LaterRequestExtension s.request R') :
    ∃ s', FittedSelectedState C hm E hV hVsub s' ∧ PathContinuation s R' s' ∧
      s'.request = (initialChartFittedPlan C E hm hV hVsub R').working := by
  obtain ⟨s', hs', hc, hreq, hrooms⟩ := fittedState_continue C hm E hV hVsub s hs.1 R' hr
  exact ⟨s', ⟨hs', hrooms, R', hreq⟩, hc, hreq⟩

/-- Genuine bounded seed states and their same-path continuations supply the
full availability contract for the fixed chart core. -/
def fittedAvailability (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) :
    PacketAvailability (initialChartCore C hm E V hV hVsub)
      (initialChartFittedPlan C E hm hV hVsub) := by
  classical
  let Hist := {s : PacketPathState (initialChartCore C hm E V hV hVsub) //
    FittedSelectedState C hm E hV hVsub s}
  let advance := fun (h : Hist) (R' : PacketRequest m n k b)
      (hr : LaterRequestExtension h.1.request R') =>
    (fittedSelectedState_continue C hm E hV hVsub h.1 h.2 R' hr).choose
  have spec := fun (h : Hist) (R' : PacketRequest m n k b)
      (hr : LaterRequestExtension h.1.request R') =>
    (fittedSelectedState_continue C hm E hV hVsub h.1 h.2 R' hr).choose_spec
  have base : ∀ (h : Hist) (R' : PacketRequest m n k b)
      (hr : LaterRequestExtension h.1.request R'),
      PathContinuationBase h.1 R' (advance h R' hr) :=
    fun h R' hr => (spec h R' hr).2.1.1
  exact
    { History := Hist
      state := fun h => h.1
      free_rules := fun h => h.1.family.free_rules ()
      next := fun h R' hr _ => ⟨advance h R' hr, (spec h R' hr).1⟩
      requested := fun h R' hr _ => (base h R' hr).1
      compatible := fun h R' hr _ => (base h R' hr).2.1
      initial_joins := fittedPlan_joins C hm E hV hVsub
      extension_joins := fun h R' hr _ => (base h R' hr).2.2.1
      clock_expression := fun h => h.1.family.logarithm_comparisons ⟨m - 1, by omega⟩
      gap_expressions := fun h j l hjl => h.1.family.gap_comparisons j l hjl
      same_path := fun h R' hr _ => (base h R' hr).2.2.2.1
      anchor := fun h R' hr _ => (base h R' hr).2.2.2.2.1
      lifts := fun h R' hr _ => (base h R' hr).2.2.2.2.2.1
      joins := fun h R' hr _ => (base h R' hr).2.2.2.2.2.2
      join_collars := fun h R' hr _ sign j hj _ => (spec h R' hr).2.1.2.1 sign j hj
      collar_window := fun h R' hr _ => (spec h R' hr).2.1.2.2
      through_anchors := by
        intro R T
        obtain ⟨I, ⟨B⟩, -, -, -, -, hSup, hRooms⟩ :=
          boundedSeedFamily_exists C hm E hV hVsub 0 (fun i => Fin.elim0 i) R T
            (fun _ i => Fin.elim0 i)
        let s := fun q => chartMemberState I.family I.evaluation B q
        have good : ∀ q, FittedSelectedState C hm E hV hVsub (s q) := by
          intro q
          exact ⟨hSup q, hRooms q, R, rfl⟩
        exact ⟨I, fun q => ⟨s q, good q⟩, fun _ => ⟨rfl, HEq.rfl, rfl⟩⟩ }

/-- Every history of this availability is an actual selected fitted state. -/
theorem fittedAvailability_selected (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) (h : (fittedAvailability C hm E hV hVsub).History) :
    FittedSelectedState C hm E hV hVsub ((fittedAvailability C hm E hV hVsub).state h) :=
  h.2

/-- The common request growth estimate applies to any actual bounded state
at a fitted request, independently of its choice of evaluation. -/
theorem fittedState_growth (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain)
    (s : PacketPathState (initialChartCore C hm E V hV hVsub)) (R : PacketRequest m n k b)
    (hreq : s.request = (initialChartFittedPlan C E hm hV hVsub R).working)
    (L : PacketRequest m n k b) (hL : L.Refines s.request) :
    PacketLabelGrowth s.family s.evaluation L (requestGrowthBound E L) := by
  rcases s with ⟨W, A, Ev, B⟩
  change W = (initialChartFittedPlan C E hm hV hVsub R).working at hreq
  subst W
  exact fittedRequestGrowth C hm E hV hVsub R A Ev L hL
    (PacketFamilyCoverage.of_bounds B.toUniformPacketBounds)

/-- All selected histories have the same smaller-request label growth
constant, including the histories reached by arbitrary later requests. -/
theorem fittedAvailability_growth (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) :
    AvailabilityLabelGrowth (fittedAvailability C hm E hV hVsub) (requestGrowthBound E) := by
  intro h L hL
  obtain ⟨R, hreq⟩ := (fittedAvailability_selected C hm E hV hVsub h).2.2
  exact fittedState_growth C hm E hV hVsub _ R hreq L hL

end Hilbert16.TerminalAtlas.InitialChartData
