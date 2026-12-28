import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CanonicalEvaluation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ContinuedFamily
import Hilbert16.TerminalAtlas.Pending.InitialChartData.DifferentiatedBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.FlagEvaluation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.PlanContinuation
/-! # Full retained continuation of finite states on a bare chart -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

/-- The retained context of a supplied test evaluates the fixed flag atoms
on its actual chart log region. -/
def selectedFlagEvaluation {R : PacketRequest m n k b} (t : PacketTest F n b R)
    (hchart : R.ordinary.larger ⊆ E.domain)
    (hs : SuppliedTest E t (fun _ j => flagBandLift t.path j))
    (hlog : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) :
    PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) t := by
  let Cx := hs.2.2.choose
  have hdet := hs.2.2.choose_spec
  exact initialChartFlagEvaluation t hchart Cx.region_open Cx.analytic
    Cx.smallest_free hdet hlog

/-- Every selected finite state continues to the fitted later request,
retaining its actual path, flag lifts, good contours and collars. The new
bounds are constructed on that same family from the fixed chart atlas. -/
theorem fittedState_continue (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain)
    (s : PacketPathState (initialChartCore C hm E V hV hVsub))
    (hs : SuppliedTest E (s.family.test ()) (s.evaluation ()).lift)
    (R' : PacketRequest m n k b) (hr : LaterRequestExtension s.request R') :
    ∃ s', SuppliedTest E (s'.family.test ()) (s'.evaluation ()).lift ∧
      PathContinuation s R' s' ∧
      s'.request = (initialChartFittedPlan C E hm hV hVsub R').working ∧
      ChartTestRooms E (s'.family.test ()) := by
  let P := initialChartFittedPlan C E hm hV hVsub R'
  obtain ⟨Tf, hp, hsame, hanchor, hsup, hrooms, hlog, hjoins, hcollars⟩ :=
    continuedFamily hm (s.family.test ()) (s.evaluation ()).lift hs (s.family.free_rules ())
      (fittedPlan_later C hm E hV hVsub hr)
  let seed : ∀ i, PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) (Tf.test i) :=
    fun i => selectedFlagEvaluation (Tf.test i)
      (initialChartFittedPlan_chart C E hm hV hVsub R') (hsup i) (hlog i)
  let Ev := fun i => canonicalEvaluation (Tf.test i)
    (initialChartFittedPlan_chart C E hm hV hVsub R') (seed i)
  let s' : PacketPathState (initialChartCore C hm E V hV hVsub) :=
    { request := P.working
      family := Tf
      evaluation := Ev
      bounds := fittedDifferentiatedBounds C hm E hV hVsub R' Tf seed }
  have heval : (Ev ()).lift = (fun _ j => flagBandLift (Tf.test ()).path j) := rfl
  refine ⟨s', ?_, ⟨?_, hcollars, P.collar_window⟩, rfl, hrooms ()⟩
  · change SuppliedTest E (Tf.test ()) (Ev ()).lift
    rw [heval]
    exact hsup ()
  · refine ⟨P.refines, fittedPlan_later C hm E hV hVsub hr,
      fittedPlan_joins C hm E hV hVsub R', hsame, hanchor, ?_, hjoins⟩
    change (Ev ()).lift = (s.evaluation ()).lift
    rw [heval, hp, hs.1]

end Hilbert16.TerminalAtlas.InitialChartData
