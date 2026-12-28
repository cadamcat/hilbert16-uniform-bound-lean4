import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLastCoordinate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLine
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationBounds.TaylorAtoms
import Hilbert16.FlagSequences.ExponentTransport
/-! # An exposed transverse coordinate on a refinement -/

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

/-- An independent chart with the transverse field as its last
coordinate. Every other retained ordinary position and every free
position is read literally. The old transverse argument is recovered
by the chart map.
Source: `05-elimination.tex:233–245,254–269,345–378`. -/
structure ScheduledTransverseInput (E D : ScheduledPreparedEndpoint source)
    (w : Fin (E.d+1)) (extra : ℕ) where
  input : Space (D.n+D.k) → Space (E.n+E.k)
  clock : ℕ → ℕ
  strict : StrictMono clock
  maps : D.SendsBalls E input clock
  uncut : D.NoCut
  graph : D.GraphRecipe
  size : D.n = extra + E.n
  axis : Fin D.n
  last : axis.val + 1 = D.n
  center : D.b axis = 0
  slot : Fin (E.d+1) → Fin (D.d+1)
  node : Fin E.m ↪o Fin D.m
  free : Fin E.k ↪o Fin D.k
  coordinate : ∀ x ∈ D.field.core.realDomain, (D.slots (slot w)).value x = x (Fin.castAdd D.k axis)
  smooth : ∀ᶠ x in D.sourceFilter, AnalyticAt ℝ input x
  ordinary : ∀ x ∈ D.field.core.realDomain, ∀ (i : Fin E.n) (j : Fin D.n),
    i.val + 1 < E.n → j.val = extra + i.val →
      input x (Fin.castAdd E.k i) = x (Fin.castAdd D.k j)
  free_input : ∀ x ∈ D.field.core.realDomain, ∀ i,
    input x (Fin.natAdd E.n i) = x (Fin.natAdd D.n (free i))
  reads : ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x,
    (∀ i, (D.slots (slot i)).value y = (E.slots i).value (input y)) ∧
    (∀ j, D.field.scale y (node j) = E.field.scale (input y) j) ∧
    D.chain.rootMap.map y = E.chain.rootMap.map (input y)

namespace ScheduledTransverseInput

variable {w : Fin (E.d+1)} {extra : ℕ} (X : ScheduledTransverseInput E D w extra)

def zeroInput := X.input ∘ transverseCenter (Fin.castAdd D.k X.axis)

theorem at_zero : Tendsto X.zeroInput D.sourceFilter E.sourceFilter :=
  (X.maps.tendsto_source X.strict).comp (ScheduledPreparedEndpoint.center_inputs (D := D) X.axis X.center)

theorem center_continuous (x : Space (D.n+D.k)) :
    ContinuousAt (transverseCenter (Fin.castAdd D.k X.axis)) x :=
  (Hilbert16.EliminationBounds.differentiableAt_transverseCenter _ x).continuousAt

theorem smooth_zero : ∀ᶠ x in D.sourceFilter, ContinuousAt X.zeroInput x := by
  have inside := ScheduledPreparedEndpoint.center_inputs (D := D) X.axis X.center
  filter_upwards [inside.eventually X.smooth] with x smooth
  exact smooth.continuousAt.comp (X.center_continuous x)

theorem reads_zero :
    ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x,
      let z := transverseCenter (Fin.castAdd D.k X.axis) y
      z ∈ D.field.core.realDomain ∧
      (E.slots w).value (X.zeroInput y) = 0 ∧
      (∀ i, (D.slots (X.slot i)).value z = (E.slots i).value (X.zeroInput y)) ∧
      ∀ γ : Space E.m, monomialValue D.field (extendScaleCoefficient X.node γ) z =
        monomialValue E.field γ (X.zeroInput y) := by
  have inside := ScheduledPreparedEndpoint.center_inputs (D := D) X.axis X.center
  filter_upwards [inside.eventually X.reads, inside.eventually X.uncut.source_inside] with x eq on
  filter_upwards [(X.center_continuous x).eventually eq,
    (X.center_continuous x).eventually (D.field.core.realDomain_open.mem_nhds on)] with y h hy
  refine ⟨hy, (h.1 w).symm.trans ((X.coordinate _ hy).trans ?_), h.1, ?_⟩
  · exact Function.update_self _ _ _
  · intro γ
    simp only [monomialValue, extendScaleCoefficient_sum]
    exact congrArg (fun t : ℝ => Real.exp (-t)) (Finset.sum_congr rfl fun j _ =>
      congrArg (γ j * ·) (h.2.1 j))

#print axioms at_zero
#print axioms smooth_zero
#print axioms reads_zero

end ScheduledTransverseInput


end Hilbert16.CleanRoom.Route
