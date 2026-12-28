import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledProjectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthProjection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Root
/-! # Filling the retained coordinates of an earlier reference -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledWidthProjection

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest
open private ScheduledComparedLift.before from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast

variable (g : ScheduledPreparedRetention E D)

def fill (x : Space (E.n+E.k)) (y : Space (D.n+D.k)) : Space (D.n+D.k) :=
  Function.extend g.position x y

theorem fill_project (x : Space (E.n+E.k)) (y : Space (D.n+D.k)) :
    g.project (fill g x y) = x := by
  rw [g.project_eq]
  exact funext (g.position_injective.extend_apply x y)

theorem fill_dist (x : Space (E.n+E.k)) (y : Space (D.n+D.k)) :
    dist y (fill g x y) ≤ dist (g.project y) x := by
  rw [g.project_eq]
  refine (dist_pi_le_iff dist_nonneg).mpr ?_
  intro j
  by_cases hj : j ∈ range g.position
  · obtain ⟨i, rfl⟩ := hj
    rw [fill, g.position_injective.extend_apply]
    exact dist_le_pi_dist (coordinateSelector g.position y) x i
  · rw [fill, Function.extend_apply' x y j hj, dist_self]
    exact dist_nonneg

theorem same_free {x y : Space (D.n+D.k)} (same : g.project x = g.project y) (i : Fin k) :
    x (Fin.natAdd D.n (D.oldFree i)) = y (Fin.natAdd D.n (D.oldFree i)) := by
  have eq := congrFun same (Fin.natAdd E.n (E.oldFree i))
  simp only [ScheduledPreparedRetention.project, Fin.append_right, g.originalFree] at eq
  exact eq

variable (Z : E.Correction) (Y : D.Correction) {s : ℕ → ℕ} (hs : StrictMono s)
    (points : ∀ a, g.project (Y.result.anchors.point a) = Z.result.anchors.point (s a))

include hs points in
theorem sends : Tendsto g.project Y.result.sourceFilter Z.result.sourceFilter := by
  have maps : Y.result.SendsBalls Z.result g.project s := by
    intro ε pos
    refine ⟨ε, pos, Eventually.of_forall fun a x hx => ?_⟩
    refine ⟨mem_ball.mpr ?_, fun i => ?_⟩
    · rw [← points]
      exact (g.project_dist _ _).trans_lt (mem_ball.mp hx.1)
    · rw [← points]
      change g.project x (Fin.natAdd E.n (E.oldFree i)) =
        g.project (Y.result.anchors.point a) (Fin.natAdd E.n (E.oldFree i))
      simp only [ScheduledPreparedRetention.project, Fin.append_right, g.originalFree]
      exact hx.2 i
  exact maps.tendsto_source hs

/-- After filling the retained inputs, the two corrections
project to one another at the chosen indices. The other coordinates
are unrestricted in a neighborhood of each late sample.
Source: `05-elimination.tex:233–245,387–400,836–861`. -/
def follow (pass : g.Passive) (uncut : D.NoCut)
    (read : ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x, g.AtPoint y)
    (strict : StrictMono s)
    (hit : ∀ a, g.project (Y.result.anchors.point a) = Z.result.anchors.point (s a)) :
    ScheduledWidthProjection Z.result Y.result where
  node := g.node
  ordinary := ord (E := E) (D := D) g pass
  free := g.free
  moves := (sends g Z Y strict hit).congr fun x => (project g pass x).symm
  scales := by
    filter_upwards [(ScheduledComparedLift.before Y uncut).eventually read] with x h
    filter_upwards [h] with y hy i
    exact (hy.scale i).trans (congrArg (fun z => E.field.scale z i) (project g pass y).symm)


#print axioms fill_project
#print axioms fill_dist
#print axioms same_free
#print axioms sends
#print axioms follow

end Hilbert16.CleanRoom.Route.ScheduledWidthProjection
