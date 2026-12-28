import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedGraphRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveInputs
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionWeights
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Exact recovery of the initial test in a promotion -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledPromotionReplay

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest Hilbert16.OneRateLayers
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m n k l d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {c : Space l} {Y : Fin (d + 1) → RealPacketField Tag F l c}
  {B : PacketRegimeWitness (Y 0).core} {free : Fin k ↪o Fin k}
  {H : ScheduledPreparedChain source free Y B} {w : ℕ → ℝ}
  (Q : ScheduledPromotionReplay H.endpoint (packetOrdinaryFlag P.core A) w)
  {C : RealFlagCoordinates F n b} {flag : T = FlagLift F} {e : Joint.Presented T C}
  (test : Joint.PreparedTested (P := P) (A := A) flag e Q.extension Q.free)
  {served : ScheduledPreparedRecorded test.field.core (fun _ : Fin 1 => test.field.core)}
  (init : Q.result.chain.initial = scheduledRetestedStart test Q.eligible served)
  (clock : Q.extension.subsequence = H.index ∘ Q.clock)

include init clock in
/-- The selected indices include the offset of the initial test. -/
theorem first_indices :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ a, t a + test.offset = Q.selected a := by
  obtain ⟨t, strict, eq⟩ := Q.result.chain.index_through_initial
  rw [init] at eq
  refine ⟨t, strict, fun a => Q.extension.strictMono.injective ?_⟩
  have actual : Q.result.chain.index a = Q.extension.subsequence (t a + test.offset) := congrFun eq a
  exact actual.symm.trans ((Q.samples.clock a).trans (congrFun clock (Q.selected a)).symm)

private theorem eq_of_projection (y z : Space (Q.extension.ordinaryCount + Q.extension.freeCount))
    (old : Refinement.project Q.extension Q.free y = Refinement.project Q.extension Q.free z)
    (ord : ∀ j, j ∉ range Q.extension.retainedOrdinary →
      y (Fin.castAdd Q.extension.freeCount j) = z (Fin.castAdd Q.extension.freeCount j))
    (extra : ∀ j, j ∉ range Q.free →
      y (Fin.natAdd Q.extension.ordinaryCount j) = z (Fin.natAdd Q.extension.ordinaryCount j)) :
    y = z := by
  funext i
  induction i using Fin.addCases with
  | left j =>
    by_cases kept : j ∈ range Q.extension.retainedOrdinary
    · obtain ⟨i, rfl⟩ := kept
      have h := congrFun old (Fin.castAdd k i)
      unfold Refinement.project at h
      erw [Fin.append_left, Fin.append_left] at h
      exact h
    exact ord j kept
  | right j =>
    by_cases kept : j ∈ range Q.free
    · obtain ⟨i, rfl⟩ := kept
      simpa only [Refinement.project, Fin.append_right] using congrFun old (Fin.natAdd n i)
    exact extra j kept

include init clock in
/-- The retained physical hit and the additional independent samples
recover the whole primitive test input. In particular every new
dependent scale is evaluated at the correct ordinary backgrounds.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:103–155,233–239`. -/
theorem first_scales (hit : H.Through) (a : ℕ) (j : Fin Q.extension.scaleCount) :
    Q.result.field.scale (Q.result.anchors.point a) (Q.scaleIndex j) =
      Q.extension.flag.sequence.scale (Q.selected a) j := by
  obtain ⟨t, _, eq⟩ := Q.first_indices test init clock
  have comp := Q.result.chain.reads_initial Q.graph Q.history.fixesFirst
  rw [init] at comp
  obtain ⟨y, _, root, scales, frees, ordinary⟩ := comp _ (Q.result.anchors.admissible a)
  have size : Q.result.n = Q.extension.ordinaryCount - n + l := Q.size
  have same : y = test.regime.point (t a) := by
    refine Q.eq_of_projection _ _ ?_ ?_ ?_
    · have h : Q.result.chain.rootMap.map (Q.result.anchors.point a) =
          A.point (Q.extension.subsequence (Q.selected a)) := by
        rw [Q.through hit a, Q.samples.clock a, clock]
        rfl
      exact root.symm.trans (h.trans ((congrArg (fun u => A.point (Q.extension.subsequence u))
        (eq a).symm).trans (test.hit (t a)).symm))
    · intro i fresh
      have small : i.val < Q.extension.ordinaryCount - n := Q.ordinary_before_retained i fresh
      let z : Fin Q.result.n := ⟨i.val, by omega⟩
      have bound : z.val < Q.result.n - H.endpoint.n := by
        change i.val < Q.result.n - l
        omega
      refine (ordinary z i rfl bound).symm.trans ((Q.addedOrdinary a z i rfl small).trans ?_)
      rw [test.point_eq, eq a]
      exact (Fin.append_left _ _ i).symm
    · intro i fresh
      have unused : Q.freeIndex i ∉ range Q.paired.free := by
        rintro ⟨u, h⟩
        exact fresh ⟨u, Q.freeIndex.injective ((Q.freeIndex_old u).trans h)⟩
      refine (frees (Q.freeIndex i) i rfl).symm.trans ((Q.addedFree a _ i rfl unused).trans ?_)
      rw [test.point_eq, eq a]
      exact (Fin.append_right (Q.extension.flag.ordinary (Q.selected a))
        (fun u : Fin Q.extension.freeCount =>
          Q.extension.flag.sequence.scale (Q.selected a) (Q.extension.signature.freeNode u)) i).symm
  have atTest := anchor_scale test.field test.regime (t a) j
  refine (scales (Q.scaleIndex j) j rfl).trans ?_
  change test.field.scale y j = _
  exact (congrArg (fun z => test.field.scale z j) same).trans (atTest.trans
    ((congrFun (test.scale_eq (t a)) j).trans (congrArg (fun u => Q.extension.flag.sequence.scale u j) (eq a))))

#print axioms first_indices
#print axioms first_scales

end Hilbert16.CleanRoom.Route.ScheduledPromotionReplay
