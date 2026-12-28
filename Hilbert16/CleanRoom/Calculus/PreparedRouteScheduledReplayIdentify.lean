import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDisplacement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayUnique
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Recovery of physical inputs after a projected hit -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledComparedLift

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.EliminationCharts

variable {p : ScheduledPreparedPosition source (E.n+E.k)}
  {w : Fin (p.before.d+1)} {extra order target : ℕ} {X : ScheduledTransverseInput p.before D w extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (R : ScheduledComparedLift E D p X ν r s order target)

open ContinuousLinearMap

variable {q d : ℕ}

namespace Coordinates

variable {R} (C : R.Coordinates q d)

variable {U : ScheduledPreparedEndpoint source} (g : ScheduledPreparedRetention U p.before)

def Reaches : Prop :=
  (∀ i : Fin U.n, i.val + 1 < U.n → ∃ j, C.lower j = Fin.castAdd p.before.k (g.ordinary i)) ∧
  ∀ i : Fin U.k, i ∉ range U.oldFree → ∃ j, C.lower j = Fin.natAdd p.before.n (g.free i)

private theorem projected_near {s t : ℕ → ℕ} {a b : ℕ → Space (p.before.n+p.before.k)}
    (left : p.before.NearSamples s a) (right : p.before.NearSamples s b)
    (center : ∀ i, g.project (a i) = U.anchors.point (t i)) :
    U.NearSamples t (g.project ∘ b) := by
  intro ε pos
  filter_upwards [left _ (half_pos pos), right _ (half_pos pos)] with i ha hb
  refine ⟨mem_ball.mpr ?_, fun j => ?_⟩
  · rw [← center]
    exact (g.project_dist (b i) (a i)).trans_lt
      ((dist_triangle _ (p.before.anchors.point (s i)) _).trans_lt
        ((add_lt_add (mem_ball.mp hb.1) ((dist_comm _ _).trans_lt (mem_ball.mp ha.1))).trans_eq
          (add_halves ε)))
  · rw [← center]
    simp only [Function.comp_apply, ScheduledPreparedRetention.project, Fin.append_right, g.originalFree]
    exact (hb.2 j).trans (ha.2 j).symm

/-- A hit of the lower block and transverse argument recovers the
old physical input. The original free entries already agree by
the common selection. This needs transversality only on the old
independent chart.
Source: `05-elimination.tex:233–245,383–400,710–748`. -/
theorem identify (pass : g.Passive) (reach : C.Reaches g) (uncut : U.NoCut)
    {i : Fin (U.d+1)} (name : w = g.slot i) (regular : ScheduledTransverse U i)
    (reads : ∀ᶠ x in p.before.sourceFilter, ∀ᶠ y in 𝓝 x, g.AtPoint y)
    {t : ℕ → ℕ} (ht : StrictMono t)
    (center : ∀ a, g.project (X.input (R.reference a)) = U.anchors.point (t a))
    {z : ℕ → Space (R.result.n+R.result.k)} (near : R.result.NearSamples id z)
    (hit : ∀ᶠ a in atTop, C.projection (R.complete.map (z a)) = C.desired a) :
    ∀ᶠ a in atTop, g.project (R.physical (z a)) = U.anchors.point (t a) ∧
      R.result.chain.rootMap.map (z a) = U.chain.rootMap.map (U.anchors.point (t a)) := by
  let a := X.input ∘ R.reference
  let b := R.physical ∘ z
  have left : p.before.NearSamples (X.clock ∘ R.clock) a :=
    X.maps.map_near R.reference_near R.strict
  have right : p.before.NearSamples (X.clock ∘ R.clock) b :=
    R.physical_source.map_near near strictMono_id
  have c := X.strict.comp R.strict
  have on := left.tendsto_source c
  have atB := right.tendsto_source c
  have actual := near.tendsto_source strictMono_id
  have first := R.reference_near.tendsto_source R.strict
  have recover : (g.project ∘ b) =ᶠ[atTop] (U.anchors.point ∘ t) := by
    refine regular.recover uncut ht (projected_near g left right center)
      (fun _ pos => Eventually.of_forall fun _ => ⟨mem_ball_self pos, fun _ => rfl⟩) ?_ ?_ ?_
    · filter_upwards [hit, actual.eventually R.physical_readings] with m eq here j hj
      obtain ⟨l, hl⟩ := reach.1 j hj
      have index : (g.ordinary j).val + 1 < p.before.n := by
        have shift := pass.1 j
        have le : U.n ≤ p.before.n := by
          simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding g.ordinary
        omega
      have h := congrFun (congrArg Prod.fst eq) l
      change R.complete.map (z m) (row X (C.lower l)) = R.reference m (row X (C.lower l)) at h
      rw [hl, row, selectIndex, Fin.addCases_left] at h
      change g.project (b m) _ = U.anchors.point (t m) _
      rw [← center]
      simp only [ScheduledPreparedRetention.project, Fin.append_left]
      exact (here.self_of_nhds.2.2.1 _ (shifted X (g.ordinary j)) index rfl).trans
        (h.trans (X.ordinary _ (D.anchors.admissible _) _ _ index rfl).symm)
    · filter_upwards [hit, actual.eventually R.pair.uncut.source_inside, left 1 one_pos,
        right 1 one_pos] with m eq inside old new j
      change g.project (b m) _ = U.anchors.point (t m) _
      rw [← center]
      simp only [ScheduledPreparedRetention.project, Fin.append_right]
      by_cases orig : j ∈ range U.oldFree
      · obtain ⟨l, rfl⟩ := orig
        rw [g.originalFree]
        exact (new.2 l).trans (old.2 l).symm
      obtain ⟨l, hl⟩ := reach.2 j orig
      have h := congrFun (congrArg Prod.fst eq) l
      change R.complete.map (z m) (row X (C.lower l)) = R.reference m (row X (C.lower l)) at h
      rw [hl, row, selectIndex, Fin.addCases_right] at h
      exact (X.free_input _ (R.complete.admissible _ inside) _).trans
        (h.trans (X.free_input _ (D.anchors.admissible _) _).symm)
    · filter_upwards [hit, actual.eventually R.pair.uncut.source_inside, on.eventually reads,
        atB.eventually reads, first.eventually X.reads, actual.eventually ((R.sends.tendsto_source R.strict).eventually X.reads)]
        with m eq inside old new ref now
      have h := congrArg Prod.snd eq
      change R.complete.map (z m) (Fin.castAdd D.k X.axis) =
        R.reference m (Fin.castAdd D.k X.axis) at h
      have value : (p.before.slots w).value (b m) = (p.before.slots w).value (a m) :=
        (now.self_of_nhds.1 w).symm.trans ((X.coordinate _ (R.complete.admissible _ inside)).trans
          (h.trans ((X.coordinate _ (D.anchors.admissible _)).symm.trans (ref.self_of_nhds.1 w))))
      rw [name] at value
      exact (new.self_of_nhds.value i).symm.trans (value.trans
        ((old.self_of_nhds.value i).trans (congrArg (U.slots i).value (center m))))
  filter_upwards [recover, actual.eventually R.physical_readings, atB.eventually reads] with m eq read prior
  exact ⟨eq, read.self_of_nhds.1.trans
    (prior.self_of_nhds.map.trans (congrArg U.chain.rootMap.map eq))⟩

#print axioms identify

end Coordinates

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
