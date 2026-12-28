import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Transport
/-! # Reusing the prepared products at selected anchors -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

section

variable [Hilbert16.CleanRoom.ScheduledRecords]

variable {Tag : Type} {m n k d l q : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}
  {Y : Fin (d + 1) → RealPacketField Tag F n b}
  {A B : PacketRegimeWitness (Y 0).core} {t : ℕ → ℕ}

namespace PacketFormula.ScheduledPreparedState.Reading

variable {v : Space (n + k) → ℝ} (read : Reading Y A v)
  (ht : StrictMono t) (points : B.point = A.point ∘ (read.storedMap.subsequence ∘ t))

/-- The selected incoming regime has already skipped the initial
segment of the read. Its product and the stored slot are unchanged.
Source: `04-calculus.tex:191–241,1121–1133`. -/
def selected : Reading Y B v where
  next := { read.next with
    regime := reindex read.next.regime t ht
    skipped := 0
    anchors := by
      intro a
      change read.next.regime.point (t a) = B.point a
      rw [points]
      exact read.next.anchors (t a) }
  slot := read.slot
  value := read.value

theorem selected_points :
    (read.selected ht points).storedMap.anchors.point = read.storedMap.anchors.point ∘ t := by
  funext a
  exact ((read.selected ht points).storedMap.exact_hit a).trans
    ((congrFun points a).trans (read.storedMap.exact_hit (t a)).symm)

end PacketFormula.ScheduledPreparedState.Reading

namespace JointGrowth.LaterWordsDraft.ScheduledPreparedRegularStep

variable {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {Z : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {U V : PacketRegimeWitness (Z 0).core}
  (step : ScheduledPreparedRegularStep S Z U)
  (ht : StrictMono t) (points : V.point = U.point ∘ (step.clock ∘ t))

/-- The same branch solves the same system on the original product.
Only the independent anchors are restricted.
Source: `04-calculus.tex:1068–1105,1121–1133`. -/
def selected : ScheduledPreparedRegularStep S Z V :=
  { step with
    clock := id
    strict := strictMono_id
    along := by
      refine ⟨reindex step.regime t ht, ?_⟩
      funext a
      rw [points]
      exact step.regime_point (t a) }

theorem selected_points : (step.selected ht points).regime.point = step.regime.point ∘ t := by
  funext a
  change (step.selected ht points).regime.point a = step.regime.point (t a)
  rw [regime_point, step.regime_point, points]
  rfl

end JointGrowth.LaterWordsDraft.ScheduledPreparedRegularStep

end

namespace Move

variable {n l k : ℕ} {b : Space n} {c : Space l} {t : ℕ → ℕ}

/-- Reselect the passive sequence with the output points of this move.
Source: `04-calculus.tex:1121–1135`. -/
def selectedSamples (M : Move b c) (ht : StrictMono t) : Move b c := by
  cases M with
  | affine b c L => exact .affine b c L
  | passive b r u hu => exact .passive b r (u ∘ t) (hu.comp ht.tendsto_atTop)
  | «section» => exact .section l

section

variable (M : Move b c) (ht : StrictMono t)

theorem selectedSamples_instruction : (M.selectedSamples ht).instruction = M.instruction := by
  cases M <;> rfl

theorem selectedSamples_input : (M.selectedSamples ht).input k = M.input k := by
  cases M <;> rfl

theorem selectedSamples_sample (x : ℕ → Space (n + k)) :
    (M.selectedSamples ht).sample k (x ∘ t) = M.sample k x ∘ t := by
  cases M <;> rfl

end

namespace ScheduledPreparedMove

variable [Hilbert16.CleanRoom.ScheduledRecords]

variable {Tag : Type} {m d : ℕ} {F : FlagSignature m k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b}
  {A B : PacketRegimeWitness (Y 0).core}
  {M : Move b c} (step : ScheduledPreparedMove M Y A)
  (ht : StrictMono t) (points : B.point = A.point ∘ (step.clock ∘ t))

/-- Keep each pulled core. The specified passive samples and the
incoming points are both reindexed by the actual output clock.
Source: `04-calculus.tex:95–127,223–241,1121–1133`. -/
def selected : ScheduledPreparedMove (M.selectedSamples ht) Y B where
  cores := step.cores
  prepared := step.prepared
  compatible := step.compatible
  domains := step.domains
  pulled := by cases M <;> exact step.pulled
  clock := id
  strict := strictMono_id
  along := by
    refine ⟨reindex step.regime t ht, ?_⟩
    rw [points, Function.comp_id, ← Function.comp_assoc, selectedSamples_sample]
    exact congrArg (· ∘ t) step.along.choose_spec

theorem selected_points : (step.selected ht points).regime.point = step.regime.point ∘ t := by
  change (step.selected ht points).along.choose.point = step.along.choose.point ∘ t
  rw [(step.selected ht points).along.choose_spec, step.along.choose_spec, points]
  exact M.selectedSamples_sample ht (A.point ∘ step.clock)

theorem selected_scalarMap (i : Fin (d + 1)) :
    ((step.selected ht points).scalarMap i) = step.scalarMap i := by
  cases M <;> rfl

end ScheduledPreparedMove
end Move

#print axioms PacketFormula.ScheduledPreparedState.Reading.selected_points
#print axioms ScheduledPreparedRegularStep.selected_points
#print axioms Move.ScheduledPreparedMove.selected_points
#print axioms Move.ScheduledPreparedMove.selected_scalarMap

end Hilbert16.CleanRoom
