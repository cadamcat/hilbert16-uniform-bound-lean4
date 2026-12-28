import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlainSteps
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorBound
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Root
/-! # Storing a finite family on a common real product -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ n₀ k₀ m n k d t : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d+1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The current independent coordinates, fields and trees are
retained throughout the storage of this list. Each new value is
read literally on the final common product.
Source: `04-calculus.tex:197–241,623–652`, `05-elimination.tex:264–281,307–332`. -/
structure ScheduledBatch (H : ScheduledPreparedChain source free Y B)
    (v : Fin t → Space (n + k) → ℝ) where
  count : ℕ
  fields : Fin (count+1) → RealPacketField Tag F n b
  pull : AnchoredPacketMap (Y 0) B (fields 0)
  history : ScheduledPreparedChain source free fields pull.anchors
  identity : pull.map = id
  nodes : ∀ i, pull.oldNode i = i
  frees : ∀ i, pull.oldFree i = i
  initial : history.initial = H.initial
  index : history.index = H.index ∘ pull.subsequence
  graph : H.endpoint.GraphRecipe → history.endpoint.GraphRecipe
  uncut : H.endpoint.NoCut → history.endpoint.NoCut
  hit : H.Through → history.Through
  fixed : H.FixedFreeAlong id → history.FixedFreeAlong id
  root : ∀ x ∈ (fields 0).core.realDomain, history.rootMap.map x = H.rootMap.map x
  kept : Fin (d+1) ↪o Fin (count+1)
  name : ∀ i, (kept i).val = i.val
  oldValues : ∀ i, EqOn (fields (kept i)).value (Y i).value (fields 0).core.realDomain
  oldTrees : ∀ i, (fields (kept i)).core.tree = (Y i).core.tree
  output : Fin t → Fin (count+1)
  plain : PlainExtension H.endpoint history.endpoint pull.map pull.subsequence pull.strictMono
  literal : ∀ i, EqOn (fields (output i)).value (v i) (fields 0).core.realDomain

theorem ScheduledBatch.sends {H : ScheduledPreparedChain source free Y B}
    {v : Fin t → Space (n + k) → ℝ} (S : ScheduledBatch H v) :
    S.history.endpoint.SendsBalls H.endpoint S.pull.map S.pull.subsequence := by
  intro ε pos
  refine ⟨ε, pos, Eventually.of_forall fun a => ?_⟩
  have hits := S.pull.exact_hit a
  rw [S.identity] at hits ⊢
  change S.pull.anchors.point a = B.point (S.pull.subsequence a) at hits
  change MapsTo id (Metric.ball (S.pull.anchors.point a) ε ∩ frozenSlice free S.pull.anchors.point a)
    (Metric.ball (B.point (S.pull.subsequence a)) ε ∩ frozenSlice free B.point (S.pull.subsequence a))
  intro x hx
  exact ⟨by rw [← hits]; exact hx.1, fun i => (hx.2 i).trans (congrFun hits _)⟩

#print axioms ScheduledBatch.sends

end Hilbert16.CleanRoom.Route
