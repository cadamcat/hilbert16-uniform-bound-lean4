import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOutput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReady
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRepresents
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRequest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterUnitExit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebaseFamilies
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayRatios
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCompose
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleExits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleInstances
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSinglePromoted
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleRestoration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleValues
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthGraph
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Visible output at a first-order numerical slot -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift


/-- The selected visible output has exactly the original number
of physical inputs. Its active ordinary count has not increased.
Source: `05-elimination.tex:627–635`. -/
def Solved (V : C.VisibleCall) :=
  ∃ (D : ScheduledPreparedEndpoint source) (Q : V.Past D), D.n + D.k = n + k ∧ Nonempty Q.Output

theorem Request.solved_unit {R : V.Past E} {j : Fin (E.d+1)} (task : R.Request j (values V))
    (formation : ScheduledPreparedFormationOn source) (G : ScheduledLeading E j) (nz : G.germ E.b ≠ 0) :
    Solved V :=
  ⟨E, R, task.size, task.unit formation G nz⟩

set_option maxHeartbeats 1000000 in
/-- Promote the regular normalized coordinate and measure the
inverse and the full division list in the smaller original
scalar. Source: `05-elimination.tex:627–635,687–729`. -/
theorem first_response (laws : ScheduledPreparedRouteLaws source) (all : ScheduledRebaseFamilies source)
    (graph : E.GraphRecipe) (uncut : E.NoCut) (current : ScheduledCurrentRetest E)
    (degree : E.n ≤ n) (size : E.n + E.k = n + k)
    {q N : ℕ} (S : Rows V q) (ready : R.Ready S (values V ∘ R.clock) N)
    {w : Fin (E.d+1)} (transverse : ScheduledTransverse E w)
    {δ : NumericalWidth} (sees : Visible δ (scheduledSamples E w))
    (small : ∀ᶠ j in atTop, values V (R.clock j) ≤ |scheduledSamples E w j|)
    {ξ : FlagExponent E.m} (pos : 0 ≤ ξ)
    (factor : ∀ᶠ x in E.sourceFilter, R.centerSum x = E.field.monomial ξ x * (E.slots w).value x) :
    Solved V := by
  obtain ⟨z, last⟩ : ∃ z : Fin E.n, z.val+1 = E.n := by
    obtain ⟨_, _, z, last, _⟩ := transverse
    exact ⟨z, last⟩
  obtain ⟨pay, X, old⟩ := ready
  obtain ⟨Y₀, U, G, prior, ok, count, _, _, bound⟩ :=
    current.first_visible laws graph uncut transverse sees
  obtain ⟨K, hK, cost⟩ := bound z last (X.slice z)
  have joint : ∀ᶠ a in atTop,
      let A := G.ratioGraph.jacobian Y₀.paired z (X.slice z) (G.result.anchors.point a)
      A.IsInvertible ∧ ‖A.inverse‖ ≤ K * (values V (R.clock (G.selected a)) ^ 2)⁻¹ := by
    obtain ⟨_, _, regular⟩ := old
    filter_upwards [cost, G.strict.tendsto_atTop.eventually small,
      G.strict.tendsto_atTop.eventually regular] with a h cap reg
    have positive : 0 < values V (R.clock (G.selected a)) := reg.1
    exact ⟨h.2.2.1, h.2.2.2.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos positive _)
      (pow_le_pow_left₀ positive.le cap _)) hK.le)⟩
  obtain ⟨t, ht, Q, read, condition⟩ := R.promoted_condition G S X uncut z last old pay ⟨K, hK, joint⟩
  obtain ⟨μ, v, positive, nz, limit⟩ := Promotion.restored R G Q laws.formation uncut
    transverse read pos factor
  have full : G.result.n + G.result.k = n + k := by rcases G.degree with h | h <;> omega
  have good := (selected_moves G.result ok t ht).1
  have family := (all prior).of_initial (D := G.result.selectAnchors t ht) rfl
  exact ⟨_, Q, full, ⟨⟨G.result.chain.graphRecipe_subsequence t ht G.graph, good, family, count.trans degree,
    μ, positive, v, nz, limit, q, 2+N, condition⟩⟩⟩

#print axioms Request.solved_unit
#print axioms first_response

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
