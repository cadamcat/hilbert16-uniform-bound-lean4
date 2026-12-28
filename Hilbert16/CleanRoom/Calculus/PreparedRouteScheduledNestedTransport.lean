import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterIterated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChargePosition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassivePair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixIterated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestIdentity
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.BlockLiteralFactors
import Hilbert16.FlagSequences.ExponentTransport
/-! # A passive column in every earlier retest -/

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


namespace Mark

variable {D : ScheduledPreparedEndpoint source} (M : Mark V E)
    {g : ScheduledPreparedRetention E D}
    {ξ : Fin (E.n+E.k)} {η : Fin (M.position.before.n+M.position.before.k)}

open private ScheduledPreparedRetention.identity_project from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestIdentity

private theorem fixed_index (i : Fin (E.n+E.k)) :
    (ScheduledPreparedRetention.identity E).position i = i := by
  induction i using Fin.addCases <;>
    simp only [ScheduledPreparedRetention.position, Fin.addCases_left, Fin.addCases_right] <;> rfl

private theorem graph {r : ScheduledPreparedRetention E D}
    (prior : ScheduledPreparedRetention.Iterated E r) (recipe : E.GraphRecipe) : D.GraphRecipe := by
  induction prior with
  | start => exact recipe
  | next _ step ih => exact step.graphRecipe ih

set_option maxHeartbeats 1500000 in
/-- Retest an independent input and retain the whole earlier
argument. The exogenous direction has the same response, even
in coordinates inserted by later retests.
Source: `05-elimination.tex:233–269,636–673,936–968`. -/
theorem follow (formation : ScheduledPreparedFormationOn source) (old : E.NoCut)
    (recipe : E.GraphRecipe)
    (history : ScheduledPreparedRetention.Iterated E g)
    (held : ScheduledPassivePair E M.position ξ η) :
    ∃ (N : Mark V D) (q : ScheduledPreparedRetention M.position.before N.position.before),
      ScheduledPreparedRetention.Iterated M.position.before q ∧ N.paired = M.paired.comp q ∧
      (∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x, q.project (N.position.input y) = M.position.input (g.project y)) ∧
      (∀ β, M.Paid β → N.Paid (extendScaleCoefficient g.node β)) ∧
      ScheduledPassivePair D N.position (g.position ξ) (q.position η) := by
  induction history with
  | start =>
    refine ⟨M, _, .start, rfl, ?_, ?_, ?_⟩
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
        rw [ScheduledPreparedRetention.identity_project, ScheduledPreparedRetention.identity_project]
    · intro β paid
      have eq : extendScaleCoefficient (ScheduledPreparedRetention.identity E).node β = β := by
        funext j
        exact extendScaleCoefficient_old (ScheduledPreparedRetention.identity E).node _ j
      rw [eq]
      exact paid
    · rw [fixed_index, fixed_index]
      exact held
  | @next D J p r s compare prior step ih =>
    obtain ⟨N, q, earlier, names, first, costs, fixed⟩ := ih
    have good := prior.noCut old
    have graphD := graph prior recipe
    have whole := step.leading formation
    obtain ⟨z, member, t, clock, same, ins, action, deep, germ, price⟩ :=
      matched_position whole good N.member
    let B := N.transport member good (whole.noCut good) t same ins.2.2.1 action deep
    refine ⟨B, q.comp t, earlier.next (deep.chronological same ins.2.2.1), ?_, ?_, ?_, ?_⟩
    · change N.paired.comp t = _
      rw [names]
      rfl
    · filter_upwards [germ, (r.project_source whole.1).eventually first] with x hx prev
      filter_upwards [hx, (r.project_analytic x).continuousAt.tendsto.eventually prev] with y on before
      exact (q.comp_project t _).trans ((congrArg q.project on).trans
        (before.trans (congrArg M.position.input (p.comp_project r y).symm)))
    · intro β paid
      erw [extendScaleCoefficient_comp p.node r.node (p.comp r).node (fun _ => rfl) β]
      exact price _ (costs β paid)
    · erw [p.comp_position r ξ, q.comp_position t η]
      exact fixed.retest whole good (whole.graphRecipe graphD) N.member member ins germ

end Mark

#print axioms Mark.follow

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
