import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterIndependent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterScale
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCompose
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCondition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSinglePast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The earlier center after a scalar substitution on the selected samples -/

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


open ContinuousLinearMap
open private ScheduledRatioGraph.raised_same from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCharge

variable {q : ℕ} (S : Rows V q) {D : ScheduledPreparedEndpoint source}
    {w : Fin (D.d+1)} {ν : FlagExponent D.m} {r : Space D.n → ℝ}
    (G : ScheduledRatioGraph D w ν r)
    {g : ScheduledPreparedRetention E D} {s : ℕ → ℕ}
    (z : Fin E.n) (B : ScheduledRatioGraph.Slice E z q)
    (fixed : ∀ v i, B.vary v (Fin.natAdd E.n (E.oldFree i)) = 0)

/-- At the selected physical hit a common power of the numerical
width bounds the old charges. The inverse exponent is the sum of
the old exponent and the single replacement loss.
Source: `05-elimination.tex:264–281,636–658,710–729,799–816`. -/
theorem first_parent (uncut : E.NoCut)
    (whole : g.Chronological s (fun _ _ h => h.LeadingComparison))
    (samples : g.ExactSamples s) (last : z.val+1 = E.n)
    {ρ : ℕ → ℝ} {N J : ℕ}
    (old : (R.square S B.vary B.unit fixed).Conditioned ρ N)
    (charges : ∃ (β : Space E.m) (K : ℕ), R.mark.Paid β ∧
      ∀ᶠ a in atTop, ρ a ^ K ≤ monomialValue E.field β (E.anchors.point a))
    (step : ∃ L : ℝ, 0 < L ∧ ∀ᶠ a in atTop,
      let A := G.jacobian g z B (G.result.anchors.point a)
      A.IsInvertible ∧ ‖A.inverse‖ ≤ L * (ρ (s (G.chart.subsequence a)) ^ J)⁻¹) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (Q : V.Past (G.result.selectAnchors t ht)),
      Q.clock = R.clock ∘ s ∘ G.chart.subsequence ∘ t ∧
      Q.Denominators (ρ ∘ s ∘ G.chart.subsequence ∘ t) ∧
      ∃ W : Lower (G.result.selectAnchors t ht) Q.position q, Covers (R := Q) W ∧
        W.Conditioned (ρ ∘ s ∘ G.chart.subsequence ∘ t) (J+N) := by
  obtain ⟨t, ht, Q, tick, read, paid⟩ := R.first_graph G uncut whole samples
  have inv := R.first_conditioned S G z B fixed Q whole.2.1 last whole.1.strict samples read old step
  refine ⟨t, ht, Q, tick, ?_, _, Q.covers_square S _ _ _, inv⟩
  have safe : (G.result.selectAnchors t ht).NoCut := by
    simp only [ScheduledPreparedEndpoint.selectAnchors, ScheduledPreparedEndpoint.NoCut,
      ScheduledPreparedEndpoint.path, ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path,
      ScheduledPreparedPosition.allSteps_append]
    exact ⟨G.uncut (whole.noCut uncut), True.intro⟩
  obtain ⟨β, K, cost, bound⟩ := charges
  have eq : HEq (extendScaleCoefficient g.node β) (G.raised g β) :=
    ScheduledRatioGraph.raised_same G.chart.oldNode G.scale G.node _
  have den := Q.denominators_of_charges safe (β := G.raised g β) ((paid β cost).change eq)
  have along := (whole.1.strict.comp (G.chart.strictMono.comp ht)).tendsto_atTop
  obtain ⟨_, _, on⟩ := old
  refine den.change (a := K) (along.eventually (on.mono fun _ h => h.1)) ?_
  filter_upwards [along.eventually bound] with a h
  exact h.trans_eq (G.raised_samples g samples β (t a)).symm

#print axioms first_parent

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
