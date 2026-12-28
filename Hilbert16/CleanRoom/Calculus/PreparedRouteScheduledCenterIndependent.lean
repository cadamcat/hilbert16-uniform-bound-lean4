import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterHit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRetained
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayEndpoint
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayIdentify
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayIndependent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquareRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayWidthAgreement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.PrefixSupport
/-! # Lifting an independent lower square back to the physical chart -/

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


variable {R} {D : ScheduledPreparedEndpoint source} {extra order target : ℕ}
  {X : ScheduledTransverseInput R.position.before D (R.paired.slot V.widthSlot) extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (L : ScheduledComparedLift E D R.position X ν r s order target)

variable {q : ℕ} (W : Lower E R.position q)

def Covers : Prop :=
  (∀ i : Fin (n+1), i.val + 1 < n+1 →
    ∃ j, W.rows j = Fin.castAdd R.position.before.k (R.paired.ordinary i)) ∧
  ∀ i : Fin k, i ∉ range free → ∃ j, W.rows j = Fin.natAdd R.position.before.n (R.paired.free i)

/-- The corrected physical hit for a thickness parameter or a
newly promoted coordinate. Only the sampled inverse of the original
lower square enters the accuracy choice.
Source: `05-elimination.tex:333–400,750–767,818–834`. -/
theorem independent_hit (uncut : H.endpoint.NoCut) (reach : Covers (R := R) W)
    (indices : L.result.chain.index = E.chain.index ∘ L.pair.clock)
    (sample : ∀ a, X.input (L.reference a) = R.target (L.pair.clock a))
    (orderPos : 1 ≤ order)
    (form : ScheduledRatio r) (formation : ScheduledPreparedFormationOn source) (positive : 0 < ν)
    (calibrated : ∀ a, scheduledSamples D (X.slot (R.paired.slot V.widthSlot)) a =
      r (packetOrdinaryInput (D.anchors.point a)) * D.field.monomial ν (D.anchors.point a))
    (direction : Space (D.n+D.k))
    (bound : ‖direction‖ ≤ 1) (axis : direction (Fin.castAdd D.k X.axis) = 0)
    (fresh : ∀ i, retainedRow R.position i → direction (row X i) = 0)
    {c : ℝ} (pos : 0 < c)
    (direct : ∀ᶠ y in D.sourceFilter,
      c * D.field.monomial ν y ≤ |fderiv ℝ (ScheduledRatio.amplitude D ν r) y direction|)
    {ρ : ℕ → ℝ} {N t : ℕ} (depth : target = (4*N+4+t) + 4*N)
    (conditioned : W.Conditioned ρ N)
    (limit : Tendsto (fun a => L.referenceWidth a / ρ (L.pair.clock a)) atTop (𝓝 1)) :
    ∃ (h : ℕ) (G : L.Coordinates q h), G.Frozen ∧ G.lower = W.rows ∧
      G.direct = direction ∧ (∀ v, L.pair.input (G.includeInputs v) = W.vary v.1) ∧
    ∃ (M : ℝ) (Z : L.result.Correction), 0 < M ∧ Z.result.GraphRecipe ∧ Z.result.NoCut ∧
      (H.Through → Z.result.chain.Through) ∧
      Z.result.chain.index = E.chain.index ∘ L.pair.clock ∘ Z.index ∧
      ∀ a, let j := Z.index a
           let y := Z.result.anchors.point a
           R.paired.project (L.physical y) = V.ambient.endpoint.anchors.point (R.clock (L.pair.clock j)) ∧
           G.Corrected (4*N+1) t M j y := by
  obtain ⟨h, G, fixed, rows, eq, projected, points⟩ :=
    W.independent_placement L R.member orderPos form formation positive calibrated direction bound axis fresh
      pos direct depth conditioned limit (reference_exact L sample)
  have covers : G.Reaches R.paired := by
    unfold Coordinates.Reaches
    rw [rows]
    exact reach
  refine ⟨h, G, fixed, rows, eq, projected, center_hit L G uncut covers indices ?_ points⟩
  intro a
  exact (congrArg R.paired.project (sample a)).trans (R.project_target _)

#print axioms independent_hit

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
