import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterIndependent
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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDisplacement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayEndpoint
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayExternal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayExternalPlacement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayIdentify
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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.Retest.PrefixSupport
/-! # Promoting the transverse coordinate with approximate lower records -/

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

theorem reference_error (a : ℕ) :
    L.ReferenceError a (dist (R.target (L.pair.clock a)) (X.input (L.reference a))) := by
  intro j ok
  have agree : X.input (L.reference a) j = L.reference a (row X j) := by
    induction j using Fin.addCases with
    | left h =>
      rw [row, selectIndex, Fin.addCases_left]
      exact X.ordinary _ (D.anchors.admissible _) h _ (ok h rfl) rfl
    | right h =>
      rw [row, selectIndex, Fin.addCases_right]
      exact X.free_input _ (D.anchors.admissible _) h
  rw [← agree, ← R.target_retains _ _ ok, ← Real.norm_eq_abs, dist_eq_norm]
  exact norm_le_pi_norm (R.target (L.pair.clock a) - X.input (L.reference a)) j

/-- At the final promotion the reference is exact in physical
coordinates. Its discrepancy in the lower records is allowed to be
of the order fixed by the inverse and the requested precision.
Source: `05-elimination.tex:383–400,836–868`. -/
theorem external_hit (U : W.External) (uncut : H.endpoint.NoCut) (reach : Covers (R := R) W)
    (indices : L.result.chain.index = E.chain.index ∘ L.pair.clock)
    (sample : ∀ a, R.paired.project (X.input (L.reference a)) =
      V.ambient.endpoint.anchors.point (R.clock (L.pair.clock a)))
    (orderPos : 1 ≤ order)
    (form : ScheduledRatio r) (formation : ScheduledPreparedFormationOn source) (positive : 0 < ν)
    (calibrated : ∀ a, scheduledSamples D (X.slot (R.paired.slot V.widthSlot)) a =
      r (packetOrdinaryInput (D.anchors.point a)) * D.field.monomial ν (D.anchors.point a))
    (direction : Space (D.n+D.k))
    (bound : ‖direction‖ ≤ 1) (axis : direction (Fin.castAdd D.k X.axis) = 0)
    (physical : ∀ i, direction (row X (W.rows i)) = 0)
    {c : ℝ} (pos : 0 < c)
    (direct : ∀ᶠ y in D.sourceFilter,
      c * D.field.monomial ν y ≤ |fderiv ℝ (ScheduledRatio.amplitude D ν r) y direction|)
    {ρ : ℕ → ℝ} {N t : ℕ} (depth : target = (4*N+4+t) + 4*N)
    (conditioned : W.Conditioned ρ N)
    (record : U.Accurate (fun i => direction (row X i)) ρ (4*N+4+t))
    (limit : Tendsto (fun a => L.referenceWidth a / ρ (L.pair.clock a)) atTop (𝓝 1))
    {K : ℝ} (nonneg : 0 ≤ K)
    (boundRef : ∀ᶠ a in atTop,
      dist (R.target (L.pair.clock a)) (X.input (L.reference a)) ≤ K * L.referenceWidth a ^ target) :
    ∃ (h : ℕ) (G : L.Coordinates q h), G.Frozen ∧ G.lower = W.rows ∧
      G.direct = direction ∧ (∀ v, L.pair.input (G.includeInputs v) = U.vary v) ∧
    ∃ (M : ℝ) (Z : L.result.Correction), 0 < M ∧ Z.result.GraphRecipe ∧ Z.result.NoCut ∧
      (H.Through → Z.result.chain.Through) ∧
      Z.result.chain.index = E.chain.index ∘ L.pair.clock ∘ Z.index ∧
      ∀ a, let j := Z.index a
           let y := Z.result.anchors.point a
           R.paired.project (L.physical y) = V.ambient.endpoint.anchors.point (R.clock (L.pair.clock j)) ∧
           G.Corrected (4*N+1) t M j y := by
  let ε := fun a => dist (R.target (L.pair.clock a)) (X.input (L.reference a))
  have small : Tendsto L.referenceWidth atTop (𝓝 0) :=
    (X.uncut.monomial_decay formation positive).1.comp (L.reference_near.tendsto_source L.strict)
  have pay : Tendsto (fun a => K * L.referenceWidth a) atTop (𝓝 0) := by
    simpa only [mul_zero] using small.const_mul K
  have error : ∀ᶠ a in atTop, 0 ≤ ε a ∧ ε a ≤ L.referenceWidth a ∧ L.ReferenceError a (ε a) := by
    filter_upwards [boundRef, pay.eventually (ge_mem_nhds one_pos),
      small.eventually (ge_mem_nhds one_pos)] with a h affordable unit
    have width : 0 < L.referenceWidth a := Real.exp_pos _
    refine ⟨dist_nonneg, h.trans ?_, reference_error L a⟩
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one width.le unit (by omega : 2 ≤ target)) nonneg).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_of_le_one_left width.le affordable
  obtain ⟨h, G, fixed, rows, eq, projected, points⟩ :=
    U.placement L R.member orderPos form formation positive calibrated direction bound axis physical
      pos direct depth conditioned record limit nonneg error boundRef
  have covers : G.Reaches R.paired := by
    unfold Coordinates.Reaches
    rw [rows]
    exact reach
  exact ⟨h, G, fixed, rows, eq, projected, center_hit L G uncut covers indices sample points⟩

#print axioms reference_error
#print axioms external_hit

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
