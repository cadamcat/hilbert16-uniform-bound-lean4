import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteForwardJetBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComposeJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledForwardJetBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixAnalytic
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorAccuracy
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackedRegime
/-! # Uniform derivatives of all previous inputs on the current product -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

def ScheduledPreparedEndpoint.ForwardJets (J : ScheduledPreparedEndpoint source) {N : ℕ}
    (f : Space (J.n + J.k) → Space N) (order : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in J.sourceFilter,
    ∀ j, 1 ≤ j → j ≤ order → ‖iteratedFDeriv ℝ j f x‖ ≤ C

private theorem affine_forward (J : ScheduledPreparedEndpoint source) {N : ℕ}
    (L : Space (J.n + J.k) →L[ℝ] Space N) (offset : Space N) (order : ℕ) :
    J.ForwardJets (fun x => offset + L x) order := by
  refine ⟨‖L‖ + 1, by positivity, Eventually.of_forall fun x j h _ => ?_⟩
  exact (Route.prepared_affine_positive_jets L offset x j h).trans (le_add_of_nonneg_right zero_le_one)

private theorem append_forward (E J : ScheduledPreparedEndpoint source) (uncut : J.NoCut)
    (L : RealPacketMap E.field J.field) {i : Instruction} {clock : ℕ → ℕ} {strict : StrictMono clock}
    (shape : J.path = ScheduledPreparedPosition.append E E.path i L.map clock strict) (order : ℕ)
    (bound : J.ForwardJets L.map order)
    (previous : ∀ p ∈ E.path, E.ForwardJets p.input order) :
    ∀ p ∈ J.path, J.ForwardJets p.input order := by
  intro p hp
  rw [shape, ScheduledPreparedPosition.append, List.mem_append] at hp
  rcases hp with earlier | last
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp earlier
    obtain ⟨C, hC, holds⟩ := previous q hq
    obtain ⟨D, _, read⟩ := bound
    obtain ⟨M, hM, composition⟩ := scheduled_compose_jets
      (E := Space (J.n + J.k)) (V := Space (E.n + E.k)) (W := Space (q.before.n + q.before.k))
      order (le_max_left 1 D)
    let last : ScheduledPreparedPosition source (J.n + J.k) := ⟨E, i, L.map, clock, strict⟩
    have mem : last ∈ J.path := by
      rw [shape, ScheduledPreparedPosition.append]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    have inputs : Tendsto L.map J.sourceFilter E.sourceFilter :=
      (J.chain.suffix_balls uncut last mem).tendsto_source strict
    refine ⟨M * C, mul_pos hM hC, ?_⟩
    filter_upwards [uncut.source_inside, read, inputs.eventually holds] with x hx newer older
    exact composition C hC.le L.map q.input x (L.analytic _ hx).contDiffAt
      (E.position_analytic hq _ (L.admissible _ hx)).contDiffAt
      (fun j hj h => (newer j hj h).trans (le_max_right _ _)) older
  · obtain rfl := List.mem_singleton.mp last
    exact bound

/-- All positive derivative orders up to the request are bounded
on a fixed neighborhood. The original free positions are fixed
only in choosing the points where the full jets are evaluated.
Source: `05-elimination.tex:254–281,319–332,383–400,436–443`. -/
theorem ScheduledPreparedChain.position_forward_jets {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k}
    {b : Space n} {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k₀ ↪o Fin k}
    (H : ScheduledPreparedChain source free Y B) (uncut : H.endpoint.NoCut) (order : ℕ) :
    ∀ p ∈ H.path, H.endpoint.ForwardJets p.input order := by
  change ScheduledPreparedPosition.AllSteps H.path Instruction.NoCut at uncut
  induction H with
  | start | startRetested =>
    intro p hp
    change p ∈ [] at hp
    exact False.elim (List.not_mem_nil hp)
  | absorb H f valid read pos ih =>
    let J := (H.absorb f valid read pos).endpoint
    refine append_forward H.endpoint J uncut read.storedMap.toRealPacketMap rfl order ?_
      (ih (ScheduledPreparedPosition.allSteps_append.mp uncut).1)
    change J.ForwardJets (fun x => x) order
    simpa only [zero_add, ContinuousLinearMap.id_apply] using
      affine_forward J (ContinuousLinearMap.id ℝ _) 0 order
  | move H move step ih =>
    let J := (H.move move step).endpoint
    refine append_forward H.endpoint J uncut (step.scalarMap 0) rfl order ?_
      (ih (ScheduledPreparedPosition.allSteps_append.mp uncut).1)
    obtain ⟨L, offset, form⟩ := Route.prepared_move_input_affine (k := J.k) move
    change J.ForwardJets (move.input J.k) order
    rw [form]
    exact affine_forward J L offset order
  | narrow => exact False.elim (ScheduledPreparedPosition.allSteps_append.mp uncut).2
  | implicit H idx ready regular step ih =>
    let J := (H.implicit idx ready regular step).endpoint
    refine append_forward H.endpoint J uncut (step.scalarMap 0) rfl order ?_
      (ih (ScheduledPreparedPosition.allSteps_append.mp uncut).1)
    obtain ⟨C, hC, bound⟩ := Route.scheduled_regular_input_uniform_jets step order
    refine ⟨C, hC, ScheduledPreparedEndpoint.source_of_sequences (D := J) ?_⟩
    intro s x hs near
    have openJ : J.NoCut := uncut
    exact bound x s (near.tracks hs) ((near.tendsto_source hs).eventually openJ.source_inside)
  | adjust H δ small fixed ok ih =>
    let J := (H.adjust δ small fixed ok).endpoint
    refine append_forward H.endpoint J uncut (AnchoredPacketMap.identity _ H.endpoint.anchors).toRealPacketMap rfl order ?_
      (ih (ScheduledPreparedPosition.allSteps_append.mp uncut).1)
    change J.ForwardJets (fun x => x) order
    simpa only [zero_add, ContinuousLinearMap.id_apply] using
      affine_forward J (ContinuousLinearMap.id ℝ _) 0 order
  | subsequence H σ strict ih =>
    let J := (H.subsequence σ strict).endpoint
    refine append_forward H.endpoint J uncut (AnchoredPacketMap.identity _ H.endpoint.anchors).toRealPacketMap rfl order ?_
      (ih (ScheduledPreparedPosition.allSteps_append.mp uncut).1)
    change J.ForwardJets (fun x => x) order
    simpa only [zero_add, ContinuousLinearMap.id_apply] using
      affine_forward J (ContinuousLinearMap.id ℝ _) 0 order

#print axioms ScheduledPreparedChain.position_forward_jets

end Hilbert16.CleanRoom
