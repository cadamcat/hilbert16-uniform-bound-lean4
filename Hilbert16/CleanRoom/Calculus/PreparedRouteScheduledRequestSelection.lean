import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRepresents
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRequest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
/-! # Selecting a cofinal numerical request -/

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


variable {R} {j : Fin (E.d+1)} {ρ : ℕ → ℝ} (s : ℕ → ℕ) (hs : StrictMono s)

theorem Request.select (h : R.Request j ρ) :
    ∃ Q : V.Past (E.selectAnchors s hs), Q.clock = R.clock ∘ s ∧ Q.Request j ρ := by
  let z : ScheduledPreparedPosition source (E.n+E.k) :=
    ⟨R.position.before, R.position.instruction, R.position.input, R.position.index ∘ s,
      R.position.strict.comp hs⟩
  have member : z ∈ (E.selectAnchors s hs).path :=
    List.mem_append_left _ (List.mem_map.mpr ⟨R.position, R.member, rfl⟩)
  let Q : V.Past (E.selectAnchors s hs) := ⟨z, member, R.paired, R.clock ∘ s,
    R.strict.comp hs, congrArg (· ∘ s) R.indices, fun a => R.center (s a), R.readings,
    R.transverse, R.solved, R.passive, R.history⟩
  obtain ⟨ok, moves⟩ := selected_moves E h.uncut s hs
  obtain ⟨q, S, N, ⟨β, K, cost, cap⟩, X, L, positive, inv⟩ := h.ready
  let Z : ScheduledActiveRows (E.selectAnchors s hs) q := ⟨X.rows, X.fixed, X.ordinary, X.extra⟩
  refine ⟨Q, rfl, E.chain.graphRecipe_subsequence s hs h.graph, ok, h.family.of_initial rfl,
    h.degree, h.size, moves.eventually h.represents, h.tends, q, S, N,
    ⟨β, K, ?_, hs.tendsto_atTop.eventually cap⟩, Z, L, positive, ?_⟩
  · exact (show ChargedSince E (R.position.before.path.length+1) β from cost).plain
      (PlainExtension.select E.chain s hs)
  · exact hs.tendsto_atTop.eventually inv

theorem Request.zero_limit (h : R.Request j ρ) (formation : ScheduledPreparedFormationOn source)
    (tiny : FloorNegligible V.width (scheduledSamples V.lower V.slot)) (G : ScheduledLeading E j)
    (sees : Visible (alongFloor V.width R.clock R.strict) G.factor) : G.germ E.b = 0 := by
  have small := G.negligible sees (h.negligible tiny)
  have bound : ∀ᶠ a in atTop, ‖G.normalized a‖ ≤ (alongFloor V.width R.clock R.strict).value a := by
    simpa only [pow_one] using small 1
  exact tendsto_nhds_unique (G.normalized_limit formation h.uncut)
    (squeeze_zero_norm' bound (alongFloor V.width R.clock R.strict).tends_zero)

/-- Either the leading monomial is itself negligible, or a
strict selection gives a visible divisor on the same numerical
request. The leading order, if already determined, is unchanged.
Source: `05-elimination.tex:687–705,790–816`. -/
theorem Request.divide_or_stop (h : R.Request j V.width.value)
    (formation : ScheduledPreparedFormationOn source)
    (tiny : FloorNegligible V.width (scheduledSamples V.lower V.slot)) (G : ScheduledLeading E j) :
    FloorNegligible (alongFloor V.width R.clock R.strict) G.factor ∨
      ∃ (t : ℕ → ℕ) (ht : StrictMono t) (Q : V.Past (E.selectAnchors t ht))
        (L : ScheduledLeading (E.selectAnchors t ht) j),
        Q.Request j V.width.value ∧ Visible (alongFloor V.width Q.clock Q.strict) L.factor ∧
        G.germ E.b = 0 ∧ (∀ r, G.Order r → L.Order r) := by
  rcases floor_alternative (alongFloor V.width R.clock R.strict) G.factor with small | ⟨t, ht, sees⟩
  · exact Or.inl small
  obtain ⟨Q, tick, old⟩ := h.select t ht
  let L : ScheduledLeading (E.selectAnchors t ht) j := ⟨G.exponent, G.first, G.germ, G.analytic, G.coefficient⟩
  have visible : Visible (alongFloor V.width Q.clock Q.strict) L.factor := by
    obtain ⟨N, pos, on⟩ := sees
    refine ⟨N, pos, ?_⟩
    change ∀ᶠ a in atTop, V.width.value (Q.clock a) ^ N ≤ |L.factor a|
    rw [tick]
    exact on
  exact Or.inr ⟨t, ht, Q, L, old, visible, old.zero_limit formation tiny L visible, fun _ h => h⟩

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
