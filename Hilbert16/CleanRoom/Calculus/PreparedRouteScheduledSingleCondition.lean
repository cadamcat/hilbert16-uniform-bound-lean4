import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCompose
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSinglePast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Physical conditioning through a single scalar replacement -/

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

variable {q : ℕ} (S : Rows V q) {D : ScheduledPreparedEndpoint source}
    {w : Fin (D.d+1)} {ν : FlagExponent D.m} {r : Space D.n → ℝ}
    (G : ScheduledRatioGraph D w ν r)
    {g : ScheduledPreparedRetention E D} {s : ℕ → ℕ}
    (z : Fin E.n) (B : ScheduledRatioGraph.Slice E z q)
    (fixed : ∀ v i, B.vary v (Fin.natAdd E.n (E.oldFree i)) = 0)
    {t : ℕ → ℕ} {ht : StrictMono t} (Q : V.Past (G.result.selectAnchors t ht))

theorem observe_composition (pass : g.Passive) (last : z.val+1 = E.n)
    (samples : g.ExactSamples s)
    (read : ∀ᶠ x in G.result.sourceFilter, Q.mark.input =ᶠ[𝓝 x] R.mark.input ∘ G.projection g) :
    ∀ᶠ a in atTop,
      (Q.square S (G.includeSlice g z B) (G.include_unit g z B) (G.include_free g z B fixed)).jacobian a =
        (R.square S B.vary B.unit fixed).jacobian (s (G.chart.subsequence (t a))) ∘L
          G.jacobian g z B (G.result.anchors.point (t a)) := by
  have on := (G.result.near_self.tendsto_source strictMono_id).eventually read
  filter_upwards [ht.tendsto_atTop.eventually on] with a ha
  have hit : G.projection g (G.result.anchors.point (t a)) = E.anchors.point (s (G.chart.subsequence (t a))) := by
    rw [ScheduledRatioGraph.projection, Function.comp_apply, G.anchors, G.chart.exact_hit, samples.hit]
  have smooth : DifferentiableAt ℝ (R.observe S) (G.projection g (G.result.anchors.point (t a))) := by
    rw [hit]
    exact R.observe_smooth S _
  have eq : Q.observe S =ᶠ[𝓝 (G.result.anchors.point (t a))] R.observe S ∘ G.projection g :=
    ha.mono fun _ h => congrArg (coordinateSelector (𝕜 := ℝ) S.pick) h
  have comp := G.composed_derivative g z B pass last (G.result.anchors.admissible _) smooth eq
  rw [hit] at comp
  erw [Q.square_jacobian, R.square_jacobian]
  exact comp

private theorem combine {A B : Space q →L[ℝ] Space q} (ha : A.IsInvertible) (hb : B.IsInvertible)
    {N J : ℕ} {K L ρ : ℝ} (pos : 0 < ρ) (hL : 0 < L)
    (a : ‖A.inverse‖ ≤ K * (ρ ^ N)⁻¹) (b : ‖B.inverse‖ ≤ L * (ρ ^ J)⁻¹) :
    (A ∘L B).IsInvertible ∧ ‖(A ∘L B).inverse‖ ≤ L * K * (ρ ^ (J + N))⁻¹ := by
  refine ⟨ha.comp hb, ?_⟩
  rw [ha.inverse_comp_of_left]
  refine (opNorm_comp_le _ _).trans ((mul_le_mul b a (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [pow_add, mul_inv]
  ring

/-- At the actual selected samples the inverse costs add. The
first-order cost is fixed independently of any later accuracy.
Source: `05-elimination.tex:636–658,710–729,799–816`. -/
theorem first_conditioned (pass : g.Passive) (last : z.val+1 = E.n)
    (strict : StrictMono s) (samples : g.ExactSamples s)
    (read : ∀ᶠ x in G.result.sourceFilter, Q.mark.input =ᶠ[𝓝 x] R.mark.input ∘ G.projection g)
    {ρ : ℕ → ℝ} {N J : ℕ}
    (old : (R.square S B.vary B.unit fixed).Conditioned ρ N)
    (step : ∃ L : ℝ, 0 < L ∧ ∀ᶠ a in atTop,
      let A := G.jacobian g z B (G.result.anchors.point a)
      A.IsInvertible ∧ ‖A.inverse‖ ≤ L * (ρ (s (G.chart.subsequence a)) ^ J)⁻¹) :
    (Q.square S (G.includeSlice g z B) (G.include_unit g z B) (G.include_free g z B fixed)).Conditioned
      (ρ ∘ s ∘ G.chart.subsequence ∘ t) (J+N) := by
  obtain ⟨K, hK, bound⟩ := old
  obtain ⟨L, hL, estimate⟩ := step
  have cofinal := (strict.comp (G.chart.strictMono.comp ht)).tendsto_atTop
  refine ⟨L*K, mul_pos hL hK, ?_⟩
  filter_upwards [R.observe_composition S G z B fixed Q pass last samples read,
    cofinal.eventually bound, ht.tendsto_atTop.eventually estimate] with a eq h e
  rw [eq]
  exact ⟨h.1, combine h.2.1 e.1 h.1 hL h.2.2 e.2⟩

#print axioms observe_composition
#print axioms first_conditioned

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
