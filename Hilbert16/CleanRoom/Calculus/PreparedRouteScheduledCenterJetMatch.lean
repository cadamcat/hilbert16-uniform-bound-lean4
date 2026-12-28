import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCurveLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterJetClock
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterJetSet
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterLineJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRootRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledJetRank
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReadLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFiberCurve
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Matching the ordinary limiting jets with the center polynomial -/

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


namespace Independent.Realized

variable {R} {ρ : ℕ → ℝ} {U : R.Independent ρ}
  {q N t order : ℕ} {W : Lower E R.position q} (J : U.Realized W N order t)

open private ScheduledComparedLift.before from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast

variable (j : Fin U.prepared.result.n) (a : Fin J.replay.result.n)

theorem tends_replay :
    Tendsto J.correction.result.anchors.point atTop J.replay.result.sourceFilter :=
  (ScheduledComparedLift.before J.correction J.replay.pair.uncut).comp
    (J.correction.result.near_self.tendsto_source strictMono_id)

set_option maxHeartbeats 1500000 in
theorem match_jets (formation : ScheduledPreparedFormationOn source) (pos : ∀ a, 0 < ρ a)
    (high : 1 < p) (multiple : ∀ e, 1 ≤ e → e ≤ p → e ∣ l) (positive : 0 < l)
    {v : ℝ} (nz : v ≠ 0)
    (unit : Tendsto (fun b => R.centerSum (E.anchors.point b) / ρ b ^ (2*l)) atTop (𝓝 v))
    (large : p < (4*N+4+t)+4*N) (requested : p-1 ≤ order)
    (one : 0 + (U.input.n-R.position.before.n) = 1) (first : j.val = 0) (align : j.val = a.val)
    {μ : FlagExponent R.position.before.m} (eq : U.width = raiseExponent U.paired.node μ)
    {c : ℝ} (ratio : ∀ x, U.prepared.ratio x = c + x j)
    {f : Space (J.correction.result.n+J.correction.result.k) → ℝ}
    (read : ScheduledPreparedState.Reading J.correction.result.slots J.correction.result.anchors f)
    (good : (read.next.fields read.slot).Positive) (L : OrdinaryPacketLimit (read.next.fields read.slot))
    (identity : ∀ᶠ x in J.correction.result.sourceFilter, f =ᶠ[𝓝 x] fun y =>
      (Y i).value (R.paired.project (J.replay.physical y)) /
        monomialValue J.replay.result.field J.replay.pair.width y ^ p) :
    ∃ (top : ℝ) (γ : ℕ → ℝ), top ≠ 0 ∧ (∃ h < p-1, γ h ≠ 0) ∧
      ∀ h < p, iteratedFDeriv ℝ h L.value J.correction.result.b (fun _ => Pi.single a 1) =
        ((Polynomial.derivative^[h]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval
          (U.prepared.ratio U.prepared.result.b) := by
  obtain ⟨s, hs, top, γ, ne, survives, lim, direction⟩ :=
    J.jet_clock formation pos high multiple positive nz unit
  have data := line_data (R := R) J.replay j a U.old (U.raised_width eq) one first align ratio
  obtain ⟨M, on⟩ := eventually_atTop.mp ((J.tends_replay.comp hs.tendsto_atTop).eventually data)
  let r (b : ℕ) := b+M
  have hr : StrictMono r := fun _ _ h => Nat.add_lt_add_right h _
  let z := J.correction.result.anchors.point ∘ s ∘ r
  let clock := J.atInput ∘ s ∘ r
  have strict := hs.comp hr
  have actual := J.tends_replay.comp strict.tendsto_atTop
  have along := curve_limits (R := R) J.replay j a formation U.prepared.positive one first align high
    large requested (c := c) (z := z) actual (fun b => on (r b) (Nat.le_add_left _ _))
    (clock := clock) (J.atInput_strict.comp strict) (fun b => J.atInput_point _)
    top ne γ (U.prepared.ratio U.prepared.result.b) (lim.comp hr.tendsto_atTop)
  have terms := along (fun h hh => ((direction h hh).comp hr.tendsto_atTop).congr fun b => by
    dsimp only [Function.comp_apply, clock, z]
    rw [J.read]
    rfl)
  refine ⟨top, γ, ne, survives, fun h hh => ?_⟩
  exact scheduled_line_limit J.uncut read good L identity a strict h (terms h hh)

#print axioms tends_replay
#print axioms match_jets

end Independent.Realized

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
