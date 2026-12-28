import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterJetMatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterNormalized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledJetRank
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledQuotientPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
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
/-! # The positive normalized field at smaller order -/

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

set_option maxHeartbeats 1500000 in
/-- The selected positive slot, its ordinary limiting germ, and
its order alternative all refer to the corrected physical hits.
Source: `05-elimination.tex:737–767,777–816`. -/
structure Reduced where
  slot : Fin (J.correction.result.d+1)
  read : ScheduledPreparedState.Reading J.correction.result.slots J.correction.result.anchors
    (PacketFormula.value J.correction.result.slots (scheduledQuotient J.correction.result slot J.replay.pair.width p))
  positive : (read.next.fields read.slot).Positive
  limit : OrdinaryPacketLimit (read.next.fields read.slot)
  identity : ∀ᶠ x in J.correction.result.sourceFilter,
    PacketFormula.value J.correction.result.slots (scheduledQuotient J.correction.result slot J.replay.pair.width p)
      =ᶠ[𝓝 x] fun y => (Y i).value (R.paired.project (J.replay.physical y)) /
        monomialValue J.replay.result.field J.replay.pair.width y ^ p
  lower : limit.value J.correction.result.b ≠ 0 ∨ ∃ r < p, 0 < r ∧
    (∀ h < r, ∀ v, iteratedFDeriv ℝ h limit.value J.correction.result.b (fun _ => v) = 0) ∧
      ∃ v, iteratedFDeriv ℝ r limit.value J.correction.result.b (fun _ => v) ≠ 0

set_option maxHeartbeats 1500000 in
theorem reduced (formation : ScheduledPreparedFormationOn source) (pos : ∀ a, 0 < ρ a)
    (high : 1 < p) (multiple : ∀ e, 1 ≤ e → e ≤ p → e ∣ l) (positive : 0 < l)
    {v : ℝ} (nz : v ≠ 0)
    (unit : Tendsto (fun b => R.centerSum (E.anchors.point b) / ρ b ^ (2*l)) atTop (𝓝 v))
    (large : p < (4*N+4+t)+4*N) (requested : p-1 ≤ order)
    (one : 0 + (U.input.n-R.position.before.n) = 1)
    {μ : FlagExponent R.position.before.m} (eq : U.width = raiseExponent U.paired.node μ)
    (j : Fin U.prepared.result.n) (first : j.val = 0)
    {c : ℝ} (ratio : ∀ x, U.prepared.ratio x = c + x j)
    (formed : Formed (R := R) J.replay J.correction) : Nonempty J.Reduced := by
  obtain ⟨slot, read, good, ⟨limit⟩, identity⟩ := formed
  have enough : 0 < J.replay.result.n := by rw [J.replay.size, one]; omega
  let a : Fin J.replay.result.n := ⟨0, enough⟩
  obtain ⟨top, γ, ne, survives, jets⟩ := J.match_jets j a formation pos high multiple positive nz
    unit large requested one first first eq ratio read good limit identity
  exact ⟨⟨slot, read, good, limit, identity, scheduled_fitted_order _ _ a high ne survives jets⟩⟩

#print axioms reduced

end Independent.Realized

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
