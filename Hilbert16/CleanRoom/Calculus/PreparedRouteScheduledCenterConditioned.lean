import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterApply
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterIndependent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterScale
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterThickness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleExits
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The visible conditioning at the root of the center monomial -/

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


variable {q N : ℕ}

theorem ConditionedAt.change {R : V.Past E} {ρ σ : ℕ → ℝ} {a : ℕ} (h : R.ConditionedAt q ρ N)
    (pos : ∀ᶠ j in atTop, 0 < σ j) (le : ∀ᶠ j in atTop, σ j ^ a ≤ ρ j) :
    R.ConditionedAt q σ (a*N) := by
  obtain ⟨den, W, cover, cond⟩ := h
  exact ⟨den.change pos le, W, cover, change_conditioning W cond pos le⟩

private theorem unit_lower {ρ f : ℕ → ℝ} (pos : ∀ a, 0 < ρ a) (small : Tendsto ρ atTop (𝓝 0))
    {c : ℝ} (ne : c ≠ 0) {j : ℕ} (limit : Tendsto (fun a => f a / ρ a ^ j) atTop (𝓝 c)) :
    ∀ᶠ a in atTop, ρ a ^ (j+1) ≤ |f a| := by
  have hc := abs_pos.mpr ne
  filter_upwards [small.eventually (ge_mem_nhds (half_pos hc)),
    limit.abs.eventually (le_mem_nhds (half_lt_self hc))] with a low high
  rw [abs_div, abs_of_pos (pow_pos (pos a) _), le_div_iff₀ (pow_pos (pos a) _)] at high
  rw [pow_succ, mul_comm]
  exact (mul_le_mul_of_nonneg_right low (pow_pos (pos a) _).le).trans high

/-- All the powers needed to replay a visible center can be
chosen on the same samples as its lower visible output.
Source: `05-elimination.tex:737–767,799–816`. -/
theorem fitted_condition (exactData : V.ExactData) (formation : ScheduledPreparedFormationOn source)
    (family : ScheduledRetestFamily E) (graph : E.GraphRecipe) (uncut : E.NoCut)
    (high : 1 < p) (hl : 0 < l) (h : Fin (E.d + 1))
    (hits : ∀ a, scheduledSamples E h a = scheduledSamples V.lower V.slot (R.clock a))
    (small : Tendsto (scheduledSamples V.lower V.slot) atTop (𝓝 0))
    (ν : FlagExponent E.m) (first : FirstPairedExponent (E.slots h).core ν)
    {g : Space E.n → ℝ} (an : AnalyticAt ℝ g E.b)
    (coeff : ((E.slots h).core.tree.array true).coeff ν = realCoefficientGerm g an)
    (nonzero : g E.b ≠ 0)
    (bound : R.ConditionedAt q (fun a => |scheduledSamples E h a|) N) :
    0 < ν ∧ R.ConditionedAt q (Fit.baseWidth E ν l) ((2*l+1)*N) ∧
      ∃ c : ℝ, Nonempty (R.Fit ν c) := by
  have decay : Tendsto (scheduledSamples E h) atTop (𝓝 0) :=
    (small.comp R.strict.tendsto_atTop).congr fun a => (hits a).symm
  obtain ⟨pos, fit⟩ := R.fit_of_unit exactData formation family graph uncut high hl h hits small ν first an coeff nonzero
  obtain ⟨_, lim⟩ := scheduled_center_unit (D := E) formation h ν l hl first an coeff nonzero decay
  have positive (a : ℕ) : 0 < Fit.baseWidth E ν l a := Real.rpow_pos_of_pos (Real.exp_pos _) _
  exact ⟨pos, bound.change (Eventually.of_forall positive)
    (unit_lower positive (Fit.small formation uncut pos hl) nonzero (j := 2*l) lim), fit⟩

#print axioms ConditionedAt.change
#print axioms fitted_condition

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
