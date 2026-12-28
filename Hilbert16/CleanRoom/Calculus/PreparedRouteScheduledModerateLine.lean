import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFittedInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteWidthTransport
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # A lower power preserved by physical recalibration -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest

variable {s : ℕ → ℕ} {x y : ℕ → Space (D.n+D.k)} {ρ w : ℕ → ℝ}

/-- The width used for promotion need not yet occur on the
old chart. Take an even root of the divisor large enough to
dominate the displacement, and compare that strict monomial on
the actual line segment.
Source: `05-elimination.tex:120–131,156–173,283–304,387–400,836–849`. -/
theorem scheduled_moderate_line (formation : ScheduledPreparedFormationOn source)
    (uncut : D.NoCut) (near : D.NearSamples s x) (grows : StrictMono s)
    (small : Tendsto ρ atTop (𝓝 0)) (positive : ∀ᶠ a in atTop, 0 < ρ a)
    {K : ℝ} (pos : 0 < K) (close : ∀ᶠ a in atTop, dist (y a) (x a) ≤ K * ρ a)
    (fixed : ∀ᶠ a in atTop, ∀ i, y a (Fin.natAdd D.n (D.oldFree i)) = x a (Fin.natAdd D.n (D.oldFree i)))
    {ν : FlagExponent D.m} (strict : 0 < ν)
    {N : ℕ} (bound : ∀ᶠ a in atTop, ρ a ^ N ≤ D.field.monomial ν (x a))
    (current : ∀ᶠ a in atTop, 0 < w a)
    (ratio : Tendsto (fun a => w a / ρ a) atTop (𝓝 1)) :
    ∃ B : ℕ, ∀ᶠ a in atTop, w a ^ B ≤ D.field.monomial ν (y a) ∧
      w a ^ B ≤ (D.field.monomial ν (y a))⁻¹ := by
  let l := N+1
  have hl : 0 < l := Nat.succ_pos _
  let e := (OrderIso.refl (Fin D.m)).toOrderEmbedding
  let μ := scheduledWidthExponent e ν l
  have root (z : Space (D.n+D.k)) : D.field.monomial μ z ^ (2*l) = D.field.monomial ν z := by
    have read := scheduled_width_read (E := D) (D := D) e ν l z z (fun _ => rfl)
    rw [show D.field.monomial μ z = _ from read, prepared_centerRoot_power _ _ hl]
  have low : ∀ᶠ a in atTop, ρ a ≤ D.field.monomial μ (x a) := by
    filter_upwards [positive, small.eventually (ge_mem_nhds one_pos), bound] with a ha tiny h
    apply le_of_pow_le_pow_left₀ (by omega : 2*l ≠ 0) (show 0 ≤ D.field.monomial μ (x a) from (Real.exp_pos _).le)
    rw [root]
    exact (pow_le_pow_of_le_one ha.le tiny (show N ≤ 2*l by unfold l; omega)).trans h
  have hμ : 0 < μ := prepared_center_width_exponent_pos e ν strict l hl
  obtain ⟨there, same⟩ := near.width_ratio grows uncut formation hμ pos
    ((close.and low).mono fun _ h => h.1.trans (mul_le_mul_of_nonneg_left h.2 pos.le)) fixed
  have zero := (uncut.monomial_decay formation strict).1.comp (there.tendsto_source grows)
  refine ⟨2*(2*l), ?_⟩
  filter_upwards [positive, small.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8)), current,
    same.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    ratio.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2)), zero.eventually (ge_mem_nhds one_pos),
    low] with a hp tiny hw above below unit cap
  have upper := (div_le_iff₀ hp).mp below
  have lower := (le_div_iff₀ (show 0 < D.field.monomial μ (x a) from Real.exp_pos _)).mp above
  have le : w a ^ 2 ≤ D.field.monomial μ (y a) := by
    refine (pow_le_pow_left₀ hw.le upper 2).trans ?_
    nlinarith only [cap, lower, mul_le_mul_of_nonneg_left tiny hp.le]
  have h : w a ^ (2*(2*l)) ≤ D.field.monomial ν (y a) := by
    rw [pow_mul, ← root]
    exact pow_le_pow_left₀ (sq_nonneg _) le _
  exact ⟨h, (h.trans unit).trans ((one_le_inv₀ (Real.exp_pos _)).mpr unit)⟩

#print axioms scheduled_moderate_line

end Hilbert16.CleanRoom.Route
