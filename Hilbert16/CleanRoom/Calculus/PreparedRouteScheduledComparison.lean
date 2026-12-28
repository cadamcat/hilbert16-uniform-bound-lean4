import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPowerTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Power comparisons tested at every nearby sequence -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {β : Space D.m}
  {order target loss : ℕ} {f g : Space (D.n + D.k) → ℝ}

/-- The comparison at an arbitrary sequence of common inputs uses
the width at those very inputs. This includes every sequence with
inserted records displaced by a vanishing amount.
Source: `05-elimination.tex:264–281,319–332,383–386,439–489`. -/
def Compares (D : ScheduledPreparedEndpoint source) (β : Space D.m) (order target : ℕ)
    (f g : Space (D.n + D.k) → ℝ) : Prop :=
  ∀ ⦃s z p⦄, D.NearSamples s z → StrictMono s → 1 ≤ p →
    NearIn z (monomialValue D.field β ∘ z) p (frozenSlice D.oldFree z) order target
      (fun _ => f) (fun _ => g)

def Grows (D : ScheduledPreparedEndpoint source) (β : Space D.m) (order loss : ℕ)
    (f : Space (D.n + D.k) → ℝ) : Prop :=
  ∀ ⦃s z p⦄, D.NearSamples s z → StrictMono s → 1 ≤ p →
    GrowIn z (monomialValue D.field β ∘ z) p (frozenSlice D.oldFree z) order loss (fun _ => f)

/-- A spare power absorbs constants that may depend on the
reference sequence and gives one bound on an ordinary neighborhood.
Source: `05-elimination.tex:439–489`. -/
theorem Compares.source_bound (close : D.Compares β order (target + 1) f g)
    (uncut : D.NoCut) (strict : 0 < exponentOfCoordinates D.m β) :
    ∀ᶠ x in D.sourceFilter, ContDiffAt ℝ order f x ∧ ContDiffAt ℝ order g x ∧
      ∀ j ≤ order, ‖iteratedFDeriv ℝ j (f - g) x‖ ≤ monomialValue D.field β x ^ target := by
  apply source_of_sequences
  intro s z hs near
  obtain ⟨c, K, hc, _, bounds⟩ := close near hs (p := 1) le_rfl
  have small := ((uncut.monomial_zero strict).comp (near.tendsto_source hs)).const_mul K
  rw [mul_zero] at small
  filter_upwards [bounds, small.eventually (ge_mem_nhds one_pos)] with a h pay
  have pos : 0 < monomialValue D.field β (z a) := Real.exp_pos _
  obtain ⟨sf, sg, jets⟩ := h (z a) ⟨mem_ball_self (mul_pos hc (pow_pos pos _)), fun _ => rfl⟩
  refine ⟨sf, sg, fun j hj => (jets j hj).trans ?_⟩
  rw [pow_succ, mul_comm (_ ^ target), ← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg pos.le _) pay

theorem Compares.value (close : D.Compares β order (target + 1) f g)
    (uncut : D.NoCut) (strict : 0 < exponentOfCoordinates D.m β) :
    ∀ᶠ x in D.sourceFilter, |f x - g x| ≤ monomialValue D.field β x ^ target := by
  filter_upwards [close.source_bound uncut strict] with x h
  have val := h.2.2 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at val
  exact val

theorem Compares.tendsto (close : D.Compares β order (target + 1) f g)
    (uncut : D.NoCut) (strict : 0 < exponentOfCoordinates D.m β) {c : ℝ}
    (limit : Tendsto g D.sourceFilter (𝓝 c)) : Tendsto f D.sourceFilter (𝓝 c) := by
  have gap : Tendsto (f - g) D.sourceFilter (𝓝 0) := by
    refine tendsto_def.mpr fun U hU => source_of_sequences (D := D) ?_
    intro s z hs near
    obtain ⟨c, K, hc, _, bounds⟩ := close near hs (p := 1) le_rfl
    have small := (((uncut.monomial_zero strict).comp (near.tendsto_source hs)).pow (target+1)).const_mul K
    rw [zero_pow (Nat.succ_ne_zero _), mul_zero] at small
    have lim : Tendsto ((f-g) ∘ z) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ small
      filter_upwards [bounds] with a h
      have pos : 0 < monomialValue D.field β (z a) := Real.exp_pos _
      have val := (h (z a) ⟨mem_ball_self (mul_pos hc (pow_pos pos _)), fun _ => rfl⟩).2.2 0 (Nat.zero_le _)
      rw [norm_iteratedFDeriv_zero] at val
      exact val
    exact lim.eventually hU
  simpa only [Pi.sub_apply, sub_add_cancel, zero_add] using gap.add limit

#print axioms Compares.source_bound
#print axioms Compares.value
#print axioms Compares.tendsto

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
