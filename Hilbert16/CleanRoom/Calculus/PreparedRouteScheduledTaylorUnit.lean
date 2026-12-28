import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Direction
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The finite Taylor unit with the width at the current input -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint.SourceModerate

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {γ β : Space D.m}
  {ι : Type*} {L : Filter ι} {z : ι → Space (D.n + D.k)}
  (moderate : D.SourceModerate γ β) (uncut : D.NoCut) (positive : 0 < exponentOfCoordinates D.m β)
  (inputs : Tendsto z L D.sourceFilter) (slot : Fin (D.n + D.k))
  {C : ℝ} (size : ∀ᶠ a in L, |z a slot| ≤ C * monomialValue D.field β (z a))

include moderate uncut positive inputs size

theorem relative_term (word : List (Fin (D.n + D.k))) {j : ℕ} (hj : 0 < j) :
    let f := monomialValue D.field γ
    Tendsto (fun a => (-z a slot) ^ j * (ambientJet word f (z a) / f (z a))) L (𝓝 0) := by
  intro f
  let w := monomialValue D.field β
  have small : Tendsto (fun a => C * w (z a)) L (𝓝 0) := by
    simpa only [w, Function.comp_apply, mul_zero] using
      ((uncut.monomial_zero positive).comp inputs).const_mul C
  have vanish := ((moderate.relative_decay uncut positive word).comp inputs).norm.const_mul C
  rw [norm_zero, mul_zero] at vanish
  refine squeeze_zero_norm' ?_ vanish
  filter_upwards [size, small.eventually (gt_mem_nhds one_pos)] with a le tiny
  have bounded := (pow_le_of_le_one (abs_nonneg _) (le.trans tiny.le) hj.ne').trans le
  have wp : 0 < w (z a) := Real.exp_pos _
  change ‖(-z a slot) ^ j * (ambientJet word f (z a) / f (z a))‖ ≤
    C * ‖w (z a) * (ambientJet word f (z a) / f (z a))‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos wp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right bounded (abs_nonneg _)

/-- The corrected divisor divided by its current monomial tends
to one before any further inversion or implicit operation.
Source: `05-elimination.tex:264–281,295–317,436–443`. -/
theorem taylor_unit {depth : ℕ} (nonempty : 0 < depth) :
    let f := monomialValue D.field γ
    Tendsto (fun a => reverseTaylor slot depth f (z a) / f (z a)) L (𝓝 1) := by
  intro f
  cases depth with
  | zero => omega
  | succ j =>
    clear nonempty
    induction j with
    | zero =>
      have nz (a) : f (z a) ≠ 0 := (Real.exp_pos _).ne'
      simpa only [reverseTaylor, Nat.zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, one_mul, List.replicate_zero, ambientJet, div_self (nz _)] using
        (tendsto_const_nhds (x := (1 : ℝ)) : Tendsto (fun _ : ι => (1 : ℝ)) L (𝓝 1))
    | succ j ih =>
      have term := moderate.relative_term uncut positive inputs slot size
        (List.replicate (j+1) slot) (Nat.succ_pos j)
      have next := ih.add (term.div_const ((j+1).factorial : ℝ))
      rw [zero_div, add_zero] at next
      refine next.congr fun a => ?_
      unfold reverseTaylor
      rw [Finset.sum_range_succ _ (j+1)]
      simp only [f, Nat.succ_eq_add_one]
      ring

#print axioms relative_term
#print axioms taylor_unit

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint.SourceModerate
