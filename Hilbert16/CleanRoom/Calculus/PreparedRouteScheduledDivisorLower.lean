import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorUnit
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationBounds.TaylorAtoms
import Hilbert16.Retest.PrefixSupport
/-! # A common lower power before choosing the Taylor depth -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint.SourceModerate

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {γ β : Space D.m}
  {ι : Type*} {L : Filter ι} {z : ι → Space (D.n + D.k)}
  (moderate : D.SourceModerate γ β) (uncut : D.NoCut)
  (positive : 0 < exponentOfCoordinates D.m β) (inputs : Tendsto z L D.sourceFilter)
  (axis : Fin D.n) {C : ℝ} (pos : 0 < C)
  (size : ∀ᶠ a in L, |z a (Fin.castAdd D.k axis)| ≤ C * monomialValue D.field β (z a))

/-- The moderation power is fixed on the unsolved ambient chart. -/
noncomputable def lowerPower (h : D.SourceModerate γ β) : ℕ := h.choose

include moderate uncut positive inputs pos size in
/-- Both the centered divisor and its polynomial admit the same
lower estimate. Only the neighborhood can shrink with the depth.
Source: `05-elimination.tex:283–317`. -/
theorem divisor_lower {depth : ℕ} (nonempty : 0 < depth) :
    let ξ := Fin.castAdd D.k axis
    let d := monomialValue D.field γ
    let W := monomialValue D.field β
    ∀ᶠ a in L, W (z a) ^ moderate.lowerPower ≤ 2 * |reverseTaylor ξ depth d (z a)| ∧
      W (z a) ^ moderate.lowerPower ≤ 2 * |d (transverseCenter ξ (z a))| := by
  intro ξ d W
  have shift := moderate.log_close uncut positive pos (Real.log_pos (show (1 : ℝ) < 2 by norm_num))
  have unit := moderate.taylor_unit uncut positive inputs ξ size nonempty
  filter_upwards [inputs.eventually moderate.choose_spec, inputs.eventually shift, size,
    unit.eventually (le_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with a bounds close width ratio
  have dp : 0 < d (z a) := Real.exp_pos _
  constructor
  · have half : (1 / 2 : ℝ) * d (z a) ≤ reverseTaylor ξ depth d (z a) := (le_div_iff₀ dp).mp ratio
    refine le_trans bounds.1 ?_
    change d (z a) ≤ _
    linarith only [half, le_abs_self (reverseTaylor ξ depth d (z a))]
  · let y := transverseCenter ξ (z a)
    have fixed (i : Fin k) : y (Fin.natAdd D.n (D.oldFree i)) = z a (Fin.natAdd D.n (D.oldFree i)) := by
      have ne : Fin.natAdd D.n (D.oldFree i) ≠ ξ := by
        simp only [ξ, Ne, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
        omega
      exact Function.update_of_ne ne _ _
    have dist : dist y (z a) ≤ C * W (z a) := by
      rw [dist_comm, Hilbert16.EliminationBounds.dist_transverseCenter]
      exact width
    have low : -Real.log 2 ≤ Real.log (d y) - Real.log (d (z a)) := (abs_le.mp (close y dist fixed).2).1
    have dy : 0 < d y := Real.exp_pos _
    refine le_trans bounds.1 ?_
    change d (z a) ≤ 2 * |d y|
    rw [abs_of_pos dy, ← Real.log_le_log_iff dp (by positivity), Real.log_mul (by norm_num) dy.ne']
    linarith only [low]

#print axioms divisor_lower

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint.SourceModerate
