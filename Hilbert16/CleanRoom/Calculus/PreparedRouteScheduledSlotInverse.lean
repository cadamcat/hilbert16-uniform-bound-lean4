import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalStep
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotTurn
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
/-! # The inverse estimate for the normalizing affine change -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route


open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space (n + 1)} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) b} {B : PacketRegimeWitness (Y 0).core}


open Hilbert16.Retest Hilbert16.EliminationCharts

variable {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d+1)} {G : ScheduledLeading H.endpoint i} {p : ℕ}

namespace ScheduledDirection

variable (U : ScheduledDirection G p)


open scoped Topology

private theorem block_round_trip {a k : ℕ} (L : Space a ≃L[ℝ] Space a) (v : Space (a+k)) :
    ordinaryBlockLinear k L.toContinuousLinearMap
      (ordinaryBlockLinear k L.symm.toContinuousLinearMap v) = v := by
  funext i
  induction i using Fin.addCases with
  | left i => simp only [ordinaryBlockLinear_left, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  | right i => simp only [ordinaryBlockLinear_right]

theorem affine_derivative (x : Space (n+1+k)) :
    HasFDerivAt U.input (ordinaryBlockLinear k U.L.toContinuousLinearMap) x :=
  (ordinaryBlockLinear k U.L.toContinuousLinearMap).hasFDerivAt.const_add
    (Fin.append (b - U.L (Fin.append (0 : Space n) (0 : Space 1))) 0)

/-- The affine turn is fixed before the subsequent request.
Its inverse acts as the identity on the independent free block.
Source: `05-elimination.tex:687–724,799–816`. -/
theorem affine_step : ScheduledPhysicalStep U.chain.endpoint H.endpoint U.input U.clock (fun _ => 1) 0 := by
  let J := ordinaryBlockLinear k U.L.symm.toContinuousLinearMap
  refine ⟨rfl, U.strict, U.hit, Eventually.of_forall fun _ => (U.affine_derivative _).differentiableAt,
    ‖J‖+1, by positivity, Eventually.of_forall fun a => ⟨one_pos, ?_⟩⟩
  intro v hv
  change Space (n+1+k) at v
  refine ⟨J v, ?_, ?_, ?_⟩
  · intro j
    change ordinaryBlockLinear k U.L.symm.toContinuousLinearMap v (Fin.natAdd (n+1) (free j)) = 0
    rw [ordinaryBlockLinear_right]
    exact hv j
  · change fderiv ℝ U.input (U.turn.regime.point a) (J v) = v
    rw [(U.affine_derivative _).fderiv]
    exact block_round_trip U.L v
  · rw [pow_zero, inv_one, mul_one]
    exact J.le_of_opNorm_le (le_add_of_nonneg_right one_pos.le) v

#print axioms affine_derivative
#print axioms affine_step

end ScheduledDirection

end Hilbert16.CleanRoom.Route
