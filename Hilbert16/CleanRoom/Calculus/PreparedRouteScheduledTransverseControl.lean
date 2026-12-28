import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseGap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseSlope
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # The transverse derivative controls the missing ordinary entry -/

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

open ContinuousLinearMap

open private ScheduledTransverse.vector_control from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseGap

/-- The nonzero last derivative and the forward first derivative
give a uniform bound for the missing entry of a variation.
Source: `05-elimination.tex:233–245,383–400`. -/
theorem ScheduledTransverse.derivative_control {w : Fin (D.d+1)} (reg : ScheduledTransverse D w) (ok : D.NoCut) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in D.sourceFilter, ∀ (v : Space (D.n+D.k)) (ε : ℝ), 0 < ε →
      |fderiv ℝ (D.slots w).value x v| ≤ ε →
      (∀ i, (∀ j, i = Fin.castAdd D.k j → j.val + 1 < D.n) → |v i| ≤ ε) →
      ‖v‖ ≤ B * ε := by
  obtain ⟨j, c, last, nz, slope⟩ := reg.partial_limit ok
  let read : PacketFormula.ScheduledPreparedState.Reading D.slots D.anchors (D.slots w).value :=
    ⟨PacketFormula.ScheduledPreparedState.initial D.chain.rawReady, w, fun _ _ => rfl⟩
  obtain ⟨K, hK, cap⟩ := ok.operand_jets read (D.chain.solverReady.2.1 w) 1
  have pos := half_pos (abs_pos.mpr nz)
  refine ⟨max 1 ((1+K)/(|c|/2)), one_pos.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [cap, slope.abs.eventually (le_mem_nhds (half_lt_self (abs_pos.mpr nz)))]
    with x h low v ε small image rest
  have bound := h.2 1 le_rfl
  rw [norm_iteratedFDeriv_one] at bound
  refine ScheduledTransverse.vector_control _ v (Fin.castAdd D.k j) pos low bound hK small ?_ ?_
  · rwa [one_mul]
  intro i ne
  exact rest i fun k eq => by
    have : k.val ≠ j.val := fun same => ne (eq.trans (congrArg (Fin.castAdd _) (Fin.ext same)))
    omega


#print axioms ScheduledTransverse.derivative_control

end Hilbert16.CleanRoom.Route
