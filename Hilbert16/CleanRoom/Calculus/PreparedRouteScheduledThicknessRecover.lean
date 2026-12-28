import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledActiveSquare
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCompose
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleDirections
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleIndices
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSinglePack
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleValues
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Recovery of physical variations through a thickness equation -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledRatioGraph

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest ContinuousLinearMap

variable {w : Fin (D.d+1)} {ν : FlagExponent D.m} {r : Space D.n → ℝ}
  (G : ScheduledRatioGraph D w ν r)
  (p : ScheduledPreparedRetention E D) (z : Fin E.n)
  {ξ : Fin (E.n+E.k)} {η : Fin (G.result.n+G.result.k)}

include z in
theorem parameter_active (index : G.retainedIndex η = p.position ξ)
    (active : ∀ i, ξ ≠ Fin.natAdd E.n (E.oldFree i)) :
    ∀ i, η ≠ Fin.natAdd G.result.n (G.result.oldFree i) := by
  intro i eq
  have keep := G.pack_retained p z (Pi.single ξ 1) η ξ index
  rw [eq, G.pack_free p z, Pi.single_eq_same, Pi.single_eq_of_ne (active i).symm] at keep
  exact zero_ne_one keep

/-- After inserting the new thickness argument, the inverse of
the active square recovers every unfrozen variation. Each retained
independent input has its prescribed derivative.
Source: `05-elimination.tex:636–658,710–729,936–968`. -/
theorem recover (pass : p.Passive) (last : z.val+1 = E.n)
    (index : G.retainedIndex η = p.position ξ) {q : ℕ} (X : ScheduledActiveRows E q)
    {x : Space (G.result.n+G.result.k)} (hx : x ∈ G.result.field.core.realDomain)
    {K : ℝ} (regular : (G.jacobian p z (X.slice z) x).IsInvertible)
    (bound : ‖(G.jacobian p z (X.slice z) x).inverse‖ ≤ K)
    (v : Space (E.n+E.k)) (fixed : ScheduledFrozen E v) :
    ∃ d, ScheduledFrozen G.result d ∧ d η = v ξ ∧
      p.project (fderiv ℝ G.chart.map x d) = v ∧ ‖d‖ ≤ K * ‖v‖ := by
  let L := G.jacobian p z (X.slice z) x
  let t := L.inverse (v ∘ X.rows)
  let d := G.pack p z (X.vary t)
  have read : p.project (G.push p z x (X.vary t)) = v := by
    refine (G.slice_motion p z (X.slice z) pass last hx t).trans ?_
    change X.vary (L (L.inverse (v ∘ X.rows))) = v
    exact (congrArg X.vary (regular.self_apply_inverse (v ∘ X.rows))).trans (X.restore fixed)
  refine ⟨d, fun i => (G.pack_free p z _ i).trans (X.frozen t i), ?_, read, ?_⟩
  · have eq := congrFun read ξ
    rw [p.project_eq, coordinateSelector_apply, ← index, G.retained_derivative p z hx] at eq
    exact eq
  · have le : ‖v ∘ X.rows‖ ≤ ‖v‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun j => norm_le_pi_norm v _
    refine (((G.pack p z).le_of_opNorm_le (G.pack_norm p z) _).trans_eq (one_mul _)).trans ?_
    refine ((X.vary.le_of_opNorm_le X.unit _).trans_eq (one_mul _)).trans ?_
    exact (L.inverse.le_of_opNorm_le bound _).trans
      (mul_le_mul_of_nonneg_left le ((norm_nonneg _).trans bound))


#print axioms parameter_active
#print axioms recover

end Hilbert16.CleanRoom.Route.ScheduledRatioGraph
