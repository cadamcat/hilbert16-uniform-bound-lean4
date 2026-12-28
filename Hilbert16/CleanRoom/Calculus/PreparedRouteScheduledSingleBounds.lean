import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleColumn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleDirections
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSinglePack
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleSlope
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # A common inverse bound for the one-coordinate graph -/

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

variable {q : ℕ}

/-- The chosen physical directions contain the last ordinary
direction and vary it alone in the matching column. In particular
the other directions can omit the original free positions.
Source: `05-elimination.tex:184–218,710–729`. -/
structure Slice (E : ScheduledPreparedEndpoint source) (z : Fin E.n) (q : ℕ) where
  rows : Fin q → Fin (E.n+E.k)
  vary : Space q →L[ℝ] Space (E.n+E.k)
  unit : ‖vary‖ ≤ 1
  reads : ∀ v i, vary v (rows i) = v i
  axis : Fin q
  last : rows axis = Fin.castAdd E.k z
  column : vary (Pi.single axis 1) = Pi.single (Fin.castAdd E.k z) 1

variable (B : Slice E z q)

def jacobian (x : Space (G.result.n+G.result.k)) : Space q →L[ℝ] Space q :=
  coordinateSelector (p.position ∘ B.rows) ∘L (G.push p z x ∘L B.vary)

theorem jacobian_bound (x : Space (G.result.n+G.result.k)) :
    ‖G.jacobian p z B x‖ ≤ ‖fderiv ℝ G.chart.map x‖ := by
  have one : ‖coordinateSelector (𝕜 := ℝ) (p.position ∘ B.rows)‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i => norm_le_pi_norm v _
  exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) one).trans
    ((opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) B.unit).trans
      ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (G.pack_norm p z))))))

theorem pointwise (pass : p.Passive) (last : z.val+1 = E.n)
    (balance : D.n+D.k = E.n+E.k+1) {ξ : Fin (D.n+D.k)} (fresh : ξ ∉ range p.position)
    (form : ScheduledRatio r) {x : Space (G.result.n+G.result.k)}
    (hx : x ∈ G.result.field.core.realDomain)
    {K c : ℝ} (pos : 0 < K) (bound : ‖G.slope x‖ ≤ K)
    (direct : c * D.field.monomial ν (G.chart.map x) ≤ |G.slope x (Pi.single ξ 1)|)
    (hc : 0 < c) (unit : D.field.monomial ν (G.chart.map x) ≤ 1) :
    let A := G.jacobian p z B x
    A.IsInvertible ∧ ‖A.inverse‖ ≤ (1 + (c/K)⁻¹ * (1 + ‖A‖)) * (D.field.monomial ν (G.chart.map x))⁻¹ := by
  refine scheduled_replacement_inverse (p.position ∘ B.rows) B.axis ξ
    (fun h => fresh ⟨B.rows B.axis, h⟩) (G.push p z x ∘L B.vary) ?_ ?_ (G.slope x)
    (G.slope_zero form hx _) pos bound direct hc (Real.exp_pos _) unit
  · intro v i ne
    have old : B.rows i ≠ Fin.castAdd E.k z := by
      intro eq
      have h := B.reads (Pi.single B.axis 1) i
      rw [eq, B.column, Pi.single_eq_same, Pi.single_eq_of_ne ne] at h
      exact one_ne_zero h
    exact (G.push_retained p z pass last hx _ _ old).trans (B.reads v i)
  · intro i ne
    rw [Function.comp_apply, B.last] at ne
    rw [comp_apply, B.column]
    exact G.push_column p z pass last balance fresh hx _ ne

/-- The direct transverse slope costs one inverse monomial on
the actual graph. The estimate holds on the same source filter
for the whole square, with no price for the unchanged rows.
Source: `05-elimination.tex:103–135,184–218,710–729`. -/
theorem inverse_estimate (pass : p.Passive) (last : z.val+1 = E.n)
    (balance : D.n+D.k = E.n+E.k+1) {ξ : Fin (D.n+D.k)} (fresh : ξ ∉ range p.position)
    (form : ScheduledRatio r) (formation : ScheduledPreparedFormationOn source)
    (uncut : D.NoCut) (positive : 0 < ν)
    {c : ℝ} (hc : 0 < c) (direct : ∀ᶠ x in G.result.sourceFilter,
      c * D.field.monomial ν (G.chart.map x) ≤ |G.slope x (Pi.single ξ 1)|) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in G.result.sourceFilter,
      (G.jacobian p z B x).IsInvertible ∧
        ‖(G.jacobian p z B x).inverse‖ ≤ C * (D.field.monomial ν (G.chart.map x))⁻¹ := by
  obtain ⟨K, hK, limit⟩ := G.slope_bounded form formation uncut positive
  obtain ⟨L, hL, forward⟩ := G.forward_bounded uncut
  refine ⟨1 + (c/K)⁻¹ * (1 + L), by positivity, ?_⟩
  filter_upwards [(G.uncut uncut).source_inside, limit, forward, direct] with x hx h b d
  obtain ⟨inv, bound⟩ := G.pointwise p z B pass last balance fresh form hx hK h.1 d hc h.2
  have le := (G.jacobian_bound p z B x).trans b
  refine ⟨inv, bound.trans (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.exp_pos _).le))⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl le) (by positivity))

#print axioms jacobian_bound
#print axioms pointwise
#print axioms inverse_estimate

end Hilbert16.CleanRoom.Route.ScheduledRatioGraph
