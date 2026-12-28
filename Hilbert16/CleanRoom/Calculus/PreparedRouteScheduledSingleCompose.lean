import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleDirections
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSinglePack
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixAnalytic
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Composition of a first-order substitution with earlier physical inputs -/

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

variable {q : ℕ} (B : Slice E z q)

theorem slice_motion (pass : p.Passive) (last : z.val+1 = E.n)
    {x : Space (G.result.n+G.result.k)} (hx : x ∈ G.result.field.core.realDomain)
    (v : Space q) :
    p.project (G.push p z x (B.vary v)) = B.vary (G.jacobian p z B x v) := by
  let y := p.project (G.push p z x (B.vary v))
  let t := y (Fin.castAdd E.k z) - B.vary v (Fin.castAdd E.k z)
  have diff : y = B.vary v + t • (Pi.single (Fin.castAdd E.k z) 1 : Space (E.n+E.k)) := by
    funext j
    rw [Pi.add_apply, Pi.smul_apply]
    by_cases h : j = Fin.castAdd E.k z
    · subst j
      rw [Pi.single_eq_same, smul_eq_mul, mul_one]
      unfold t
      rw [add_comm, sub_add_cancel]
    rw [Pi.single_eq_of_ne h, smul_zero, add_zero]
    unfold y
    rw [p.project_eq, coordinateSelector_apply]
    exact G.push_retained p z pass last hx _ _ h
  have observed : G.jacobian p z B x v = v + t • Pi.single B.axis (1 : ℝ) := by
    funext j
    have read : G.jacobian p z B x v j = y (B.rows j) := by
      unfold y
      rw [p.project_eq]
      rfl
    rw [read, diff, ← B.column, Pi.add_apply, Pi.smul_apply, B.reads, B.reads]
    rfl
  rw [observed, map_add, map_smul, B.column]
  exact diff

def includeSlice : Space q →L[ℝ] Space (G.result.n+G.result.k) := G.pack p z ∘L B.vary

theorem include_unit : ‖G.includeSlice p z B‖ ≤ 1 :=
  (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (G.pack_norm p z)).trans B.unit)

theorem include_free (frozen : ∀ v i, B.vary v (Fin.natAdd E.n (E.oldFree i)) = 0)
    (v : Space q) (i : Fin k) :
    G.includeSlice p z B v (Fin.natAdd G.result.n (G.result.oldFree i)) = 0 :=
  (G.pack_free p z _ i).trans (frozen v i)

def projection := p.project (𝕜 := ℝ) ∘ G.chart.map

theorem projection_derivative (pass : p.Passive) (last : z.val+1 = E.n)
    {x : Space (G.result.n+G.result.k)} (hx : x ∈ G.result.field.core.realDomain) :
    fderiv ℝ (G.projection p) x ∘L G.includeSlice p z B = B.vary ∘L G.jacobian p z B x := by
  obtain ⟨i, hi⟩ := G.position
  have smooth : AnalyticAt ℝ G.chart.map x := G.result.position_analytic hi _ hx
  rw [projection, p.project_eq, fderiv_comp _ (ContinuousLinearMap.differentiableAt _) smooth.differentiableAt,
    ContinuousLinearMap.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  have eq := G.slice_motion p z B pass last hx v
  rw [p.project_eq] at eq
  exact eq

/-- Compose with the differential of any earlier output, also
when the equality with that output holds only as a germ on the
physical product. The frozen-coordinate directions are preserved.
Source: `05-elimination.tex:184–218,710–729,799–816`. -/
theorem composed_derivative (pass : p.Passive) (last : z.val+1 = E.n)
    {x : Space (G.result.n+G.result.k)} (hx : x ∈ G.result.field.core.realDomain)
    {f : Space (E.n+E.k) → Space q} {g : Space (G.result.n+G.result.k) → Space q}
    (smooth : DifferentiableAt ℝ f (G.projection p x))
    (eq : g =ᶠ[𝓝 x] f ∘ G.projection p) :
    fderiv ℝ g x ∘L G.includeSlice p z B =
      (fderiv ℝ f (G.projection p x) ∘L B.vary) ∘L G.jacobian p z B x := by
  obtain ⟨i, hi⟩ := G.position
  have an : AnalyticAt ℝ G.chart.map x := G.result.position_analytic hi _ hx
  have diff : DifferentiableAt ℝ (G.projection p) x := by
    rw [projection, p.project_eq]
    exact (ContinuousLinearMap.differentiableAt _).comp x an.differentiableAt
  rw [eq.fderiv_eq, fderiv_comp x smooth diff, ContinuousLinearMap.comp_assoc,
    G.projection_derivative p z B pass last hx, ContinuousLinearMap.comp_assoc]

#print axioms slice_motion
#print axioms include_unit
#print axioms include_free
#print axioms projection_derivative
#print axioms composed_derivative

end Hilbert16.CleanRoom.Route.ScheduledRatioGraph
