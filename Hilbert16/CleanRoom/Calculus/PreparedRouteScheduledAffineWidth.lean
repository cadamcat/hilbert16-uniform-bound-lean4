import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.ResidualPartials
/-! # A strict monomial with a bounded affine logarithmic remainder -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.FlagSequences
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  (D : ScheduledPreparedEndpoint source) (ν : FlagExponent D.m) (c : ℝ) (u : Space D.n)

def affineWidth (x : Space (D.n + D.k)) : ℝ :=
  D.field.monomial ν x * Real.exp (-(c + ∑ j, u j * packetOrdinaryInput x j))

theorem affineWidth_pos (x : Space (D.n + D.k)) : 0 < D.affineWidth ν c u x :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem log_affineWidth (x : Space (D.n + D.k)) :
    Real.log (D.affineWidth ν c u x) = -(∑ i, exponentCoordinates D.m ν i * D.field.scale x i) -
      (c + ∑ j, u j * packetOrdinaryInput x j) := by
  rw [affineWidth, RealPacketField.monomial, ← Real.exp_add, Real.log_exp]
  rfl

theorem affineWidth_analytic : AnalyticOnNhd ℝ (D.affineWidth ν c u) D.field.core.realDomain := by
  intro x hx
  have sm : AnalyticAt ℝ (fun y => -(∑ j, exponentCoordinates D.m ν j *
      D.field.core.realScaleFunction y j)) x := by
    refine AnalyticAt.neg (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul ?_)
    exact ((ContinuousLinearMap.proj j : Space D.m →L[ℝ] ℝ).analyticAt _).comp
      (D.field.core.realScale_analytic x hx)
  have rem : AnalyticAt ℝ (fun y : Space (D.n + D.k) => -(c + ∑ j, u j * packetOrdinaryInput y j)) x := by
    refine AnalyticAt.neg (analyticAt_const.add (Finset.analyticAt_fun_sum _ fun j _ =>
      analyticAt_const.mul ?_))
    exact (ContinuousLinearMap.proj (Fin.castAdd D.k j) : Space (D.n + D.k) →L[ℝ] ℝ).analyticAt _
  apply ((analyticAt_rexp.comp sm).mul (analyticAt_rexp.comp rem)).congr
  filter_upwards [D.field.core.realDomain_open.mem_nhds hx] with y hy
  simp only [Pi.mul_apply, Function.comp_apply, affineWidth, RealPacketField.monomial, RealPacketField.scale_eq_real _ _ hy]

/-- Differentiate the logarithm in independent inputs before any
substitution of the promoted equation. Source: `05-elimination.tex:120–175`. -/
theorem affineWidth_log_partial (x v : Space (D.n + D.k)) (hx : x ∈ D.field.core.realDomain) :
    fderiv ℝ (Real.log ∘ D.affineWidth ν c u) x v =
      -(∑ i, exponentCoordinates D.m ν i * Target.scalePartial D.field.core x v i) -
        ∑ j, u j * v (Fin.castAdd D.k j) := by
  have eq : Real.log ∘ D.affineWidth ν c u =ᶠ[𝓝 x] fun y =>
      -(∑ i, exponentCoordinates D.m ν i * D.field.core.realScaleFunction y i) -
        (c + ∑ j, u j * y (Fin.castAdd D.k j)) := by
    filter_upwards [D.field.core.realDomain_open.mem_nhds hx] with y hy
    rw [Function.comp_apply, D.log_affineWidth, RealPacketField.scale_eq_real _ _ hy]
    rfl
  have small := weighted_partial u (fun j (y : Space (D.n + D.k)) => y (Fin.castAdd D.k j))
    (fun j => differentiableAt_apply _ x)
  have scales := weighted_partial (exponentCoordinates D.m ν) (fun j y => D.field.core.realScaleFunction y j)
    (differentiableAt_pi.mp (D.field.core.realScale_analytic x hx).differentiableAt)
  have diff := (scales.neg.sub (small.const_add c)).congr_of_eventuallyEq eq
  rw [diff.fderiv]
  simp only [Target.scalePartial, sub_apply, neg_apply, sum_apply, smul_apply, smul_eq_mul,
    (hasFDerivAt_apply (𝕜 := ℝ) _ x).fderiv, ContinuousLinearMap.proj_apply]

/-- Every fixed jet of a width of strictly positive order tends to
zero in the filter of independent input neighborhoods.
Source: `04-calculus.tex:197–205,561–605`, `05-elimination.tex:120–182`. -/
theorem affineWidth_jet (uncut : D.NoCut) (formation : Route.ScheduledPreparedFormationOn source)
    (strict : 0 < ν) (q : ℕ) :
    Tendsto (fun x => iteratedFDeriv ℝ q (D.affineWidth ν c u) x) D.sourceFilter (𝓝 0) := by
  obtain ⟨_, read, pos, _, support, _⟩ := formation.store_promotion_width D ν strict c u
  change ∀ s μ, ((read.stored (Fin.last (D.d + 1))).core.tree.array s).coeff μ ≠ 0 → 0 < μ at support
  rw [read.stored_last] at support
  have eq : EqOn (read.next.fields read.slot).value (D.affineWidth ν c u)
      (read.next.fields read.slot).core.realDomain := by
    intro x hx
    rw [read.value_on_result hx]
    simp only [value, PacketFormula.eval, FloorPlan.logUnit_value, affineWidth, field,
      RealPacketField.monomial, packetOrdinaryInput]
    exact mul_comm _ _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r, hr, room⟩ := uncut.strict_jets (read.next.ready.1.complex read.slot)
    read.restriction eq pos support (D.affineWidth_analytic ν c u) q hε
  refine D.source_eventually.mpr ⟨r, hr, ?_⟩
  filter_upwards [room] with a ha x hx
  rw [dist_zero_right]
  exact (ha x hx).2

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
