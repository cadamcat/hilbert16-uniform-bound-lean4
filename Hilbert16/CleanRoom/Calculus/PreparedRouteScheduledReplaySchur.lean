import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SchurWidthBounds
import Hilbert16.Retest.PrefixSupport
/-! # The complete transverse derivative in a compensated direction -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledComparedLift

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.EliminationCharts

variable {p : ScheduledPreparedPosition source (E.n+E.k)}
  {w : Fin (p.before.d+1)} {extra order target : ℕ} {X : ScheduledTransverseInput p.before D w extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (R : ScheduledComparedLift E D p X ν r s order target)

open ContinuousLinearMap

def transverse (y : Space (R.result.n+R.result.k)) : ℝ :=
  R.complete.map y (Fin.castAdd D.k X.axis)

theorem transverse_identity (x) (hx : x ∈ R.result.field.core.realDomain) :
    R.transverse x = ScheduledRatio.amplitude D ν r (R.complete.map x) := by
  refine (X.coordinate _ (R.complete.admissible x hx)).symm.trans ?_
  rw [R.equation x hx, R.width x hx]
  rfl

theorem transverse_derivative (form : ScheduledRatio r) (x) (hx : x ∈ R.result.field.core.realDomain) :
    let τ := Fin.castAdd D.k X.axis
    let B := fderiv ℝ (ScheduledRatio.amplitude D ν r) (R.complete.map x)
    ∀ v, fderiv ℝ R.transverse x v = (fderiv ℝ R.complete.map x v) τ ∧
      fderiv ℝ R.transverse x v = B (fderiv ℝ R.complete.map x v) := by
  intro τ B v
  have maps := (R.complete.analytic x hx).differentiableAt.hasFDerivAt
  have first := ((ContinuousLinearMap.proj τ : Space (D.n+D.k) →L[ℝ] ℝ).hasFDerivAt.comp x maps)
  have read : R.transverse =ᶠ[𝓝 x] ScheduledRatio.amplitude D ν r ∘ R.complete.map :=
    by filter_upwards [R.result.field.core.realDomain_open.mem_nhds hx] with y hy; exact R.transverse_identity y hy
  have second := (form.amplitude_analytic (ν := ν) _ (R.complete.admissible x hx)).differentiableAt.hasFDerivAt
  exact ⟨congrArg (fun L : Space (R.result.n+R.result.k) →L[ℝ] ℝ => L v) first.fderiv,
    congrArg (fun L : Space (R.result.n+R.result.k) →L[ℝ] ℝ => L v)
      (read.fderiv_eq.trans (second.comp x maps).fderiv)⟩

/-- After holding the lower physical output fixed, only the
direct parameter, transverse feedback and record variation remain.
The latter may cost a constant times one full power of the width,
because the full derivative of the right hand side tends to zero.
Source: `05-elimination.tex:333–381`. -/
theorem schur (form : ScheduledRatio r) (formation : ScheduledPreparedFormationOn source)
    (positive : 0 < ν) {c K : ℝ} (pos : 0 < c) (_nonneg : 0 ≤ K) :
    ∀ᶠ x in R.result.sourceFilter,
      let ρ := monomialValue R.result.field R.pair.width x
      let B := fderiv ℝ (ScheduledRatio.amplitude D ν r) (R.complete.map x)
      let e := Pi.single (Fin.castAdd D.k X.axis) (1 : ℝ)
      ∀ v d, c * ρ ≤ |B d| →
        ‖fderiv ℝ R.complete.map x v - d - (fderiv ℝ R.transverse x v) • e‖ ≤ K * ρ →
        |B e| ≤ 1/2 ∧
        fderiv ℝ R.transverse x v * (1 - B e) =
          B d + B (fderiv ℝ R.complete.map x v - d - (fderiv ℝ R.transverse x v) • e) ∧
        c * ρ / 4 ≤ |fderiv ℝ R.transverse x v| := by
  have small := (form.amplitude_decay formation X.uncut positive).comp (R.sends.tendsto_source R.strict)
  have cost := small.norm.mul_const K
  rw [norm_zero, zero_mul] at cost
  filter_upwards [R.pair.uncut.source_inside,
    small.norm.eventually (ge_mem_nhds (by rw [norm_zero]; norm_num : ‖(0 : Space (D.n+D.k) →L[ℝ] ℝ)‖ < 1/2)),
    cost.eventually (ge_mem_nhds (half_pos pos))] with x hx feedback bound
  intro ρ B e v d direct records
  let S := fderiv ℝ R.transverse x v
  let err := fderiv ℝ R.complete.map x v - d - S • e
  have width : 0 < ρ := Real.exp_pos _
  have smallE : |B e| ≤ 1/2 := by
    have normE : ‖e‖ = 1 := by simp [e, Pi.norm_single]
    rw [← Real.norm_eq_abs]
    exact (B.le_of_opNorm_le feedback e).trans_eq (by rw [normE, mul_one])
  have correction : |B err| ≤ c * ρ / 2 := by
    rw [← Real.norm_eq_abs]
    refine (B.le_opNorm err).trans ((mul_le_mul_of_nonneg_left records (norm_nonneg _)).trans ?_)
    rw [← mul_assoc, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right bound width.le
  have identity : S * (1 - B e) = B d + B err := by
    unfold err
    rw [map_sub, map_sub, map_smul, smul_eq_mul, ← (R.transverse_derivative form x hx v).2]
    unfold S
    ring
  refine ⟨smallE, identity, ?_⟩
  have lower : c * ρ / 2 ≤ |B d + B err| := by
    have triangle := abs_sub_abs_le_abs_sub (B d) (-B err)
    rw [sub_neg_eq_add, abs_neg] at triangle
    linarith
  rw [← identity, abs_mul] at lower
  have upper : |1 - B e| ≤ 3/2 := (abs_sub _ _).trans (by rw [abs_one]; linarith)
  change c * ρ / 4 ≤ |S|
  linarith [lower.trans (mul_le_mul_of_nonneg_left upper (abs_nonneg S)), abs_nonneg S]

#print axioms transverse_identity
#print axioms transverse_derivative
#print axioms schur

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
