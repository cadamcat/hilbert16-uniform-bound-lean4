import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.LimitingComplexJacobian
import Hilbert16.CleanRoom.Calculus.OrdinaryTerminal
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.ImplicitRoots.Contraction
import Hilbert16.TerminalModels.RealFactorCharts
/-! # The common ordinary room for the limiting complex Jacobian -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Metric Set Hilbert16.Blueprint Hilbert16.ImplicitRoots Hilbert16.TerminalModels
open scoped Topology ContDiff

open private ordinaryTerminalEquation ordinaryTerminalEquation_analytic ordinaryTerminalEquation_real
  complexify_append from Hilbert16.CleanRoom.Calculus.OrdinaryTerminal
open private splitRealImag from Hilbert16.CleanRoom.Calculus.LimitingComplexJacobian

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}

/-- The two signed terminal equations have the complexification of the
limiting regular derivative at their common real ordinary base point.
Source: `04-calculus.tex:569–586,889–906`. -/
theorem terminalUnknownJacobian_at_base (P : OrdinaryImplicitProblem Tag F n q b u) (sign : Bool) :
    let insert : ComplexSpace q →L[ℂ] ComplexSpace (n + q) :=
      (appendL ℂ ℂ n q).comp (ContinuousLinearMap.inr ℂ _ _)
    (fderiv ℂ (ordinaryTerminalEquation P sign) (complexify (Fin.append b u))).comp insert =
      (limitingComplexJacobian (squareRealLinearization P)).toContinuousLinearMap := by
  let base := complexify (Fin.append b u)
  let insert : ComplexSpace q →L[ℂ] ComplexSpace (n + q) :=
    (appendL ℂ ℂ n q).comp (ContinuousLinearMap.inr ℂ _ _)
  let D := (fderiv ℂ (ordinaryTerminalEquation P sign) base).comp insert
  let J := squareRealLinearization P
  have realAnalytic : AnalyticAt ℝ (fun x => P.limitingEquation (Fin.append b x)) u := by
    have affine : AnalyticAt ℝ (fun x : Space q => Fin.append b x) u := by
      simpa only [appendL_apply, Function.comp_def] using ((appendL ℝ ℝ n q).analyticAt (b, u)).comp
        (analyticAt_const.prod analyticAt_id : AnalyticAt ℝ (fun x : Space q => (b, x)) u)
    exact P.limiting_analytic.comp affine
  have realDerivative : HasFDerivAt (fun x => P.limitingEquation (Fin.append b x)) J.toContinuousLinearMap u :=
    realAnalytic.differentiableAt.hasFDerivAt
  have embed : HasFDerivAt (fun x => Fin.append (complexify b) x) insert (complexify u) := by
    simpa only [insert, Function.comp_def, appendL_apply] using
      ((appendL ℂ ℂ n q).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right (𝕜 := ℂ) (complexify b) (complexify u)))
  have analytic := ordinaryTerminalEquation_analytic P sign
  have atJoin : HasFDerivAt (ordinaryTerminalEquation P sign)
      (fderiv ℂ (ordinaryTerminalEquation P sign) base) (Fin.append (complexify b) (complexify u)) := by
    rw [← complexify_append]
    exact analytic.differentiableAt.hasFDerivAt
  have complexDerivative : HasFDerivAt (fun x => ordinaryTerminalEquation P sign (Fin.append (complexify b) x))
      D (complexify u) := by
    simpa only [D, Function.comp_def] using atJoin.comp (complexify u) embed
  have continuousAppend : Continuous (fun x : Space q => Fin.append b x) := by
    simpa only [appendL_apply, Function.comp_def, id_eq] using
      (appendL ℝ ℝ n q).continuous.comp (continuous_const.prodMk continuous_id)
  have agrees : (fun x : Space q => ordinaryTerminalEquation P sign (Fin.append (complexify b) (complexify x)))
      =ᶠ[𝓝 u] (fun x => complexify (P.limitingEquation (Fin.append b x))) := by
    filter_upwards [continuousAppend.continuousAt.eventually (ordinaryTerminalEquation_real P)] with x same
    simpa only [complexify_append] using same sign
  have complexAsReal : HasFDerivAt (fun x : Space q =>
      ordinaryTerminalEquation P sign (Fin.append (complexify b) (complexify x)))
      ((D.restrictScalars ℝ).comp (complexifyLinear q)) u := by
    simpa only [Function.comp_def, complexifyLinear_apply] using
      (complexDerivative.restrictScalars ℝ).comp u (complexifyLinear q).hasFDerivAt
  have realAsComplex : HasFDerivAt (fun x => complexify (P.limitingEquation (Fin.append b x)))
      ((complexifyLinear q).comp J.toContinuousLinearMap) u := by
    simpa only [Function.comp_def, complexifyLinear_apply] using
      (complexifyLinear q).hasFDerivAt.comp u realDerivative
  have sameMap := complexAsReal.fderiv.symm.trans (realAsComplex.congr_of_eventuallyEq agrees).fderiv
  have sameReal (x : Space q) : D (complexifyLinear q x) = complexifyLinear q (J x) :=
    congrArg (fun L : Space q →L[ℝ] ComplexSpace q => L x) sameMap
  change D = (limitingComplexJacobian J).toContinuousLinearMap
  apply ContinuousLinearMap.ext
  intro x
  conv_lhs => rw [splitRealImag x]
  conv_rhs => rw [splitRealImag x]
  simp only [map_add, map_smul, sameReal, ContinuousLinearEquiv.coe_coe, limitingComplexJacobian_real]

/-- One ordinary complex neighborhood pays the prescribed Jacobian error
for both terminal equations before any controlled family or trial point is
chosen. Source: `04-calculus.tex:889–906`. -/
theorem terminalUnknownJacobian_near (P : OrdinaryImplicitProblem Tag F n q b u) {ε : ℝ} (positive : 0 < ε) :
    let insert : ComplexSpace q →L[ℂ] ComplexSpace (n + q) :=
      (appendL ℂ ℂ n q).comp (ContinuousLinearMap.inr ℂ _ _)
    ∃ r : ℝ, 0 < r ∧ ∀ sign z, z ∈ ball (complexify (Fin.append b u)) r →
      ‖(fderiv ℂ (ordinaryTerminalEquation P sign) z).comp insert -
        (limitingComplexJacobian (squareRealLinearization P)).toContinuousLinearMap‖ ≤ ε := by
  let base := complexify (Fin.append b u)
  let insert : ComplexSpace q →L[ℂ] ComplexSpace (n + q) :=
    (appendL ℂ ℂ n q).comp (ContinuousLinearMap.inr ℂ _ _)
  let J := (limitingComplexJacobian (squareRealLinearization P)).toContinuousLinearMap
  have near (sign : Bool) : ∀ᶠ z in 𝓝 base,
      ‖(fderiv ℂ (ordinaryTerminalEquation P sign) z).comp insert - J‖ ≤ ε := by
    have smooth : ContDiffAt ℂ 1 (ordinaryTerminalEquation P sign) base :=
      (ordinaryTerminalEquation_analytic P sign).contDiffAt
    have continuous : ContinuousAt (fun z => (fderiv ℂ (ordinaryTerminalEquation P sign) z).comp insert) base :=
      (smooth.continuousAt_fderiv (by simp)).clm_comp continuousAt_const
    have close := continuous.eventually (ball_mem_nhds _ positive)
    filter_upwards [close] with z hz
    have eq : (fderiv ℂ (ordinaryTerminalEquation P sign) base).comp insert = J :=
      terminalUnknownJacobian_at_base P sign
    exact (by simpa only [mem_ball, dist_eq_norm, eq] using hz :
      ‖(fderiv ℂ (ordinaryTerminalEquation P sign) z).comp insert - J‖ < ε).le
  obtain ⟨r, hr, room⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr near)
  exact ⟨r, hr, fun sign z hz => room hz sign⟩

#print axioms terminalUnknownJacobian_at_base
#print axioms terminalUnknownJacobian_near

end Hilbert16.CleanRoom
