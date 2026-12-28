import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Tactic.Abel
/-! # Record derivatives at fixed lower physical output -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter
open scoped Topology

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem derivative_at_fixed_last {f : E × ℝ → G} {q : E} {u : ℝ}
    (smooth : DifferentiableAt ℝ f (q, u)) (v : E) :
    fderiv ℝ (fun z => f (z, u)) q v = fderiv ℝ f (q, u) (v, 0) := by
  have d := smooth.hasFDerivAt.comp q (hasFDerivAt_prodMk_left (𝕜 := ℝ) q u)
  exact congrArg (fun D : E →L[ℝ] G => D v) d.fderiv

/-- Along a local inverse of the lower physical output, the record
variation includes the dependence of the completed lower variables.
Only the lower Jacobian is inverted. Source: `05-elimination.tex:334–345`. -/
theorem deriv_records_at_fixed_lower {Y : E × ℝ → E} {records : E × ℝ → G}
    {q : ℝ → E} {u : ℝ} (lower : DifferentiableAt ℝ Y (q u, u))
    (output : DifferentiableAt ℝ records (q u, u)) (curve : DifferentiableAt ℝ q u)
    (fixed : (fun t => Y (q t, t)) =ᶠ[𝓝 u] fun _ => Y (q u, u))
    (inverse : (fderiv ℝ (fun z => Y (z, u)) (q u)).IsInvertible) :
    let J := fderiv ℝ (fun z => Y (z, u)) (q u)
    let Yu := fderiv ℝ Y (q u, u) (0, 1)
    deriv (fun t => records (q t, t)) u = fderiv ℝ records (q u, u) (0, 1) -
      fderiv ℝ (fun z => records (z, u)) (q u) (J.inverse Yu) := by
  dsimp only
  let J := fderiv ℝ (fun z => Y (z, u)) (q u)
  let Yu := fderiv ℝ Y (q u, u) (0, 1)
  have curveDerivative := curve.hasDerivAt.prodMk (hasDerivAt_id' u)
  have lowerAlong := lower.hasFDerivAt.comp_hasDerivAt_of_eq u curveDerivative rfl
  have fixedDerivative : fderiv ℝ Y (q u, u) (deriv q u, 1) = 0 := by
    rw [← lowerAlong.deriv]
    exact fixed.deriv_eq.trans (deriv_const _ _)
  have splitLower : (deriv q u, (1 : ℝ)) = (deriv q u, 0) + (0, 1) := by simp
  rw [splitLower, map_add, ← derivative_at_fixed_last lower] at fixedDerivative
  have eliminate : deriv q u = -(J.inverse Yu) := by
    have solved : J (deriv q u) = -Yu := by
      change J (deriv q u) + Yu = 0 at fixedDerivative
      calc
        J (deriv q u) = (J (deriv q u) + Yu) - Yu := (add_sub_cancel_right _ _).symm
        _ = -Yu := by rw [fixedDerivative, zero_sub]
    have useInverse := (inverse.inverse_apply_eq.mpr solved.symm).symm
    simpa only [map_neg] using useInverse
  have recordAlong := output.hasFDerivAt.comp_hasDerivAt_of_eq u curveDerivative rfl
  have recordDerivative : deriv (fun t => records (q t, t)) u =
      fderiv ℝ records (q u, u) (deriv q u, 1) := recordAlong.deriv
  rw [recordDerivative]
  have splitRecord : (deriv q u, (1 : ℝ)) = ((0, 1) : E × ℝ) - (J.inverse Yu, 0) := by
    apply Prod.ext
    · simpa using eliminate
    · simp
  rw [splitRecord, map_sub, ← derivative_at_fixed_last output]

/-- A perturbation of the lower inverse costs one factor of each
inverse Jacobian norm. Source: `05-elimination.tex:341–345`. -/
theorem lower_inverse_difference_bound {Y Z : E →L[ℝ] E}
    (hy : Y.IsInvertible) (hz : Z.IsInvertible) :
    ‖Y.inverse - Z.inverse‖ ≤ ‖Z.inverse‖ * ‖Z - Y‖ * ‖Y.inverse‖ := by
  have identity : Y.inverse - Z.inverse = (Z.inverse ∘L (Z - Y)) ∘L Y.inverse := by
    ext v
    simp [ContinuousLinearMap.comp_apply, hy.self_apply_inverse,
      hz.inverse_apply_self]
  rw [identity]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))

/-- Compare the fixed-lower record derivatives on the completed and center
charts. Each error uses bounds for the lower inverse and the displayed
derivative blocks. Source: `05-elimination.tex:334–348`. -/
theorem fixed_lower_record_perturbation
    {Yq Zq : E →L[ℝ] E} {Rq Sq : E →L[ℝ] G} {Yu Zu : E} {Ru Su : G}
    (lower : Yq.IsInvertible) (center : Zq.IsInvertible) :
    ‖(Ru - Rq (Yq.inverse Yu)) - (Su - Sq (Zq.inverse Zu))‖ ≤
      ‖Ru - Su‖ + (‖Rq - Sq‖ * (‖Yq.inverse‖ * ‖Yu‖) +
        ‖Sq‖ * ((‖Zq.inverse‖ * ‖Zq - Yq‖ * ‖Yq.inverse‖) * ‖Yu‖) +
        ‖Sq‖ * (‖Zq.inverse‖ * ‖Yu - Zu‖)) := by
  let jetError := (Rq - Sq) (Yq.inverse Yu)
  let inverseError := Sq ((Yq.inverse - Zq.inverse) Yu)
  let columnError := Sq (Zq.inverse (Yu - Zu))
  have split : (Ru - Rq (Yq.inverse Yu)) - (Su - Sq (Zq.inverse Zu)) =
      (Ru - Su) - (jetError + inverseError + columnError) := by
    simp only [jetError, inverseError, columnError, sub_apply, map_sub]
    abel
  have jetBound : ‖jetError‖ ≤ ‖Rq - Sq‖ * (‖Yq.inverse‖ * ‖Yu‖) :=
    ((Rq - Sq).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (Yq.inverse.le_opNorm _) (norm_nonneg _))
  have inverseBound : ‖inverseError‖ ≤
      ‖Sq‖ * ((‖Zq.inverse‖ * ‖Zq - Yq‖ * ‖Yq.inverse‖) * ‖Yu‖) :=
    (Sq.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((Yq.inverse - Zq.inverse).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (lower_inverse_difference_bound lower center) (norm_nonneg _)))
      (norm_nonneg _))
  have columnBound : ‖columnError‖ ≤ ‖Sq‖ * (‖Zq.inverse‖ * ‖Yu - Zu‖) :=
    (Sq.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (Zq.inverse.le_opNorm _) (norm_nonneg _))
  rw [split]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add jetBound inverseBound)) columnBound)))

/-- Independence of the center from the thickness parameter leaves
only the differentiated replay errors in the transverse columns. The
lower inverse and record derivative consume their preassigned powers.
Source: `05-elimination.tex:338–348,912–929`. -/
theorem thickness_record_feedback_bound
    {Yq : E →L[ℝ] E} {Rq : E →L[ℝ] G} {Yu : E} {Ru : G}
    {r inverseConstant recordConstant fieldError recordError : ℝ}
    {inversePower recordPower accuracy : ℕ} (positive : 0 < r)
    (inverseBound : ‖Yq.inverse‖ ≤ inverseConstant * (r ^ inversePower)⁻¹)
    (recordBound : ‖Rq‖ ≤ recordConstant * (r ^ recordPower)⁻¹)
    (physicalJet : ‖Yu‖ ≤ fieldError * r ^ (inversePower + recordPower + accuracy))
    (recordJet : ‖Ru‖ ≤ recordError * r ^ accuracy) :
    ‖Ru - Rq (Yq.inverse Yu)‖ ≤
      (recordError + recordConstant * inverseConstant * fieldError) * r ^ accuracy := by
  have lowerBound := (Yq.inverse.le_opNorm Yu).trans
    (mul_le_mul inverseBound physicalJet (norm_nonneg _)
      ((norm_nonneg Yq.inverse).trans inverseBound))
  have productBound := (Rq.le_opNorm (Yq.inverse Yu)).trans
    (mul_le_mul recordBound lowerBound (norm_nonneg _) ((norm_nonneg Rq).trans recordBound))
  calc
    ‖Ru - Rq (Yq.inverse Yu)‖ ≤ ‖Ru‖ + ‖Rq (Yq.inverse Yu)‖ := norm_sub_le _ _
    _ ≤ recordError * r ^ accuracy + (recordConstant * (r ^ recordPower)⁻¹) *
        ((inverseConstant * (r ^ inversePower)⁻¹) *
          (fieldError * r ^ (inversePower + recordPower + accuracy))) :=
      add_le_add recordJet productBound
    _ = (recordError + recordConstant * inverseConstant * fieldError) * r ^ accuracy := by
      rw [pow_add, pow_add]
      field_simp [pow_ne_zero _ positive.ne']

#print axioms deriv_records_at_fixed_lower
#print axioms lower_inverse_difference_bound
#print axioms fixed_lower_record_perturbation
#print axioms thickness_record_feedback_bound

end Hilbert16.CleanRoom
