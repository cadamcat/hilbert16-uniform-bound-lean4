import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.MixedCoordinates
/-!
# The undamped mixed admitted domain

The independent mixed domain is the exact `MixedCertificate.admitted`
condition for `damped = false`, with the slope occurrence `W / L` cleared:
on `{L > 0}` every rate inequality is equivalent to a globally continuous
linear inequality in `(L, W)`. Hence the domain is open.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

section LinearRates

/-- Clearing the slope occurrence: the linear form is `L` times the rate. -/
theorem mixed_linear_rate_eq (R : MixedRateList) (L W : ℝ) (hL : L ≠ 0)
    (j : Fin R.count) :
    (R.intercept j : ℝ) * L + (R.slope j : ℝ) * W
      = L * R.rate (W / L) j := by
  simp only [MixedRateList.rate]
  field_simp

/-- Rate positivity is the linear inequality, for `L > 0`. -/
theorem mixed_rate_pos_iff (R : MixedRateList) (L W : ℝ) (hL : 0 < L)
    (j : Fin R.count) :
    0 < R.rate (W / L) j ↔
      0 < (R.intercept j : ℝ) * L + (R.slope j : ℝ) * W := by
  rw [mixed_linear_rate_eq _ _ _ (ne_of_gt hL)]
  constructor
  · intro h
    exact mul_pos hL h
  · intro h
    rcases mul_pos_iff.mp h with ⟨_, hr⟩ | ⟨hLneg, _⟩
    · exact hr
    · linarith

/-- A rate lower bound is the linear inequality, for `L > 0`. -/
theorem mixed_rate_lower_iff (R : MixedRateList) (L W thr : ℝ) (hL : 0 < L)
    (j : Fin R.count) :
    thr < R.rate (W / L) j ↔
      thr * L < (R.intercept j : ℝ) * L + (R.slope j : ℝ) * W := by
  rw [mixed_linear_rate_eq _ _ _ (ne_of_gt hL), mul_comm thr L]
  exact (mul_lt_mul_iff_right₀ hL).symm

end LinearRates

/-- Each linear rate form is continuous. -/
theorem mixedLinearRate_cont (S : MixedSpec) (R : MixedRateList) (j : Fin R.count) :
    Continuous fun x : Space (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) =>
      (R.intercept j : ℝ) * mixedLength S.left.count S.right.count S.ordinaryDimension x +
        (R.slope j : ℝ) * mixedSlope S.left.count S.right.count S.ordinaryDimension x :=
  (continuous_const.mul (mixedLength_cont _ _ _)).add
    (continuous_const.mul (mixedSlope_cont _ _ _))

section UndampedDomain

variable (S : MixedSpec) (amp inRad pSlack maxSlope : ℝ)

/-- The undamped admitted set, with cleared slope occurrences. The intersection
is explicitly right-nested so openness proofs peel one condition at a time. -/
def undampedMixedDomain :
    Set (Space (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))) :=
  ({x | 0 < mixedLength S.left.count S.right.count S.ordinaryDimension x} ∩
  ({x | 0 < mixedSlope S.left.count S.right.count S.ordinaryDimension x} ∩
  ({x | mixedSlope S.left.count S.right.count S.ordinaryDimension x <
    maxSlope * mixedLength S.left.count S.right.count S.ordinaryDimension x} ∩
  ((⋂ j, {x | 0 < (S.left.intercept j : ℝ) *
    mixedLength S.left.count S.right.count S.ordinaryDimension x +
    (S.left.slope j : ℝ) * mixedSlope S.left.count S.right.count S.ordinaryDimension x}) ∩
  ((⋂ j, {x | 0 < (S.right.intercept j : ℝ) *
    mixedLength S.left.count S.right.count S.ordinaryDimension x +
    (S.right.slope j : ℝ) * mixedSlope S.left.count S.right.count S.ordinaryDimension x}) ∩
  ((⋂ j ∈ S.left.fast, {x | (S.fastLower / 2) *
    mixedLength S.left.count S.right.count S.ordinaryDimension x <
    (S.left.intercept j : ℝ) *
      mixedLength S.left.count S.right.count S.ordinaryDimension x +
    (S.left.slope j : ℝ) * mixedSlope S.left.count S.right.count S.ordinaryDimension x}) ∩
  ((⋂ j ∈ S.right.fast, {x | (S.fastLower / 2) *
    mixedLength S.left.count S.right.count S.ordinaryDimension x <
    (S.right.intercept j : ℝ) *
      mixedLength S.left.count S.right.count S.ordinaryDimension x +
    (S.right.slope j : ℝ) * mixedSlope S.left.count S.right.count S.ordinaryDimension x}) ∩
  ({x | ‖mixedLeft S.left.count S.right.count S.ordinaryDimension x‖ < amp} ∩
  ({x | ‖mixedRight S.left.count S.right.count S.ordinaryDimension x‖ < amp} ∩
  ({x | |mixedInput S.left.count S.right.count S.ordinaryDimension x - S.stateCenter| < inRad} ∩
  {x | ‖mixedParam S.left.count S.right.count S.ordinaryDimension x - S.parameterCenter‖ < pSlack}))))))))))

/-- The admitted set is open: every condition is a strict inequality of
globally continuous functions. -/
theorem undampedMixedDomain_open :
    IsOpen (undampedMixedDomain S amp inRad pSlack maxSlope) := by
  unfold undampedMixedDomain
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt continuous_const (mixedLength_cont _ _ _)
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt continuous_const (mixedSlope_cont _ _ _)
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt (mixedSlope_cont _ _ _)
      (continuous_const.mul (mixedLength_cont _ _ _))
  refine IsOpen.inter ?_ ?_
  · exact isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const (mixedLinearRate_cont S S.left j)
  refine IsOpen.inter ?_ ?_
  · exact isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const (mixedLinearRate_cont S S.right j)
  refine IsOpen.inter ?_ ?_
  · exact isOpen_biInter_finset fun j _ =>
      isOpen_lt (continuous_const.mul (mixedLength_cont _ _ _))
        (mixedLinearRate_cont S S.left j)
  refine IsOpen.inter ?_ ?_
  · exact isOpen_biInter_finset fun j _ =>
      isOpen_lt (continuous_const.mul (mixedLength_cont _ _ _))
        (mixedLinearRate_cont S S.right j)
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt (mixedLeft_cont _ _ _).norm continuous_const
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt (mixedRight_cont _ _ _).norm continuous_const
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt
        ((mixedInput_cont _ _ _).sub continuous_const).abs continuous_const
  · exact isOpen_lt
        (((mixedParam_cont _ _ _).sub continuous_const).norm) continuous_const

end UndampedDomain

#print axioms mixed_linear_rate_eq
#print axioms mixed_rate_pos_iff
#print axioms mixed_rate_lower_iff
#print axioms undampedMixedDomain_open

end Hilbert16.TerminalAnnuli
