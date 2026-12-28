import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphPreparedSeamWidth
import Hilbert16.RequestRooms.AngularRooms
/-! # Uniform size bounds for prepared seam widths -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The derivative of the prepared width is controlled by the original
relative rate error. The lower rate bound cancels the geometry constant
from this estimate. Source: `02-flags.tex:355–360,581–597`;
`03-separation.tex:270–294`. -/
theorem preparedSeamWidth_deriv_le (G : AngularGeometry P) (sign : Bool) (j : Fin m) {u : ℝ}
    (past : (G.room sign j).start < u) :
    |deriv (fun v => G.epsilon j / (G.constant * (P.rate j v) ^ 2)) u| ≤
      2 * G.epsilon j * G.error.value u := by
  have realRate := G.rates_positive sign j u past
  have cpos := G.constant_positive
  have epos := G.epsilon_positive j
  have rate : ContDiff ℝ (⊤ : ℕ∞) (P.rate j) := by
    exact contDiff_infty_iff_deriv.mp (P.referenceLog_smooth j) |>.2
  have atRate : HasDerivAt (P.rate j) (deriv (P.rate j) u) u :=
    (rate.differentiable (by simp) u).hasDerivAt
  have denom : 0 < G.constant * (P.rate j u) ^ 2 := mul_pos cpos (pow_pos realRate 2)
  have rule := ((hasDerivAt_const u (G.epsilon j)).div ((atRate.pow 2).const_mul G.constant) denom.ne').deriv
  change deriv (fun v => G.epsilon j / (G.constant * (P.rate j v) ^ 2)) u =
    (0 * (G.constant * (P.rate j u) ^ 2) -
        G.epsilon j * (G.constant * (2 * (P.rate j u) ^ (2 - 1) * deriv (P.rate j) u))) /
        (G.constant * (P.rate j u) ^ 2) ^ 2 at rule
  rw [rule]
  have derivative : (0 * (G.constant * (P.rate j u) ^ 2) -
        G.epsilon j * (G.constant * (2 * (P.rate j u) ^ (2 - 1) * deriv (P.rate j) u))) /
        (G.constant * (P.rate j u) ^ 2) ^ 2 =
      -(2 * G.epsilon j * deriv (P.rate j) u) / (G.constant * (P.rate j u) ^ 3) := by
    field_simp [cpos.ne', realRate.ne'] <;> ring
  rw [derivative, abs_div, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * G.epsilon j),
    abs_of_pos (mul_pos cpos (pow_pos realRate 3))]
  have rateFloor : 1 ≤ G.constant * P.rate j u := by
    have logFloor := (G.reference_positive sign j j u past).le
    have lower := (G.real_rate_bounds sign j j u past).1
    rw [div_le_iff₀ cpos, mul_comm (P.rate j u)] at lower
    exact logFloor.trans lower
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (G.second_rate_small sign j j u past) (by positivity)) (by positivity)).trans ?_
  rw [div_le_iff₀ (mul_pos cpos (pow_pos realRate 3))]
  calc
    _ = (2 * G.epsilon j * G.error.value u * (P.rate j u) ^ 2) * 1 := by ring
    _ ≤ (2 * G.epsilon j * G.error.value u * (P.rate j u) ^ 2) * (G.constant * P.rate j u) :=
      mul_le_mul_of_nonneg_left rateFloor (mul_nonneg (mul_nonneg (by positivity) (G.error.nonnegative u)) (sq_nonneg _))
    _ = _ := by ring

variable {n : ℕ} {b : Space n} {W : PacketRequest m n k b} {ι : Type}

/-- At shared angular parameters the reciprocal prepared width has a common
bound in the reference logarithm of its owning band. The constants
depend on the controlled family and the selected angle only.
Source: `02-flags.tex:355–360,581–597`; `03-separation.tex:270–294`. -/
theorem preparedSeamWidth_family_reciprocal (A : ControlledPacketTests F b W ι) (p : AngularParameters m)
    (rooms : ∀ i, (A.test i).InAngularRoomsAt p) (j : Fin m) (positive : 0 < p.epsilon j) :
    ∀ i sign u, ((A.test i).geometry.room sign j).start < u →
      1 / (((A.test i).geometry.epsilon j) / ((A.test i).geometry.constant * ((A.test i).path.rate j u) ^ 2)) ≤
        (A.commonBound ^ 3 / p.epsilon j) * ((A.test i).path.referenceLog j u) ^ 2 *
          ((1 + Real.log ((A.test i).path.referenceLog j u)) ^ A.polylogBound) ^ 2 := by
  intro i sign u past
  let T := A.test i
  have logOne : 1 < T.path.referenceLog j u := T.geometry.reference_positive sign j j u past
  have logPos := (zero_lt_one.trans logOne).le
  have level : 1 ≤ 1 + Real.log (T.path.referenceLog j u) := by
    linarith [Real.log_nonneg logOne.le]
  have poly := pow_le_pow_right₀ level (A.polylog_bound i)
  have rate : 0 ≤ T.path.rate j u := (T.geometry.rates_positive sign j u past).le
  have cpos := T.geometry.constant_positive.le
  have upper := (T.geometry.real_rate_bounds sign j j u past).2
  have polyNonneg : 0 ≤ (1 + Real.log (T.path.referenceLog j u)) ^ A.polylogBound :=
    pow_nonneg (zero_le_one.trans level) _
  have grows := upper.trans ((mul_le_mul_of_nonneg_left poly (mul_nonneg cpos logPos)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (A.geometry_bound i) logPos) polyNonneg))
  have squares := pow_le_pow_left₀ rate grows 2
  rw [one_div_div, (rooms i).1 j, div_le_iff₀ positive]
  calc
    _ ≤ A.commonBound * (T.path.rate j u) ^ 2 := mul_le_mul_of_nonneg_right (A.geometry_bound i) (sq_nonneg _)
    _ ≤ A.commonBound * (A.commonBound * T.path.referenceLog j u *
        (1 + Real.log (T.path.referenceLog j u)) ^ A.polylogBound) ^ 2 :=
      mul_le_mul_of_nonneg_left squares A.commonBound_positive.le
    _ = _ := by field_simp; ring

#print axioms preparedSeamWidth_deriv_le
#print axioms preparedSeamWidth_family_reciprocal

end Hilbert16.CleanRoom
