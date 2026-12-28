import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.MonomialEstimates
/-! # The uniform error payment in half of an earlier side interval -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- A logarithm threshold fixed by the upper bounds on the room constant
and buffer order makes the final band's derivative pay an error of two
over half the earlier side width.
Source: 02-flags.tex:581–630,659–697; 03-separation.tex:91–112,142–147. -/
theorem finalSideSlope_pays_halfWidth (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    (u : ℝ) (past : (G.room sign j).start < u) {C : ℝ} {N : ℕ}
    (constant : G.constant ≤ C) (buffer : G.bufferPower ≤ N)
    (offset : 32 * Real.exp 1 * C ≤ P.referenceLog j u)
    (large : let M : ℝ := ((N + 1 : ℕ) : ℝ); M + M * (M + 1) * M ≤ P.referenceLog j u) :
    2 ≤ (Real.exp (P.referenceLog j u - 1) * P.rate j u / 8) * ((G.room sign j).sideWidth u / 2) := by
  let x := P.referenceLog j u
  let r := P.rate j u
  let c := G.constant
  let q := (1 + x) ^ G.bufferPower
  have posC : 0 < c := G.constant_positive
  have posR : 0 < r := G.rates_positive sign j u past
  have logOne : 1 ≤ 1 + x := by linarith [G.reference_positive sign j j u past]
  have posQ : 0 < q := pow_pos (zero_lt_one.trans_le logOne) _
  have dominated : 32 * c * q ≤ Real.exp (x - 1) := by
    rw [Real.exp_sub]
    apply (le_div_iff₀ (Real.exp_pos 1)).mpr
    calc
      _ = (32 * Real.exp 1 * c) * q := by ring
      _ ≤ (1 + x) * q := by
        apply mul_le_mul_of_nonneg_right _ posQ.le
        have payment := mul_le_mul_of_nonneg_left constant (show 0 ≤ 32 * Real.exp 1 by positivity)
        linarith only [payment, offset]
      _ ≤ (1 + x) * (1 + x) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ logOne buffer) (zero_le_one.trans logOne)
      _ = (1 + x) ^ (N + 1) := (pow_succ' _ _).symm
      _ ≤ Real.exp x := one_add_pow_le_exp_of_ge (N + 1) (by linarith)
        (by simpa only [mul_assoc, mul_comm, mul_left_comm] using large)
  have width : 1 / (c * r * q) ≤ (G.room sign j).sideWidth u := G.side_width_lower sign j u past
  calc
    2 ≤ Real.exp (x - 1) / (16 * c * q) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith only [dominated])
    _ = (Real.exp (x - 1) * r / 8) * ((1 / (c * r * q)) / 2) := by
      field_simp [posC.ne', posR.ne', posQ.ne']
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right width (by norm_num)) (by positivity)

#print axioms finalSideSlope_pays_halfWidth

end Hilbert16.CleanRoom.JointGrowth
