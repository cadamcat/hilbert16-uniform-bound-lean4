import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.OuterPhase
/-! # Enlarging the common error of the served trial geometry

Before a good contour moves, its later scale estimate reserves the fixed
factor from moving outward on the same determination. Enlarging the
vanishing modulus makes this reserve available throughout the old rooms.
Source: `02-flags.tex:581–619,636–697`; `04-calculus.tex:101–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The angular inequalities remain valid with a larger vanishing modulus.
The real rooms and all their contours and determinations stay fixed. -/
def AngularGeometry.withLargerError (G : AngularGeometry P) (error : VanishingModulus)
    (bound : ∀ u, G.error.value u ≤ error.value u) : AngularGeometry P := by
  have rate {sign j i z} (hz : z ∈ (G.room sign j).domain) : 0 < P.rate i z.re :=
    G.rates_positive sign i z.re (by rw [G.common_start, ← G.common_start sign j]; exact hz.1)
  refine { G with
    error := error
    second_rate_small := fun sign j i u start => (G.second_rate_small sign j i u start).trans
      (mul_le_mul_of_nonneg_right (bound u) (sq_nonneg _))
    angular_real := fun sign j i z hj hz => (G.angular_real sign j i z hj hz).trans (bound z.re)
    angular_imaginary := fun sign j i z hj hz => (G.angular_imaginary sign j i z hj hz).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (bound z.re) (abs_nonneg _)) (rate hz).le)
    angular_gap := fun sign j i l z hj hil hz => (G.angular_gap sign j i l z hj hil hz).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (bound z.re) (abs_nonneg _))
        (sub_nonneg.mpr (G.real_rate_order sign j i l z.re hz.1 hil).le))
    angular_speed := fun sign j i z hj hz => (G.angular_speed sign j i z hj hz).trans
      (mul_le_mul_of_nonneg_right (bound z.re) (rate hz).le)
    vertical_real_speed := fun sign j i z hj hz => (G.vertical_real_speed sign j i z hj hz).trans
      (mul_le_mul_of_nonneg_right (bound z.re) (rate hz).le)
    side_approximation := fun sign j z hz => (G.side_approximation sign j z hz).trans (bound z.re)
    later_ratio := fun sign j i l z hj hil hz => (G.later_ratio sign j i l z hj hil hz).trans
      (mul_le_mul_of_nonneg_right (bound z.re) (scale_re_pos_on_band G hj.le hz.1).le)
    later_join_cost := fun sign j i z hj hz => (G.later_join_cost sign j i z hj hz).trans
      (mul_le_mul_of_nonneg_right (bound z.re) (div_nonneg (Real.exp_pos _).le (rate hz.1).le))
    exceptional_speed_bound := fun sign j hj z hz => (G.exceptional_speed_bound sign j hj z hz).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (bound z.re) (scale_re_pos_on_band G le_rfl hz).le)) }

#print axioms AngularGeometry.withLargerError

end Hilbert16.CleanRoom
