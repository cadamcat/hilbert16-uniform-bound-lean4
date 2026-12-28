import Hilbert16.PowerAnnuli.Engines
/-!
# Renormalizing the coefficient of an annulus with time power one

The coefficient `A T u^(m-1)` at a point is the left coefficient times
`exp(log(T/T_L) + (m-1) log(u/u_L))`.
Source: 10-terminal.tex:76-95.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

/- Proof sketch. `Real.exp_add`, `Real.exp_log` on `T/T_L`-type quotients via
`Real.log_div`... simplest: rewrite `Real.exp ((m - 1) * (log U - log UL))` as
`(U / UL) ^ ((m - 1 : ℤ))` using `Real.exp_mul`-free route: `Real.rpow_def_of_pos`
(`x ^ y = exp (log x * y)`) for `U / UL > 0` and `Real.rpow_intCast`; then
`div_zpow`, `field_simp`, `ring`. -/
theorem coef_shift (Amp TL UL T U : ℝ) (m : ℤ) (hTL : 0 < TL) (hUL : 0 < UL) (hT : 0 < T)
    (hU : 0 < U) :
    Amp * TL * UL ^ (m - 1) *
        Real.exp ((Real.log T - Real.log TL) + ((m : ℝ) - 1) * (Real.log U - Real.log UL)) =
      Amp * T * U ^ (m - 1) := by
  have hULT : 0 < U / UL := div_pos hU hUL
  have hmcast : ((m : ℝ) - 1) = ((m - 1 : ℤ) : ℝ) := by
    simp
  have hTpart : Real.exp (Real.log T - Real.log TL) = T / TL := by
    rw [Real.exp_sub, Real.exp_log hT, Real.exp_log hTL]
  have hUpart :
      Real.exp (((m : ℝ) - 1) * (Real.log U - Real.log UL)) = (U / UL) ^ (m - 1) := by
    calc
      Real.exp (((m : ℝ) - 1) * (Real.log U - Real.log UL)) =
          Real.exp (Real.log (U / UL) * ((m - 1 : ℤ) : ℝ)) := by
            congr 1
            rw [← Real.log_div hU.ne' hUL.ne', hmcast]
            ring
      _ = Real.rpow (U / UL) ((m - 1 : ℤ) : ℝ) :=
        (Real.rpow_def_of_pos hULT _).symm
      _ = (U / UL) ^ (m - 1) := Real.rpow_intCast _ _
  rw [Real.exp_add, hTpart, hUpart, div_zpow]
  field_simp [hTL.ne', zpow_ne_zero (m - 1) hUL.ne']

end Hilbert16.PowerAnnuli
