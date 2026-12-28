import Hilbert16.PowerAnnuli.Engines
/-!
# Renormalizing a profile of an annulus

A profile `χ T^a u^β` at a point is its value at the left end times
`exp(a log(T/T_L) + β log(u/u_L))`.
Source: 10-terminal.tex:76-95.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

/- Proof sketch. `Real.rpow_def_of_pos` for `T, TL, U, UL > 0`
(`x ^ y = exp (log x * y)`), then `← Real.exp_add`, and both sides are
`χ * exp (a log T + β log U)`; `ring_nf` inside `congr`. -/
theorem prof_shift (χ TL UL T U a β : ℝ) (hTL : 0 < TL) (hUL : 0 < UL) (hT : 0 < T)
    (hU : 0 < U) :
    χ * Real.rpow TL a * Real.rpow UL β *
        Real.exp (a * (Real.log T - Real.log TL) + β * (Real.log U - Real.log UL)) =
      χ * Real.rpow T a * Real.rpow U β := by
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_def_of_pos hTL, Real.rpow_def_of_pos hUL,
    Real.rpow_def_of_pos hT, Real.rpow_def_of_pos hU]
  simp only [mul_assoc, ← Real.exp_add]
  congr 1
  ring_nf

end Hilbert16.PowerAnnuli
