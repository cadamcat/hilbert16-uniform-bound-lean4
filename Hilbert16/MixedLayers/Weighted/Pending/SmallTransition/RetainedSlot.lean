import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.SmallResidueDefs
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
/-!
# One retained term of the presentation in residue form
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {S : MixedSpec}

/- Proof sketch. Put `h := W / L`, `s := mixedSmallInverseShift S ν`, `σ := mixedSmallSlopeShift S ν`,
`ω := ((smallOmega S : ℝ) : ℂ) = 1 / q` (`smallOmega`, `q := mixedRateDenominator S`), `B := mixedSmallSlopeIndex S ν m
= ((m : ℤ) - σ)/q`. Rewrite with `hret`; `(L/W)^s * (W/L)^s = 1` (`← mul_pow`, `div_mul_div_cancel₀`/`field_simp`
with `hL hW`). The exponentials: `exp (-ω W)^m = exp (-(m ω W))` (`← Complex.exp_nat_mul`), and
`exp (a) * exp (b) = exp (a + b)` (`← Complex.exp_add`); then `congr 1` and the exponent identity
`-ν L + σ ω W - m ω W = -(ν + B (W/L)) L`, i.e. `B (W/L) L = (m - σ) ω W` (`field_simp`, `push_cast` of
`mixedSmallSlopeIndex`, `smallOmega`; `Int.cast_sub`, `Int.cast_natCast`). Finally reassociate (`ring`). -/
/-- A retained term of the presentation, `e^{-νL + σωW} (L/W)^s · regularized · D^m` with `D = e^{-ωW}`, is the
residue-form term `e^{-(ν + B_m h) L} · retainedCoefficient` at `h = W/L`, `B_m = (m - σ)/q`. -/
theorem slot_retained_eq_residue (ν : ℝ) (T : OrderedMixedTree S) (m l : ℕ) (L W : ℂ) (hL : L ≠ 0) (hW : W ≠ 0)
    (hret : mixedSmallRegularized S ν T (mixedSmallSlopeIndex S ν m) l (W / L) =
      (W / L) ^ mixedSmallInverseShift S ν *
        mixedSmallRetainedCoefficient T.cost 0 ν (mixedSmallSlopeIndex S ν m) l (W / L)) :
    Complex.exp (-(ν : ℂ) * L + ((mixedSmallSlopeShift S ν : ℂ) * ((smallOmega S : ℝ) : ℂ)) * W) *
        ((L / W) ^ mixedSmallInverseShift S ν *
          (mixedSmallRegularized S ν T (mixedSmallSlopeIndex S ν m) l (W / L) *
            Complex.exp (-((smallOmega S : ℝ) : ℂ) * W) ^ m)) =
      Complex.exp (-((ν : ℂ) + ((mixedSmallSlopeIndex S ν m : ℚ) : ℂ) * (W / L)) * L) *
        mixedSmallRetainedCoefficient T.cost 0 ν (mixedSmallSlopeIndex S ν m) l (W / L) := by
  have hWL : W / L * L = W := by field_simp
  have hLW : L / W * (W / L) = 1 := by field_simp
  have hpow : (L / W) ^ mixedSmallInverseShift S ν * (W / L) ^ mixedSmallInverseShift S ν = 1 := by
    rw [← mul_pow, hLW, one_pow]
  have hB : ((mixedSmallSlopeIndex S ν m : ℚ) : ℂ) =
      ((m : ℂ) - (mixedSmallSlopeShift S ν : ℂ)) / (mixedRateDenominator S : ℂ) := by
    unfold mixedSmallSlopeIndex
    push_cast
    ring
  have hω : ((smallOmega S : ℝ) : ℂ) = 1 / (mixedRateDenominator S : ℂ) := by
    unfold smallOmega
    push_cast
    ring
  have hexp : Complex.exp (-(ν : ℂ) * L + ((mixedSmallSlopeShift S ν : ℂ) * ((smallOmega S : ℝ) : ℂ)) * W) *
      Complex.exp (-((smallOmega S : ℝ) : ℂ) * W) ^ m =
      Complex.exp (-((ν : ℂ) + ((mixedSmallSlopeIndex S ν m : ℚ) : ℂ) * (W / L)) * L) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    rw [hB, hω]
    linear_combination (((m : ℂ) - (mixedSmallSlopeShift S ν : ℂ)) / (mixedRateDenominator S : ℂ)) * hWL
  rw [hret]
  calc _ = (Complex.exp (-(ν : ℂ) * L + ((mixedSmallSlopeShift S ν : ℂ) * ((smallOmega S : ℝ) : ℂ)) * W) *
        Complex.exp (-((smallOmega S : ℝ) : ℂ) * W) ^ m) *
          mixedSmallRetainedCoefficient T.cost 0 ν (mixedSmallSlopeIndex S ν m) l (W / L) *
          ((L / W) ^ mixedSmallInverseShift S ν * (W / L) ^ mixedSmallInverseShift S ν) := by ring
    _ = _ := by rw [hpow, mul_one, hexp]

end Hilbert16.MixedLayers
