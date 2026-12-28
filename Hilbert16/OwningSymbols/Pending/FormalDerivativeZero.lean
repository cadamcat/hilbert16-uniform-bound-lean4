import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Formal derivatives of zero trees

Source: 04-calculus.tex:356–402.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `A = 0` makes `slotDerivativeArray slot (A sign)` and every
`exponentWeightArray q (A sign)` zero (coefficientwise: `coefficientSlotDerivative_zero`,
`mul_zero`), so the right side is `0`; conclude with `Retest.toHahnSeries_injective`
and `Retest.toHahnSeries_zero`, sign by sign. -/
/-- The formal derivative of the zero tree is zero. Source: 04-calculus.tex:356–402. -/
theorem formalDerivative_zero (slot : ComplexDerivativeSlot (n + k)) (p : Fin m)
    (A A' : PairedArray m n b) (S : ∀ q : Fin m, p ≤ q → PairedArray m n b)
    (hA' : ∀ sign, (A' sign).toHahnSeries =
      (slotDerivativeArray slot (A sign)).toHahnSeries +
        ∑ q : Fin m, if h : p ≤ q then
          (exponentWeightArray q (A sign)).toHahnSeries * (S q h sign).toHahnSeries
        else 0)
    (hA : A = 0) : A' = 0 := by
  funext sign
  rw [Pi.zero_apply]
  apply Retest.CoefficientArray.toHahnSeries_injective
  rw [hA' sign]
  have hsign : A sign = 0 := by
    rw [hA]
    exact Pi.zero_apply sign
  have hslot :
      slotDerivativeArray slot (0 : Retest.CoefficientArray m (ComplexOrdinaryGerm b)) = 0 := by
    apply Retest.CoefficientArray.ext
    funext ν
    exact coefficientSlotDerivative_zero slot
  have hweight : ∀ q : Fin m,
      exponentWeightArray q (0 : Retest.CoefficientArray m (ComplexOrdinaryGerm b)) = 0 := by
    intro q
    apply Retest.CoefficientArray.ext
    funext ν
    change _ * 0 = 0
    exact mul_zero _
  rw [hsign, hslot, Retest.CoefficientArray.toHahnSeries_zero, zero_add]
  refine Finset.sum_eq_zero ?_
  intro q _
  by_cases hq : p ≤ q
  · rw [dite_eq_left hq, hweight q, Retest.CoefficientArray.toHahnSeries_zero, zero_mul]
  · rw [dite_eq_right hq]

end Hilbert16.OwningSymbols
