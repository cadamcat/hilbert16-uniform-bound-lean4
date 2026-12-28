import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestSymbolBackground
import Hilbert16.CleanRoom.Tools.RetestTailArithmetic
import Hilbert16.CleanRoom.Tools.RetestTailPowers
import Hilbert16.CleanRoom.Tools.RetestTailZero
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedExponential
/-! # Transparent zero bands in the actual background exponential -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols
open Set Classical Hilbert16.Blueprint Hilbert16.IndependentDerivatives
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val+1 < m)

/-- If the original background has no nonzero coefficient at a nonzero
owning exponent below its zero prefix, the full positive band series
vanishes coefficientwise, including syntactically present children. -/
theorem background_posPart_zero (l : Fin m) (sign : Bool)
    (zero : ∀ ν, (∀ q : Fin m, q.val < i.val → exponentCoordinates m ν q = 0) →
      exponentCoordinates m ν i ≠ 0 → ((C.backgroundAtlas l).tree.array sign).coeff ν = 0) :
    ∀ a, (backgroundSeries C D i hi l).posPart.hahnCoefficient a sign = 0 := by
  intro a
  rw [TailSeries.hahnCoefficient_posPart]
  split_ifs with ha
  · rfl
  · unfold TailSeries.hahnCoefficient
    rw [backgroundSeries_coef_array]
    apply HahnSeries.ext
    funext ν
    change ((backgroundCoef C D i hi l a).tail.atlas.tree.array sign).coeff ν = 0
    rw [backgroundCoef_coeff]
    split_ifs with h
    · exact zero ν h.1 (fun hz => ha (h.2.symm.trans hz))
    · rfl

/-- At a zero band, the actual selected background exponential has
exactly the array of its recursively chosen next-band exponential. -/
theorem retainedExpCoef_step_zero (positive : 0 < i.val) (l : Fin m) (sign : Bool)
    (zero : ∀ ν, (∀ q : Fin m, q.val < i.val → exponentCoordinates m ν q = 0) →
      exponentCoordinates m ν i ≠ 0 → ((C.backgroundAtlas l).tree.array sign).coeff ν = 0) :
    ((retainedExpCoef C D i positive l).tail.atlas.tree.array sign).toHahnSeries =
      ((retainedExpCoef C D (nextBand i hi) (Nat.succ_pos _) l).tail.atlas.tree.array sign).toHahnSeries := by
  classical
  let next := retainedExpCoef C D (nextBand i hi) (Nat.succ_pos _) l
  let control := expBackgroundProductControl_of_source C D i hi l next
    (retainedExpCoef_sources C D (nextBand i hi) (Nat.succ_pos _) l)
  let series := retainedExpSeries C D i hi l next control
  have read (a : ℝ) : series.hahnCoefficient a sign =
      if a = 0 then (next.tail.atlas.tree.array sign).toHahnSeries else 0 := by
    change (TailSeries.mul (TailSeries.later next)
      (TailSeries.exp (backgroundSeries C D i hi l).posPart (TailSeries.posPart_positive _)
        (expBackgroundPowerControl C D i hi l)) control).hahnCoefficient a sign = _
    rw [TailSeries.hahnCoefficient_mul_later,TailSeries.hahnCoefficient_exp_zero _ _ _ sign
      (background_posPart_zero C D i hi l sign zero)]
    split_ifs
    · exact mul_one _
    · exact mul_zero _
  apply HahnSeries.ext
  funext ν
  change ((retainedExpCoef C D i positive l).tail.atlas.tree.array sign).coeff ν =
    (next.tail.atlas.tree.array sign).coeff ν
  rw [retainedExpCoef_step C D i positive hi l sign]
  have coeff := congrArg (fun z => z.coeff ν) (read (exponentCoordinates m ν i))
  change ((series.coef (exponentCoordinates m ν i)).tail.atlas.tree.array sign).coeff ν = _ at coeff
  change (if ∀ q : Fin m, q.val < i.val → exponentCoordinates m ν q = 0 then
    ((series.coef (exponentCoordinates m ν i)).tail.atlas.tree.array sign).coeff ν else 0) = _
  rw [coeff]
  by_cases z : (next.tail.atlas.tree.array sign).coeff ν = 0
  · split_ifs
    · rfl
    · rw [HahnSeries.coeff_zero]
      exact z.symm
    · exact z.symm
  · have prefixEq : ∀ q : Fin m, q.val < i.val → exponentCoordinates m ν q = 0 := by
      intro q hq
      exact next.tail.prefix_support sign ν z q (by change q.val < i.val+1; omega)
    have own : exponentCoordinates m ν i = 0 := next.tail.prefix_support sign ν z i (Nat.lt_succ_self _)
    rw [if_pos prefixEq,if_pos own]
    rfl

#print axioms background_posPart_zero
#print axioms retainedExpCoef_step_zero

end Hilbert16.OwningSymbols
