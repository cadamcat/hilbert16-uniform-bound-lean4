import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestExpZeroBand
import Hilbert16.CleanRoom.Tools.RetestLastExpArithmetic
import Hilbert16.CleanRoom.Tools.RetestLastExpCompare
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedLastExp
/-! # Constant selected background exponentials with vanishing later coefficients -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols
open Set Classical Hilbert16.Blueprint Hilbert16.RetestCompatibility.DerivativePassive
open private LeafCoef.germ LeafCoef.exp LeafSeries LeafSeries.coef LeafSeries.support LeafSeries.mul
  LeafSeries.pow LeafSeries.Positive LeafSeries.exp LeafSeries.posPart LeafSeries.posPart_positive
  LeafSeries.constant LeafSeries.scale LeafSeries.locSum LeafSeries.exists_lower LeafSeries.pow_support_lower
  lastBackgroundSeries lastExpSeries lastLeaf lastLeaf_self lastLeaf_ne expGerm
  from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {i l : Fin m} {sign : Bool}

private theorem leafPow_zero (X : LeafSeries C i l sign) (zero : ∀ a, leafGermAt X a = 0)
    (j : ℕ) (pos : 0 < j) (a : ℝ) : leafGermAt (LeafSeries.pow X j) a = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    rw [LeafSeries.pow,leafMul_germ]
    exact Finset.sum_eq_zero fun q _ => by rw [zero,mul_zero]

/-- The selected leaf exponential is the unit when every coefficient of
its positive part vanishes, independently of syntactic zero terms. -/
theorem leafExp_zero (X : LeafSeries C i l sign) (positive : LeafSeries.Positive X)
    (zero : ∀ a, leafGermAt X a = 0) (a : ℝ) :
    leafGermAt (LeafSeries.exp X positive) a = if a = 0 then 1 else 0 := by
  unfold LeafSeries.exp
  erw [leafLocSum_germ]
  rw [Finset.sum_eq_single 0]
  · rw [leafScale_germ]
    simp only [Nat.factorial_zero,Nat.cast_one,inv_one]
    change (1 : ComplexOrdinaryGerm b) * leafGermAt (LeafSeries.constant C i l sign 1) a = _
    rw [one_mul,leafConstant_germ]
    split_ifs <;> rfl
  · intro j _ hj
    rw [leafScale_germ,leafPow_zero X zero j (Nat.pos_of_ne_zero hj),mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim

/-- If the final-band background has only its ordinary coefficient,
its actual exponential array has only the ordinary exponential germ. -/
theorem lastExpCoefficient_zero (i l : Fin m) (sign : Bool)
    (zero : ∀ a ≠ 0, ((C.backgroundAtlas l).tree.array sign).coeff (exponentOfCoordinates m (lastLeaf i a)) = 0)
    (a : ℝ) : lastExpCoefficient C i l sign a =
      if a = 0 then expGerm (((C.backgroundAtlas l).tree.array sign).coeff 0) else 0 := by
  classical
  change leafGermAt (lastExpSeries C i l sign) a = _
  unfold lastExpSeries
  rw [leafMulCoef_germ]
  have hz : ∀ x, leafGermAt (LeafSeries.posPart (lastBackgroundSeries C i l sign)) x = 0 := by
    intro x
    rw [leafPosPart_germ]
    split_ifs with h
    · rfl
    · rw [lastBackground_germ,zero x h]
  rw [leafExp_zero _ _ hz]
  split_ifs with h
  · rw [mul_one]
    change expGerm (leafGermAt (lastBackgroundSeries C i l sign) 0) = _
    rw [lastBackground_germ]
    have z : lastLeaf i 0 = 0 := by
      funext j
      by_cases hj : j = i
      · subst j; exact lastLeaf_self i 0
      · exact lastLeaf_ne i 0 hj
    rw [z,exponentOfCoordinates_zero]
  · exact mul_zero _

/-- If no nonzero coefficient survives the zero prefix before this
band, the selected full exponential tail is the ordinary exponential
of the zero coefficient. -/
theorem retainedExpCoef_constant (D : PacketData C) (i l : Fin m) (positive : 0 < i.val)
    (sign : Bool) (zero : ∀ ν ≠ 0, (∀ q : Fin m, q.val < i.val → exponentCoordinates m ν q = 0) →
      ((C.backgroundAtlas l).tree.array sign).coeff ν = 0) :
    ((retainedExpCoef C D i positive l).tail.atlas.tree.array sign).toHahnSeries =
      HahnSeries.single 0 (expGerm (((C.backgroundAtlas l).tree.array sign).coeff 0)) := by
  induction eq : m-i.val using Nat.strong_induction_on generalizing i with
  | _ rank ih =>
    by_cases last : i.val+1 = m
    · apply HahnSeries.ext
      funext ν
      change ((retainedExpCoef C D i positive l).tail.atlas.tree.array sign).coeff ν = _
      rw [retainedExpCoef_last C D i positive last l sign,HahnSeries.coeff_single]
      have coordZero : exponentCoordinates m (0 : Retest.FlagExponent m) = 0 := by
        rw [← exponentOfCoordinates_zero m,exponentCoordinates_ofCoordinates]
      have hz (a : ℝ) (ha : a ≠ 0) : ((C.backgroundAtlas l).tree.array sign).coeff
          (exponentOfCoordinates m (lastLeaf i a)) = 0 := by
        apply zero
        · intro h
          have read := congrArg (fun w => exponentCoordinates m w i) h
          rw [exponentCoordinates_ofCoordinates,lastLeaf_self,coordZero] at read
          exact ha read
        · intro j hj
          rw [exponentCoordinates_ofCoordinates,lastLeaf_ne i a (Fin.ne_of_lt hj)]
      by_cases supported : ∀ q : Fin m, q ≠ i → exponentCoordinates m ν q = 0
      · rw [if_pos supported,lastExpCoefficient_zero i l sign hz]
        by_cases z : ν = 0
        · subst ν
          simp only [coordZero,Pi.zero_apply,if_true]
        · have nonzero : exponentCoordinates m ν i ≠ 0 := by
            intro h
            apply z
            have coord : exponentCoordinates m ν = 0 := by
              funext j
              by_cases hj : j = i
              · subst j; exact h
              · exact supported j hj
            rw [← exponentOfCoordinates_coordinates m ν,coord,exponentOfCoordinates_zero]
          rw [if_neg z,if_neg nonzero]
      · rw [if_neg supported]
        have notzero : ν ≠ 0 := by
          intro h
          apply supported
          intro q _
          rw [h,coordZero]
          rfl
        rw [if_neg notzero]
    · have next : i.val+1 < m := by have := i.isLt; omega
      rw [retainedExpCoef_step_zero C D i next positive l sign]
      · apply ih (m-(nextBand i next).val) (by change m-(i.val+1) < rank; omega)
          (nextBand i next) (Nat.succ_pos _) _ rfl
        intro ν hn earlier
        exact zero ν hn fun j hj => earlier j (by change j.val < i.val+1; omega)
      · intro ν before own
        apply zero ν _ before
        intro h
        apply own
        rw [h,← exponentOfCoordinates_zero m,exponentCoordinates_ofCoordinates]
        rfl

#print axioms lastExpCoefficient_zero
#print axioms retainedExpCoef_constant

end Hilbert16.OwningSymbols
