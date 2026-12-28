import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestTailArithmetic
import Hilbert16.CleanRoom.Tools.RetestTailPowers
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Vanishing coefficients and constant later tails in the actual band algebra -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols.TailSeries
open Set Classical Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val+1 < m}

/-- A later coefficient occurs only at the zero owning exponent. -/
theorem hahnCoefficient_later (T : CoefTail C D (⟨i.val+1,hi⟩ : Fin m) 0) (a : ℝ) (sign : Bool) :
    (later T).hahnCoefficient a sign =
      if a = 0 then (T.tail.atlas.tree.array sign).toHahnSeries else 0 := by
  classical
  by_cases ha : a = 0
  · subst a
    rw [if_pos rfl]
    simp only [hahnCoefficient,later]
    erw [dif_pos (show (0 : ℝ) = 0 from rfl)]
    rw [CoefTail.cast_array]
  · rw [if_neg ha]
    exact hahnCoefficient_absent _ ha sign

/-- Multiplication by a later coefficient multiplies each actual formal
band coefficient by its full later series. -/
theorem hahnCoefficient_mul_later (T : CoefTail C D (⟨i.val+1,hi⟩ : Fin m) 0) (X : TailSeries C D i hi)
    (control : (later T).ProductControl X) (a : ℝ) (sign : Bool) :
    (mul (later T) X control).hahnCoefficient a sign =
      (T.tail.atlas.tree.array sign).toHahnSeries * X.hahnCoefficient a sign := by
  classical
  rw [hahnCoefficient_mul]
  by_cases ha : a ∈ X.support
  · have eq : (pairs_finite (later T) X a).toFinset = {(0,a)} := by
      ext q
      rw [Set.Finite.mem_toFinset,Finset.mem_singleton]
      constructor
      · rintro ⟨first,second,total⟩
        have h₁ : q.1 = 0 := first
        have h₂ : q.2 = a := by rw [h₁,zero_add] at total; exact total
        exact Prod.ext h₁ h₂
      · rintro rfl
        exact ⟨rfl,ha,zero_add _⟩
    rw [eq,Finset.sum_singleton,hahnCoefficient_later,if_pos rfl]
  · rw [hahnCoefficient_absent X ha,mul_zero]
    apply Finset.sum_eq_zero
    intro q hq
    obtain ⟨first,second,total⟩ := (Set.Finite.mem_toFinset _).mp hq
    have h₁ : q.1 = 0 := first
    rw [h₁,zero_add] at total
    exact (ha (total ▸ second)).elim

/-- Zero coefficient arrays remain zero after the actual band product,
regardless of the syntactic support of the zero factor. -/
theorem hahnCoefficient_mul_zero_right (X Y : TailSeries C D i hi) (control : X.ProductControl Y)
    (sign : Bool) (zero : ∀ a, Y.hahnCoefficient a sign = 0) (a : ℝ) :
    (X.mul Y control).hahnCoefficient a sign = 0 := by
  rw [hahnCoefficient_mul]
  exact Finset.sum_eq_zero fun q _ => by rw [zero,mul_zero]

/-- Every positive power of a series with vanishing actual coefficients
has vanishing actual coefficients. -/
theorem hahnCoefficient_pow_zero (X : TailSeries C D i hi) (sign : Bool)
    (zero : ∀ a, X.hahnCoefficient a sign = 0) (j : ℕ) (pos : 0 < j) (control : X.PowerControl j) (a : ℝ) :
    (X.pow j control).hahnCoefficient a sign = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    rw [pow_succ]
    exact hahnCoefficient_mul_zero_right _ X _ sign zero a

/-- The locally finite exponential of a formally zero positive part is
its constant unit, even if the positive part has syntactic children. -/
theorem hahnCoefficient_exp_zero (X : TailSeries C D i hi) (positive : X.Positive)
    (control : ∀ j, X.PowerControl j) (sign : Bool) (zero : ∀ a, X.hahnCoefficient a sign = 0) (a : ℝ) :
    (X.exp positive control).hahnCoefficient a sign = if a = 0 then 1 else 0 := by
  unfold exp
  erw [hahnCoefficient_locSum]
  rw [Finset.sum_eq_single 0]
  · rw [hahnCoefficient_scale]
    simp only [Nat.factorial_zero,Nat.cast_one,inv_one]
    change HahnSeries.single 0 (1 : ComplexOrdinaryGerm b) *
      (constant C D i hi 1).hahnCoefficient a sign = _
    rw [HahnSeries.single_zero_one,one_mul,hahnCoefficient_constant]
    split_ifs
    · rfl
    · rfl
  · intro j _ hj
    rw [hahnCoefficient_scale,hahnCoefficient_pow_zero X sign zero j (Nat.pos_of_ne_zero hj),mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim

#print axioms hahnCoefficient_mul_later
#print axioms hahnCoefficient_exp_zero

end Hilbert16.OwningSymbols.TailSeries
