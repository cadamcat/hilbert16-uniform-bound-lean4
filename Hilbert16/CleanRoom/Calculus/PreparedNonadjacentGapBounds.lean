import Hilbert16.CleanRoom.Calculus.PreparedRealLowerRate
/-! # Bounds on nonadjacent logarithmic gaps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

/-- Adding the successive positive gaps extends the lower half-value
rate bound to every ordered pair of real logarithms.
Source: `02-flags.tex:495–505`. -/
theorem realGap_lower_of_adjacent {m : ℕ} (f v : Fin m → ℝ)
    (adjacent : ∀ i j, j.val = i.val + 1 → (f i - f j) / 2 ≤ v i - v j) :
    ∀ i j, i < j → (f i - f j) / 2 ≤ v i - v j := by
  suffices all : ∀ n (j : Fin m), j.val = n → ∀ i, i < j → (f i - f j) / 2 ≤ v i - v j from
    fun i j ordered => all _ j rfl i ordered
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j jValue i ordered
    have vals := Fin.lt_def.mp ordered
    let k : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
    have successor : j.val = k.val + 1 := by dsimp only [k]; omega
    have near := adjacent k j successor
    have kLe : i ≤ k := Fin.le_def.mpr (by dsimp only [k]; omega)
    rcases kLe.lt_or_eq with before | equal
    · have kEarlier : k.val < n := by dsimp only [k]; omega
      have earlier := ih _ kEarlier k rfl i before
      linarith only [near, earlier]
    · exact equal.symm ▸ near

/-- When every successive gap is at least one, a common power of its
logarithm also bounds any nonadjacent gap. The read can be the gap rate
or the norm of an actual gap jet because it need only be subadditive
under splitting the gap. Source: `02-flags.tex:369–375,495–505,532–552`. -/
theorem realGap_polylog_of_adjacent {m : ℕ} (f : Fin m → ℝ) (read : Fin m → Fin m → ℝ)
    {C : ℝ} (Cnonnegative : 0 ≤ C) (power : ℕ)
    (positive : ∀ i j, i < j → 1 ≤ f i - f j)
    (subadditive : ∀ i k j, i < k → k < j → read i j ≤ read i k + read k j)
    (adjacent : ∀ i j, j.val = i.val + 1 →
      read i j ≤ C * (f i - f j) * (1 + Real.log (f i - f j)) ^ power) :
    ∀ i j, i < j → read i j ≤ C * (f i - f j) * (1 + Real.log (f i - f j)) ^ power := by
  let bound (x : ℝ) := C * x * (1 + Real.log x) ^ power
  have combine {x y : ℝ} (xOne : 1 ≤ x) (yOne : 1 ≤ y) : bound x + bound y ≤ bound (x + y) := by
    have xPos := zero_lt_one.trans_le xOne
    have yPos := zero_lt_one.trans_le yOne
    have pay {a b : ℝ} (aOne : 1 ≤ a) (aLe : a ≤ b) :
        (1 + Real.log a) ^ power ≤ (1 + Real.log b) ^ power :=
      pow_le_pow_left₀ (by linarith only [Real.log_nonneg aOne])
        (add_le_add le_rfl (Real.log_le_log (zero_lt_one.trans_le aOne) aLe)) _
    have xPay := mul_le_mul_of_nonneg_left (pay xOne (le_add_of_nonneg_right yPos.le))
      (mul_nonneg Cnonnegative xPos.le)
    have yPay := mul_le_mul_of_nonneg_left (pay yOne (le_add_of_nonneg_left xPos.le))
      (mul_nonneg Cnonnegative yPos.le)
    dsimp only [bound]
    linarith only [xPay, yPay]
  suffices all : ∀ n (j : Fin m), j.val = n → ∀ i, i < j → read i j ≤ bound (f i - f j) from
    fun i j ordered => all _ j rfl i ordered
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j jValue i ordered
    have vals := Fin.lt_def.mp ordered
    let k : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
    have successor : j.val = k.val + 1 := by dsimp only [k]; omega
    have near := adjacent k j successor
    have kLe : i ≤ k := Fin.le_def.mpr (by dsimp only [k]; omega)
    rcases kLe.lt_or_eq with before | equal
    · have kEarlier : k.val < n := by dsimp only [k]; omega
      have kLt : k < j := Fin.lt_def.mpr (by omega)
      have earlier := ih _ kEarlier k rfl i before
      calc
        _ ≤ read i k + read k j := subadditive i k j before kLt
        _ ≤ bound (f i - f k) + bound (f k - f j) := add_le_add earlier near
        _ ≤ bound ((f i - f k) + (f k - f j)) := combine (positive i k before) (positive k j kLt)
        _ = _ := congrArg bound (by ring)
    · exact equal.symm ▸ near

#print axioms realGap_lower_of_adjacent
#print axioms realGap_polylog_of_adjacent

end Hilbert16.CleanRoom
