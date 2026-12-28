import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestMonomialDead
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveSeedOccurrence
import Hilbert16.ExponentialMonomial.Pending.TaylorExponentialCoefficientPadding
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # The finite Taylor arithmetic after deleting zero-weight terms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial.TaylorSeries
open Classical Hilbert16.Blueprint

variable {m d : ℕ} (live : Fin m → Space d → Prop)

/-- The sublist of terms with nonzero scalar weight and supported
background factors. Multiplicities are retained. -/
def prune (X : TaylorSeries m d) : TaylorSeries m d :=
  X.filter fun p => decide (¬ TaylorTerm.Dead live p.2)

theorem prune_append (X Y : TaylorSeries m d) : prune live (X++Y) = prune live X ++ prune live Y := by
  simp only [prune,List.filter_append]

theorem prune_one : prune live (one : TaylorSeries m d) = one := by
  simp [prune,one,TaylorTerm.Dead,TaylorTerm.one]

private theorem prune_mul_head_live (a : ℝ × TaylorTerm m d) (Y : TaylorSeries m d)
    (ha : ¬ TaylorTerm.Dead live a.2) :
    prune live (Y.map fun p => (a.1+p.1,a.2.mul p.2)) =
      (prune live Y).map (fun p => (a.1+p.1,a.2.mul p.2)) := by
  unfold prune
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro p _
  simp [TaylorTerm.dead_mul_iff,ha]

private theorem prune_mul_head_dead (a : ℝ × TaylorTerm m d) (Y : TaylorSeries m d)
    (ha : TaylorTerm.Dead live a.2) :
    prune live (Y.map fun p => (a.1+p.1,a.2.mul p.2)) = [] := by
  unfold prune
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have dead := TaylorTerm.dead_mul_left (σ := q.2) ha
  simp [dead]

/-- A dead product term is precisely a product containing a dead factor.
Pruning therefore commutes with the literal list convolution. -/
theorem prune_mul (X Y : TaylorSeries m d) : prune live (mul X Y) = mul (prune live X) (prune live Y) := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    change prune live ((Y.map fun p => (a.1+p.1,a.2.mul p.2)) ++ mul X Y) = _
    rw [prune_append,ih]
    by_cases h : TaylorTerm.Dead live a.2
    · rw [prune_mul_head_dead live a Y h,List.nil_append]
      have tail : prune live (a::X) = prune live X := by simp [prune,h]
      rw [tail]
    · rw [prune_mul_head_live live a Y h]
      have head : prune live (a::X) = a :: prune live X := by simp [prune,h]
      rw [head]
      rfl

theorem prune_truncate (M : ℝ) (X : TaylorSeries m d) :
    prune live (truncate M X) = truncate M (prune live X) := by
  unfold prune truncate
  rw [List.filter_filter,List.filter_filter]
  congr 1
  funext p
  simp [Bool.and_comm]

theorem prune_mulTrunc (M : ℝ) (X Y : TaylorSeries m d) :
    prune live (mulTrunc M X Y) = mulTrunc M (prune live X) (prune live Y) := by
  rw [mulTrunc,prune_truncate,prune_mul]
  rfl

theorem prune_smul (c : ℂ) (X : TaylorSeries m d) (nonzero : c ≠ 0) :
    prune live (smul c X) = smul c (prune live X) := by
  unfold prune smul
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro p _
  simp [TaylorTerm.Dead,TaylorTerm.smul,mul_eq_zero,nonzero]

theorem prune_smul_zero (X : TaylorSeries m d) : prune live (smul 0 X) = [] := by
  unfold prune smul
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  simp [TaylorTerm.Dead,TaylorTerm.smul]

theorem prune_shift (e : ℝ) (X : TaylorSeries m d) : prune live (shift e X) = shift e (prune live X) := by
  unfold prune shift
  rw [List.filter_map]
  rfl

/-- Finite Taylor powers commute with semantic pruning. -/
theorem prune_powTrunc (M : ℝ) (X : TaylorSeries m d) (j : ℕ) :
    prune live (powTrunc M X j) = powTrunc M (prune live X) j := by
  induction j with
  | zero => exact prune_one live
  | succ j ih => rw [powTrunc,powTrunc,prune_mulTrunc,ih]

/-- Pruning preserves every literal lower bound and strict positive
exponent bound, since it only removes terms. -/
theorem prune_lower {L : ℝ} {X : TaylorSeries m d} (h : LowerBound L X) : LowerBound L (prune live X) :=
  fun p hp => h p (List.mem_of_mem_filter hp)

theorem prune_positive {X : TaylorSeries m d} (h : Positive X) : Positive (prune live X) :=
  fun p hp => h p (List.mem_of_mem_filter hp)

#print axioms prune_mul
#print axioms prune_powTrunc

end Hilbert16.ExponentialMonomial.TaylorSeries
