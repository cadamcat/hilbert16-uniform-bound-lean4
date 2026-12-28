import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableComposition
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFieldAt
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalPolynomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
import Hilbert16.OneRateStable.Arrays
import Hilbert16.OneRateStable.Index
import Hilbert16.OneRateStable.Pending.FinTwoAntidiagonal
/-!
# The stable composition coefficient as an array formula

The coefficient of `h ^ j u ^ m` in `∂_v^d g (s, T)` is the finite sum over
`r ≤ j + m` of the state Taylor coefficients of the field times the
coefficient of the `r`-th power of the array of `T`. The truncation degree
of the defining polynomial is exactly large enough.
Source: `07-regular.tex:205–219,305–332`.
-/

noncomputable section

namespace Hilbert16.OneRateStable

open Finset
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The `(r + d)`-th state derivative of the field at state zero divided by `r!`. -/
def fieldCoeff (S : StableSpec) (d r : ℕ) (x : StableSlowPoint S) : ℂ :=
  iteratedDeriv (r + d) (stableFieldAt S x) 0 / (r.factorial : ℂ)

/-- The array of a formal transformation at one slow point. -/
def pointArray {S : StableSpec} (T : StableFormalArray S) (x : StableSlowPoint S) :
    ℕ → ℕ → ℂ := fun a p => T a p x

theorem coeff_stableFormalPolynomial (S : StableSpec) (T : StableFormalArray S)
    (N a p : ℕ) (x : StableSlowPoint S) :
    (stableFormalPolynomial S T N x).coeff (finTwoIndex a p) =
      if a + p ≤ N then T a p x else 0 := by
  unfold stableFormalPolynomial
  rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
  simp [Fin.sum_univ_two]

theorem coeff_pow_stableFormalPolynomial (S : StableSpec) (T : StableFormalArray S)
    (N : ℕ) (x : StableSlowPoint S) (r : ℕ) :
    ∀ a p, a + p ≤ N → ((stableFormalPolynomial S T N x) ^ r).coeff (finTwoIndex a p) =
      pow2 (pointArray T x) r a p := by
  induction r with
  | zero =>
    intro a p _
    rw [pow_zero, MvPolynomial.coeff_one]
    simp only [pow2_zero, unit2]
    by_cases h : a = 0 ∧ p = 0
    · rw [if_pos h, if_pos ((finTwoIndex_eq_zero_iff a p).mpr h).symm]
    · rw [if_neg h, if_neg (fun h' => h ((finTwoIndex_eq_zero_iff a p).mp h'.symm))]
  | succ r ih =>
    intro a p hap
    rw [pow_succ', MvPolynomial.coeff_mul, sum_antidiagonal_finTwoIndex]
    simp only [pow2_succ, conv2]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    rw [mem_antidiagonal] at hu hv
    rw [coeff_stableFormalPolynomial, if_pos (by omega), ih _ _ (by omega)]
    rfl

/-- The stable composition coefficient as a finite array formula. -/
theorem stableComposition_eq (S : StableSpec) (T : StableFormalArray S) (d j m : ℕ)
    (x : StableSlowPoint S) :
    stableComposition S T d j m x =
      ∑ r ∈ range (j + m + 1), fieldCoeff S d r x * pow2 (pointArray T x) r j m := by
  simp only [stableComposition, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [show (Finsupp.equivFunOnFinite.symm fun i : Fin 2 => if i = 0 then j else m) =
    finTwoIndex j m from rfl]
  rw [coeff_pow_stableFormalPolynomial S T (j + m) x r j m le_rfl]
  rfl

/-- The composition coefficient at `(j, m)` sees only coefficients `(a, p)` with
`a ≤ j` and `p ≤ m`. -/
theorem stableComposition_congr {S : StableSpec} {T T' : StableFormalArray S} {d j m : ℕ}
    {x : StableSlowPoint S} (h : ∀ a p, a ≤ j → p ≤ m → T a p x = T' a p x) :
    stableComposition S T d j m x = stableComposition S T' d j m x := by
  rw [stableComposition_eq, stableComposition_eq]
  refine sum_congr rfl fun r _ => ?_
  rw [pow2_congr (F := pointArray T x) (G := pointArray T' x) h]

/-- With unit linear fiber coefficient, the linear fiber coefficient of
`g (s, T)` is the constant fiber coefficient of `g_v (s, T)`. -/
theorem stableComposition_fiber_one {S : StableSpec} {T : StableFormalArray S} (j : ℕ)
    {x : StableSlowPoint S} (hT : ∀ a, T a 1 x = if a = 0 then 1 else 0) :
    stableComposition S T 0 j 1 x = stableComposition S T 1 j 0 x := by
  rw [stableComposition_eq, stableComposition_eq, sum_range_succ']
  simp only [pow2_zero, unit2, one_ne_zero, and_false, if_false, mul_zero, add_zero]
  rw [show j + 0 + 1 = j + 1 by omega]
  refine sum_congr rfl fun r _ => ?_
  rw [pow2_fiber_one (F := pointArray T x) hT]
  unfold fieldCoeff
  rw [Nat.factorial_succ]
  have hr : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hr1 : ((r + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  rw [show r + 1 + 0 = r + 1 by omega]
  push_cast
  field_simp

end Hilbert16.OneRateStable
