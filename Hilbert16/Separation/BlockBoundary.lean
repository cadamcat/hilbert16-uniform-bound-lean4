import Mathlib.Analysis.Calculus.Deriv.Pow
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Separation.FreeGapPaths
/-!
Finite exponential towers in independent free paths at block boundaries.
The actual expression is T²+x, where T is a finite exponential iterate of
the squared retained free scale, as in §2, lines 324–336 and 449–468.
-/

open Set Filter
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- The derivative multiplier of a finite exponential iterate. -/
noncomputable def expIterateMultiplier (n : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.range n, Real.exp ((Real.exp^[j]) x)

/-- The derivative of an exponential tower is the product of its proper
exponential levels, with the empty product giving the identity derivative. -/
theorem hasDerivAt_exp_iterate (n : ℕ) (x : ℝ) :
    HasDerivAt (Real.exp^[n]) (expIterateMultiplier n x) x := by
  induction n with
  | zero => simpa only [Function.iterate_zero, expIterateMultiplier,
      Finset.range_zero, Finset.prod_empty] using hasDerivAt_id x
  | succ n ih =>
    rw [Function.iterate_succ']
    simpa only [Function.comp_def, expIterateMultiplier, Finset.prod_range_succ, mul_comm]
      using ih.exp

theorem expIterateMultiplier_pos (n : ℕ) (x : ℝ) : 0 < expIterateMultiplier n x :=
  Finset.prod_pos fun _ _ => Real.exp_pos _

/-- A positive input remains positive through every finite tower. -/
theorem exp_iterate_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < (Real.exp^[n]) x := by
  induction n with
  | zero => exact hx
  | succ n _ => rw [Function.iterate_succ_apply']; exact Real.exp_pos _

theorem one_le_exp_iterate {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    1 ≤ (Real.exp^[n]) x := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Real.one_le_exp_iff.mpr (zero_le_one.trans ih)

/-- Exponentiating preserves the lower derivative bound for inputs at least
one. This follows from the actual finite derivative product. -/
theorem exp_iterate_le_multiplier_mul (n : ℕ) {x d : ℝ}
    (hx : 1 ≤ x) (hd : x ≤ d) :
    (Real.exp^[n]) x ≤ expIterateMultiplier n x * d := by
  induction n with
  | zero => simpa only [Function.iterate_zero, id_eq, expIterateMultiplier,
      Finset.range_zero, Finset.prod_empty, one_mul] using hd
  | succ n ih =>
    have hprod : 1 ≤ expIterateMultiplier n x * d :=
      (one_le_exp_iterate hx n).trans ih
    rw [Function.iterate_succ_apply', expIterateMultiplier, Finset.prod_range_succ]
    calc
      _ ≤ Real.exp ((Real.exp^[n]) x) * (expIterateMultiplier n x * d) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg _)
      _ = _ := by unfold expIterateMultiplier; ring

/-- The tower T built solely from a retained free logarithm. The natural
depth is the leading-chain length minus one. -/
noncomputable def blockTower (depth : ℕ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (Real.exp^[depth]) ((Real.exp (f u)) ^ 2)

theorem blockTower_pos (depth : ℕ) (f : ℝ → ℝ) (u : ℝ) : 0 < blockTower depth f u :=
  exp_iterate_pos (pow_pos (Real.exp_pos _) _) depth

/-- Exact derivative of T along an actual differentiable free path. -/
theorem hasDerivAt_blockTower {f : ℝ → ℝ} {u L : ℝ}
    (hf : HasDerivAt f L u) (depth : ℕ) :
    HasDerivAt (blockTower depth f)
      (expIterateMultiplier depth ((Real.exp (f u)) ^ 2) *
        (2 * (Real.exp (f u)) ^ 2 * L)) u := by
  have hbase : HasDerivAt (fun t => (Real.exp (f t)) ^ 2)
      (2 * (Real.exp (f u)) ^ 2 * L) u := by
    convert hf.exp.pow 2 using 1
    norm_num
    ring
  exact (hasDerivAt_exp_iterate depth _).comp u hbase

/-- With no additional exponential level the logarithmic derivative is twice
the derivative of the retained free logarithm. -/
theorem deriv_blockTower_zero_div {f : ℝ → ℝ} {u L : ℝ}
    (hf : HasDerivAt f L u) :
    deriv (blockTower 0 f) u / blockTower 0 f u = 2 * L := by
  rw [(hasDerivAt_blockTower hf 0).deriv]
  simp only [expIterateMultiplier, Finset.range_zero, Finset.prod_empty,
    one_mul, blockTower, Function.iterate_zero, id_eq]
  field_simp

/-- One more exponential level cancels on division by T, leaving only the
lower-level derivative product. -/
theorem deriv_blockTower_succ_div {f : ℝ → ℝ} {u L : ℝ}
    (hf : HasDerivAt f L u) (depth : ℕ) :
    deriv (blockTower (depth + 1) f) u / blockTower (depth + 1) f u =
      expIterateMultiplier depth ((Real.exp (f u)) ^ 2) *
        (2 * (Real.exp (f u)) ^ 2 * L) := by
  rw [(hasDerivAt_blockTower hf (depth + 1)).deriv]
  simp only [expIterateMultiplier, Finset.prod_range_succ, blockTower,
    Function.iterate_succ_apply']
  field_simp

/-- The source's independent free path at a block boundary. -/
noncomputable def blockBoundaryPath (depth : ℕ) (x₀ u₀ : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (blockTower depth f u) ^ 2 + exponentialGap x₀ u₀ u

/-- Subtracting the tower contribution chooses an exactly interpolating
anchor input. Positivity of that input is a separate regime condition. -/
theorem blockBoundaryPath_anchor (depth : ℕ) (a u₀ : ℝ) (f : ℝ → ℝ) :
    blockBoundaryPath depth (a - (blockTower depth f u₀) ^ 2) u₀ f u₀ = a := by
  simp only [blockBoundaryPath, exponentialGap_anchor]
  ring

theorem blockBoundaryPath_pos (depth : ℕ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (u₀ : ℝ) (f : ℝ → ℝ) (u : ℝ) : 0 < blockBoundaryPath depth x₀ u₀ f u :=
  add_pos (pow_pos (blockTower_pos _ _ _) _) (exponentialGap_pos hx₀ u₀ u)

/-- The exact first derivative of the actual block-boundary path. -/
theorem hasDerivAt_blockBoundaryPath {f : ℝ → ℝ} {u L : ℝ}
    (hf : HasDerivAt f L u) (depth : ℕ) (x₀ u₀ : ℝ) :
    HasDerivAt (blockBoundaryPath depth x₀ u₀ f)
      (2 * blockTower depth f u *
        (expIterateMultiplier depth ((Real.exp (f u)) ^ 2) *
          (2 * (Real.exp (f u)) ^ 2 * L)) + exponentialGap x₀ u₀ u) u := by
  change HasDerivAt (fun t => (blockTower depth f t) ^ 2 + exponentialGap x₀ u₀ t) _ u
  simpa only [Nat.reduceSub, pow_one, Nat.cast_ofNat] using
    ((hasDerivAt_blockTower hf depth).fun_pow 2).fun_add (hasDerivAt_exponentialGap x₀ u₀ u)

/-- A nonnegative retained free logarithm with derivative at least one gives
the lower growth bound for the actual block-boundary path. -/
theorem blockBoundaryPath_le_deriv {f : ℝ → ℝ} {u L : ℝ}
    (hf : HasDerivAt f L u) (hfu : 0 ≤ f u) (hL : 1 ≤ L)
    (depth : ℕ) (x₀ u₀ : ℝ) :
    blockBoundaryPath depth x₀ u₀ f u ≤ deriv (blockBoundaryPath depth x₀ u₀ f) u := by
  have hbase : 1 ≤ (Real.exp (f u)) ^ 2 :=
    one_le_pow₀ (Real.one_le_exp_iff.mpr hfu)
  have hbase_deriv : (Real.exp (f u)) ^ 2 ≤ 2 * (Real.exp (f u)) ^ 2 * L := by
    nlinarith [mul_le_mul_of_nonneg_left hL (sq_nonneg (Real.exp (f u)))]
  have hT := exp_iterate_le_multiplier_mul depth hbase hbase_deriv
  have hTpos := blockTower_pos depth f u
  rw [(hasDerivAt_blockBoundaryPath hf depth x₀ u₀).deriv]
  unfold blockBoundaryPath
  change (blockTower depth f u) ^ 2 + exponentialGap x₀ u₀ u ≤ _
  have hmul := mul_le_mul_of_nonneg_left hT hTpos.le
  change blockTower depth f u * blockTower depth f u ≤ _ at hmul
  nlinarith [sq_nonneg (blockTower depth f u)]

end Hilbert16.Separation

#print axioms Hilbert16.Separation.hasDerivAt_exp_iterate
#print axioms Hilbert16.Separation.hasDerivAt_blockTower
#print axioms Hilbert16.Separation.deriv_blockTower_succ_div
#print axioms Hilbert16.Separation.blockBoundaryPath_anchor
#print axioms Hilbert16.Separation.blockBoundaryPath_le_deriv
