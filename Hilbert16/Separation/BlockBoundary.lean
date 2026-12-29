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

theorem one_le_exp_iterate {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    1 ≤ (Real.exp^[n]) x := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Real.one_le_exp_iff.mpr (zero_le_one.trans ih)

/-- The tower T built solely from a retained free logarithm. The natural
depth is the leading-chain length minus one. -/
noncomputable def blockTower (depth : ℕ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (Real.exp^[depth]) ((Real.exp (f u)) ^ 2)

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

/-- The source's independent free path at a block boundary. -/
noncomputable def blockBoundaryPath (depth : ℕ) (x₀ u₀ : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (blockTower depth f u) ^ 2 + exponentialGap x₀ u₀ u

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

end Hilbert16.Separation
