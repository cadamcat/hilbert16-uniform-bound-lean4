import Mathlib.Analysis.SpecialFunctions.Exp
/-
Zero subtrees: determination-currency decay to path-currency decay.

Mathematical names only. A norm bound with a determination-scale exponent
implies the same bound with a path-scale exponent once the path scale is
controlled by the determination scale up to the error factor; the requested
order absorbs that factor by running the determination bound at `N * e`.
-/
namespace Hilbert16.ZeroTargets

/-- Decay in determination currency gives decay in path currency.
Proof sketch:
- Scale the conversion by `N`: `N * Pp u ≤ N * (e * S₀ u)` by
  `mul_le_mul_of_nonneg_left` with `hconv` and `hN`.
- Reassociate `(N * e) * S₀ u = N * (e * S₀ u)` by `ring`, hence
  `-(N * e) * S₀ u ≤ -N * Pp u` by `linarith`.
- Feed this to `Real.exp_le_exp` and close by `mul_le_mul_of_nonneg_left`
  with `hM` on the `hbound` calc step. -/
theorem decay_of_detBound {f : ℝ → ℂ} {S₀ Pp : ℝ → ℝ} {start M N : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hbound : ∀ u, start ≤ u → ‖f u‖ ≤ M * Real.exp (-(N * Real.exp 1) * S₀ u))
    (hconv : ∀ u, start ≤ u → Pp u ≤ Real.exp 1 * S₀ u) :
    ∀ u, start ≤ u → ‖f u‖ ≤ M * Real.exp (-N * Pp u) := by
  intro u hu
  have h1 : N * Pp u ≤ N * (Real.exp 1 * S₀ u) :=
    mul_le_mul_of_nonneg_left (hconv u hu) hN
  have e1 : -(N * Real.exp 1) * S₀ u ≤ -N * Pp u := by
    have hrw : (N * Real.exp 1) * S₀ u = N * (Real.exp 1 * S₀ u) := by ring
    linarith
  calc ‖f u‖ ≤ M * Real.exp (-(N * Real.exp 1) * S₀ u) := hbound u hu
    _ ≤ M * Real.exp (-N * Pp u) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e1) hM

#print axioms decay_of_detBound

end Hilbert16.ZeroTargets
