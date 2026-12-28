import Hilbert16.Blueprint.PrimitiveModels
/-!
# The outer endpoint of the additive action

For `0 < q < Q` and `|δ| < 1/4` the action `A(w) = w + δ q log(w/q)` is
strictly increasing on `w ≥ q` with `A(q) = q < Q`, so `A(p) = Q` has exactly
one root `p > q`, the outer endpoint of the passage. It is an analytic
function of `(q, Q, δ)` by the implicit function theorem, and `3 p ≤ 4 Q`.
Source: 06-additive.tex:28–61; 10-terminal.tex:303–313.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set

/-- The admitted triples `(q, Q, δ)`. -/
def endTriples : Set (ℝ × ℝ × ℝ) := {u | 0 < u.1 ∧ u.1 < u.2.1 ∧ |u.2.2| < 1 / 4}

theorem endTriples_open : IsOpen endTriples := by
  have h1 : IsOpen {u : ℝ × ℝ × ℝ | 0 < u.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {u : ℝ × ℝ × ℝ | u.1 < u.2.1} :=
    isOpen_lt continuous_fst (continuous_fst.comp continuous_snd)
  have h3 : IsOpen {u : ℝ × ℝ × ℝ | |u.2.2| < 1 / 4} :=
    isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const
  exact h1.inter (h2.inter h3)

open Classical in
/-- The outer endpoint: the root `p > q` of `A(p) = Q` when it exists. -/
def outerEnd (q Q δ : ℝ) : ℝ :=
  if h : ∃ p, q < p ∧ action q δ p = Q then h.choose else 0

end Hilbert16.BoxKernels
