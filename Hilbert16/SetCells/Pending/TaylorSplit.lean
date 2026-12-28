import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.AnalyticDefs
import Hilbert16.SetCells.Series.TaylorSplitProof
/-!
# Splitting a power series along the product of two variables
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

/-- Splitting of the Taylor series (Lemma of §1.6): near the origin, an analytic
function of `(x, y, w)` is, with `b = y * w`, the sum of a function analytic in
`(x, y, b)` (the terms of `y`-degree at least the `w`-degree) and `w` times a
function analytic in `(x, b, w)` (the remaining terms).
Source: refs/lion-rolin-1997-aif-1583.txt:720–745 (§1.6, lemme et preuve).

The Taylor series is regrouped into the two split series of
`Hilbert16/SetCells/Series/SplitSeries.lean`; see `Series.taylor_split_of_series`. -/
theorem taylor_split {N : ℕ} {F : Space (N + 2) → ℝ} {U : Set (Space (N + 2))}
    (hF : AnalyticOnNhd ℝ F U) (hU : IsOpen U) (h0 : (0 : Space (N + 2)) ∈ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ G H : Space (N + 2) → ℝ,
      (∀ x : Space N, (∀ i, |x i| < ρ) → ∀ y w : ℝ, |y| < ρ → |w| < ρ →
        unsnoc2 x y w ∈ U) ∧
      (∀ x : Space N, (∀ i, |x i| < ρ) → ∀ y b : ℝ, |y| < ρ → |b| < ρ ^ 2 →
        AnalyticAt ℝ G (unsnoc2 x y b)) ∧
      (∀ x : Space N, (∀ i, |x i| < ρ) → ∀ b w : ℝ, |b| < ρ ^ 2 → |w| < ρ →
        AnalyticAt ℝ H (unsnoc2 x b w)) ∧
      ∀ x : Space N, (∀ i, |x i| < ρ) → ∀ y w : ℝ, |y| < ρ → |w| < ρ →
        F (unsnoc2 x y w) = G (unsnoc2 x y (y * w)) + w * H (unsnoc2 x (y * w) w) :=
  Series.taylor_split_of_series hF hU h0

end Hilbert16.SetCells.Reduced
