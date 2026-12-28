import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealClasses
/-!
# Iterated exponential towers

Jet bounds and growth of `exp^[n] ∘ h`, and of the block-boundary term
`(exp^[ℓ-1] (e^(f)^2))^2 = (exp^[ℓ] (2 f))^2`.
Source: 02-flags.tex:331–341,449–465.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Set Filter
open scoped Topology

/-- The `n`-th exponential level of `h`. -/
def levelFun (n : ℕ) (h : ℝ → ℝ) (t : ℝ) : ℝ := (Real.exp^[n]) (h t)

theorem levelFun_zero (h : ℝ → ℝ) : levelFun 0 h = h := rfl

theorem levelFun_succ (n : ℕ) (h : ℝ → ℝ) :
    levelFun (n + 1) h = fun t => Real.exp (levelFun n h t) := by
  funext t; exact Function.iterate_succ_apply' _ _ _

theorem levelFun_smooth {h : ℝ → ℝ} (hh : Smooth h) (n : ℕ) : Smooth (levelFun n h) := by
  induction n with
  | zero => exact hh
  | succ n ih => rw [levelFun_succ]; exact ih.exp

theorem le_levelFun (h : ℝ → ℝ) (n : ℕ) (t : ℝ) : h t ≤ levelFun n h t := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [levelFun_succ]
    exact ih.trans ((Real.add_one_le_exp _).trans' (by linarith))

/-- Constants for the jets of the exponential levels. -/
def levelConst (S : ℕ) : ℕ → ℝ × ℕ → ℝ × ℕ
  | 0, p => p
  | n + 1, p =>
    ((S.factorial : ℝ) * 4 ^ S * (1 + (levelConst S n p).1) ^ S, S * ((levelConst S n p).2 + 1))

theorem levelConst_nonneg (S n : ℕ) {C : ℝ} {P : ℕ} (hC : 0 ≤ C) : 0 ≤ (levelConst S n (C, P)).1 := by
  induction n with
  | zero => exact hC
  | succ n ih => simp only [levelConst]; positivity

theorem JetsAt.levelFun {S : ℕ} {C : ℝ} {P : ℕ} {h : ℝ → ℝ} {u : ℝ} (hj : JetsAt S C P h u)
    (h1 : 1 ≤ h u) (hs : Smooth h) (hC : 0 ≤ C) (n : ℕ) :
    JetsAt S (levelConst S n (C, P)).1 (levelConst S n (C, P)).2 (levelFun n h) u := by
  induction n with
  | zero => exact hj
  | succ n ih =>
    rw [levelFun_succ]
    exact ih.exp (h1.trans (le_levelFun h n u)) (levelFun_smooth hs n)
      (levelConst_nonneg S n hC)

theorem hasDerivAt_levelFun {h : ℝ → ℝ} (hs : Smooth h) (n : ℕ) (u : ℝ) :
    HasDerivAt (levelFun (n + 1) h) (levelFun (n + 1) h u * deriv (levelFun n h) u) u := by
  have hd : HasDerivAt (levelFun n h) (deriv (levelFun n h) u) u :=
    (((levelFun_smooth hs n) 1).differentiable (by norm_num) u).hasDerivAt
  rw [levelFun_succ]
  exact hd.exp

/-- Growth of the levels: if `h ≥ 0` and `h' ≥ 1`, each positive level has
derivative at least itself. -/
theorem levelFun_deriv_ge {h : ℝ → ℝ} (hs : Smooth h) {u : ℝ} (hh0 : 0 ≤ h u)
    (hd : 1 ≤ deriv h u) :
    ∀ n : ℕ, 1 ≤ deriv (levelFun n h) u ∧
      (0 < n → levelFun n h u ≤ deriv (levelFun n h) u) := by
  intro n
  induction n with
  | zero => exact ⟨hd, fun h => absurd h (lt_irrefl 0)⟩
  | succ n ih =>
    rw [(hasDerivAt_levelFun hs n u).deriv]
    have hpos : 1 ≤ levelFun (n + 1) h u := by
      rw [levelFun_succ]
      exact Real.one_le_exp (hh0.trans (le_levelFun h n u))
    refine ⟨?_, fun _ => ?_⟩
    · nlinarith [ih.1]
    · nlinarith [ih.1]

/-- The block-boundary tower `(exp^[ℓ-1] (e^f)^2)^2` as a square of a level. -/
def towerFun (ℓ : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ := ((Real.exp^[ℓ - 1]) (Real.exp (f t) ^ 2)) ^ 2

theorem towerFun_eq {ℓ : ℕ} (hℓ : 0 < ℓ) (f : ℝ → ℝ) :
    towerFun ℓ f = fun t => levelFun ℓ (fun t => 2 * f t) t ^ 2 := by
  funext t
  unfold towerFun levelFun
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hℓ
  rw [show 0 + n + 1 - 1 = n by omega, show 0 + n + 1 = n + 1 by omega,
    Function.iterate_succ_apply, ← Real.exp_nat_mul]
  norm_num

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
