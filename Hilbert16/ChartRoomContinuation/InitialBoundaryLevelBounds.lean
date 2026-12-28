import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealTower
import Hilbert16.FlagPaths.TowerCompare
/-! # Bounds for a boundary tower and its first derivative -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.FlagPaths

/-- A fixed finite level and its derivative, based on twice the terminal
logarithm, are controlled by the exponential of the matching level based on
half that logarithm. The floor is independent of the path and column.
Source `02-flags.tex:323–336,409–424,815–826`. -/
theorem initialBoundary_level_bounds (C : ℝ) (cap : 0 ≤ C) (p n : ℕ) :
    ∃ floor : ℝ, ∀ (f : ℝ → ℝ) (u : ℝ), Smooth f → floor ≤ f u → 1 ≤ f u →
      |deriv f u| ≤ C * f u * plog p (f u) →
      2 * levelFun n (fun v => 2 * f v) u ≤ Real.exp (levelFun n (fun v => f v / 2) u) ∧
      2 * |deriv (levelFun n (fun v => 2 * f v)) u| ≤ Real.exp (levelFun n (fun v => f v / 2) u) := by
  let c := (levelConst 1 n (C, p)).1
  let q := (levelConst 1 n (C, p)).2
  let K := max (max 2 (2 * c)) ((q : ℝ) + 1)
  have cNonnegative : 0 ≤ c := levelConst_nonneg 1 n cap
  have size : 2 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have coeff : 2 * c ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have KOne : 1 ≤ K := by linarith
  have power : q + 1 ≤ ⌈K⌉₊ := by
    have h : ((q + 1 : ℕ) : ℝ) ≤ K := by push_cast; exact le_max_right _ _
    exact Nat.cast_le.mp (h.trans (Nat.le_ceil K))
  obtain ⟨floor, late⟩ := eventually_atTop.mp (eventually_level_compare n K KOne)
  refine ⟨floor, ?_⟩
  intro f u smooth ready fOne rate
  let h : ℝ → ℝ := fun v => 2 * f v
  let L := levelFun n h u
  have doubledOne : 1 ≤ h u := by dsimp [h]; linarith
  have smoothH : Smooth h := smooth.const_mul 2
  have base : JetsAt 1 C p h u := by
    intro r positive order
    have eq : r = 1 := by omega
    subst r
    rw [iteratedDeriv_one]
    change |deriv (fun v => 2 * f v) u| ≤ C * (2 * f u) * plog p (2 * f u)
    rw [deriv_const_mul _ (((smooth 1).differentiable (by norm_num)) u), abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ 2 * (C * f u * plog p (f u)) := mul_le_mul_of_nonneg_left rate (by norm_num)
      _ = C * (2 * f u) * plog p (f u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (plog_mono fOne (by linarith) p) (by positivity)
  have derivative := (base.levelFun doubledOne smoothH cap n) 1 le_rfl le_rfl
  rw [iteratedDeriv_one] at derivative
  change |deriv (levelFun n h) u| ≤ c * L * plog q L at derivative
  have lOne : 1 ≤ L := doubledOne.trans (le_levelFun h n u)
  have poly := mul_plog_le lOne q
  have baseOne : 1 ≤ 1 + L := by linarith
  have powerOne : 1 ≤ ⌈K⌉₊ := by omega
  have bound := late (f u) ready
  change K * (1 + L) ^ ⌈K⌉₊ ≤ Real.exp (levelFun n (fun v => f v / 2) u) at bound
  constructor
  · change 2 * L ≤ _
    refine le_trans ?_ bound
    have hL : L ≤ (1 + L) ^ ⌈K⌉₊ := by
      have h := pow_le_pow_right₀ baseOne powerOne
      rw [pow_one] at h
      linarith
    exact mul_le_mul size hL (by linarith) (by linarith)
  · change 2 * |deriv (levelFun n h) u| ≤ _
    calc
      _ ≤ 2 * (c * L * plog q L) := mul_le_mul_of_nonneg_left derivative (by norm_num)
      _ = (2 * c) * (L * plog q L) := by ring
      _ ≤ (2 * c) * (1 + L) ^ (q + 1) :=
        mul_le_mul_of_nonneg_left poly (by positivity)
      _ ≤ K * (1 + L) ^ ⌈K⌉₊ :=
        mul_le_mul coeff (pow_le_pow_right₀ baseOne power) (by positivity) (by linarith)
      _ ≤ _ := bound

#print axioms initialBoundary_level_bounds

end Hilbert16.FramePolynomial.ChartRoomAssembly
