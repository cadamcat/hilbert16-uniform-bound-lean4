import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.AnalyticDefs
import Hilbert16.SetCells.Series.SplitSeries
import Hilbert16.SetCells.Series.SplitWords
import Hilbert16.TerminalModels.MultilinearCoordinates
/-!
# Splitting a power series along the product of two variables

Near the origin an analytic function of `(x, y, w)` is, with `b = y w`, the sum
of a function analytic in `(x, y, b)` (the monomials of `y`-degree at least the
`w`-degree) and `w` times a function analytic in `(x, b, w)` (the remaining
monomials). Both functions are sums of the split series of the Taylor series.
-/

noncomputable section

namespace Hilbert16.SetCells.Series

open Hilbert16.Preparation Hilbert16.SetCells.Reduced Hilbert16.TerminalModels Filter Set
open scoped BigOperators Topology

variable {N : ℕ}

/-- The slot of `y`. -/
def yIdx (N : ℕ) : Fin (N + 2) := Fin.castSucc (Fin.last N)

/-- The slot of `w`. -/
def wIdx (N : ℕ) : Fin (N + 2) := Fin.last (N + 1)

theorem yIdx_ne_wIdx (N : ℕ) : yIdx N ≠ wIdx N := by
  simp [yIdx, wIdx, Fin.castSucc_ne_last]

@[simp] theorem unsnoc2_yIdx (x : Space N) (y w : ℝ) : unsnoc2 x y w (yIdx N) = y := by
  simp [unsnoc2, yIdx]

@[simp] theorem unsnoc2_wIdx (x : Space N) (y w : ℝ) : unsnoc2 x y w (wIdx N) = w := by
  simp [unsnoc2, wIdx]

theorem blowupMap_unsnoc2_yw (x : Space N) (y w : ℝ) :
    blowupMap (yIdx N) (wIdx N) (unsnoc2 x y w) = unsnoc2 x y (y * w) := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [blowupMap, unsnoc2, yIdx, wIdx]
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [blowupMap, unsnoc2, yIdx, wIdx, Fin.castSucc_ne_last]
    · simp [blowupMap, unsnoc2, wIdx, Fin.castSucc_ne_last]

theorem blowupMap_unsnoc2_wy (x : Space N) (y w : ℝ) :
    blowupMap (wIdx N) (yIdx N) (unsnoc2 x y w) = unsnoc2 x (y * w) w := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [blowupMap, unsnoc2, yIdx, wIdx, (Fin.castSucc_ne_last (Fin.last N)).symm]
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [blowupMap, unsnoc2, yIdx, wIdx, mul_comm]
    · have h : (Fin.castSucc (Fin.castSucc i) : Fin (N + 2)) ≠ Fin.castSucc (Fin.last N) := by
        rw [Ne, Fin.castSucc_inj]; exact Fin.castSucc_ne_last i
      simp [blowupMap, unsnoc2, yIdx, h]

theorem unsnoc2_mem_ball {ρ : ℝ} (hρ : 0 < ρ) {x : Space N} {y w : ℝ}
    (hx : ∀ i, |x i| < ρ) (hy : |y| < ρ) (hw : |w| < ρ) :
    unsnoc2 x y w ∈ Metric.ball (0 : Space (N + 2)) ρ := by
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hρ]
  intro j
  rw [Real.norm_eq_abs]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa [unsnoc2] using hw
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [unsnoc2] using hy
    · simpa [unsnoc2] using hx i

/-- Every word satisfies exactly one of the two retention conditions. -/
theorem keep_add_keep (p : FormalMultilinearSeries ℝ (Space (N + 2)) ℝ) (m : ℕ)
    (v : Space (N + 2)) :
    keepSeries (yIdx N) (wIdx N) 0 p m (fun _ => v) +
      keepSeries (wIdx N) (yIdx N) 1 p m (fun _ => v) = p m (fun _ => v) := by
  classical
  rw [keepSeries_apply_eq_sum_words, keepSeries_apply_eq_sum_words, ← Finset.sum_add_distrib]
  conv_rhs => rw [← coordinateExpansion_one (p m), coordinateExpansion_apply]
  apply Finset.sum_congr rfl
  intro w _
  unfold keptWordValue
  by_cases h : (List.ofFn w).count (wIdx N) + 0 ≤ (List.ofFn w).count (yIdx N)
  · have h' : ¬ (List.ofFn w).count (yIdx N) + 1 ≤ (List.ofFn w).count (wIdx N) := by omega
    dsimp only
    rw [if_pos h, if_neg h']
    ring
  · have h' : (List.ofFn w).count (yIdx N) + 1 ≤ (List.ofFn w).count (wIdx N) := by omega
    dsimp only
    rw [if_neg h, if_pos h']
    ring

/-- The splitting identity on a neighborhood of the origin. -/
theorem split_identity {F : Space (N + 2) → ℝ} {p : FormalMultilinearSeries ℝ (Space (N + 2)) ℝ}
    (hp : HasFPowerSeriesAt F p 0) :
    ∀ᶠ v in 𝓝 (0 : Space (N + 2)),
      F v = (splitSeries (yIdx N) (wIdx N) 0 p).sum (blowupMap (yIdx N) (wIdx N) v) +
        v (wIdx N) * (splitSeries (wIdx N) (yIdx N) 1 p).sum (blowupMap (wIdx N) (yIdx N) v) := by
  have hr := hp.radius_pos
  have h1 : ∀ᶠ v in 𝓝 (0 : Space (N + 2)), HasSum
      (fun m => keepSeries (yIdx N) (wIdx N) 0 p m (fun _ => v))
      ((keepSeries (yIdx N) (wIdx N) 0 p).sum v) := by
    simpa only [zero_add] using ((keepSeries (yIdx N) (wIdx N) 0 p).hasFPowerSeriesOnBall
      (keepSeries_radius_pos _ _ 0 p hr)).eventually_hasSum
  have h2 : ∀ᶠ v in 𝓝 (0 : Space (N + 2)), HasSum
      (fun m => keepSeries (wIdx N) (yIdx N) 1 p m (fun _ => v))
      ((keepSeries (wIdx N) (yIdx N) 1 p).sum v) := by
    simpa only [zero_add] using ((keepSeries (wIdx N) (yIdx N) 1 p).hasFPowerSeriesOnBall
      (keepSeries_radius_pos _ _ 1 p hr)).eventually_hasSum
  filter_upwards [hp.eventually_hasSum, h1, h2,
    split_series_pullback (yIdx_ne_wIdx N) 0 p hr,
    split_series_pullback (yIdx_ne_wIdx N).symm 1 p hr] with v hF hk1 hk2 hs1 hs2
  rw [zero_add] at hF
  have hsum := hk1.add hk2
  simp only [keep_add_keep] at hsum
  rw [hF.unique hsum, ← hs1, ← hs2, pow_zero, one_mul, pow_one]

/-- Splitting of the Taylor series (Lemma of §1.6 of Lion–Rolin).
Source: refs/lion-rolin-1997-aif-1583.txt:720–745. -/
theorem taylor_split_of_series {F : Space (N + 2) → ℝ} {U : Set (Space (N + 2))}
    (hF : AnalyticOnNhd ℝ F U) (hU : IsOpen U) (h0 : (0 : Space (N + 2)) ∈ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ G H : Space (N + 2) → ℝ,
      (∀ x : Space N, (∀ i, |x i| < ρ) → ∀ y w : ℝ, |y| < ρ → |w| < ρ →
        unsnoc2 x y w ∈ U) ∧
      (∀ x : Space N, (∀ i, |x i| < ρ) → ∀ y b : ℝ, |y| < ρ → |b| < ρ ^ 2 →
        AnalyticAt ℝ G (unsnoc2 x y b)) ∧
      (∀ x : Space N, (∀ i, |x i| < ρ) → ∀ b w : ℝ, |b| < ρ ^ 2 → |w| < ρ →
        AnalyticAt ℝ H (unsnoc2 x b w)) ∧
      ∀ x : Space N, (∀ i, |x i| < ρ) → ∀ y w : ℝ, |y| < ρ → |w| < ρ →
        F (unsnoc2 x y w) = G (unsnoc2 x y (y * w)) + w * H (unsnoc2 x (y * w) w) := by
  obtain ⟨p, hp⟩ := hF 0 h0
  have hr := hp.radius_pos
  set G := (splitSeries (yIdx N) (wIdx N) 0 p).sum
  set H := (splitSeries (wIdx N) (yIdx N) 1 p).sum
  have hGa : ∀ᶠ v in 𝓝 (0 : Space (N + 2)), AnalyticAt ℝ G v :=
    (((splitSeries (yIdx N) (wIdx N) 0 p).hasFPowerSeriesOnBall
      (splitSeries_radius_pos _ _ 0 p hr)).hasFPowerSeriesAt.analyticAt).eventually_analyticAt
  have hHa : ∀ᶠ v in 𝓝 (0 : Space (N + 2)), AnalyticAt ℝ H v :=
    (((splitSeries (wIdx N) (yIdx N) 1 p).hasFPowerSeriesOnBall
      (splitSeries_radius_pos _ _ 1 p hr)).hasFPowerSeriesAt.analyticAt).eventually_analyticAt
  have hall := ((hGa.and hHa).and (split_identity hp)).and (hU.mem_nhds h0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  set ρ := min (ε / 2) (1 / 2) with hρdef
  have hρ : 0 < ρ := lt_min (half_pos hε) (by norm_num)
  have hρε : ρ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hρ1 : ρ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith
  have hsub : ∀ {v : Space (N + 2)}, v ∈ Metric.ball (0 : Space (N + 2)) ρ →
      v ∈ Metric.ball (0 : Space (N + 2)) ε := fun hv =>
    Metric.ball_subset_ball hρε.le hv
  refine ⟨ρ, hρ, G, H, fun x hx y w hy hw => ?_, fun x hx y b hy hb => ?_,
    fun x hx b w hb hw => ?_, fun x hx y w hy hw => ?_⟩
  · exact (hball _ (hsub (unsnoc2_mem_ball hρ hx hy hw))).2
  · exact (hball _ (hsub (unsnoc2_mem_ball hρ hx hy (lt_of_lt_of_le hb hρ2)))).1.1.1
  · exact (hball _ (hsub (unsnoc2_mem_ball hρ hx (lt_of_lt_of_le hb hρ2) hw))).1.1.2
  · have h := (hball _ (hsub (unsnoc2_mem_ball hρ hx hy hw))).1.2
    rw [blowupMap_unsnoc2_yw, blowupMap_unsnoc2_wy, unsnoc2_wIdx] at h
    exact h

end Hilbert16.SetCells.Series
