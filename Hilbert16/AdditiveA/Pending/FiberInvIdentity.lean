import Mathlib.Analysis.Complex.TaylorSeries
import Hilbert16.AdditiveA.FormalTransform
import Hilbert16.AdditiveA.Pending.PowerSeriesFacts
import Hilbert16.AdditiveA.Pending.CoefficientCauchy
/-! # The normalized inverse of `u ∂_u - 1` -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric

/-- The coefficients of the normalized inverse of `u ∂_u - 1` from order two on. -/
private def fiberInvCoeff (F : ℂ → ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 0
  | (m + 2) => iteratedDeriv (m + 2) F 0 / ((m + 2).factorial : ℂ) / ((m + 1 : ℕ) : ℂ)

private theorem taylor_hasSum {F : ℂ → ℂ} {ρ : ℝ} (hF : DifferentiableOn ℂ F (ball 0 ρ))
    {u : ℂ} (hu : ‖u‖ < ρ) :
    HasSum (fun m => iteratedDeriv m F 0 / (m.factorial : ℂ) * u ^ m) (F u) := by
  have h := Complex.hasSum_taylorSeries_on_ball hF (z := u) (by simpa using hu)
  convert h using 1
  funext n
  simp only [sub_zero, smul_eq_mul]
  ring

private theorem fiberInv_coeff_summable {F : ℂ → ℂ} {ρ : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 ρ)) {r : ℝ} (hr : 0 < r) (hrρ : r < ρ) :
    Summable (fun m => ‖fiberInvCoeff F m‖ * r ^ m) := by
  obtain ⟨r₀, hr₀def⟩ : ∃ r₀ : ℝ, r₀ = (r + ρ) / 2 := ⟨_, rfl⟩
  have hr₀ : 0 < r₀ := by rw [hr₀def]; linarith
  have hr₀ρ : r₀ < ρ := by rw [hr₀def]; linarith
  have hrr₀ : r < r₀ := by rw [hr₀def]; linarith
  obtain ⟨B, hB⟩ : ∃ B, ∀ u ∈ closedBall (0 : ℂ) r₀, ‖F u‖ ≤ B :=
    (isCompact_closedBall 0 r₀).exists_bound_of_continuousOn
      (hF.continuousOn.mono (closedBall_subset_ball hr₀ρ))
  have hc : ∀ m, ‖iteratedDeriv m F 0 / (m.factorial : ℂ)‖ ≤ B / r₀ ^ m := fun m =>
    norm_coeff_le_of_hasSum (D := F) hr₀ hr₀ρ (fun u hu => taylor_hasSum hF hu)
      (fun u hu => hB u (by simpa using hu)) m
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp [hr₀.le]))
  have hq0 : 0 ≤ r / r₀ := div_nonneg hr.le hr₀.le
  have hq1 : r / r₀ < 1 := (div_lt_one hr₀).mpr hrr₀
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left B)
  have ht : ‖fiberInvCoeff F m‖ ≤ B / r₀ ^ m := by
    rcases m with _ | _ | m
    · simp only [fiberInvCoeff, norm_zero]; positivity
    · simp only [fiberInvCoeff, norm_zero]; positivity
    · simp only [fiberInvCoeff]
      rw [norm_div]
      have h1 : 1 ≤ ‖((m + 1 : ℕ) : ℂ)‖ := by
        rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos m
      exact (div_le_self (norm_nonneg _) h1).trans (hc (m + 2))
  calc ‖fiberInvCoeff F m‖ * r ^ m ≤ B / r₀ ^ m * r ^ m :=
        mul_le_mul_of_nonneg_right ht (by positivity)
    _ = B * (r / r₀) ^ m := by rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]

/- Proof sketch. On `ball 0 ρ`, `F u = ∑ c_m u ^ m` with `c_m = iteratedDeriv m F 0 / m!`
(analytic on the disk, `Complex.hasSum_taylorSeries_on_ball` or `cauchyPowerSeries`), and the
series `∑_{m≥2} c_m / (m - 1) u ^ m` converges on the same disk (coefficients `O (ρ'^(-m))` for
every `ρ' < ρ`). Differentiate termwise (`power_series_facts`-type argument, or
`HasFPowerSeriesOnBall.hasSum_derivSeries`): `u (fiberInv F)' u - fiberInv F u
= ∑_{m≥2} (m / (m - 1) - 1 / (m - 1)) c_m u ^ m + F 0 = F u - c_1 u`, with `c_1 = deriv F 0`.
At `u = 0`: `fiberInv F 0 = -F 0`, and the derivative at `0` is `0` (the series starts at
`u ^ 2`). -/
/-- On a disk where `F` is analytic, `fiberInv F` is analytic, inverts
`u ∂_u - 1` up to the linear term of `F`, takes the value `-F 0` at the
center and has derivative zero there. -/
theorem fiberInv_identity {F : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : DifferentiableOn ℂ F (ball 0 ρ)) :
    DifferentiableOn ℂ (fiberInv F) (ball 0 ρ) ∧
      (∀ u ∈ ball (0 : ℂ) ρ, u * deriv (fiberInv F) u - fiberInv F u = F u - deriv F 0 * u) ∧
      fiberInv F 0 = -F 0 ∧ deriv (fiberInv F) 0 = 0 := by
  set t := fiberInvCoeff F with htdef
  set S : ℂ → ℂ := fun u => ∑' j, t j * u ^ j with hSdef
  set S' : ℂ → ℂ := fun u => ∑' m, ((m + 1 : ℕ) : ℂ) * t (m + 1) * u ^ m with hS'def
  have ht0 : t 0 = 0 := rfl
  have ht1 : t 1 = 0 := rfl
  -- local facts at a point of the disk
  have hloc : ∀ u ∈ ball (0 : ℂ) ρ, HasSum (fun m => t m * u ^ m) (S u) ∧
      HasDerivAt S (S' u) u ∧ HasSum (fun m => ((m + 1 : ℕ) : ℂ) * t (m + 1) * u ^ m) (S' u) := by
    intro u hu
    obtain ⟨r, hur, hrρ⟩ := exists_between (mem_ball_zero_iff.mp hu)
    have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hur
    obtain ⟨hsum, -, hder⟩ := power_series_facts hr (fiberInv_coeff_summable hF hr hrρ)
    have hu' : u ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr hur
    exact ⟨hsum u hu', (hder u hu').1, (hder u hu').2⟩
  have hrep : ∀ u ∈ ball (0 : ℂ) ρ, fiberInv F u = -F 0 + S u := by
    intro u hu
    have h2 := (hasSum_nat_add_iff' 2).mpr (hloc u hu).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ht0, ht1, zero_mul, add_zero,
      sub_zero] at h2
    show -F 0 + ∑' m, t (m + 2) * u ^ (m + 2) = _
    rw [h2.tsum_eq]
  have hball : ∀ u ∈ ball (0 : ℂ) ρ, ball (0 : ℂ) ρ ∈ nhds u := fun u hu =>
    isOpen_ball.mem_nhds hu
  have hderiv : ∀ u ∈ ball (0 : ℂ) ρ, HasDerivAt (fiberInv F) (S' u) u := by
    intro u hu
    have h := ((hloc u hu).2.1).const_add (-F 0)
    exact h.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hball u hu) hrep)
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  refine ⟨fun u hu => (hderiv u hu).differentiableAt.differentiableWithinAt, ?_, ?_, ?_⟩
  · intro u hu
    rw [(hderiv u hu).deriv, hrep u hu]
    obtain ⟨hS, -, hS'⟩ := hloc u hu
    -- `u S' u = ∑ k t_k u ^ k`
    set g : ℕ → ℂ := fun k => (k : ℂ) * t k * u ^ k with hgdef
    have hg : HasSum g (u * S' u) := by
      have h1 := hS'.mul_left u
      have h2 : HasSum (fun n => g (n + 1)) (u * S' u - ∑ i ∈ Finset.range 1, g i) := by
        simp only [Finset.sum_range_one, hgdef, Nat.cast_zero, zero_mul, sub_zero]
        convert h1 using 1
        funext n
        push_cast
        ring
      exact (hasSum_nat_add_iff' 1).mp h2
    have he := hg.sub hS
    have he2 := (hasSum_nat_add_iff' 2).mpr he
    have hc2 := (hasSum_nat_add_iff' 2).mpr (taylor_hasSum hF (mem_ball_zero_iff.mp hu))
    have hfun : (fun n => g (n + 2) - t (n + 2) * u ^ (n + 2)) =
        (fun n => iteratedDeriv (n + 2) F 0 / ((n + 2).factorial : ℂ) * u ^ (n + 2)) := by
      funext n
      simp only [hgdef, htdef, fiberInvCoeff]
      have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      push_cast at hn ⊢
      field_simp
      ring
    rw [hfun] at he2
    have heq := he2.unique hc2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hgdef, ht0, ht1, Nat.cast_zero,
      Nat.cast_one, zero_mul, mul_zero, sub_zero, zero_add, iteratedDeriv_zero,
      iteratedDeriv_one, Nat.factorial_zero, Nat.factorial_one, div_one, pow_zero, pow_one,
      mul_one, one_mul, sub_self] at heq
    linear_combination heq
  · have h := hrep 0 h0mem
    rw [h]
    simp only [hSdef]
    rw [tsum_eq_single 0 (fun j hj => by simp [zero_pow hj])]
    simp [ht0]
  · rw [(hderiv 0 h0mem).deriv]
    simp only [hS'def]
    rw [tsum_eq_single 0 (fun j hj => by simp [zero_pow hj])]
    simp [ht1]

end Hilbert16.AdditiveA
