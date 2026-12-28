import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
/-! # The variable-rate kernel along one monotone leg -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set MeasureTheory

/- Proof sketch. Put `d = p' - p`, `γ τ = p + τ d`. Since `ε re d ≤ 0`, `re (-ε d) = |re d|`,
and `‖a γ + ε‖ ≤ 1/64` gives `re (a γ * d) ≥ |re d| - ‖d‖/64 ≥ (15/16) |re d|`. With
`HasDerivAt.comp` along the segment, `τ ↦ A (γ τ)` has derivative `a (γ τ) d`, so
`τ ↦ re A (γ τ)` is monotone (`monotoneOn_of_deriv_nonneg` on `[0, 1]`) and
`re (A p' - A (γ τ)) ≥ (15/16) (1 - τ) |re d|` (integrate, or the mean value inequality).
For the bound, `H p' - H p = ∫₀¹ exp (k A (γ τ)) F (γ τ) d` (`integral_eq_sub_of_hasDerivAt`;
`F` continuous on the segment, `A` continuous), hence
`‖exp (-k A p') (H p' - H p)‖ ≤ ∫₀¹ exp (-k (15/16) (1-τ) |re d|) M 4 |re d| ≤ (64/15) M / k`
(if `re d = 0` then `d = 0` and both sides vanish). -/
/-- Along a leg moving away from the starting vertex, with a rate function `a`
close to `-ε`, the real part of its primitive `A` increases, and a primitive of
`exp (k A) F` changes by at most `5 M / k` after multiplication by `exp (-k A)` at
the end of the leg. Source: `06-additive.tex:236–245,356–364`. -/
theorem fiber_leg_bound {Ω : Set ℂ} {a A F H : ℂ → ℂ} {ε k M : ℝ} (hε : ε = -1 ∨ ε = 1)
    (hk : 1 ≤ k) (ha : ∀ w ∈ Ω, ‖a w + ε‖ ≤ 1 / 64) (hA : ∀ w ∈ Ω, HasDerivAt A (a w) w)
    (hF : ContinuousOn F Ω)
    (hH : ∀ w ∈ Ω, HasDerivAt H (Complex.exp ((k : ℂ) * A w) * F w) w)
    {p p' : ℂ} (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, p + (τ : ℂ) * (p' - p) ∈ Ω)
    (hmono : ε * (p' - p).re ≤ 0) (hslope : ‖p' - p‖ ≤ 4 * |(p' - p).re|)
    (hM : ∀ τ ∈ Icc (0 : ℝ) 1, ‖F (p + (τ : ℂ) * (p' - p))‖ ≤ M) :
    (∀ τ ∈ Icc (0 : ℝ) 1, (A p).re ≤ (A (p + (τ : ℂ) * (p' - p))).re ∧
      (A (p + (τ : ℂ) * (p' - p))).re ≤ (A p').re) ∧
      ‖Complex.exp (-((k : ℂ) * A p')) * (H p' - H p)‖ ≤ 5 * M / k := by
  let d : ℂ := p' - p
  let R : ℝ := |d.re|
  let C : ℝ := (15 / 16) * R
  let γ : ℝ → ℂ := fun τ => p + (τ : ℂ) * d
  let f : ℝ → ℝ := fun τ => (A (γ τ)).re
  have hR_nonneg : 0 ≤ R := by simp [R]
  have hd_bound : ‖d‖ ≤ 4 * R := by simpa [d, R] using hslope
  have hγ_deriv (τ : ℝ) : HasDerivAt γ d τ := by
    have hbase : HasDerivAt (fun s : ℝ => (s : ℂ) * d) d τ := by
      simpa [mul_comm] using (((hasDerivAt_id (τ : ℂ)).const_mul d).comp_ofReal)
    change HasDerivAt (fun s : ℝ => p + (s : ℂ) * d) d τ
    exact hbase.const_add p
  have hγ_mem (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) : γ τ ∈ Ω := by
    simpa [γ, d] using hseg τ hτ
  have hAγ_deriv (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => A (γ s)) (a (γ τ) * d) τ := by
    have hc := (hA (γ τ) (hγ_mem τ hτ)).comp τ (hγ_deriv τ)
    simpa [Function.comp_def] using hc
  have hF_rate (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ‖a (γ τ) + (ε : ℂ)‖ ≤ 1 / 64 := by
    simpa [γ, d] using ha (γ τ) (hγ_mem τ hτ)
  have hsignal : -ε * d.re = R := by
    rcases hε with he | he
    · rw [he] at hmono ⊢
      have hdre : 0 ≤ d.re := by nlinarith
      simp [R, abs_of_nonneg hdre]
    · rw [he] at hmono ⊢
      have hdre : d.re ≤ 0 := by nlinarith
      simp [R, abs_of_nonpos hdre]
  have herror (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      |((a (γ τ) + (ε : ℂ)) * d).re| ≤ (1 / 16) * R := by
    calc
      |((a (γ τ) + (ε : ℂ)) * d).re| ≤ ‖(a (γ τ) + (ε : ℂ)) * d‖ :=
        Complex.abs_re_le_norm _
      _ = ‖a (γ τ) + (ε : ℂ)‖ * ‖d‖ := by rw [Complex.norm_mul]
      _ ≤ (1 / 64) * (4 * R) :=
        mul_le_mul (hF_rate τ hτ) hd_bound (norm_nonneg d) (by positivity)
      _ = (1 / 16) * R := by ring
  have hrate_deriv (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      C ≤ (a (γ τ) * d).re := by
    have hsplit : a (γ τ) * d =
        (a (γ τ) + (ε : ℂ)) * d - (ε : ℂ) * d := by ring
    have hreal : (((ε : ℂ) * d).re) = ε * d.re := by simp [Complex.mul_re]
    have herrlow : -(1 / 16 * R) ≤ ((a (γ τ) + (ε : ℂ)) * d).re :=
      (abs_le.mp (herror τ hτ)).1
    rw [hsplit, Complex.sub_re, hreal]
    dsimp [C]
    nlinarith [hsignal]
  have hf_deriv (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      HasDerivAt f ((a (γ τ) * d).re) τ := by
    have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hAγ_deriv τ hτ)
    simpa [f, Function.comp_def, Complex.reCLM_apply] using hc
  have hC_nonneg : 0 ≤ C := by positivity
  have hf_mono : MonotoneOn f (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · intro τ hτ
      exact (hf_deriv τ hτ).continuousAt.continuousWithinAt
    · intro τ hτ
      exact (hf_deriv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [(hf_deriv τ (interior_subset hτ)).deriv]
      exact hC_nonneg.trans (hrate_deriv τ (interior_subset hτ))
  let g : ℝ → ℝ := fun τ => f τ - C * τ
  have hg_deriv (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g ((a (γ τ) * d).re - C) τ := by
    have hid : HasDerivAt (fun s : ℝ => C * s) C τ := by
      simpa [mul_comm] using (hasDerivAt_id τ).const_mul C
    change HasDerivAt (fun s : ℝ => f s - C * s) ((a (γ τ) * d).re - C) τ
    exact (hf_deriv τ hτ).sub hid
  have hg_mono : MonotoneOn g (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · intro τ hτ
      exact (hg_deriv τ hτ).continuousAt.continuousWithinAt
    · intro τ hτ
      exact (hg_deriv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [(hg_deriv τ (interior_subset hτ)).deriv]
      have hh := hrate_deriv τ (interior_subset hτ)
      linarith
  have hγ_zero : γ 0 = p := by simp [γ]
  have hγ_one : γ 1 = p' := by
    dsimp [γ, d]
    ring
  have hf_zero : f 0 = (A p).re := by simp [f, hγ_zero]
  have hf_one : f 1 = (A p').re := by simp [f, hγ_one]
  have hfirst : ∀ τ ∈ Icc (0 : ℝ) 1,
      (A p).re ≤ (A (γ τ)).re ∧ (A (γ τ)).re ≤ (A p').re := by
    intro τ hτ
    have h := hf_mono (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1) hτ hτ.1
    have h' := hf_mono hτ (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1) hτ.2
    rw [hf_zero] at h
    rw [hf_one] at h'
    exact ⟨h, h'⟩
  have hgap (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      C * (1 - τ) ≤ f 1 - f τ := by
    have h := hg_mono hτ (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1) hτ.2
    dsimp [g] at h
    nlinarith
  have hM_nonneg : 0 ≤ M := by
    have h := hM 0 (by norm_num)
    exact le_trans (norm_nonneg _) h
  let q : ℝ → ℂ := fun τ => Complex.exp ((k : ℂ) * A (γ τ)) * F (γ τ) * d
  have hq_deriv (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => H (γ s)) (q τ) τ := by
    have hc := (hH (γ τ) (hγ_mem τ hτ)).comp τ (hγ_deriv τ)
    simpa [q, Function.comp_def] using hc
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun τ : ℝ => p + (τ : ℂ) * d) (Icc (0 : ℝ) 1)
    fun_prop
  have hAγ_cont : ContinuousOn (fun τ : ℝ => A (γ τ)) (Icc (0 : ℝ) 1) := by
    intro τ hτ
    exact (hAγ_deriv τ hτ).continuousAt.continuousWithinAt
  have hFγ_cont : ContinuousOn (fun τ : ℝ => F (γ τ)) (Icc (0 : ℝ) 1) :=
    hF.comp hγ_cont hγ_mem
  have hq_cont : ContinuousOn q (Icc (0 : ℝ) 1) := by
    dsimp [q]
    have hexp : ContinuousOn (fun τ : ℝ => Complex.exp ((k : ℂ) * A (γ τ)))
        (Icc (0 : ℝ) 1) := by
      exact Complex.continuous_exp.continuousOn.comp
        (continuousOn_const.mul hAγ_cont) (by intro τ hτ; exact Set.mem_univ _)
    exact (hexp.mul hFγ_cont).mul continuousOn_const
  have hq_int : IntervalIntegrable q volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hq_cont
  have hFTC : (∫ τ in (0 : ℝ)..1, q τ) = H p' - H p := by
    calc
      (∫ τ in (0 : ℝ)..1, q τ) = H (γ 1) - H (γ 0) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ hτ => by
            have ht : τ ∈ Icc (0 : ℝ) 1 := by
              simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hτ
            exact hq_deriv τ ht) hq_int]
      _ = H p' - H p := by rw [hγ_one, hγ_zero]
  by_cases hR_pos : 0 < R
  · let K : ℝ := k * C
    let D : ℝ := M * (4 * R)
    let G : ℝ → ℝ := fun τ => D * Real.exp (K * (τ - 1))
    have hk_pos : 0 < k := by linarith
    have hK_pos : 0 < K := by
      apply mul_pos hk_pos
      dsimp [C]
      positivity
    have hD_nonneg : 0 ≤ D := by
      dsimp [D]
      exact mul_nonneg hM_nonneg (mul_nonneg (by norm_num) hR_nonneg)
    have hpoint (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
        ‖Complex.exp (-((k : ℂ) * A p')) * q τ‖ ≤ G τ := by
      have harg : k * (f τ - f 1) ≤ K * (τ - 1) := by
        have hmul := mul_le_mul_of_nonneg_left (hgap τ hτ) (le_of_lt hk_pos)
        dsimp [f] at hmul ⊢
        dsimp [K, C] at hmul ⊢
        nlinarith [hmul]
      have hexp : Real.exp (k * (f τ - f 1)) ≤ Real.exp (K * (τ - 1)) :=
        (Real.exp_le_exp).2 harg
      have hprod : ‖F (γ τ)‖ * ‖d‖ ≤ D := by
        calc
          ‖F (γ τ)‖ * ‖d‖ ≤ M * (4 * R) :=
            mul_le_mul (hM τ hτ) hd_bound (norm_nonneg d) hM_nonneg
          _ = D := by rfl
      have hnorm : ‖Complex.exp (-((k : ℂ) * A p')) * q τ‖ =
          Real.exp (k * (f τ - f 1)) * (‖F (γ τ)‖ * ‖d‖) := by
        change ‖Complex.exp (-((k : ℂ) * A p')) *
            (Complex.exp ((k : ℂ) * A (γ τ)) * F (γ τ) * d)‖ = _
        have hre : -((k : ℂ) * A p').re + ((k : ℂ) * A (γ τ)).re =
            k * (f τ - f 1) := by
          simp [Complex.mul_re, f, hγ_one]
          ring
        calc
          _ = (Real.exp (-((k : ℂ) * A p').re) *
              Real.exp (((k : ℂ) * A (γ τ)).re)) * (‖F (γ τ)‖ * ‖d‖) := by
                simp only [Complex.norm_mul, Complex.norm_exp, mul_assoc]
                rfl
          _ = Real.exp (-((k : ℂ) * A p').re + ((k : ℂ) * A (γ τ)).re) *
              (‖F (γ τ)‖ * ‖d‖) := by rw [← Real.exp_add]
          _ = _ := by rw [hre]
      rw [hnorm]
      dsimp [G, D]
      calc
        Real.exp (k * (f τ - f 1)) * (‖F (γ τ)‖ * ‖d‖) ≤
            Real.exp (k * (f τ - f 1)) * (M * (4 * R)) := by
          exact mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg _)
        _ ≤ Real.exp (K * (τ - 1)) * (M * (4 * R)) :=
          mul_le_mul_of_nonneg_right hexp hD_nonneg
        _ = M * (4 * R) * Real.exp (K * (τ - 1)) := by ring
    have hleft_cont : ContinuousOn
        (fun τ : ℝ => Complex.exp (-((k : ℂ) * A p')) * q τ) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul hq_cont
    have hleft_int : IntervalIntegrable
        (fun τ : ℝ => Complex.exp (-((k : ℂ) * A p')) * q τ) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hleft_cont
    have hG_cont : ContinuousOn G (Icc (0 : ℝ) 1) := by
      dsimp [G]
      fun_prop
    have hG_int : IntervalIntegrable G volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hG_cont
    have hprim (τ : ℝ) :
        HasDerivAt (fun s : ℝ => Real.exp (K * (s - 1)) / K)
          (Real.exp (K * (τ - 1))) τ := by
      have hlin : HasDerivAt (fun s : ℝ => K * (s - 1)) K τ := by
        simpa [mul_comm] using (hasDerivAt_id τ).sub_const 1 |>.const_mul K
      simpa [ne_of_gt hK_pos] using
        (((Real.hasDerivAt_exp (K * (τ - 1))).comp τ hlin).div_const K)
    have hExpInt : (∫ τ in (0 : ℝ)..1, Real.exp (K * (τ - 1))) ≤ 1 / K := by
      have hexp_cont : ContinuousOn (fun τ : ℝ => Real.exp (K * (τ - 1))) (Set.uIcc 0 1) := by
        fun_prop
      have hexp_int : IntervalIntegrable (fun τ : ℝ => Real.exp (K * (τ - 1))) volume 0 1 :=
        ContinuousOn.intervalIntegrable hexp_cont
      have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ => hprim τ) hexp_int
      rw [hInt]
      have hnonneg : 0 ≤ Real.exp (-K) / K := div_nonneg (Real.exp_nonneg _) hK_pos.le
      have hzero : K * (0 - 1) = -K := by ring
      have hone : K * (1 - 1) = 0 := by ring
      rw [hone, hzero, Real.exp_zero]
      nlinarith
    have hG_bound : (∫ τ in (0 : ℝ)..1, G τ) ≤ D / K := by
      rw [show (∫ τ in (0 : ℝ)..1, G τ) =
        D * ∫ τ in (0 : ℝ)..1, Real.exp (K * (τ - 1)) by
          dsimp [G]
          rw [intervalIntegral.integral_const_mul]]
      calc
        D * (∫ τ in (0 : ℝ)..1, Real.exp (K * (τ - 1))) ≤ D * (1 / K) :=
          mul_le_mul_of_nonneg_left hExpInt hD_nonneg
        _ = D / K := by ring
    have hD_over_K : D / K = (64 / 15) * M / k := by
      dsimp [D, K, C]
      field_simp [ne_of_gt hR_pos, ne_of_gt hk_pos]
      ring
    have hnumeric : D / K ≤ 5 * M / k := by
      rw [hD_over_K]
      apply div_le_div_of_nonneg_right
      · nlinarith [hM_nonneg]
      · exact hk_pos.le
    have hnorm_bound :
        ‖Complex.exp (-((k : ℂ) * A p')) * (H p' - H p)‖ ≤ D / K := by
      calc
        ‖Complex.exp (-((k : ℂ) * A p')) * (H p' - H p)‖ =
            ‖∫ τ in (0 : ℝ)..1, Complex.exp (-((k : ℂ) * A p')) * q τ‖ := by
          rw [← hFTC, ← intervalIntegral.integral_const_mul]
        _ ≤ ∫ τ in (0 : ℝ)..1,
            ‖Complex.exp (-((k : ℂ) * A p')) * q τ‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
        _ ≤ ∫ τ in (0 : ℝ)..1, G τ := by
          have hleftnorm_int : IntervalIntegrable
              (fun τ : ℝ => ‖Complex.exp (-((k : ℂ) * A p')) * q τ‖) volume 0 1 := by
            apply ContinuousOn.intervalIntegrable
            have hncont := hleft_cont.norm
            simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hncont
          exact intervalIntegral.integral_mono_on (by norm_num) hleftnorm_int hG_int hpoint
        _ ≤ D / K := hG_bound
    exact ⟨hfirst, hnorm_bound.trans hnumeric⟩
  · have hR_zero : R = 0 := le_antisymm (le_of_not_gt hR_pos) hR_nonneg
    have hd_zero : d = 0 := by
      apply norm_eq_zero.mp
      have h : ‖d‖ ≤ 0 := by simpa [hR_zero] using hd_bound
      exact le_antisymm h (norm_nonneg d)
    have hp_eq : p' = p := by
      dsimp [d] at hd_zero
      exact sub_eq_zero.mp hd_zero
    have hzero : H p' - H p = 0 := by rw [hp_eq, sub_self]
    have hbound : 0 ≤ 5 * M / k := by
      have hk_pos : 0 < k := by linarith
      positivity
    rw [hzero, mul_zero, norm_zero]
    exact ⟨hfirst, hbound⟩

end Hilbert16.AdditiveA
