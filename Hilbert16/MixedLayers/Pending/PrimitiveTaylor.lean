import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.Basic
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
/-!
# Taylor coefficients of the primitive along rays
-/

noncomputable section

namespace Hilbert16.MixedLayers

private lemma hasDerivAt_succ_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ (n + 1)) ((n + 1 : ℝ) * x ^ n) x := by
  induction n with
  | zero => simpa using (hasDerivAt_id' x)
  | succ n ih =>
    have h := ih.mul (hasDerivAt_id' x)
    convert h using 1
    · ext y
      change y ^ n * y * y = (y ^ n * y) * y
      ring
    · simp only [Nat.cast_add, Nat.cast_one, pow_succ]
      ring

private lemma intervalIntegral_pow_zero_one (n : ℕ) :
    ∫ s : ℝ in (0 : ℝ)..1, s ^ n = (1 : ℝ) / (n + 1) := by
  have hderiv (x : ℝ) :
      HasDerivAt (fun y : ℝ => y ^ (n + 1) / (n + 1 : ℝ)) (x ^ n) x := by
    convert (hasDerivAt_succ_pow n x).div_const (n + 1 : ℝ) using 1
    · field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun x _ => hderiv x)
    ((continuous_id.pow n).intervalIntegrable 0 1 :
      IntervalIntegrable (fun s : ℝ => s ^ n) MeasureTheory.volume 0 1)
  simpa using h

private lemma hasSum_intervalIntegral_power_series {g : ℂ → ℂ} {a : ℕ → ℂ}
    {R : ENNReal}
    (hR : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ a) 0 R)
    (v : ℂ) (hv : ENNReal.ofNNReal ‖v‖₊ < R) :
    HasSum (fun n => a n * v ^ n / (n + 1 : ℂ))
      (∫ s in (0 : ℝ)..1, g (v * (s : ℂ))) := by
  let F : ℕ → ℝ → ℂ := fun n s => a n * (v * (s : ℂ)) ^ n
  let B : ℕ → ℝ → ℝ := fun n _ => ‖a n‖ * ‖v‖ ^ n
  have hB : Summable (fun n => ‖a n‖ * ‖v‖ ^ n) := by
    have h := (FormalMultilinearSeries.ofScalars ℂ a).summable_norm_mul_pow
      (r := ‖v‖₊) (lt_of_lt_of_le hv hR.r_le)
    simpa [FormalMultilinearSeries.ofScalars_norm] using h
  have hmeas : ∀ n, MeasureTheory.AEStronglyMeasurable (F n)
      (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    intro n
    exact (by fun_prop : Continuous (F n)).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.uIoc (0 : ℝ) 1 →
      ‖F n s‖ ≤ B n s := by
    intro n
    filter_upwards [] with s
    intro hs
    have hs01 : 0 < s ∧ s ≤ 1 := by
      have hsIoc : s ∈ Set.Ioc (0 : ℝ) 1 := by
        simpa only [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hs
      exact hsIoc
    have hsabs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    dsimp [F, B]
    calc
      ‖a n * (v * (s : ℂ)) ^ n‖ = ‖a n‖ * ‖v‖ ^ n * |s| ^ n := by
        simp [norm_pow, mul_pow, mul_assoc]
      _ ≤ ‖a n‖ * ‖v‖ ^ n := by
        calc
          ‖a n‖ * ‖v‖ ^ n * |s| ^ n ≤ ‖a n‖ * ‖v‖ ^ n * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg s) hsabs) (by positivity)
          _ = ‖a n‖ * ‖v‖ ^ n := by simp
  have hbound_sum : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.uIoc (0 : ℝ) 1 →
      Summable (fun n => B n s) := by
    filter_upwards [] with s
    intro _
    simpa [B] using hB
  have hbound_int : IntervalIntegrable (fun s : ℝ => ∑' n, B n s)
      MeasureTheory.volume 0 1 := by
    change IntervalIntegrable (fun _ : ℝ => ∑' n, ‖a n‖ * ‖v‖ ^ n)
      MeasureTheory.volume 0 1
    exact (continuous_const : Continuous (fun _ : ℝ => ∑' n, ‖a n‖ * ‖v‖ ^ n))
      |>.intervalIntegrable 0 1
  have hlim : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.uIoc (0 : ℝ) 1 →
      HasSum (fun n => F n s) (g (v * (s : ℂ))) := by
    filter_upwards [] with s
    intro hs
    have hs01 : 0 < s ∧ s ≤ 1 := by
      have hsIoc : s ∈ Set.Ioc (0 : ℝ) 1 := by
        simpa only [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hs
      exact hsIoc
    have hsabs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hvs : ‖v * (s : ℂ)‖₊ ≤ ‖v‖₊ := by
      exact_mod_cast (show ‖v * (s : ℂ)‖ ≤ ‖v‖ by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_of_le_one_right (norm_nonneg v) hsabs)
    have hvz : ENNReal.ofNNReal ‖v * (s : ℂ)‖₊ < R :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hvs) hv
    have hvball : v * (s : ℂ) ∈ Metric.eball (0 : ℂ) R := by
      simpa [Metric.mem_eball, enorm_eq_nnnorm] using hvz
    have hsum := hR.hasSum hvball
    simpa [F, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hsum
  have hsumInt := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1) (F := F)
    (bound := B) (f := fun s => g (v * (s : ℂ))) hmeas hbound hbound_sum hbound_int hlim
  have hterm (n : ℕ) : ∫ s in (0 : ℝ)..1, F n s = a n * v ^ n / (n + 1 : ℂ) := by
    have hfun : (fun s : ℝ => F n s) = fun s : ℝ => (a n * v ^ n) * (s ^ n : ℂ) := by
      funext s
      simp [F, mul_pow, mul_assoc]
    have hInt : ∫ s in (0 : ℝ)..1, (s ^ n : ℂ) = ((1 : ℝ) / (n + 1) : ℂ) := by
      calc
        ∫ s in (0 : ℝ)..1, (s ^ n : ℂ) =
            ∫ s in (0 : ℝ)..1, ((s ^ n : ℝ) : ℂ) := by congr 1; funext s; simp
        _ = ((∫ s in (0 : ℝ)..1, s ^ n : ℝ) : ℂ) := intervalIntegral.integral_ofReal
        _ = _ := by rw [intervalIntegral_pow_zero_one]; push_cast; ring
    rw [hfun, intervalIntegral.integral_const_mul, hInt]
    simp [div_eq_mul_inv]
  convert hsumInt using 1
  · ext n
    exact (hterm n).symm

/- Proof sketch. Put `G v = v * ∫ s in 0..1, g (v * s)`. On a small ball `‖v‖ < ρ'` where `g`
is analytic (hence `g = ∑ a_k w^k` with a convergent power series, `HasFPowerSeriesOnBall`),
`∫₀¹ g(vs) ds = ∑ a_k v^k / (k+1)` (termwise integration, uniform convergence on `[0,1]`),
so `G v = ∑ a_k v^(k+1) / (k+1)`; hence `G` has a power series at `0` whose coefficients are
those of a primitive, and `iteratedDeriv (j+1) G 0 = j! a_j = iteratedDeriv j g 0`
(`HasFPowerSeriesAt` coefficients via `factorial_smul`). Alternatively show
`deriv G = g` near `0` (differentiation under the integral, `∫₀¹ (d/ds)(s g(vs)) ds = g v`) and
use `iteratedDeriv_succ'` with `Filter.EventuallyEq.iteratedDeriv_eq`. -/
/-- The `(j+1)`-th derivative at zero of the primitive `v ↦ v ∫₀¹ g(v s) ds` is the
`j`-th derivative of `g`. -/
theorem iteratedDeriv_succ_primitive {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (j : ℕ) :
    iteratedDeriv (j + 1) (fun v => v * ∫ s in (0 : ℝ)..1, g (v * (s : ℂ))) 0 =
      iteratedDeriv j g 0 := by
  let a : ℕ → ℂ := fun n => iteratedDeriv n g 0 / (n.factorial : ℂ)
  let b : ℕ → ℂ
    | 0 => 0
    | n + 1 => a n / (n + 1 : ℂ)
  let G : ℂ → ℂ := fun v => v * ∫ s in (0 : ℝ)..1, g (v * (s : ℂ))
  let q := FormalMultilinearSeries.ofScalars ℂ b
  have hgp : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    simpa [a] using hg.hasFPowerSeriesAt
  rcases hgp with ⟨R, hR⟩
  have hGpow : HasFPowerSeriesAt G q 0 := by
    apply (hasFPowerSeriesAt_iff).2
    filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hR.r_pos] with v hv
    have hvR : ENNReal.ofNNReal ‖v‖₊ < R := by
      simpa [Metric.mem_eball, enorm_eq_nnnorm] using hv
    have hIntegral := hasSum_intervalIntegral_power_series hR v hvR
    have htail : HasSum (fun n => v ^ (n + 1) * b (n + 1)) (G v) := by
      have hscaled := hIntegral.const_smul v
      convert hscaled using 1
      · ext n
        simp [b, smul_eq_mul, pow_succ]
        ring
    have htail' : HasSum (fun n => v ^ (n + 1) * b (n + 1))
        (G v - ∑ i ∈ Finset.range 1, v ^ i * b i) := by
      convert htail using 1
      simp [b]
    have hfull : HasSum (fun n => v ^ n * b n) (G v) := by
      simpa [b] using (hasSum_nat_add_iff' 1).mp htail'
    simpa [q, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add] using hfull
  rcases hGpow with ⟨S, hS⟩
  have hfact := hS.factorial_smul (1 : ℂ) (j + 1)
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hfact
  have hcoeff : ((j + 1).factorial : ℂ) * (a j / (j + 1 : ℂ)) =
      iteratedDeriv (j + 1) G 0 := by
    simpa [q, b, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hfact
  calc
    iteratedDeriv (j + 1) G 0 =
        ((j + 1).factorial : ℂ) * (a j / (j + 1 : ℂ)) := hcoeff.symm
    _ = iteratedDeriv j g 0 := by
      simp only [a]
      rw [Nat.factorial_succ]
      push_cast
      field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]

end Hilbert16.MixedLayers
