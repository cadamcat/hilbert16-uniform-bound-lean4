import Mathlib.Analysis.Complex.Liouville
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastInverseSlopeDisk
import Hilbert16.MixedLayers.FastRecipe
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Disk data give Gevrey-1 bounds of the inverse-slope coefficients with rate `6 / c`.
Source: `08-mixed.tex:1073–1137`. -/
theorem InverseSlopeDisk.gevrey {S : MixedSpec} {ι : Type} {d : ι → ℕ} {c rE rv reta : ℝ} {A : ι → ℝ}
    {f : ι → ℂ → FastEndpointOrdinaryPoint S → ℂ} (hc : 0 < c) (hD : InverseSlopeDisk S d c rE rv reta A f)
    (q : ℕ) (i : ι) (y : FastEndpointOrdinaryPoint S) (hy : y ∈ fastEndpointOrdinaryRoom S rv reta) :
    ‖iteratedDeriv q (fastInfinityExtension (fun z => f i z y)) 0 / (q.factorial : ℂ)‖ ≤
      (6 / c) ^ q * (q.factorial : ℝ) * (A i * Real.exp (((d i : ℝ) + 1) / 3)) := by
  classical
  rcases hD with ⟨hA, _, hanalytic, hbound⟩
  obtain ⟨g, hg, hidentity⟩ := hanalytic i
  let ρ : ℝ := c / ((d i : ℝ) + 1)
  let R : ℝ := ρ / 2
  let n : ℝ := (d i : ℝ) + 1
  let f₀ : ℂ → ℂ := fun z => f i z y
  let G : ℂ → ℂ := fun h => g (h, y)
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hR : 0 < R := by
    dsimp [R]
    positivity
  have hRlt : R < ρ := by
    dsimp [R]
    linarith
  have hn : 0 < n := by
    dsimp [n]
    positivity
  have hball (z : ℂ) (hz : ‖z‖ ≤ R) : z ∈ Metric.ball (0 : ℂ) ρ := by
    change dist z (0 : ℂ) < ρ
    simpa only [dist_zero_right] using lt_of_le_of_lt hz hRlt
  have hcont0 : ContinuousAt G 0 := by
    have hpoint : AnalyticAt ℂ g (0, y) :=
      hg (0, y) ⟨Metric.mem_ball_self hρ, hy⟩
    have hmap : AnalyticAt ℂ (fun h : ℂ => (h, y)) 0 := by fun_prop
    exact (AnalyticAt.comp (g := g) (f := fun h : ℂ => (h, y)) hpoint hmap).continuousAt
  have hEq : (fun z : ℂ => f₀ z⁻¹) =ᶠ[𝓝[≠] (0 : ℂ)] G := by
    have hsmall : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball 0 ρ :=
      Filter.Eventually.filter_mono inf_le_left (Metric.ball_mem_nhds 0 hρ)
    filter_upwards [hsmall, eventually_mem_nhdsWithin] with z hz hne
    have hz0 : z ≠ 0 := by simpa using hne
    exact (hidentity z y hz hz0 hy).symm
  have hlim : Filter.limUnder (𝓝[≠] (0 : ℂ)) (fun z => f₀ z⁻¹) = g (0, y) := by
    have htend : Tendsto (fun z : ℂ => f₀ z⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 (g (0, y))) :=
      hcont0.tendsto.mono_left inf_le_left |>.congr' hEq.symm
    exact htend.limUnder_eq
  have hext : fastInfinityExtension f₀ =ᶠ[𝓝 (0 : ℂ)] G := by
    filter_upwards [Metric.ball_mem_nhds 0 hρ] with h hh
    by_cases h0 : h = 0
    · subst h
      have hzero : fastInfinityExtension f₀ 0 = g (0, y) := by
        simpa [fastInfinityExtension, f₀] using hlim
      simpa [G] using hzero
    · have hnonzero : fastInfinityExtension f₀ h = f₀ h⁻¹ := by
        simp [fastInfinityExtension, h0]
      rw [hnonzero]
      exact (hidentity h y hh h0 hy).symm
  have hderiv :
      iteratedDeriv q (fastInfinityExtension f₀) 0 = iteratedDeriv q G 0 :=
    hext.iteratedDeriv_eq q
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖G z‖ ≤ A i := by
    intro z hz
    have hzR : ‖z‖ = R := by
      change dist z (0 : ℂ) = R at hz
      simpa only [dist_zero_right] using hz
    have hz0 : z ≠ 0 := by
      intro hz0
      have hnorm : ‖z‖ = 0 := by simp [hz0]
      rw [hzR] at hnorm
      exact (ne_of_gt hR) hnorm
    have hident := hidentity z y (hball z hzR.le) hz0 hy
    change ‖g (z, y)‖ ≤ A i
    rw [hident]
    exact hbound i z y (hball z hzR.le) hz0 hy
  have hcauchy : ‖iteratedDeriv q G 0‖ ≤ (q.factorial : ℝ) * A i / R ^ q := by
    have hGan : ∀ h ∈ Metric.ball (0 : ℂ) ρ, AnalyticAt ℂ G h := by
      intro h hh
      have hpoint : AnalyticAt ℂ g (h, y) := hg (h, y) ⟨hh, hy⟩
      have hmap : AnalyticAt ℂ (fun h' : ℂ => (h', y)) h := by fun_prop
      exact AnalyticAt.comp (g := g) (f := fun h' : ℂ => (h', y)) hpoint hmap
    have hdiffCl : DiffContOnCl ℂ G (Metric.ball (0 : ℂ) R) := by
      refine ⟨fun h hh => ?_, ?_⟩
      · exact (hGan h (Metric.ball_subset_ball hRlt.le hh)).differentiableAt.differentiableWithinAt
      · rw [closure_ball _ hR.ne']
        intro h hh
        exact (hGan h (hball h (mem_closedBall_zero_iff.mp hh))).continuousAt.continuousWithinAt
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le q hR hdiffCl hsphere
  have hcoeff : ‖iteratedDeriv q G 0 / (q.factorial : ℂ)‖ ≤ A i / R ^ q := by
    rw [norm_div, Complex.norm_natCast]
    have hfac : 0 < (q.factorial : ℝ) := by positivity
    rw [div_le_iff₀ hfac]
    calc
      ‖iteratedDeriv q G 0‖ ≤ (q.factorial : ℝ) * A i / R ^ q := hcauchy
      _ = A i / R ^ q * (q.factorial : ℝ) := by ring
  have hRvalue : R = c / (2 * n) := by
    dsimp [R, ρ, n]
    have hdpos : (0 : ℝ) < (d i : ℝ) + 1 := by positivity
    field_simp [ne_of_gt hdpos]
  have hRinv : R⁻¹ = 2 * n / c := by
    rw [hRvalue]
    field_simp [ne_of_gt hc, ne_of_gt hn]
  have hfac : 0 < (q.factorial : ℝ) := by positivity
  have hexp := Real.pow_div_factorial_le_exp (x := n / 3) (by positivity) q
  have hpow : n ^ q ≤ (3 : ℝ) ^ q * (q.factorial : ℝ) * Real.exp (n / 3) := by
    have hpow' : (n / 3) ^ q ≤ Real.exp (n / 3) * (q.factorial : ℝ) :=
      (div_le_iff₀ hfac).mp hexp
    calc
      n ^ q = 3 ^ q * (n / 3) ^ q := by
        have heq : n = 3 * (n / 3) := by ring
        calc
          n ^ q = (3 * (n / 3)) ^ q := congrArg (fun x : ℝ => x ^ q) heq
          _ = 3 ^ q * (n / 3) ^ q := by rw [mul_pow]
      _ ≤ 3 ^ q * (Real.exp (n / 3) * (q.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow' (by positivity)
      _ = 3 ^ q * (q.factorial : ℝ) * Real.exp (n / 3) := by ring
  have hsplit : (2 * n / c) ^ q = (2 / c) ^ q * n ^ q := by
    have heq : 2 * n / c = (2 / c) * n := by
      field_simp [ne_of_gt hc]
    rw [heq, mul_pow]
  have hstep : (2 / c) ^ q * n ^ q ≤ (2 / c) ^ q *
      ((3 : ℝ) ^ q * (q.factorial : ℝ) * Real.exp (n / 3)) :=
    mul_le_mul_of_nonneg_left hpow (pow_nonneg (by positivity) q)
  have hconstant : (6 : ℝ) / c = (2 / c) * 3 := by
    field_simp [ne_of_gt hc]
    norm_num
  calc
    ‖iteratedDeriv q (fastInfinityExtension (fun z => f i z y)) 0 /
        (q.factorial : ℂ)‖ = ‖iteratedDeriv q G 0 / (q.factorial : ℂ)‖ := by
          rw [hderiv]
    _ ≤ A i / R ^ q := hcoeff
    _ = A i * (2 * n / c) ^ q := by
          rw [div_eq_mul_inv, ← inv_pow, hRinv]
    _ = A i * ((2 / c) ^ q * n ^ q) := by rw [hsplit]
    _ ≤ A i * ((2 / c) ^ q *
          ((3 : ℝ) ^ q * (q.factorial : ℝ) * Real.exp (n / 3))) :=
          mul_le_mul_of_nonneg_left hstep (hA i)
    _ = (6 / c) ^ q * (q.factorial : ℝ) * (A i * Real.exp (n / 3)) := by
          rw [hconstant, mul_pow]
          ring

end Hilbert16.MixedLayers
