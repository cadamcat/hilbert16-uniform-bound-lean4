import Mathlib.Analysis.Complex.Liouville
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastInverseSlopeNormal
import Hilbert16.MixedLayers.FastRecipe
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- A family that extends analytically in the inverse slope on disks of radius proportional to the
reciprocal of the degree, with bounds there that remain summable after any polynomial factor in the
degree, is inverse-slope normal (Cauchy estimates on those disks).
Source: `08-mixed.tex:1094–1118,1130–1135`. -/
private theorem iteratedDeriv_eq_of_eventuallyEq_nhds {f g : ℂ → ℂ} {x : ℂ}
    (p : ℕ) (hfg : f =ᶠ[𝓝 x] g) : iteratedDeriv p f x = iteratedDeriv p g x := by
  have hiter : ∀ n : ℕ, iteratedDeriv n f =ᶠ[𝓝 x] iteratedDeriv n g := by
    intro n
    induction n with
    | zero => simpa using hfg
    | succ n ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      exact ih.deriv
  exact (hiter p).eq_of_nhds

theorem InverseSlopeNormal.of_disk_bounds (S : MixedSpec) {ι : Type} (d : ι → ℕ) {rE rv reta c : ℝ}
    (hc : 0 < c) (f : ι → ℂ → FastEndpointOrdinaryPoint S → ℂ) (A : ι → ℝ) (hA : ∀ i, 0 ≤ A i)
    (hgerm : ∀ i, ∃ g : ℂ × FastEndpointOrdinaryPoint S → ℂ,
      AnalyticOnNhd ℂ g
        (Metric.ball (0 : ℂ) (c / ((d i : ℝ) + 1)) ×ˢ fastEndpointOrdinaryRoom S rv reta) ∧
      ∀ h y, h ∈ Metric.ball (0 : ℂ) (c / ((d i : ℝ) + 1)) → h ≠ 0 →
        y ∈ fastEndpointOrdinaryRoom S rv reta → g (h, y) = f i h⁻¹ y)
    (hbound : ∀ i h y, h ∈ Metric.ball (0 : ℂ) (c / ((d i : ℝ) + 1)) → h ≠ 0 →
      y ∈ fastEndpointOrdinaryRoom S rv reta → ‖f i h⁻¹ y‖ ≤ A i)
    (hsum : ∀ p : ℕ, Summable (fun i => A i * ((d i : ℝ) + 1) ^ p * rE ^ d i)) :
    InverseSlopeNormal S d rE rv reta f := by
  refine ⟨?_, ?_⟩
  · intro i
    let rho : ℝ := c / ((d i : ℝ) + 1)
    have hrho : 0 < rho := by dsimp [rho]; positivity
    obtain ⟨g, hg, hgeq⟩ := hgerm i
    exact ⟨rho, hrho, g, hg, hgeq⟩
  · intro p
    let B : ι → ℝ := fun i => A i * ((2 / c) ^ p * ((d i : ℝ) + 1) ^ p)
    refine ⟨B, ?_, ?_, ?_⟩
    · intro i
      dsimp [B]
      apply mul_nonneg (hA i)
      apply mul_nonneg
      · exact pow_nonneg (div_nonneg (by norm_num) hc.le) p
      · exact pow_nonneg (by positivity) p
    · have hscaled := (hsum p).mul_left ((2 / c) ^ p)
      have heq : (fun i => B i * rE ^ d i) =
          fun i => (2 / c) ^ p * (A i * ((d i : ℝ) + 1) ^ p * rE ^ d i) := by
        funext i
        dsimp [B]
        ring
      rw [heq]
      exact hscaled
    · intro i y hy
      let rho : ℝ := c / ((d i : ℝ) + 1)
      have hrho : 0 < rho := by dsimp [rho]; positivity
      obtain ⟨g, hg, hgeq⟩ := hgerm i
      let G : ℂ → ℂ := fun z => g (z, y)
      have hGanalytic : AnalyticAt ℂ G 0 := by
        exact (AnalyticAt.comp (g := g) (f := fun z : ℂ => (z, y))
          (hg (0, y) ⟨Metric.mem_ball_self hrho, hy⟩)
          (analyticAt_id.prod analyticAt_const))
      have hGtendsto : Tendsto G (𝓝[≠] (0 : ℂ)) (𝓝 (G 0)) :=
        hGanalytic.continuousAt.tendsto.mono_left inf_le_left
      have hball : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) rho :=
        Filter.Eventually.filter_mono inf_le_left
          (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hrho) fun _ hz => hz)
      have hpunct : (fun z : ℂ => f i z⁻¹ y) =ᶠ[𝓝[≠] (0 : ℂ)] G := by
        filter_upwards [eventually_mem_nhdsWithin, hball] with z hne hz
        have hne0 : z ≠ (0 : ℂ) := by simpa using hne
        change f i z⁻¹ y = g (z, y)
        exact (hgeq z y hz hne0 hy).symm
      have hlim : Filter.limUnder (𝓝[≠] (0 : ℂ)) (fun z : ℂ => f i z⁻¹ y) = G 0 :=
        (hGtendsto.congr' hpunct.symm).limUnder_eq
      have hext : fastInfinityExtension (fun z : ℂ => f i z y) =ᶠ[𝓝 (0 : ℂ)] G := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hrho] with z hz
        by_cases hz0 : z = 0
        · subst z
          simpa [fastInfinityExtension, G] using hlim
        · simp only [fastInfinityExtension, if_neg hz0]
          change f i z⁻¹ y = g (z, y)
          exact (hgeq z y hz hz0 hy).symm
      have hjet : iteratedDeriv p (fastInfinityExtension (fun z : ℂ => f i z y)) 0 =
          iteratedDeriv p G 0 := iteratedDeriv_eq_of_eventuallyEq_nhds p hext
      have hR : 0 < rho / 2 := by positivity
      have hdiff : DifferentiableOn ℂ G (closure (Metric.ball (0 : ℂ) (rho / 2))) := by
        rw [closure_ball _ hR.ne']
        intro z hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        have hzrho : z ∈ Metric.ball (0 : ℂ) rho := by
          rw [Metric.mem_ball, dist_zero_right]
          linarith
        have hzAnalytic : AnalyticAt ℂ G z :=
          AnalyticAt.comp (g := g) (f := fun w : ℂ => (w, y))
            (hg (z, y) ⟨hzrho, hy⟩) (analyticAt_id.prod analyticAt_const)
        exact hzAnalytic.differentiableAt.differentiableWithinAt
      have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) (rho / 2), ‖G z‖ ≤ A i := by
        intro z hz
        rw [mem_sphere_zero_iff_norm] at hz
        have hzne : z ≠ (0 : ℂ) := by
          intro heq
          subst z
          have hzero : rho / 2 = 0 := by simpa using hz.symm
          exact (ne_of_gt hR) hzero
        have hzrho : z ∈ Metric.ball (0 : ℂ) rho := by
          rw [Metric.mem_ball, dist_zero_right]
          linarith
        simpa only [G, hgeq z y hzrho hzne hy] using hbound i z y hzrho hzne hy
      have hcauchy : ‖iteratedDeriv p G 0‖ ≤
          (p.factorial : ℝ) * A i / (rho / 2) ^ p := by
        simpa using
          Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le p hR
            hdiff.diffContOnCl hsphere
      have hfac : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast p.factorial_pos
      have hscale : (rho / 2)⁻¹ = (2 / c) * ((d i : ℝ) + 1) := by
        dsimp [rho]
        have hd : (d i : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      have hscalePow : ((rho / 2) ^ p)⁻¹ = (2 / c) ^ p * ((d i : ℝ) + 1) ^ p := by
        rw [← inv_pow, hscale, mul_pow]
      rw [hjet, norm_div, Complex.norm_natCast, div_le_iff₀ hfac]
      calc
        ‖iteratedDeriv p G 0‖ ≤ (p.factorial : ℝ) * A i / (rho / 2) ^ p := hcauchy
        _ = B i * (p.factorial : ℝ) := by
          rw [div_eq_mul_inv, hscalePow]
          dsimp [B]
          ring

end Hilbert16.MixedLayers
