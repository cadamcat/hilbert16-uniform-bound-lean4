import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastInverseSlopeDisk
import Hilbert16.MixedLayers.FastRecipe
/-!
# Taylor remainder of a disk family in the inverse slope

A member of a family with inverse-slope disk data, read at an inverse slope `h` within a quarter of its disk radius,
differs from its Taylor polynomial of degree below `Q` in `h` by at most `2 A (1/2)^Q`, `A` its bound on the disk.
Source: `08-mixed.tex:755–760` (for small tree degree the coefficient disk is larger than the used `h` by a fixed factor;
the Taylor remainder is exponentially small in the truncation degree).
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/- Proof sketch. As in `InverseSlopeDisk.gevrey` (Weighted/Pending/InverseSlopeDiskGevrey.lean), with `ρ := c / (d i + 1)`
and `G h := g (h, y)` for the germ `g` of `hD.2.2.1 i`: `G` is analytic on `ball 0 ρ`, `fastInfinityExtension (fun z => f i z y)`
agrees with `G` near `0` (copy the `hlim`/`hext` steps), so the coefficients in the sum are `iteratedDeriv q G 0 / q!`
(`Filter.EventuallyEq.iteratedDeriv_eq`), and `f i h⁻¹ y = G h` (`h ≠ 0`, `h ∈ ball 0 ρ`). The Cauchy estimate on the
sphere of radius `ρ / 2` (`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`, bound `A i` from `hD.2.2.2`) gives
`‖iteratedDeriv q G 0 / q!‖ ≤ A i (2 / ρ)^q`. `Complex.hasSum_taylorSeries_on_ball` (with `G` differentiable on `ball 0 ρ`)
gives `G h = ∑' q, (q!)⁻¹ • h^q • iteratedDeriv q G 0`; subtract the first `Q` terms (`sum_add_tsum_nat_add`), and bound the
rest by `∑_{q ≥ Q} A i (2 ‖h‖ / ρ)^q ≤ A i ∑_{q ≥ Q} (1/2)^q = 2 A i (1/2)^Q` since `2 ‖h‖ / ρ ≤ 1/2`
(`tsum_geometric_two'`-type bounds, `tsum_le_tsum`). -/
/-- The Taylor remainder in the inverse slope of a disk family, at a quarter of the disk radius, is at most
`2 A (1/2)^Q`. -/
theorem InverseSlopeDisk.taylor_remainder {S : MixedSpec} {ι : Type} {d : ι → ℕ} {c rE rv reta : ℝ}
    {A : ι → ℝ} {f : ι → ℂ → FastEndpointOrdinaryPoint S → ℂ} (hc : 0 < c)
    (hD : InverseSlopeDisk S d c rE rv reta A f) (i : ι) (y : FastEndpointOrdinaryPoint S)
    (hy : y ∈ fastEndpointOrdinaryRoom S rv reta) (h : ℂ) (hh0 : h ≠ 0)
    (hh : ‖h‖ ≤ c / (4 * ((d i : ℝ) + 1))) (Q : ℕ) :
    ‖f i h⁻¹ y - ∑ q ∈ Finset.range Q,
        iteratedDeriv q (fastInfinityExtension (fun z => f i z y)) 0 / (q.factorial : ℂ) * h ^ q‖ ≤
      2 * A i * (1 / 2) ^ Q := by
  classical
  rcases hD with ⟨hA, _, hanalytic, hbound⟩
  obtain ⟨g, hg, hidentity⟩ := hanalytic i
  let ρ : ℝ := c / ((d i : ℝ) + 1)
  let R : ℝ := ρ / 2
  let n : ℝ := (d i : ℝ) + 1
  let f₀ : ℂ → ℂ := fun z => f i z y
  let G : ℂ → ℂ := fun z => g (z, y)
  let a : ℕ → ℂ := fun q =>
    iteratedDeriv q G 0 / (q.factorial : ℂ) * h ^ q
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
  have hhball : h ∈ Metric.ball (0 : ℂ) ρ := by
    change dist h (0 : ℂ) < ρ
    rw [dist_zero_right]
    calc
      ‖h‖ ≤ c / (4 * ((d i : ℝ) + 1)) := hh
      _ < ρ := by
        dsimp [ρ]
        have hn' : 0 < (d i : ℝ) + 1 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hn']
        nlinarith [hc, hn']
  have hball (z : ℂ) (hz : ‖z‖ ≤ R) : z ∈ Metric.ball (0 : ℂ) ρ := by
    change dist z (0 : ℂ) < ρ
    rw [dist_zero_right]
    exact lt_of_le_of_lt hz hRlt
  have hcont0 : ContinuousAt G 0 := by
    have hpoint : AnalyticAt ℂ g (0, y) :=
      hg (0, y) ⟨Metric.mem_ball_self hρ, hy⟩
    have hmap : AnalyticAt ℂ (fun z : ℂ => (z, y)) 0 := by fun_prop
    exact (AnalyticAt.comp (g := g) (f := fun z : ℂ => (z, y)) hpoint hmap).continuousAt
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
    filter_upwards [Metric.ball_mem_nhds 0 hρ] with z hz
    by_cases hz0 : z = 0
    · subst z
      have hzero : fastInfinityExtension f₀ 0 = g (0, y) := by
        simpa [fastInfinityExtension, f₀] using hlim
      simpa [G] using hzero
    · have hnonzero : fastInfinityExtension f₀ z = f₀ z⁻¹ := by
        simp [fastInfinityExtension, f₀, hz0]
      rw [hnonzero]
      exact (hidentity z y hz hz0 hy).symm
  have hderiv (q : ℕ) :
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
  have hGan : ∀ z ∈ Metric.ball (0 : ℂ) ρ, AnalyticAt ℂ G z := by
    intro z hz
    have hpoint : AnalyticAt ℂ g (z, y) := hg (z, y) ⟨hz, hy⟩
    have hmap : AnalyticAt ℂ (fun z' : ℂ => (z', y)) z := by fun_prop
    exact AnalyticAt.comp (g := g) (f := fun z' : ℂ => (z', y)) hpoint hmap
  have hGdiff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) ρ) := by
    intro z hz
    exact (hGan z hz).differentiableAt.differentiableWithinAt
  have hdiffCl : DiffContOnCl ℂ G (Metric.ball (0 : ℂ) R) := by
    refine ⟨fun z hz => ?_, ?_⟩
    · exact (hGan z (Metric.ball_subset_ball hRlt.le hz)).differentiableAt.differentiableWithinAt
    · rw [closure_ball _ hR.ne']
      intro z hz
      exact (hGan z (hball z (mem_closedBall_zero_iff.mp hz))).continuousAt.continuousWithinAt
  have hcauchy (q : ℕ) :
      ‖iteratedDeriv q G 0‖ ≤ (q.factorial : ℝ) * A i / R ^ q :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le q hR hdiffCl hsphere
  have hcoeff (q : ℕ) : ‖iteratedDeriv q G 0 / (q.factorial : ℂ)‖ ≤ A i / R ^ q := by
    rw [norm_div, Complex.norm_natCast]
    have hfac : 0 < (q.factorial : ℝ) := by positivity
    rw [div_le_iff₀ hfac]
    calc
      ‖iteratedDeriv q G 0‖ ≤ (q.factorial : ℝ) * A i / R ^ q := hcauchy q
      _ = A i / R ^ q * (q.factorial : ℝ) := by ring
  have hRvalue : R = c / (2 * n) := by
    dsimp [R, ρ, n]
    have hn' : 0 < (d i : ℝ) + 1 := by positivity
    field_simp [ne_of_gt hn']
  have hhR : ‖h‖ ≤ R / 2 := by
    rw [hRvalue]
    calc
      ‖h‖ ≤ c / (4 * ((d i : ℝ) + 1)) := hh
      _ = c / (2 * n) / 2 := by
        dsimp [n]
        field_simp [ne_of_gt hn]
        norm_num
  have hratio : ‖h‖ / R ≤ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hR]
    nlinarith [hhR]
  have hterm (q : ℕ) : ‖a q‖ ≤ A i * (1 / 2 : ℝ) ^ q := by
    dsimp [a]
    rw [norm_mul, norm_pow]
    calc
      ‖iteratedDeriv q G 0 / (q.factorial : ℂ)‖ * ‖h‖ ^ q ≤
          (A i / R ^ q) * ‖h‖ ^ q :=
        mul_le_mul_of_nonneg_right (hcoeff q) (pow_nonneg (norm_nonneg h) q)
      _ = A i * (‖h‖ ^ q / R ^ q) := by ring
      _ = A i * (‖h‖ / R) ^ q := by rw [← div_pow]
      _ ≤ A i * (1 / 2 : ℝ) ^ q := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hratio q) (hA i)
  have hHasSum : HasSum a (G h) := by
    apply HasSum.congr_fun (Complex.hasSum_taylorSeries_on_ball hGdiff hhball)
    intro q
    dsimp [a]
    simp only [sub_zero]
    rw [div_eq_mul_inv]
    ring
  have hTaylor : ∑' q, a q = G h := hHasSum.tsum_eq
  have hseriesSummable : Summable a := hHasSum.summable
  have hshiftSummable : Summable (fun q : ℕ => a (q + Q)) :=
    (summable_nat_add_iff Q).2 hseriesSummable
  have htail : G h - ∑ q ∈ Finset.range Q, a q = ∑' q, a (q + Q) := by
    have hsplit := hshiftSummable.sum_add_tsum_nat_add'
    rw [hTaylor] at hsplit
    apply sub_eq_iff_eq_add.mpr
    calc
      G h = (∑ q ∈ Finset.range Q, a q) + ∑' q, a (q + Q) := hsplit.symm
      _ = (∑' q, a (q + Q)) + ∑ q ∈ Finset.range Q, a q := by rw [add_comm]
  have hnormTail : Summable (fun q : ℕ => ‖a (q + Q)‖) := by
    exact hshiftSummable.norm
  have hmajor : Summable (fun q : ℕ => A i * (1 / 2 : ℝ) ^ (q + Q)) := by
    have heq : (fun q : ℕ => A i * (1 / 2 : ℝ) ^ (q + Q)) =
        fun q => (A i * (1 / 2 : ℝ) ^ Q) * (1 / 2 : ℝ) ^ q := by
      funext q
      rw [pow_add]
      ring
    rw [heq]
    exact summable_geometric_two.mul_left (A i * (1 / 2 : ℝ) ^ Q)
  have hmajorBound (q : ℕ) : ‖a (q + Q)‖ ≤ A i * (1 / 2 : ℝ) ^ (q + Q) :=
    hterm (q + Q)
  have hmajorSum : ∑' q : ℕ, A i * (1 / 2 : ℝ) ^ (q + Q) =
      2 * A i * (1 / 2 : ℝ) ^ Q := by
    calc
      ∑' q : ℕ, A i * (1 / 2 : ℝ) ^ (q + Q) =
          ∑' q : ℕ, (A i * (1 / 2 : ℝ) ^ Q) * (1 / 2 : ℝ) ^ q := by
        apply tsum_congr
        intro q
        rw [pow_add]
        ring
      _ = (A i * (1 / 2 : ℝ) ^ Q) * ∑' q : ℕ, (1 / 2 : ℝ) ^ q := by
        rw [tsum_mul_left]
      _ = 2 * A i * (1 / 2 : ℝ) ^ Q := by
        rw [tsum_geometric_two]
        ring
  have hpoly : ∑ q ∈ Finset.range Q,
      iteratedDeriv q (fastInfinityExtension (fun z => f i z y)) 0 /
        (q.factorial : ℂ) * h ^ q = ∑ q ∈ Finset.range Q, a q := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [hderiv]
  have hvalue : f i h⁻¹ y = G h := by
    exact (hidentity h y hhball hh0 hy).symm
  calc
    ‖f i h⁻¹ y - ∑ q ∈ Finset.range Q,
        iteratedDeriv q (fastInfinityExtension (fun z => f i z y)) 0 /
          (q.factorial : ℂ) * h ^ q‖ =
      ‖G h - ∑ q ∈ Finset.range Q, a q‖ := by
        exact congrArg norm (by rw [hvalue, hpoly])
    _ = ‖∑' q, a (q + Q)‖ := by rw [htail]
    _ ≤ ∑' q, ‖a (q + Q)‖ := norm_tsum_le_tsum_norm hnormTail
    _ ≤ ∑' q, A i * (1 / 2 : ℝ) ^ (q + Q) := hnormTail.tsum_le_tsum hmajorBound hmajor
    _ = 2 * A i * (1 / 2 : ℝ) ^ Q := hmajorSum

end Hilbert16.MixedLayers
