import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.EvalBasics
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.WeightedVanishing
/-! # Taylor coefficients of a convergent series in small functions -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {n : ℕ}

/-- A monomial whose variables all have norm at most `t` has norm at most `t` raised to its total
degree. -/
private theorem norm_chargeMonomial_le_pow {r : ℕ} (ζ : Fin r → ℂ) (κ : Fin r → ℕ) {t : ℝ}
    (hζ : ∀ i, ‖ζ i‖ ≤ t) :
    ‖∏ i, ζ i ^ κ i‖ ≤ t ^ (∑ i, κ i) := by
  calc ‖∏ i, ζ i ^ κ i‖ = ∏ i, ‖ζ i‖ ^ κ i := by simp [norm_prod, norm_pow]
    _ ≤ ∏ i, t ^ κ i :=
        Finset.prod_le_prod₀ (fun i _ => by positivity)
          fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hζ i) _
    _ = t ^ (∑ i, κ i) := Finset.prod_pow_eq_pow_sum _ _ _

/-- A coefficient bounded by `M / R ^ |κ|` times a monomial whose variables are bounded by `t`
is bounded by `M (t / R) ^ |κ|`. -/
private theorem norm_coeff_mul_chargeMonomial_le {r : ℕ} (a : ℂ) (ζ : Fin r → ℂ) (κ : Fin r → ℕ)
    {M R t : ℝ} (hM : 0 ≤ M) (hR : 0 < R) (ha : ‖a‖ ≤ M / R ^ (∑ i, κ i))
    (hζ : ∀ i, ‖ζ i‖ ≤ t) :
    ‖a * ∏ i, ζ i ^ κ i‖ ≤ M * (t / R) ^ (∑ i, κ i) := by
  rw [norm_mul]
  calc ‖a‖ * ‖∏ i, ζ i ^ κ i‖ ≤ (M / R ^ (∑ i, κ i)) * t ^ (∑ i, κ i) :=
        mul_le_mul ha (norm_chargeMonomial_le_pow ζ κ hζ) (norm_nonneg _)
          (div_nonneg hM (pow_nonneg hR.le _))
    _ = M * (t / R) ^ (∑ i, κ i) := by rw [div_pow]; ring

/-- Below total degree `N`, the Taylor coefficients at zero small arguments of `h · ∑_κ c_κ ζ^κ`,
a convergent series in small functions `ζ_i` vanishing at zero small arguments with coefficients
depending on the ordinary inputs, are those of the finitely many terms with every `κ_i < N`.

Proof sketch. Fix `w ∈ V` and write `S := Fintype.piFinset fun _ => Finset.range N`; every `κ ∉ S` has
`∑ i, κ i ≥ N`. On `ball 0 ρ ×ˢ V` the family `κ ↦ c κ y.2 * ∏ i, ζ i y ^ κ i` is summable
(`‖c κ y.2 ∏ ζ^κ‖ ≤ M 2^{-|κ|}` by `hc`, `hsmall`, `chargeMonomial`, and `summable_half_pow_sum`,
`PrefixShiftsBase.lean:2130`), so `chargeSeries = ∑_{κ ∈ S} + ∑'_{κ ∉ S}` (`sum_add_tsum_compl`).
The finite part gives the right side (`teTaylor_sum`, `Finset.mul_sum`, analyticity of each term).
For the remainder `g s := h (s, w) * ∑'_{κ ∉ S} c κ w ∏ ζ i (s, w) ^ κ i` (analytic on `ball 0 ρ` as the
difference of analytic functions): since `ζ i (0, w) = 0` and `ζ i` is differentiable at `(0, w)`,
`‖ζ i (s, w)‖ ≤ L ‖s‖` for `‖s‖ ≤ r₀` (`DifferentiableAt.isBigO_sub`, `Asymptotics.IsBigO.bound`), and
`‖h (s, w)‖ ≤ H` there (continuity); choose `r₁ ≤ r₀` with `L r₁ ≤ R / 2` and `r₁ < ρ`. For
`0 < ε ≤ 1` and `‖s t‖ ≤ ε r₁` for all `t`: `‖c κ w ∏ ζ^κ‖ ≤ M (L ε r₁ / R)^{|κ|} ≤ M ε^N 2^{-|κ|}`
for `|κ| ≥ N`, so `‖g s‖ ≤ H M 2^r ε^N`. By `teTaylor_slice_eq` (EvalBasics) and
`multiTaylorCoefficient_eq_zero_of_weighted` (`OneRateLayers/Pending/WeightedVanishing.lean:17`, weights
`1`, `K = N - 1`, `U = ball 0 ρ`), the Taylor coefficient of the remainder at `β` vanishes
(`∑ β < N`). Conclude with `teTaylor_add`. Source: `06-additive.tex:1211–1252`. -/
theorem smallTaylorCoeff_mul_chargeSeries {p r : ℕ} {ρ : ℝ} {V : Set (ComplexSpace n)} (hρ : 0 < ρ)
    (hV : IsOpen V) {ζ : Fin r → (Fin p → ℂ) × ComplexSpace n → ℂ}
    (hζ : ∀ i, AnalyticOnNhd ℂ (ζ i) (Metric.ball 0 ρ ×ˢ V)) (hζ0 : ∀ i w, ζ i (0, w) = 0)
    {h : (Fin p → ℂ) × ComplexSpace n → ℂ} (hh : AnalyticOnNhd ℂ h (Metric.ball 0 ρ ×ˢ V))
    {c : (Fin r → ℕ) → ComplexSpace n → ℂ} (hca : ∀ κ, AnalyticOnNhd ℂ (c κ) V) {M R : ℝ}
    (hR : 0 < R) (hc : ∀ κ, ∀ w ∈ V, ‖c κ w‖ ≤ M / R ^ (∑ i, κ i))
    (hsmall : ∀ y ∈ Metric.ball (0 : Fin p → ℂ) ρ ×ˢ V, ∀ i, ‖ζ i y‖ < R / 2)
    (hfa : AnalyticOnNhd ℂ (fun y => h y * chargeSeries (fun κ => c κ y.2) (fun i => ζ i y))
      (Metric.ball 0 ρ ×ˢ V))
    {w : ComplexSpace n} (hw : w ∈ V) (N : ℕ) {β : Fin p → ℕ} (hβ : ∑ t, β t < N) :
    smallTaylorCoeff (fun y => h y * chargeSeries (fun κ => c κ y.2) (fun i => ζ i y)) (0, w) β =
      ∑ κ ∈ Fintype.piFinset (fun _ : Fin r => Finset.range N),
        smallTaylorCoeff (fun y => c κ y.2 * (h y * ∏ i, ζ i y ^ κ i)) (0, w) β := by
  classical
  have hUo : IsOpen (Metric.ball (0 : Fin p → ℂ) ρ ×ˢ V) := Metric.isOpen_ball.prod hV
  have hw0 : ((0 : Fin p → ℂ), w) ∈ Metric.ball (0 : Fin p → ℂ) ρ ×ˢ V :=
    ⟨Metric.mem_ball_self hρ, hw⟩
  have hRne : R ≠ 0 := hR.ne'
  have hM : 0 ≤ M := by simpa using (norm_nonneg (c 0 w)).trans (hc 0 w hw)
  have hembw : ∀ x : Fin p → ℂ,
      AnalyticAt ℂ (fun s : Fin p → ℂ => ((s, w) : (Fin p → ℂ) × ComplexSpace n)) x :=
    fun x => AnalyticAt.prod analyticAt_id analyticAt_const
  have hζw : ∀ i, AnalyticAt ℂ (ζ i) (0, w) := fun i => hζ i _ hw0
  -- the summands are analytic on the product domain
  have hTan : ∀ κ : Fin r → ℕ, AnalyticOnNhd ℂ
      (fun y : (Fin p → ℂ) × ComplexSpace n => c κ y.2 * (h y * ∏ i, ζ i y ^ κ i))
      (Metric.ball 0 ρ ×ˢ V) := by
    intro κ y hy
    have hcy : AnalyticAt ℂ (fun y : (Fin p → ℂ) × ComplexSpace n => c κ y.2) y :=
      (hca κ y.2 hy.2).comp analyticAt_snd
    have hmon : AnalyticAt ℂ (fun y : (Fin p → ℂ) × ComplexSpace n => ∏ i, ζ i y ^ κ i) y :=
      Finset.analyticAt_fun_prod _ fun i _ => (hζ i y hy).pow (κ i)
    exact hcy.mul ((hh y hy).mul hmon)
  -- the function `F`, the finite index set `S`, and the remainder `rest`
  obtain ⟨F, hFdef⟩ : ∃ F : (Fin p → ℂ) × ComplexSpace n → ℂ,
      ∀ z, F z = h z * ∑' κ, c κ z.2 * ∏ i, ζ i z ^ κ i :=
    ⟨fun z => h z * ∑' κ, c κ z.2 * ∏ i, ζ i z ^ κ i, fun z => rfl⟩
  have hFeq : (fun y : (Fin p → ℂ) × ComplexSpace n =>
      h y * chargeSeries (fun κ => c κ y.2) (fun i => ζ i y)) = F :=
    funext fun z => (hFdef z).symm
  rw [hFeq]
  have hFan : AnalyticOnNhd ℂ F (Metric.ball 0 ρ ×ˢ V) := by rw [← hFeq]; exact hfa
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin r → ℕ),
      S = Fintype.piFinset (fun _ : Fin r => Finset.range N) := ⟨_, rfl⟩
  rw [← hS]
  obtain ⟨rest, hrest⟩ : ∃ rest : (Fin p → ℂ) × ComplexSpace n → ℂ,
      ∀ z, rest z = F z - ∑ κ ∈ S, c κ z.2 * (h z * ∏ i, ζ i z ^ κ i) :=
    ⟨fun z => F z - ∑ κ ∈ S, c κ z.2 * (h z * ∏ i, ζ i z ^ κ i), fun z => rfl⟩
  have hran : AnalyticOnNhd ℂ rest (Metric.ball 0 ρ ×ˢ V) := by
    have hfun : rest = fun z => F z - ∑ κ ∈ S, c κ z.2 * (h z * ∏ i, ζ i z ^ κ i) :=
      funext hrest
    rw [hfun]
    intro z hz
    exact (hFan z hz).sub (Finset.analyticAt_fun_sum _ fun κ _ => hTan κ z hz)
  -- bounds and summability of the series on the product domain
  have hsumm : ∀ z ∈ Metric.ball (0 : Fin p → ℂ) ρ ×ˢ V, ∀ κ : Fin r → ℕ,
      ‖c κ z.2 * ∏ i, ζ i z ^ κ i‖ ≤ M * (1 / 2 : ℝ) ^ (∑ i, κ i) := by
    intro z hz κ
    have h1 := norm_coeff_mul_chargeMonomial_le (c κ z.2) (fun i => ζ i z) κ hM hR
      (hc κ z.2 hz.2) (fun i => (hsmall z hz i).le)
    have hq : R / 2 / R = 1 / 2 := by field_simp
    rw [hq] at h1
    exact h1
  have hsummable : ∀ z ∈ Metric.ball (0 : Fin p → ℂ) ρ ×ˢ V,
      Summable (fun κ : Fin r → ℕ => c κ z.2 * ∏ i, ζ i z ^ κ i) := fun z hz =>
    Summable.of_norm_bounded ((summable_half_pow_sum r).mul_left M) (hsumm z hz)
  have hnormsum : ∀ z ∈ Metric.ball (0 : Fin p → ℂ) ρ ×ˢ V,
      Summable (fun κ : Fin r → ℕ => ‖c κ z.2 * ∏ i, ζ i z ^ κ i‖) := fun z hz =>
    Summable.of_nonneg_of_le (fun κ => norm_nonneg _) (hsumm z hz)
      ((summable_half_pow_sum r).mul_left M)
  -- the remainder is `h` times the tail of the series outside `S`
  have hRtail : ∀ z ∈ Metric.ball (0 : Fin p → ℂ) ρ ×ˢ V,
      rest z = h z * ∑' x : ↥((S : Set (Fin r → ℕ))ᶜ), c x.1 z.2 * ∏ i, ζ i z ^ x.1 i := by
    intro z hz
    have key := (hsummable z hz).sum_add_tsum_compl (s := S)
    have hTsum : ∑ κ ∈ S, c κ z.2 * (h z * ∏ i, ζ i z ^ κ i) =
        h z * ∑ κ ∈ S, c κ z.2 * ∏ i, ζ i z ^ κ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun κ _ => by ring
    rw [hrest z, hFdef z, hTsum, ← key]
    ring
  -- Lipschitz bound for the small arguments at the base point
  have hφdiff : DifferentiableAt ℂ (fun s : Fin p → ℂ => fun i => ζ i (s, w)) 0 := by
    rw [differentiableAt_pi]
    intro i
    exact ((hζw i).comp (f := fun s : Fin p → ℂ => ((s, w) : (Fin p → ℂ) × ComplexSpace n))
      (hembw 0)).differentiableAt
  obtain ⟨Lc, hLc⟩ := hφdiff.isBigO_sub.bound
  have hLζ : ∀ᶠ s in 𝓝 (0 : Fin p → ℂ), ∀ i, ‖ζ i (s, w)‖ ≤ |Lc| * ‖s‖ := by
    filter_upwards [hLc] with s hs i
    have hg0 : (fun j => ζ j ((0 : Fin p → ℂ), w)) = 0 := funext fun j => hζ0 j w
    have h1 : ‖ζ i (s, w)‖ ≤
        ‖(fun j => ζ j (s, w)) - (fun j => ζ j ((0 : Fin p → ℂ), w))‖ := by
      rw [hg0, sub_zero]
      exact norm_le_pi_norm (fun j => ζ j (s, w)) i
    refine h1.trans (hs.trans ?_)
    simp only [sub_zero]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  have hHc : ∀ᶠ s in 𝓝 (0 : Fin p → ℂ), ‖h (s, w)‖ < ‖h (0, w)‖ + 1 := by
    have hcont : ContinuousAt (fun s : Fin p → ℂ => ‖h (s, w)‖) 0 :=
      (((hh _ hw0).comp (f := fun s : Fin p → ℂ => ((s, w) : (Fin p → ℂ) × ComplexSpace n))
      (hembw 0)).continuousAt).norm
    exact Filter.Tendsto.eventually_lt_const (by linarith : ‖h (0, w)‖ < ‖h (0, w)‖ + 1) hcont
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.1 (hHc.and hLζ)
  have hLabs : 0 ≤ |Lc| := abs_nonneg _
  obtain ⟨ρ₁, hρ₁, hρ₁ε, hρ₁ρ, hρ₁m⟩ : ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < ε₀ ∧ ρ₁ < ρ ∧
      ρ₁ * (2 * (|Lc| + 1)) ≤ R := by
    refine ⟨min (ε₀ / 2) (min (ρ / 2) (R / (2 * (|Lc| + 1)))), ?_, ?_, ?_, ?_⟩
    · exact lt_min (half_pos hε₀) (lt_min (half_pos hρ) (div_pos hR (by positivity)))
    · exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)
    · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hρ)
    · have hm : min (ε₀ / 2) (min (ρ / 2) (R / (2 * (|Lc| + 1)))) ≤
          R / (2 * (|Lc| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      exact (le_div_iff₀ (by positivity)).1 hm
  have hρ₁L : |Lc| * ρ₁ ≤ R / 2 := by nlinarith
  -- small points: the polydisc of radius `ε ρ₁` lies in the domain, with the bounds used below
  have hsmallpt : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : Fin p → ℂ, ‖s‖ ≤ ε * ρ₁ →
      s ∈ Metric.ball (0 : Fin p → ℂ) ρ ∧ ‖h (s, w)‖ ≤ ‖h (0, w)‖ + 1 ∧
        ∀ i, ‖ζ i (s, w)‖ ≤ ε * (R / 2) := by
    intro ε hε hε1 s hs
    have hsρ₁ : ‖s‖ ≤ ρ₁ := hs.trans (mul_le_of_le_one_left hρ₁.le hε1)
    obtain ⟨hHs, hζs⟩ := hball (show dist s 0 < ε₀ by rw [dist_zero_right]; linarith)
    refine ⟨Metric.mem_ball.2 (by rw [dist_zero_right]; linarith), hHs.le, fun i => ?_⟩
    calc ‖ζ i (s, w)‖ ≤ |Lc| * ‖s‖ := hζs i
      _ ≤ |Lc| * (ε * ρ₁) := mul_le_mul_of_nonneg_left hs hLabs
      _ = ε * (|Lc| * ρ₁) := by ring
      _ ≤ ε * (R / 2) := mul_le_mul_of_nonneg_left hρ₁L hε.le
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = ∑' κ : Fin r → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ i) := ⟨_, rfl⟩
  -- indices outside `S` have total degree at least `N`
  have hnotS : ∀ κ : Fin r → ℕ, κ ∉ S → N ≤ ∑ i, κ i := by
    intro κ hκ
    rw [hS, Fintype.mem_piFinset, not_forall] at hκ
    obtain ⟨i, hi⟩ := hκ
    rw [Finset.mem_range, not_lt] at hi
    exact hi.trans (Finset.single_le_sum (fun j _ => Nat.zero_le (κ j)) (Finset.mem_univ i))
  -- the tail bound on the polydisc of radius `ε ρ₁`
  have htail : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : Fin p → ℂ, ‖s‖ ≤ ε * ρ₁ →
      ‖∑' x : ↥((S : Set (Fin r → ℕ))ᶜ), c x.1 (s, w).2 * ∏ i, ζ i (s, w) ^ x.1 i‖ ≤
        M * ε ^ N * K0 := by
    intro ε hε hε1 s hs
    obtain ⟨hsball, -, hζs⟩ := hsmallpt ε hε hε1 s hs
    have hzU : ((s, w) : (Fin p → ℂ) × ComplexSpace n) ∈ Metric.ball (0 : Fin p → ℂ) ρ ×ˢ V :=
      ⟨hsball, hw⟩
    have hterm : ∀ x : ↥((S : Set (Fin r → ℕ))ᶜ),
        ‖c x.1 (s, w).2 * ∏ i, ζ i (s, w) ^ x.1 i‖ ≤
          M * ε ^ N * (1 / 2 : ℝ) ^ (∑ i, x.1 i) := by
      intro x
      have hxS : x.1 ∉ S := fun h => x.2 (Finset.mem_coe.2 h)
      have hN : N ≤ ∑ i, x.1 i := hnotS x.1 hxS
      have h1 := norm_coeff_mul_chargeMonomial_le (c x.1 (s, w).2) (fun i => ζ i (s, w)) x.1
        hM hR (hc x.1 (s, w).2 hzU.2) hζs
      have hq : (ε * (R / 2) / R) ^ (∑ i, x.1 i) =
          ε ^ (∑ i, x.1 i) * (1 / 2 : ℝ) ^ (∑ i, x.1 i) := by
        rw [← mul_pow]
        congr 1
        field_simp
      have hpow : ε ^ (∑ i, x.1 i) ≤ ε ^ N := pow_le_pow_of_le_one hε.le hε1 hN
      calc ‖c x.1 (s, w).2 * ∏ i, ζ i (s, w) ^ x.1 i‖
          ≤ M * (ε * (R / 2) / R) ^ (∑ i, x.1 i) := h1
        _ = M * (ε ^ (∑ i, x.1 i) * (1 / 2 : ℝ) ^ (∑ i, x.1 i)) := by rw [hq]
        _ ≤ M * (ε ^ N * (1 / 2 : ℝ) ^ (∑ i, x.1 i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) hM
        _ = M * ε ^ N * (1 / 2 : ℝ) ^ (∑ i, x.1 i) := by ring
    have hGs : Summable (fun κ : Fin r → ℕ => M * ε ^ N * (1 / 2 : ℝ) ^ (∑ i, κ i)) :=
      (summable_half_pow_sum r).mul_left (M * ε ^ N)
    have hnorm := hnormsum (s, w) hzU
    calc ‖∑' x : ↥((S : Set (Fin r → ℕ))ᶜ), c x.1 (s, w).2 * ∏ i, ζ i (s, w) ^ x.1 i‖
        ≤ ∑' x : ↥((S : Set (Fin r → ℕ))ᶜ), ‖c x.1 (s, w).2 * ∏ i, ζ i (s, w) ^ x.1 i‖ :=
          norm_tsum_le_tsum_norm (hnorm.subtype _)
      _ ≤ ∑' x : ↥((S : Set (Fin r → ℕ))ᶜ), M * ε ^ N * (1 / 2 : ℝ) ^ (∑ i, x.1 i) :=
          Summable.tsum_le_tsum (fun x => hterm x) (hnorm.subtype _) (hGs.subtype _)
      _ ≤ ∑' κ : Fin r → ℕ, M * ε ^ N * (1 / 2 : ℝ) ^ (∑ i, κ i) :=
          Summable.tsum_subtype_le (fun κ : Fin r → ℕ => M * ε ^ N * (1 / 2 : ℝ) ^ (∑ i, κ i))
            _ (fun κ => mul_nonneg (mul_nonneg hM (pow_nonneg hε.le _)) (pow_nonneg (by norm_num) _))
            hGs
      _ = M * ε ^ N * K0 := by rw [hK0, tsum_mul_left]
  -- the Taylor coefficients of the remainder of degree below `N` vanish
  have hRzero : smallTaylorCoeff rest (0, w) β = 0 := by
    rw [teTaylor_slice_eq hUo hran hw0 β]
    have hgan : AnalyticOnNhd ℂ (fun X : ComplexSpace p => rest (X, w))
        (Metric.ball (0 : Fin p → ℂ) ρ) :=
      fun X hX => (hran (X, w) ⟨hX, hw⟩).comp
        (f := fun s : Fin p → ℂ => ((s, w) : (Fin p → ℂ) × ComplexSpace n)) (hembw X)
    refine multiTaylorCoefficient_eq_zero_of_weighted hgan (fun _ : Fin p => 1) (N - 1) hρ₁
      (C := (‖h (0, w)‖ + 1) * (M * K0)) ?_ (by simpa using Nat.le_sub_one_of_lt hβ)
    intro ε hε hε1 y hy
    have hyn : ‖y‖ ≤ ε * ρ₁ := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hε.le hρ₁.le)).2 fun i => ?_
      simpa using hy i
    obtain ⟨hyball, hHy, -⟩ := hsmallpt ε hε hε1 y hyn
    refine ⟨hyball, ?_⟩
    rw [show N - 1 + 1 = N by omega]
    show ‖rest (y, w)‖ ≤ _
    rw [hRtail (y, w) ⟨hyball, hw⟩, norm_mul]
    calc ‖h (y, w)‖ * ‖∑' x : ↥((S : Set (Fin r → ℕ))ᶜ), c x.1 (y, w).2 * ∏ i, ζ i (y, w) ^ x.1 i‖
        ≤ (‖h (0, w)‖ + 1) * (M * ε ^ N * K0) :=
          mul_le_mul hHy (htail ε hε hε1 y hyn) (norm_nonneg _) (by positivity)
      _ = ((‖h (0, w)‖ + 1) * (M * K0)) * ε ^ N := by ring
  -- splitting the summands off the remainder
  have hFsplit : F = fun z => (∑ κ ∈ S, c κ z.2 * (h z * ∏ i, ζ i z ^ κ i)) + rest z := by
    funext z
    rw [hrest z]
    ring
  have hsumA : AnalyticAt ℂ (fun z => ∑ κ ∈ S, c κ z.2 * (h z * ∏ i, ζ i z ^ κ i)) (0, w) :=
    Finset.analyticAt_fun_sum _ fun κ _ => hTan κ (0, w) hw0
  have hrA : AnalyticAt ℂ rest (0, w) := hran _ hw0
  rw [hFsplit, teTaylor_add _ _ (0, w) β hsumA hrA,
    teTaylor_sum S (fun κ z => c κ z.2 * (h z * ∏ i, ζ i z ^ κ i)) (0, w) β
      (fun κ _ => hTan κ (0, w) hw0), hRzero, add_zero]

end Hilbert16.AdditiveA
