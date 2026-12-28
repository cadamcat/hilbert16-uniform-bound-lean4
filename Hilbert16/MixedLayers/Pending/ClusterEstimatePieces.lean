import Mathlib.Analysis.Complex.CauchyIntegral
/-!
# Analytic dependence of circle integrals and Taylor coefficients on parameters
-/
-- Contains passages from `OAI/Analysis/PathSelection/ParameterIntegrals.lean` (openai/math, Apache-2.0), changed.
noncomputable section

namespace Hilbert16.MixedLayers

open Set

open Set Filter Topology Metric MeasureTheory Complex in
open scoped NNReal ENNReal in
/-- Integral of a family of power series with a common radius is a power series with the integrated
coefficients. -/
private theorem hasFPowerSeriesOnBall_integral_param
    {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : α → E → ℂ} {p : α → FormalMultilinearSeries ℂ E ℂ}
    {a : E} {R : ℝ≥0} (hR : 0 < R)
    (hp : ∀ᵐ t ∂μ, HasFPowerSeriesOnBall (F t) (p t) a R)
    (hi : ∀ n, Integrable (fun t => p t n) μ)
    (hs : Summable (fun n => (∫ t, ‖p t n‖ ∂μ) * (R : ℝ) ^ n)) :
    HasFPowerSeriesOnBall (fun x => ∫ t, F t x ∂μ)
      (fun n => ∫ t, p t n ∂μ) a R := by
  let q : FormalMultilinearSeries ℂ E ℂ := fun n => ∫ t, p t n ∂μ
  have hb (n : ℕ) : ‖q n‖ * (R : ℝ) ^ n ≤ (∫ t, ‖p t n‖ ∂μ) * (R : ℝ) ^ n :=
    mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (by positivity)
  refine ⟨?_, by exact_mod_cast hR, ?_⟩
  · apply q.le_radius_of_bound (∑' n, (∫ t, ‖p t n‖ ∂μ) * (R : ℝ) ^ n)
    intro n
    exact (hb n).trans (hs.le_tsum n
      (fun _ _ => mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (by positivity)))
  · intro x hx
    have hxR : ‖x‖ ≤ (R : ℝ) := by
      have hh : (‖x‖₊ : ℝ≥0∞) < R := mem_eball_zero_iff.mp hx
      exact_mod_cast hh.le
    have hpi (n : ℕ) : Integrable (fun t => p t n (fun _ => x)) μ :=
      (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) ℂ (fun _ => x)).integrable_comp (hi n)
    have hpn (n : ℕ) : (∫ t, ‖p t n (fun _ => x)‖ ∂μ) ≤ (∫ t, ‖p t n‖ ∂μ) * (R : ℝ) ^ n := by
      rw [← integral_mul_const]
      apply integral_mono (hpi n).norm ((hi n).norm.mul_const _)
      intro t
      apply ((p t n).le_opNorm (fun _ => x)).trans
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hxR n) (norm_nonneg _)
    have hsum : Summable (fun n => ∫ t, ‖p t n (fun _ => x)‖ ∂μ) :=
      Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hpn hs
    have hh := hasSum_integral_of_summable_integral_norm hpi hsum
    have he : (∫ t, (∑' n, p t n (fun _ => x)) ∂μ) = ∫ t, F t (a + x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hp] with t ht
      exact (ht.hasSum hx).tsum_eq
    rw [he] at hh
    simpa only [ContinuousMultilinearMap.integral_apply (hi _)] using hh

open Set Filter Topology Metric MeasureTheory Complex in
open scoped NNReal ENNReal in
private lemma changeOrigin_uniform_majorant_param {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (p : FormalMultilinearSeries ℂ E ℂ)
    {r R : ℝ≥0} (hr : (r + R : ℝ≥0∞) < p.radius) :
    ∃ M : ℕ → ℝ≥0, Summable (fun n => (M n : ℝ) * (R : ℝ) ^ n) ∧
      ∀ x, ‖x‖₊ ≤ r → ∀ n, ‖p.changeOrigin x n‖₊ ≤ M n := by
  let M : ℕ → ℝ≥0 := fun k =>
    ∑' s : Σ l : ℕ, {s : Finset (Fin (k + l)) // s.card = l}, ‖p (k + s.1)‖₊ * r ^ s.1
  have hrp : (r : ℝ≥0∞) < p.radius := (le_add_of_nonneg_right (by positivity)).trans_lt hr
  have hsum : Summable (fun n => M n * R ^ n) := by
    simpa only [M, NNReal.tsum_mul_right] using
      (NNReal.summable_sigma.1 (p.changeOriginSeries_summable_aux₁ hr)).2
  refine ⟨M, by exact_mod_cast NNReal.summable_coe.mpr hsum, ?_⟩
  intro x hx n
  have hxp : (‖x‖₊ : ℝ≥0∞) < p.radius :=
    (by exact_mod_cast hx : (‖x‖₊ : ℝ≥0∞) ≤ r).trans_lt hrp
  apply (p.nnnorm_changeOrigin_le n hxp).trans
  exact Summable.tsum_le_tsum
    (fun s => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx s.1) (by positivity))
    (p.changeOriginSeries_summable_aux₂ hxp n) (p.changeOriginSeries_summable_aux₂ hrp n)

open Set Filter Topology Metric MeasureTheory Complex in
open scoped NNReal ENNReal in
private theorem analyticAt_integral_shift_piece_param
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : Set ℝ} (hK : MeasurableSet K)
    [IsFiniteMeasure (volume.restrict K)]
    {F : E → ℂ} {p : FormalMultilinearSeries ℂ E ℂ} {a : E} {ρ : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall F p a ρ)
    {v : ℝ → E} {w : ℝ → ℂ}
    (hv : ContinuousOn v K) (hw : ContinuousOn w K)
    {r R : ℝ≥0} (hR : 0 < R) (hr : (r + R : ℝ≥0∞) < ρ)
    (hb : ∀ t ∈ K, ‖v t‖₊ ≤ r)
    {C : ℝ} (hC : 0 ≤ C) (hwb : ∀ t ∈ K, ‖w t‖ ≤ C) :
    AnalyticAt ℂ (fun x => ∫ t in K, w t * F (x + v t)) a := by
  let μ := volume.restrict K
  let q : ℝ → FormalMultilinearSeries ℂ E ℂ := fun t => w t • p.changeOrigin (v t)
  have hrp : (r + R : ℝ≥0∞) < p.radius := hr.trans_le hp.r_le
  obtain ⟨M, hM, hbound⟩ := changeOrigin_uniform_majorant_param p hrp
  have hrr : (r : ℝ≥0∞) < ρ := (le_add_of_nonneg_right (by positivity)).trans_lt hr
  have hvr (t : ℝ) (ht : t ∈ K) : (‖v t‖₊ : ℝ≥0∞) < ρ :=
    (by exact_mod_cast hb t ht : (‖v t‖₊ : ℝ≥0∞) ≤ r).trans_lt hrr
  have hq (n : ℕ) : ContinuousOn (fun t => q t n) K := by
    apply hw.smul
    exact (p.hasFPowerSeriesOnBall_changeOrigin n (hp.r_pos.trans_le hp.r_le)).continuousOn.comp hv
      (fun t ht => mem_eball_zero_iff.mpr ((hvr t ht).trans_le hp.r_le))
  have hqn (n : ℕ) : ∀ t ∈ K, ‖q t n‖ ≤ C * (M n : ℝ) := by
    intro t ht
    change ‖w t • p.changeOrigin (v t) n‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul (hwb t ht) (by exact_mod_cast hbound (v t) (hb t ht) n)
      (norm_nonneg _) hC
  have hi (n : ℕ) : Integrable (fun t => q t n) μ :=
    Integrable.of_bound ((hq n).aestronglyMeasurable hK) (C * (M n : ℝ))
      (by filter_upwards [ae_restrict_mem hK] with t ht; exact hqn n t ht)
  have hs : Summable (fun n => (∫ t, ‖q t n‖ ∂μ) * (R : ℝ) ^ n) := by
    have hmajor := hM.mul_left (μ.real univ * C)
    apply Summable.of_nonneg_of_le
      (fun _ => mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (by positivity)) _ hmajor
    intro n
    have hn : (∫ t, ‖q t n‖ ∂μ) ≤ μ.real univ * (C * (M n : ℝ)) := by
      calc
        _ ≤ ∫ _t, C * (M n : ℝ) ∂μ := integral_mono_ae (hi n).norm (integrable_const _)
          (by filter_upwards [ae_restrict_mem hK] with t ht; exact hqn n t ht)
        _ = _ := by simp [integral_const]
    calc
      _ ≤ μ.real univ * (C * (M n : ℝ)) * (R : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hn (by positivity)
      _ = _ := by ring
  have hpq : ∀ᵐ t ∂μ, HasFPowerSeriesOnBall (fun x => w t * F (x + v t)) (q t) a R := by
    filter_upwards [ae_restrict_mem hK] with t ht
    have hrad : (R : ℝ≥0∞) ≤ ρ - (‖v t‖₊ : ℝ≥0∞) := by
      apply ENNReal.le_sub_of_add_le_right (by finiteness)
      calc
        (R : ℝ≥0∞) + (‖v t‖₊ : ℝ≥0∞) ≤ R + r :=
          add_le_add_right (by exact_mod_cast hb t ht : (‖v t‖₊ : ℝ≥0∞) ≤ r) _
        _ ≤ ρ := by simpa [add_comm] using hr.le
    have h := ((hp.changeOrigin (hvr t ht)).comp_sub (-(v t))).mono
      (by exact_mod_cast hR) hrad
    simpa [q, sub_neg_eq_add, Pi.smul_def, smul_eq_mul] using h.const_smul (c := w t)
  exact (hasFPowerSeriesOnBall_integral_param hR hpq hi hs).analyticAt

open Set Filter Topology Metric MeasureTheory Complex in
open scoped NNReal ENNReal in
private lemma analyticAt_integral_finite_cover_param
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : E} {F : E → ℝ → ℂ} {K : Set ℝ} {B : ι → Set ℝ}
    (T : Finset ι) (hB : ∀ i, MeasurableSet (B i))
    (hi : ∀ᶠ x in 𝓝 a, IntegrableOn (F x) K)
    (hl : ∀ i ∈ T, ∀ S, MeasurableSet S → S ⊆ K → S ⊆ B i →
      AnalyticAt ℂ (fun x => ∫ t in S, F x t) a) :
    ∀ S, MeasurableSet S → S ⊆ K → S ⊆ ⋃ i ∈ T, B i →
      AnalyticAt ℂ (fun x => ∫ t in S, F x t) a := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      intro S hS hSK hc
      have he : S = ∅ := by simpa using hc
      simpa only [he, setIntegral_empty] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : E => (0 : ℂ)) a)
  | @insert i T hiT ih =>
      intro S hS hSK hc
      have h1 := hl i (Finset.mem_insert_self i T) (S ∩ B i) (hS.inter (hB i))
        (inter_subset_left.trans hSK) inter_subset_right
      have h2 : AnalyticAt ℂ (fun x => ∫ t in S \ B i, F x t) a := by
        apply ih (fun j hj => hl j (Finset.mem_insert_of_mem hj)) (S \ B i)
          (hS.diff (hB i)) (sdiff_subset.trans hSK)
        intro t ht
        have hh := hc ht.1
        simp only [mem_iUnion, Finset.mem_insert, exists_prop] at hh ⊢
        obtain ⟨j, hj, htj⟩ := hh
        rcases hj with rfl | hj
        · exact False.elim (ht.2 htj)
        · exact ⟨j, hj, htj⟩
      apply (h1.add h2).congr
      filter_upwards [hi] with x hx
      have he := setIntegral_union
        (show Disjoint (S ∩ B i) (S \ B i) from disjoint_left.mpr (fun t ht hu => hu.2 ht.2))
        (hS.diff (hB i)) (hx.mono_set (inter_subset_left.trans hSK))
        (hx.mono_set (sdiff_subset.trans hSK))
      simpa only [inter_union_sdiff, Pi.add_apply] using he.symm

open Set Filter Topology Metric MeasureTheory Complex in
open scoped NNReal ENNReal in
private theorem analyticOnNhd_integral_compact_param
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {K : Set ℝ} {c w : ℝ → ℂ} {F : E × ℂ → ℂ}
    (hU : IsOpen U) (hK : IsCompact K) (hc : Continuous c) (hw : Continuous w)
    (hf : AnalyticOnNhd ℂ F (U ×ˢ (c '' K))) :
    AnalyticOnNhd ℂ (fun a => ∫ t in K, w t * F (a, c t)) U := by
  classical
  intro a ha
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hwb : ∀ t ∈ K, ‖w t‖ ≤ C := fun t ht => (hC₀ t ht).trans (le_max_left _ _)
  have hchart : ∀ t : K, ∃ δ : ℝ, 0 < δ ∧ ∀ S : Set ℝ,
      MeasurableSet S → S ⊆ K → S ⊆ c ⁻¹' ball (c t) δ →
      AnalyticAt ℂ (fun x => ∫ s in S, w s * F (x, c s)) a := by
    intro t
    obtain ⟨p, ρ, hp⟩ := hf (a, c t) ⟨ha, mem_image_of_mem c t.property⟩
    obtain ⟨b, hb0, hbρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
    have hb : (0 : ℝ≥0) < b := by exact_mod_cast hb0
    let δ : ℝ≥0 := b / 3
    have hδ : 0 < δ := div_pos hb (by norm_num)
    have hrad : (δ + δ : ℝ≥0∞) < ρ := by
      apply lt_trans _ hbρ
      have hδδ : δ + δ < b := by
        have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
        have h : ((δ + δ : ℝ≥0) : ℝ) < ((b : ℝ≥0) : ℝ) := by
          simp only [δ]
          push_cast
          linarith
        exact_mod_cast h
      exact_mod_cast hδδ
    refine ⟨δ, by exact_mod_cast hδ, ?_⟩
    intro S hS hSK hSB
    let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr
      ((measure_mono hSK).trans_lt hK.measure_lt_top).ne
    let v : ℝ → E × ℂ := fun s => (0, c s - c t)
    have hv : ContinuousOn v S :=
      (continuous_const.prodMk (hc.sub continuous_const)).continuousOn
    have hvb : ∀ s ∈ S, ‖v s‖₊ ≤ δ := by
      intro s hs
      have hh := hSB hs
      have hn : ‖c s - c t‖ ≤ (δ : ℝ) := (mem_ball_iff_norm.mp hh).le
      change ‖((0, c s - c t) : E × ℂ)‖₊ ≤ δ
      rw [Prod.nnnorm_mk, nnnorm_zero, max_eq_right (by positivity)]
      exact_mod_cast hn
    have hh := analyticAt_integral_shift_piece_param hS hp hv hw.continuousOn hδ hrad hvb hC
      (fun s hs => hwb s (hSK hs))
    have hi : AnalyticAt ℂ (fun x : E => (x, c t)) a := analyticAt_id.prod analyticAt_const
    have hh' := hh.comp (f := fun x : E => (x, c t)) hi
    apply hh'.congr
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with s
    congr 1
    apply congrArg F
    change (x, c t) + (0, c s - c t) = (x, c s)
    ext <;> simp
  choose δ hδ hlocal using hchart
  let B : K → Set ℝ := fun t => c ⁻¹' ball (c t) (δ t)
  have hBo (t : K) : IsOpen (B t) := isOpen_ball.preimage hc
  have hcover : K ⊆ ⋃ t : K, B t := by
    intro s hs
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, by simp [B, hδ]⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover B hBo hcover
  have hi : ∀ᶠ x in 𝓝 a, IntegrableOn (fun t => w t * F (x, c t)) K := by
    filter_upwards [hU.mem_nhds ha] with x hx
    apply ContinuousOn.integrableOn_compact hK
    apply hw.continuousOn.mul
    exact hf.continuousOn.comp (continuous_const.prodMk hc).continuousOn
      (fun t ht => ⟨hx, mem_image_of_mem c ht⟩)
  exact analyticAt_integral_finite_cover_param T (fun t => (hBo t).measurableSet) hi
    (fun t _ => hlocal t) K hK.measurableSet Subset.rfl hT

open Set Filter Topology Metric MeasureTheory Complex in
open scoped NNReal ENNReal in
private theorem analyticOnNhd_circleIntegral_open_param
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {F : E × ℂ → ℂ} {r : ℝ}
    (hU : IsOpen U) (hr : 0 ≤ r)
    (hf : AnalyticOnNhd ℂ F (U ×ˢ sphere 0 r)) :
    AnalyticOnNhd ℂ (fun a => ∮ z in C(0, r), F (a, z)) U := by
  have hdc : Continuous (deriv (circleMap 0 r)) := by
    have he : deriv (circleMap 0 r) = fun t => circleMap 0 r t * I :=
      funext (deriv_circleMap 0 r)
    rw [he]
    exact (continuous_circleMap 0 r).mul continuous_const
  have hh := analyticOnNhd_integral_compact_param (K := Icc 0 (2 * Real.pi)) hU isCompact_Icc
    (continuous_circleMap 0 r) hdc
    (hf.mono (prod_mono Subset.rfl (by rintro _ ⟨t, ht, rfl⟩; exact circleMap_mem_sphere 0 hr t)))
  simpa only [circleIntegral_def_Icc, smul_eq_mul] using hh

/- Proof outline. Fix `p₀ ∈ U`. Compactness of the sphere (tube lemma) gives a ball around `p₀` on which `g` is analytic at
every `(p, z)` with `z` on the sphere. The integral is then analytic on that ball by the parametric power-series argument above
(`analyticOnNhd_circleIntegral_open_param`): a uniform majorant for the change-of-origin series of `g(·, z)` at `p₀`, termwise
integration, and a finite cover of the parameter interval. The case `R = 0` needs no separate treatment: the circle integral
then vanishes identically. The radius is nonnegative because `R < 0` would make the sphere empty. -/
/-- A circle integral of a jointly analytic function is analytic in the parameter. -/
theorem analyticOnNhd_circleIntegral_param {g : (ℂ × ℂ) × ℂ → ℂ} {U : Set (ℂ × ℂ)} {R : ℝ} (hR : 0 ≤ R)
    (hg : ∀ p ∈ U, ∀ z ∈ Metric.sphere (0 : ℂ) R, AnalyticAt ℂ g (p, z)) :
    AnalyticOnNhd ℂ (fun p => ∮ z in C(0, R), g (p, z)) U := by
  intro p₀ hp₀
  -- joint analyticity of `g` on a product neighbourhood of `p₀` times the sphere (compactness)
  have hA : ∀ᶠ p in nhds p₀, ∀ z ∈ Metric.sphere (0 : ℂ) R, AnalyticAt ℂ g (p, z) := by
    refine IsCompact.eventually_forall_of_forall_eventually
      (P := fun p z => AnalyticAt ℂ g (p, z)) (isCompact_sphere (0 : ℂ) R) fun z hz => ?_
    exact (hg p₀ hp₀ z hz).eventually_analyticAt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hA
  have hf : AnalyticOnNhd ℂ g (Metric.ball p₀ δ ×ˢ Metric.sphere (0 : ℂ) R) := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    exact hball (Metric.mem_ball.1 hp) z hz
  exact analyticOnNhd_circleIntegral_open_param Metric.isOpen_ball hR hf p₀
    (Metric.mem_ball_self hδ)

open Complex Filter Topology Metric in
/-- A circle integral `∮ k z • F (z, H)` over a positive radius, where `k` is continuous on the circle and
`F` is analytic at every `(z, H)` with `z` on the circle and `H` near `H₀`, is analytic in `H` at `H₀`. -/
private theorem circleIntegral_analyticAt_of_pos {F : ℂ × ℂ → ℂ} {k : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hk : ContinuousOn k (sphere (0 : ℂ) R)) {H₀ : ℂ}
    (hF : ∀ᶠ H in 𝓝 H₀, ∀ z ∈ sphere (0 : ℂ) R, AnalyticAt ℂ F (z, H)) :
    AnalyticAt ℂ (fun H => ∮ z in C(0, R), k z • F (z, H)) H₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hF
  have hSc : IsCompact (sphere (0 : ℂ) R) := isCompact_sphere _ _
  have hKc : IsCompact (sphere (0 : ℂ) R ×ˢ closedBall H₀ (ε / 2)) :=
    hSc.prod (isCompact_closedBall _ _)
  have hKan : ∀ x ∈ sphere (0 : ℂ) R ×ˢ closedBall H₀ (ε / 2), AnalyticAt ℂ F x := by
    rintro ⟨z, H⟩ ⟨hz, hH⟩
    exact hball (lt_of_le_of_lt (mem_closedBall.1 hH) (by linarith)) z hz
  have hSmem : ∀ θ : ℝ, circleMap 0 R θ ∈ sphere (0 : ℂ) R := fun θ =>
    circleMap_mem_sphere 0 hR.le θ
  have hDcont : ContinuousOn (fun x : ℂ × ℂ => fderiv ℂ F x (0, 1))
      (sphere (0 : ℂ) R ×ˢ closedBall H₀ (ε / 2)) := by
    intro x hx
    have hc : ContDiffAt ℂ 1 F x := (hKan x hx).contDiffAt
    have h1 : ContinuousAt (fderiv ℂ F) x := (hc.fderiv_right (m := 0) (by simp)).continuousAt
    exact (h1.clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hDcont
  obtain ⟨Ck, hCk⟩ := hSc.exists_bound_of_continuousOn hk
  have hCk0 : 0 ≤ Ck := le_trans (norm_nonneg _) (hCk _ (hSmem 0))
  have hdc : Continuous (fun θ : ℝ => deriv (circleMap 0 R) θ) := by
    have e : (fun θ : ℝ => deriv (circleMap 0 R) θ) = fun θ => circleMap 0 R θ * I :=
      funext fun θ => deriv_circleMap 0 R θ
    rw [e]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hkc : Continuous (fun θ : ℝ => k (circleMap 0 R θ)) :=
    hk.comp_continuous (continuous_circleMap 0 R) hSmem
  have hFc : ∀ H ∈ closedBall H₀ (ε / 2), Continuous (fun θ : ℝ => F (circleMap 0 R θ, H)) := by
    intro H hH
    refine continuous_iff_continuousAt.2 fun θ => ?_
    exact ContinuousAt.comp (f := fun θ : ℝ => (circleMap 0 R θ, H))
      (hKan (circleMap 0 R θ, H) ⟨hSmem θ, hH⟩).continuousAt
      ((continuous_circleMap 0 R).prodMk continuous_const).continuousAt
  have hDc : ∀ H ∈ closedBall H₀ (ε / 2),
      Continuous (fun θ : ℝ => fderiv ℂ F (circleMap 0 R θ, H) (0, 1)) := by
    intro H hH
    exact hDcont.comp_continuous ((continuous_circleMap 0 R).prodMk continuous_const)
      (fun θ => ⟨hSmem θ, hH⟩)
  have hFn_cont : ∀ H ∈ closedBall H₀ (ε / 2), Continuous (fun θ : ℝ =>
      deriv (circleMap 0 R) θ • (k (circleMap 0 R θ) • F (circleMap 0 R θ, H))) :=
    fun H hH => hdc.smul (hkc.smul (hFc H hH))
  have hF'_cont : ∀ H ∈ closedBall H₀ (ε / 2), Continuous (fun θ : ℝ =>
      deriv (circleMap 0 R) θ • (k (circleMap 0 R θ) • fderiv ℂ F (circleMap 0 R θ, H) (0, 1))) :=
    fun H hH => hdc.smul (hkc.smul (hDc H hH))
  have hbound : ∀ H ∈ closedBall H₀ (ε / 2), ∀ θ : ℝ,
      ‖deriv (circleMap 0 R) θ • (k (circleMap 0 R θ) • fderiv ℂ F (circleMap 0 R θ, H) (0, 1))‖
        ≤ R * Ck * M := by
    intro H hH θ
    have hd : ‖deriv (circleMap 0 R) θ‖ = R := by
      rw [deriv_circleMap, norm_mul, norm_I, mul_one, norm_circleMap_zero, abs_of_pos hR]
    have hk' : ‖k (circleMap 0 R θ)‖ ≤ Ck := hCk _ (hSmem θ)
    have hD' : ‖fderiv ℂ F (circleMap 0 R θ, H) (0, 1)‖ ≤ M := hM (circleMap 0 R θ, H) ⟨hSmem θ, hH⟩
    rw [norm_smul, norm_smul, hd]
    calc R * (‖k (circleMap 0 R θ)‖ * ‖fderiv ℂ F (circleMap 0 R θ, H) (0, 1)‖)
        ≤ R * (Ck * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hk' hD' (norm_nonneg _) hCk0) hR.le
      _ = R * Ck * M := by ring
  have hderiv_pt : ∀ θ : ℝ, ∀ x ∈ closedBall H₀ (ε / 2), HasDerivAt
      (fun y : ℂ => deriv (circleMap 0 R) θ • (k (circleMap 0 R θ) • F (circleMap 0 R θ, y)))
      (deriv (circleMap 0 R) θ • (k (circleMap 0 R θ) • fderiv ℂ F (circleMap 0 R θ, x) (0, 1))) x := by
    intro θ x hx
    have hFa : HasFDerivAt F (fderiv ℂ F (circleMap 0 R θ, x)) (circleMap 0 R θ, x) :=
      ((hKan (circleMap 0 R θ, x) ⟨hSmem θ, hx⟩).differentiableAt).hasFDerivAt
    have hline : HasDerivAt (fun y : ℂ => (circleMap 0 R θ, y)) ((0 : ℂ), (1 : ℂ)) x :=
      (hasDerivAt_const x (circleMap 0 R θ)).prodMk (hasDerivAt_id' x)
    have hcomp := hFa.comp_hasDerivAt x hline
    exact (hcomp.const_smul (k (circleMap 0 R θ))).const_smul (deriv (circleMap 0 R) θ)
  have hΦdiff : DifferentiableOn ℂ (fun H => ∮ z in C(0, R), k z • F (z, H)) (ball H₀ (ε / 4)) := by
    intro H₁ hH₁
    have hH₁' : H₁ ∈ closedBall H₀ (ε / 2) := by
      rw [mem_ball] at hH₁
      rw [mem_closedBall]
      linarith
    have hsub : ∀ x ∈ ball H₁ (ε / 4), x ∈ closedBall H₀ (ε / 2) := by
      intro x hx
      rw [mem_ball] at hx hH₁
      rw [mem_closedBall]
      linarith [dist_triangle x H₁ H₀]
    have hopen : ∀ x ∈ ball H₀ (ε / 4), x ∈ closedBall H₀ (ε / 2) := by
      intro x hx
      rw [mem_ball] at hx
      rw [mem_closedBall]
      linarith
    have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi)
      (F := fun x θ => deriv (circleMap 0 R) θ • (k (circleMap 0 R θ) • F (circleMap 0 R θ, x)))
      (F' := fun x θ => deriv (circleMap 0 R) θ •
        (k (circleMap 0 R θ) • fderiv ℂ F (circleMap 0 R θ, x) (0, 1)))
      (bound := fun _ => R * Ck * M) (x₀ := H₁) (s := ball H₁ (ε / 4))
      (Metric.ball_mem_nhds H₁ (by linarith))
      (Filter.Eventually.mono (isOpen_ball.mem_nhds hH₁) fun x hx =>
        (hFn_cont x (hopen x hx)).aestronglyMeasurable)
      ((hFn_cont H₁ hH₁').intervalIntegrable _ _)
      (hF'_cont H₁ hH₁').aestronglyMeasurable
      (MeasureTheory.ae_of_all _ fun t _ x hx => hbound x (hsub x hx) t)
      intervalIntegrable_const
      (MeasureTheory.ae_of_all _ fun t _ x hx => hderiv_pt t x (hsub x hx))
    exact key.2.differentiableAt.differentiableWithinAt
  exact hΦdiff.analyticAt (Metric.ball_mem_nhds H₀ (by linarith))

/- Proof sketch. Fix `H₀ ∈ U` and `0 < ρ' < ρ`. By compactness of the closed disk of radius `ρ'` there is `ε > 0` with `F` analytic
at `(s, H)` for `‖s‖ ≤ ρ'`, `‖H - H₀‖ < ε` (finitely many polydisks). For such `H` the Cauchy formula
(`Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable`, `HasFPowerSeriesOnBall.factorial_smul`, or
`iteratedDeriv` as `n! (2πi)⁻¹ ∮ F(s, H) s^{-n-1} ds`) writes the iterated derivative at `0` as a circle integral of radius `ρ'`
of `(H, s) ↦ s^{-q-1} F (s, H)`, jointly analytic near `{H} × sphere 0 ρ'`; conclude by the parametric circle integral
(`analyticOnNhd_circleIntegral_param`, after embedding `H` as `(H, 0)`, or its one-parameter analogue). -/
/-- The Taylor coefficients in the first variable of a jointly analytic function are analytic in the second. -/
theorem analyticOnNhd_iteratedDeriv_param {F : ℂ × ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) {U : Set ℂ}
    (hF : ∀ s ∈ Metric.ball (0 : ℂ) ρ, ∀ H ∈ U, AnalyticAt ℂ F (s, H)) (q : ℕ) :
    AnalyticOnNhd ℂ (fun H => iteratedDeriv q (fun s => F (s, H)) 0) U := by
  intro H₀ hH₀
  have hr0 : (0 : ℝ) < ρ / 2 := half_pos hρ
  have hrρ : ρ / 2 < ρ := half_lt_self hρ
  -- uniform analyticity on the closed disk of radius ρ / 2 for parameters near H₀
  have hA : ∀ᶠ H in nhds H₀, ∀ s ∈ Metric.closedBall (0 : ℂ) (ρ / 2), AnalyticAt ℂ F (s, H) := by
    refine IsCompact.eventually_forall_of_forall_eventually
      (P := fun H s => AnalyticAt ℂ F (s, H)) (isCompact_closedBall (0 : ℂ) (ρ / 2)) fun s hs => ?_
    have h0 : AnalyticAt ℂ F (s, H₀) := hF s (Metric.closedBall_subset_ball hrρ hs) H₀ hH₀
    exact (continuous_swap.tendsto (H₀, s)).eventually h0.eventually_analyticAt
  have hA' : ∀ᶠ H in nhds H₀, ∀ z ∈ Metric.sphere (0 : ℂ) (ρ / 2), AnalyticAt ℂ F (z, H) :=
    hA.mono fun H hH z hz => hH z (Metric.sphere_subset_closedBall hz)
  have hne : ∀ z ∈ Metric.sphere (0 : ℂ) (ρ / 2), z ≠ 0 := fun z hz h0 => by
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz
    exact hr0.ne hz
  have hk : ContinuousOn (fun z : ℂ => z⁻¹ ^ q * z⁻¹) (Metric.sphere (0 : ℂ) (ρ / 2)) :=
    ((continuousOn_id.inv₀ hne).pow q).mul (continuousOn_id.inv₀ hne)
  have hΦ := circleIntegral_analyticAt_of_pos (F := F) (k := fun z : ℂ => z⁻¹ ^ q * z⁻¹) hr0 hk hA'
  obtain ⟨rr, hrr⟩ : ∃ rr : NNReal, (rr : ℝ) = ρ / 2 := ⟨⟨ρ / 2, hr0.le⟩, rfl⟩
  have hrr_pos : 0 < rr := by
    rw [← NNReal.coe_pos, hrr]
    exact hr0
  -- Cauchy's formula for the Taylor coefficient, for parameters whose slice is analytic on the disk
  have hCauchy : ∀ H : ℂ, (∀ s ∈ Metric.closedBall (0 : ℂ) (ρ / 2), AnalyticAt ℂ F (s, H)) →
      iteratedDeriv q (fun s => F (s, H)) 0 =
        (q.factorial : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ z in C(0, ρ / 2), (z⁻¹ ^ q * z⁻¹) • F (z, H)) := by
    intro H hH
    have hdiff : DifferentiableOn ℂ (fun s => F (s, H)) (Metric.closedBall (0 : ℂ) (rr : ℝ)) := by
      intro s hs
      rw [hrr] at hs
      have hp : DifferentiableAt ℂ (fun s : ℂ => (s, H)) s :=
        differentiableAt_id.prodMk (differentiableAt_const H)
      exact ((hH s hs).differentiableAt.comp s hp).differentiableWithinAt
    have hps := hdiff.hasFPowerSeriesOnBall hrr_pos
    have hfac := hps.factorial_smul 1 q
    rw [iteratedDeriv_eq_iteratedFDeriv, ← hfac, cauchyPowerSeries_apply, hrr, nsmul_eq_mul,
      smul_eq_mul]
    congr 1
    congr 1
    congr 1
    funext z
    simp [mul_assoc]
  have hD : ∀ᶠ H in nhds H₀, iteratedDeriv q (fun s => F (s, H)) 0 =
      (q.factorial : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ z in C(0, ρ / 2), (z⁻¹ ^ q * z⁻¹) • F (z, H)) :=
    hA.mono fun H hH => hCauchy H hH
  have hG : AnalyticAt ℂ (fun H => (q.factorial : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∮ z in C(0, ρ / 2), (z⁻¹ ^ q * z⁻¹) • F (z, H))) H₀ :=
    analyticAt_const.mul (analyticAt_const.mul hΦ)
  exact hG.congr (hD.mono fun H h => h.symm)

end Hilbert16.MixedLayers
