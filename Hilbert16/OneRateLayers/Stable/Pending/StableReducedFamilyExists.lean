import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableComposition
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFieldAt
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalEquations
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalPolynomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.OneRateLayers.Stable.ReducedDefs
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators Topology

/-! ### Private analytic and Cauchy helpers -/

private theorem srf_analyticOnNhd_of_tendstoUniformlyOn_fd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {f : ℕ → E → ℂ} {g : E → ℂ}
    (hf : ∀ k, AnalyticOnNhd ℂ (f k) U) (hfg : TendstoUniformlyOn f g Filter.atTop U) :
    AnalyticOnNhd ℂ g U := by
  classical
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hU' : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have hf' : ∀ k, AnalyticOnNhd ℂ (fun y => f k (e.symm y)) (e.symm ⁻¹' U) := fun k =>
    (hf k).compContinuousLinearMap (u := (e.symm : (Fin (Module.finrank ℂ E) → ℂ) →L[ℂ] E))
  have hfg' : TendstoUniformlyOn (fun k y => f k (e.symm y)) (fun y => g (e.symm y))
      Filter.atTop (e.symm ⁻¹' U) :=
    (hfg.comp e.symm).mono fun _ hy => hy
  have hG : AnalyticOnNhd ℂ (fun y => g (e.symm y)) (e.symm ⁻¹' U) :=
    analyticOnNhd_of_tendstoUniformlyOn hU' hf' hfg'
  intro x hx
  have hxe : e x ∈ e.symm ⁻¹' U := by simpa using hx
  have h := (hG (e x) hxe).compContinuousLinearMap
    (u := (e : E →L[ℂ] (Fin (Module.finrank ℂ E) → ℂ))) (x := x)
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using h

private theorem srf_analyticOnNhd_tsum_of_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {f : ℕ → E → ℂ}
    (hf : ∀ d, AnalyticOnNhd ℂ (f d) U) {u : ℕ → ℝ} (hu : Summable u)
    (hb : ∀ d, ∀ x ∈ U, ‖f d x‖ ≤ u d) : AnalyticOnNhd ℂ (fun x => ∑' d, f d x) U :=
  srf_analyticOnNhd_of_tendstoUniformlyOn_fd hU
    (fun M => Finset.analyticOnNhd_fun_sum (Finset.range M) fun d _ => hf d)
    (tendstoUniformlyOn_tsum_nat hu hb)

private theorem srf_exists_analytic_fixedPoint
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {U : Set P} (hU : IsOpen U) {c : ℂ} {R₀ R₁ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₀)
    {F : P → ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ (fun x : P × ℂ => F x.1 x.2) (U ×ˢ Metric.ball c R₀))
    (hmaps : ∀ p ∈ U, ∀ y ∈ Metric.ball c R₀, ‖F p y - c‖ ≤ R₁)
    (hlip : ∀ p ∈ U, ∀ y ∈ Metric.ball c R₀, ∀ y' ∈ Metric.ball c R₀,
      ‖F p y - F p y'‖ ≤ ‖y - y'‖ / 2) :
    ∃ u : P → ℂ, AnalyticOnNhd ℂ u U ∧ ∀ p ∈ U, u p = F p (u p) ∧ ‖u p - c‖ ≤ R₁ := by
  have hR₀ : 0 < R₀ := lt_of_le_of_lt hR₁ hR
  let u : ℕ → P → ℂ := fun k => Nat.rec (fun _ => c) (fun _ v => fun p => F p (v p)) k
  have hu0 : ∀ p, u 0 p = c := fun _ => rfl
  have husucc : ∀ k p, u (k + 1) p = F p (u k p) := fun _ _ => rfl
  have hball : ∀ k, ∀ p ∈ U, u k p ∈ Metric.ball c R₀ := by
    intro k
    induction k with
    | zero =>
        intro p _
        rw [hu0 p]
        exact Metric.mem_ball_self hR₀
    | succ k ih =>
        intro p hp
        rw [husucc k p, Metric.mem_ball, dist_eq_norm]
        exact lt_of_le_of_lt (hmaps p hp (u k p) (ih p hp)) hR
  have hstep : ∀ k, ∀ p ∈ U, ‖u (k + 1) p - u k p‖ ≤ R₁ * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero =>
        intro p hp
        rw [husucc 0 p, hu0 p]
        simpa using hmaps p hp c (Metric.mem_ball_self hR₀)
    | succ k ih =>
        intro p hp
        rw [husucc (k + 1) p, husucc k p]
        calc ‖F p (u (k + 1) p) - F p (u k p)‖ ≤ ‖u (k + 1) p - u k p‖ / 2 :=
              hlip p hp (u (k + 1) p) (hball (k + 1) p hp) (u k p) (hball k p hp)
          _ ≤ (R₁ * (1 / 2) ^ k) / 2 := by linarith [ih p hp]
          _ = R₁ * (1 / 2) ^ (k + 1) := by rw [pow_succ]; ring
  have hgeom : ∀ k n, ∀ p ∈ U,
      ‖u (n + k) p - u n p‖ ≤ R₁ * (∑ i ∈ Finset.range k, (1 / 2) ^ (n + i)) := by
    intro k
    induction k with
    | zero =>
        intro n p _
        simp
    | succ k ih =>
        intro n p hp
        rw [Nat.add_succ]
        have h1 : ‖u ((n + k) + 1) p - u (n + k) p‖ ≤ R₁ * (1 / 2) ^ (n + k) := hstep (n + k) p hp
        have h2 := ih n p hp
        have hsplit : u ((n + k) + 1) p - u n p =
            (u ((n + k) + 1) p - u (n + k) p) + (u (n + k) p - u n p) := by ring
        rw [hsplit]
        calc ‖(u ((n + k) + 1) p - u (n + k) p) + (u (n + k) p - u n p)‖
            ≤ ‖u ((n + k) + 1) p - u (n + k) p‖ + ‖u (n + k) p - u n p‖ := norm_add_le _ _
          _ ≤ R₁ * (1 / 2) ^ (n + k) + R₁ * (∑ i ∈ Finset.range k, (1 / 2) ^ (n + i)) :=
              add_le_add h1 h2
          _ = R₁ * (∑ i ∈ Finset.range (k + 1), (1 / 2) ^ (n + i)) := by
              rw [Finset.sum_range_succ]; ring
  have hsum_le : ∀ n k, ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (n + i) ≤ 2 * (1 / 2) ^ n := by
    intro n k
    have hfac : ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (n + i)
        = (1 / 2) ^ n * ∑ i ∈ Finset.range k, (1 / 2) ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← pow_add]
    rw [hfac]
    have hg : ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i ≤ 2 := by
      have hs : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ i) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hle := hs.sum_le_tsum (Finset.range k) (fun _ _ => by positivity)
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
      have htwo : (1 - (1 : ℝ) / 2)⁻¹ = 2 := by norm_num
      rw [htwo] at hle
      simpa [one_div, inv_pow] using hle
    calc (1 / 2) ^ n * ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i ≤ (1 / 2) ^ n * 2 :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = 2 * (1 / 2) ^ n := by ring
  have htail : ∀ n m, n ≤ m → ∀ p ∈ U, ‖u m p - u n p‖ ≤ 2 * R₁ * (1 / 2) ^ n := by
    intro n m hnm p hp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    calc ‖u (n + k) p - u n p‖ ≤ R₁ * (∑ i ∈ Finset.range k, (1 / 2) ^ (n + i)) := hgeom k n p hp
      _ ≤ R₁ * (2 * (1 / 2) ^ n) := mul_le_mul_of_nonneg_left (hsum_le n k) hR₁
      _ = 2 * R₁ * (1 / 2) ^ n := by ring
  have hucauchy : ∀ ε > 0, ∃ N₀, ∀ m ≥ N₀, ∀ n ≥ N₀, ∀ p ∈ U, dist (u m p) (u n p) < ε := by
    intro ε hε
    have hlim : Filter.Tendsto (fun N₀ : ℕ => 2 * R₁ * (1 / 2) ^ N₀) Filter.atTop (nhds 0) := by
      have hp : Filter.Tendsto (fun N₀ : ℕ => (1 / 2 : ℝ) ^ N₀) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
      simpa [mul_assoc] using hp.const_mul (2 * R₁)
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N₀, hN₀⟩ := hlim ε hε
    have hN₀' : 2 * R₁ * (1 / 2) ^ N₀ < ε := by
      have h := hN₀ N₀ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    refine ⟨N₀, fun m hm n hn p hp => ?_⟩
    rcases le_total n m with hmn | hmn
    · have h1 := htail n m hmn p hp
      have h2 : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ N₀ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have h3 : 2 * R₁ * (1 / 2) ^ n ≤ 2 * R₁ * (1 / 2) ^ N₀ :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (le_trans h1 h3) hN₀'
    · have h1 := htail m n hmn p hp
      have h2 : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ N₀ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      have h3 : 2 * R₁ * (1 / 2) ^ m ≤ 2 * R₁ * (1 / 2) ^ N₀ :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      rw [dist_eq_norm, norm_sub_rev]
      exact lt_of_le_of_lt (le_trans h1 h3) hN₀'
  have hcauchy : ∀ p ∈ U, CauchySeq (fun k => u k p) := by
    intro p hp
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hucauchy ε hε
    exact ⟨N₀, fun m hm n hn => hN₀ m hm n hn p hp⟩
  let g : P → ℂ := fun p => Filter.limUnder Filter.atTop (fun k => u k p)
  have hg : ∀ p ∈ U, Filter.Tendsto (fun k => u k p) Filter.atTop (nhds (g p)) :=
    fun p hp => (hcauchy p hp).tendsto_limUnder
  have huni : TendstoUniformlyOn u g Filter.atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hucauchy (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn p hp => ?_⟩
    obtain ⟨k, hkg⟩ := Metric.tendsto_atTop.mp (hg p hp) (ε / 2) (half_pos hε)
    have h1 : dist (u n p) (u (max N₀ k) p) < ε / 2 := hN₀ n hn (max N₀ k) (le_max_left _ _) p hp
    have h2 : dist (u (max N₀ k) p) (g p) < ε / 2 := hkg (max N₀ k) (le_max_right _ _)
    calc dist (g p) (u n p) = dist (u n p) (g p) := dist_comm _ _
      _ ≤ dist (u n p) (u (max N₀ k) p) + dist (u (max N₀ k) p) (g p) := dist_triangle _ _ _
      _ < ε := by linarith
  have hana : ∀ k, AnalyticOnNhd ℂ (u k) U := by
    intro k
    induction k with
    | zero => exact analyticOnNhd_const
    | succ k ih =>
        have hpair : AnalyticOnNhd ℂ (fun p : P => (p, u k p)) U :=
          analyticOnNhd_id.prod ih
        have hmaps' : MapsTo (fun p : P => (p, u k p)) U (U ×ˢ Metric.ball c R₀) :=
          fun p hp => ⟨hp, hball k p hp⟩
        simpa [Function.comp_def, husucc] using hF.comp hpair hmaps'
  have hgan : AnalyticOnNhd ℂ g U :=
    srf_analyticOnNhd_of_tendstoUniformlyOn_fd hU hana huni
  have hbound : ∀ p ∈ U, ‖g p - c‖ ≤ R₁ := by
    intro p hp
    have h3 : Filter.Tendsto (fun k => u (k + 1) p) Filter.atTop (nhds (g p)) :=
      (hg p hp).comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun k => ‖u (k + 1) p - c‖) Filter.atTop (nhds ‖g p - c‖) :=
      (h3.sub tendsto_const_nhds).norm
    exact le_of_tendsto h2 (Filter.Eventually.of_forall fun k => hmaps p hp (u k p) (hball k p hp))
  refine ⟨g, hgan, fun p hp => ⟨?_, hbound p hp⟩⟩
  have hFcont : ContinuousAt (fun y : ℂ => F p y) (g p) := by
    have hmem : (p, g p) ∈ U ×ˢ Metric.ball c R₀ := by
      refine ⟨hp, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt (hbound p hp) hR
    have hcont := (hF (p, g p) hmem).continuousAt
    simpa [Function.comp_def] using
      hcont.comp (ContinuousAt.prodMk continuousAt_const continuousAt_id)
  have h1 : Filter.Tendsto (fun k => u (k + 1) p) Filter.atTop (nhds (F p (g p))) :=
    (hFcont.tendsto.comp (hg p hp)).congr' (Filter.Eventually.of_forall fun k => husucc k p)
  have h3 : Filter.Tendsto (fun k => u (k + 1) p) Filter.atTop (nhds (g p)) :=
    (hg p hp).comp (Filter.tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h3 h1

private lemma srf_iterate_dslope_zero {f : ℂ → ℂ} {r : ℝ} {K : ℕ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hK : ∀ i ≤ K, iteratedDeriv i f 0 = 0) (hr : 0 < r) (k : ℕ) (hk : k ≤ K) :
    ((Function.swap dslope 0)^[k] f) 0 = 0 := by
  have han : AnalyticAt ℂ f 0 :=
    hf.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  set p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n f 0 / n.factorial)
  have hp : HasFPowerSeriesAt f p 0 := han.hasFPowerSeriesAt
  have h_iter := HasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope k hp
  have h_coeff : ((Function.swap dslope 0)^[k] f) 0 =
      (FormalMultilinearSeries.fslope^[k] p).coeff 0 := by
    rw [← h_iter.coeff_zero 1, FormalMultilinearSeries.coeff]
  rw [h_coeff, FormalMultilinearSeries.coeff_iterate_fslope, zero_add,
    FormalMultilinearSeries.coeff_ofScalars, hK k hk, zero_div]

private lemma srf_norm_iterate_dslope_le {f : ℂ → ℂ} {r M : ℝ} {K : ℕ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hM : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖f z‖ ≤ M)
    (hK : ∀ i ≤ K, iteratedDeriv i f 0 = 0) (hr : 0 < r) :
    ∀ n ≤ K + 1,
      DifferentiableOn ℂ ((Function.swap dslope 0)^[n] f) (Metric.ball 0 r) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, ‖((Function.swap dslope 0)^[n] f) z‖ ≤ M / r ^ n) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨hf, by simpa using hM⟩
  | succ n ih =>
    intro hn_succ
    have hn : n ≤ K := Nat.le_of_lt_add_one hn_succ
    have ⟨hd, hbd⟩ := ih (Nat.le_succ_of_le hn)
    have hnhds : Metric.ball (0 : ℂ) r ∈ nhds 0 :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
    have hd_succ : DifferentiableOn ℂ ((Function.swap dslope 0)^[n + 1] f) (Metric.ball 0 r) := by
      rw [Function.iterate_succ_apply']
      exact (Complex.differentiableOn_dslope hnhds).mpr hd
    refine ⟨hd_succ, fun z hz => ?_⟩
    rw [Function.iterate_succ_apply']
    have h0 : ((Function.swap dslope 0)^[n] f) 0 = 0 :=
      srf_iterate_dslope_zero hf hK hr n hn
    have h_maps : MapsTo ((Function.swap dslope 0)^[n] f) (Metric.ball 0 r)
        (Metric.closedBall (((Function.swap dslope 0)^[n] f) 0) (M / r ^ n)) := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm, h0, sub_zero]
      exact hbd w hw
    have h_le := Complex.norm_dslope_le_div_of_mapsTo_ball hd h_maps hz
    exact h_le.trans_eq (by rw [div_div, ← pow_succ])

private theorem srf_norm_le_of_iteratedDeriv_eq_zero {f : ℂ → ℂ} {r M : ℝ} {K : ℕ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hM : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖f z‖ ≤ M)
    (hK : ∀ i ≤ K, iteratedDeriv i f 0 = 0) {z : ℂ} (hz : ‖z‖ < r) :
    ‖f z‖ ≤ M * (‖z‖ / r) ^ (K + 1) := by
  have hr : 0 < r := (norm_nonneg z).trans_lt hz
  have hz_mem : z ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball] using hz
  have h_iter_zero : ∀ k < K + 1, ((Function.swap dslope 0)^[k] f) 0 = 0 := fun k hk =>
    srf_iterate_dslope_zero hf hK hr k (Nat.le_of_lt_add_one hk)
  have h_id := pow_sub_smul_iterate_dslope_of_zero (K + 1) h_iter_zero z
  simp only [sub_zero, smul_eq_mul] at h_id
  have ⟨_, hbd⟩ := srf_norm_iterate_dslope_le hf hM hK hr (K + 1) le_rfl
  have h_norm : ‖f z‖ = ‖z‖ ^ (K + 1) * ‖((Function.swap dslope 0)^[K + 1] f) z‖ := by
    rw [← h_id, norm_mul, norm_pow]
  have h_mul : ‖z‖ ^ (K + 1) * ‖((Function.swap dslope 0)^[K + 1] f) z‖ ≤
      ‖z‖ ^ (K + 1) * (M / r ^ (K + 1)) :=
    mul_le_mul_of_nonneg_left (hbd z hz_mem) (by positivity)
  refine (h_norm.trans_le h_mul).trans_eq ?_
  rw [div_pow]
  ring

private theorem srf_iteratedDeriv_slice
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set (E × ℂ)} (hW : IsOpen W) {G : E × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G W) (x : E) (hx : (x, 0) ∈ W) (j : ℕ) :
    iteratedDeriv j (fun v => G (x, v)) 0 =
      iteratedFDeriv ℂ j G (x, 0) (fun _ => (0, 1)) := by
  let a : E × ℂ := (x, 0)
  let S₀ : Set (E × ℂ) := (fun z : E × ℂ => z + a) ⁻¹' W
  let L : ℂ →L[ℂ] E × ℂ := ContinuousLinearMap.inr ℂ E ℂ
  let T : E × ℂ → ℂ := fun z => G (z + a)
  have hSopen : IsOpen S₀ := hW.preimage (continuous_id.add continuous_const)
  have hPreopen : IsOpen (L ⁻¹' S₀) := hSopen.preimage L.continuous
  have haS : (0 : E × ℂ) ∈ S₀ := by change (0 : E × ℂ) + a ∈ W; simpa [a] using hx
  have hL0 : L 0 ∈ S₀ := by change L 0 + a ∈ W; simpa [L, a] using hx
  have hT : ContDiffOn ℂ j T S₀ := by
    intro z hz
    have hshift : AnalyticAt ℂ (fun y : E × ℂ => y + a) z := by fun_prop
    have hanalytic : AnalyticAt ℂ T z :=
      AnalyticAt.comp (f := fun y : E × ℂ => y + a) (hG (z + a) hz) hshift
    exact hanalytic.contDiffAt.contDiffWithinAt
  have hcomp := L.iteratedFDerivWithin_comp_right (f := T) hT hSopen.uniqueDiffOn
    hPreopen.uniqueDiffOn hL0 (i := j) le_rfl
  have hTwithin : iteratedFDerivWithin ℂ j T S₀ (0, 0) = iteratedFDeriv ℂ j T (0, 0) :=
    iteratedFDerivWithin_of_isOpen j hSopen (x := (0, 0)) haS
  have hLinewithin :
      iteratedFDerivWithin ℂ j (T ∘ L) (L ⁻¹' S₀) 0 = iteratedFDeriv ℂ j (T ∘ L) 0 :=
    iteratedFDerivWithin_of_isOpen j hPreopen (x := 0) (by simpa using haS)
  have hEval := congrArg (fun f => f (fun _ : Fin j => (1 : ℂ))) hcomp
  have hcompEval :
      iteratedFDeriv ℂ j (T ∘ L) 0 (fun _ : Fin j => (1 : ℂ)) =
        iteratedFDeriv ℂ j T (0, 0) (fun _ : Fin j => (0, 1)) := by
    rw [← hLinewithin, ← hTwithin]
    simpa [L, ContinuousMultilinearMap.compContinuousLinearMap_apply] using hEval
  have hslice : (fun v : ℂ => G (x, v)) = T ∘ L := by funext v; simp [T, L, a]
  calc
    iteratedDeriv j (fun v => G (x, v)) 0 =
        iteratedFDeriv ℂ j (fun v => G (x, v)) 0 (fun _ : Fin j => (1 : ℂ)) := by
      rw [iteratedDeriv_eq_iteratedFDeriv]
    _ = iteratedFDeriv ℂ j (T ∘ L) 0 (fun _ : Fin j => (1 : ℂ)) := by rw [hslice]
    _ = iteratedFDeriv ℂ j T 0 (fun _ : Fin j => (0, 1)) := hcompEval
    _ = iteratedFDeriv ℂ j G (x, 0) (fun _ : Fin j => (0, 1)) := by
      have hshift := iteratedFDeriv_comp_add_right (𝕜 := ℂ) (f := G) j a (0 : E × ℂ)
      have heval := congrArg (fun f : ContinuousMultilinearMap ℂ (fun _ : Fin j => E × ℂ) ℂ =>
        f (fun _ : Fin j => (0, 1))) hshift
      simpa [T, a] using heval

private theorem srf_analyticOnNhd_iteratedDeriv_snd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set (E × ℂ)} (hW : IsOpen W) {G : E × ℂ → ℂ} (hG : AnalyticOnNhd ℂ G W) (j : ℕ) :
    AnalyticOnNhd ℂ (fun x => iteratedDeriv j (fun v => G (x, v)) 0) {x | (x, 0) ∈ W} := by
  let A : Set E := {x | (x, 0) ∈ W}
  let v : Fin j → E × ℂ := fun _ => (0, 1)
  let ev : ContinuousMultilinearMap ℂ (fun _ : Fin j => E × ℂ) ℂ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f => f v
        map_add' := by intro f g; simp
        map_smul' := by intro c f; simp }
      (∏ i, ‖v i‖) (by intro f; simpa [mul_comm] using (f.le_opNorm v))
  have hAopen : IsOpen A := hW.preimage (ContinuousLinearMap.inl ℂ E ℂ).continuous
  have hder : AnalyticOnNhd ℂ (fun y : E × ℂ => iteratedFDeriv ℂ j G y v) W := by
    have hc := ev.comp_analyticOnNhd (hG.iteratedFDeriv_of_isOpen hW j)
    exact AnalyticOnNhd.congr hW hc fun y _ => by simp [ev, LinearMap.mkContinuous_apply]
  have hpair : AnalyticOnNhd ℂ (fun x : E => (x, (0 : ℂ))) A :=
    AnalyticOnNhd.congr hAopen ((ContinuousLinearMap.inl ℂ E ℂ).analyticOnNhd (s := A))
      fun x _ => by simp [ContinuousLinearMap.inl_apply]
  have hcomp : AnalyticOnNhd ℂ (fun x : E => iteratedFDeriv ℂ j G (x, 0) v) A := by
    simpa [A, Function.comp_def] using hder.comp hpair fun _ hx => hx
  exact AnalyticOnNhd.congr hAopen hcomp fun x hx => (srf_iteratedDeriv_slice hW hG x hx j).symm

private theorem srf_norm_iteratedDeriv_le_of_sphere_bound {c : ℂ} {R C : ℝ} {f : ℂ → ℂ}
    (n : ℕ) (hR : 0 < R) (hf : DiffContOnCl ℂ f (Metric.ball c R))
    (hC : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ C) :
    ‖iteratedDeriv n f c‖ ≤ n.factorial * C / R ^ n := by
  have hp (z) (hz : z ∈ Metric.sphere c R) :
      ‖(z - c)⁻¹ ^ (n + 1) • f z‖ ≤ C / (R ^ n * R) := by
    simpa [norm_smul, norm_pow, norm_inv, ← div_eq_inv_mul, mem_sphere_iff_norm.1 hz] using!
      (div_le_div_iff_of_pos_right (mul_pos (pow_pos hR n) hR)).2 (hC z hz)
  have hform : (∮ z in C(c, R), (z - c)⁻¹ ^ (n + 1) • f z) =
      (2 * Real.pi * Complex.I / n.factorial) • iteratedDeriv n f c := by
    simpa [one_div, inv_pow] using
      (DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul hR n hf)
  have hq : iteratedDeriv n f c = n.factorial • (2 * Real.pi * Complex.I)⁻¹ •
      ∮ z in C(c, R), (z - c)⁻¹ ^ (n + 1) • f z := by
    have hne : (2 * Real.pi * Complex.I / n.factorial) ≠ 0 := by simp [Nat.factorial_ne_zero]
    rw [← inv_smul_smul₀ hne (iteratedDeriv n f c), inv_div, div_eq_inv_mul, mul_comm,
      ← nsmul_eq_mul, smul_assoc, ← hform]
  calc
    ‖iteratedDeriv n f c‖ = ‖n.factorial • (2 * Real.pi * Complex.I)⁻¹ •
        ∮ z in C(c, R), (z - c)⁻¹ ^ (n + 1) • f z‖ := by rw [hq]
    _ ≤ n.factorial * (R * (C / (R ^ (n + 1)))) := by
      rw [RCLike.norm_nsmul (K := ℂ), nsmul_eq_mul, mul_le_mul_iff_right₀ (by positivity)]
      exact circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hp
    _ = n.factorial * C / R ^ n := by grind

private theorem srf_analyticOnNhd_deriv_fst
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set (ℂ × E)} (hU : IsOpen U) {f : ℂ × E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun x : ℂ × E => deriv (fun s => f (s, x.2)) x.1) U := by
  have h_fderiv : AnalyticOnNhd ℂ (fderiv ℂ f) U := hf.fderiv_of_isOpen hU
  have h_eval : AnalyticOnNhd ℂ (fun x : ℂ × E => fderiv ℂ f x (1, 0)) U :=
    (ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : E))).comp_analyticOnNhd h_fderiv
  refine h_eval.congr hU fun x hx => ?_
  have hf' : HasFDerivAt f (fderiv ℂ f x) x := (hf x hx).differentiableAt.hasFDerivAt
  have hg : HasFDerivAt (fun s : ℂ => (s, x.2)) (ContinuousLinearMap.inl ℂ ℂ E) x.1 :=
    hasFDerivAt_prodMk_left x.1 x.2
  exact (hf'.comp x.1 hg).hasDerivAt.deriv.symm

private theorem srf_analyticOnNhd_stableArgs {n : ℕ} (s : Set ((ℂ × (Fin n → ℂ)) × ℂ)) :
    AnalyticOnNhd ℂ (fun y : (ℂ × (Fin n → ℂ)) × ℂ =>
      Fin.append (Fin.append (fun _ : Fin 1 => y.1.1) (fun _ : Fin 1 => y.2)) y.1.2) s := by
  refine AnalyticOnNhd.pi fun i => ?_
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
  · simp only [Fin.append_left]
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i₁
    · simp only [Fin.append_left]
      exact ((ContinuousLinearMap.fst ℂ ℂ (Fin n → ℂ)).comp
        (ContinuousLinearMap.fst ℂ (ℂ × (Fin n → ℂ)) ℂ)).analyticOnNhd s
    · simp only [Fin.append_right]
      exact (ContinuousLinearMap.snd ℂ (ℂ × (Fin n → ℂ)) ℂ).analyticOnNhd s
  · simp only [Fin.append_right]
    exact (((ContinuousLinearMap.proj (R := ℂ) i₂).comp
      (ContinuousLinearMap.snd ℂ ℂ (Fin n → ℂ))).comp
        (ContinuousLinearMap.fst ℂ (ℂ × (Fin n → ℂ)) ℂ)).analyticOnNhd s

private theorem srf_clockSector_small {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 5 ≤ T ∧ ∀ q ∈ clockSector T 3,
      ‖q‖ * ‖Complex.exp (-q)‖ < ε ∧ ‖Complex.exp (-q)‖ < ε ∧ 1 / ε < ‖q‖ := by
  let T : ℝ := 5 + 1 / ε + 2 * |Real.log ε|
  have hT5 : 5 ≤ T := by
    dsimp [T]
    have : 0 < 1 / ε := by positivity
    have : 0 ≤ |Real.log ε| := abs_nonneg _
    linarith
  refine ⟨T, hT5, fun q hq => ?_⟩
  have hqre : T < q.re := hq.1
  have hnormpos : 0 < ‖q‖ := by
    have h5 : 5 < q.re := lt_of_le_of_lt hT5 hqre
    linarith [Complex.re_le_norm q]
  have hlog : Real.log ‖q‖ < q.re / 3 := by
    have hslope : 3 * Real.log ‖q‖ < q.re := hq.2
    linarith
  have hnormexp : ‖q‖ < Real.exp (q.re / 3) := (Real.log_lt_iff_lt_exp hnormpos).mp hlog
  have hlarge : 3 / 2 * |Real.log ε| < q.re := by
    dsimp [T] at hqre
    have : 0 < 1 / ε := by positivity
    have : 0 ≤ |Real.log ε| := abs_nonneg _
    linarith
  have hprod_exp : q.re / 3 - q.re < Real.log ε := by
    have hneg : -(2 / 3 : ℝ) * q.re < -|Real.log ε| := by nlinarith [hlarge]
    calc q.re / 3 - q.re = -(2 / 3 : ℝ) * q.re := by ring
      _ < -|Real.log ε| := hneg
      _ ≤ Real.log ε := neg_abs_le _
  have hdecay : Real.exp (q.re / 3 - q.re) < ε :=
    (Real.exp_lt_exp.mpr hprod_exp).trans_eq (Real.exp_log hε)
  have hprod : ‖q‖ * ‖Complex.exp (-q)‖ < ε := by
    calc ‖q‖ * ‖Complex.exp (-q)‖ = ‖q‖ * Real.exp (-q.re) := by
          rw [Complex.norm_exp, Complex.neg_re]
      _ < Real.exp (q.re / 3) * Real.exp (-q.re) :=
          mul_lt_mul_of_pos_right hnormexp (Real.exp_pos _)
      _ = Real.exp (q.re / 3 - q.re) := by rw [← Real.exp_add]; congr 1
      _ < ε := hdecay
  have hexp_exp : -q.re < Real.log ε := by
    dsimp [T] at hqre
    have : 0 < 1 / ε := by positivity
    have : 0 ≤ |Real.log ε| := abs_nonneg _
    calc -q.re < -|Real.log ε| := by linarith
      _ ≤ Real.log ε := neg_abs_le _
  have hexp : ‖Complex.exp (-q)‖ < ε := by
    rw [Complex.norm_exp, Complex.neg_re]
    exact (Real.exp_lt_exp.mpr hexp_exp).trans_eq (Real.exp_log hε)
  have hclock : 1 / ε < ‖q‖ := by
    have hinv : 1 / ε < q.re := by
      dsimp [T] at hqre
      have : 0 < 5 + 2 * |Real.log ε| := by positivity
      linarith
    exact hinv.trans_le (Complex.re_le_norm q)
  exact ⟨hprod, hexp, hclock⟩

private theorem srf_one_half_pow_le_exp {prop x : ℝ} {J : ℕ} (hJ : prop * x ≤ 2 * (J : ℝ)) :
    (1 / 2 : ℝ) ^ J ≤ Real.exp (-(2 * (Real.log 2 * prop / 4) * x)) := by
  have h2 : (1 / 2 : ℝ) ^ J = Real.exp (-((J : ℝ) * Real.log 2)) := by
    rw [show -((J : ℝ) * Real.log 2) = (J : ℝ) * Real.log (1 / 2) by
      rw [one_div, Real.log_inv]; ring]
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h2]
  apply Real.exp_le_exp.mpr
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

private theorem srf_mul_exp_neg_two_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    (1 + x) * Real.exp (-(2 * a * x)) ≤ (1 + 1 / a) * Real.exp (-(a * x)) := by
  have h1 : Real.exp (-(2 * a * x)) = Real.exp (-(a * x)) * Real.exp (-(a * x)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : a * x + 1 ≤ Real.exp (a * x) := Real.add_one_le_exp _
  have h3 : x * Real.exp (-(a * x)) ≤ 1 / a := by
    rw [le_div_iff₀ ha]
    have : Real.exp (a * x) * Real.exp (-(a * x)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-(a * x))]
  have h4 : Real.exp (-(a * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [h1]
  nlinarith [Real.exp_pos (-(a * x))]

private theorem srf_finiteFastPolynomial_coeff {n : ℕ} (M : ℕ) (c : (Fin n → ℕ) → ℂ)
    (m : Fin n →₀ ℕ) :
    (finiteFastPolynomial M c).coeff m = if ∑ i, m i ≤ M then c (fun i => m i) else 0 := by
  classical
  let S₀ : Finset (Fin n → Fin (M + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun μ => (∑ i, (μ i).val) ≤ M
  let e (μ : Fin n → Fin (M + 1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)
  change (∑ μ ∈ S₀, MvPolynomial.monomial (e μ) (c (fun i => (μ i).val))).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hM : (∑ i, m i) ≤ M
  · simp only [hM, ↓reduceIte]
    have hmcoord (i : Fin n) : m i ≤ M :=
      (Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)).trans hM
    let μm : Fin n → Fin (M + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hmcoord i)⟩
    have hmem : μm ∈ S₀ := by
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [μm] using hM
    have hexp : e μm = m := by ext i; simp [e, μm, Finsupp.equivFunOnFinite]
    have huniq {μ : Fin n → Fin (M + 1)} (he : e μ = m) : μ = μm := by
      funext i; apply Fin.ext
      simpa [e, Finsupp.equivFunOnFinite, μm] using congrFun (congrArg Finsupp.equivFunOnFinite he) i
    rw [Finset.sum_eq_single μm]
    · simp [hexp, μm]
    · intro μ _ hne
      have hnot : e μ ≠ m := fun he => hne (huniq he)
      simp [hnot]
    · intro hnot; exact (hnot hmem).elim
  · simp only [hM, ↓reduceIte]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    have hμM : (∑ i, (μ i).val) ≤ M := by simpa [S₀] using hμ
    have hnot : e μ ≠ m := by
      intro he
      have hcoord (i : Fin n) : (μ i).val = m i := by
        simpa [e, Finsupp.equivFunOnFinite] using congrFun (congrArg Finsupp.equivFunOnFinite he) i
      rw [Finset.sum_congr rfl fun i _ => hcoord i] at hμM
      exact hM hμM
    simp [hnot]

/-! ### Open domains, constants, fiber series, and truncated normalizations -/

private theorem srf_isOpen_stableSlowBox (S : StableSpec) (tr pr : ℝ) :
    IsOpen (stableSlowBox S tr pr) := by
  have h1 : IsOpen {x : StableSlowPoint S | ∃ t ∈ Icc (0 : ℝ) 1, ‖x.1 - (t : ℂ)‖ < tr} := by
    have hEq : {x : StableSlowPoint S | ∃ t ∈ Icc (0 : ℝ) 1, ‖x.1 - (t : ℂ)‖ < tr} =
        ⋃ t ∈ Icc (0 : ℝ) 1, Prod.fst ⁻¹' Metric.ball (t : ℂ) tr := by
      ext x; simp [Metric.mem_ball, dist_eq_norm]
    rw [hEq]
    exact isOpen_biUnion fun _ _ => Metric.isOpen_ball.preimage continuous_fst
  have h2 : IsOpen {x : StableSlowPoint S | ‖x.2 - complexify S.parameterCenter‖ < pr} :=
    isOpen_lt ((continuous_snd.sub continuous_const).norm) continuous_const
  exact h1.inter h2

private theorem srf_isOpen_stableBoundedBox (S : StableSpec) (ir pr : ℝ) :
    IsOpen (stableBoundedBox S ir pr) :=
  (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_norm.comp (continuous_snd.sub continuous_const)) continuous_const)

private theorem srf_isOpen_reducedPolydisc (ρ r : ℝ) (J : ℕ) :
    IsOpen (reducedPolydisc ρ r J) :=
  (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))

private abbrev srf_box4 {S : StableSpec} (N : StableFormalNormalization S) :
    Set (StableSlowPoint S) :=
  stableSlowBox S (4 * N.timeRadius) (4 * N.parameterRadius)

private abbrev srf_box2 {S : StableSpec} (N : StableFormalNormalization S) :
    Set (StableSlowPoint S) :=
  stableSlowBox S (2 * N.timeRadius) (2 * N.parameterRadius)

private theorem srf_box2_subset_box4 {S : StableSpec} (N : StableFormalNormalization S) :
    srf_box2 N ⊆ srf_box4 N := by
  rintro x ⟨⟨t, ht, h1⟩, h2⟩
  exact ⟨⟨t, ht, by linarith [N.time_positive]⟩, by linarith [N.parameter_positive]⟩

private theorem srf_box4_subset_fieldRoom {S : StableSpec} (N : StableFormalNormalization S) :
    srf_box4 N ⊆ stableSlowBox S S.timeSlack S.parameterRadius := by
  rintro x ⟨⟨t, ht, h1⟩, h2⟩
  exact ⟨⟨t, ht, by linarith [N.time_inside, N.time_positive]⟩,
    by linarith [N.parameter_inside, N.parameter_positive]⟩

private theorem srf_analyticOnNhd_stableField (S : StableSpec) :
    AnalyticOnNhd ℂ (fun y : StableSlowPoint S × ℂ => stableFieldAt S y.1 y.2)
      {y | y.1 ∈ stableSlowBox S S.timeSlack S.parameterRadius ∧ ‖y.2‖ < S.stateRadius} := by
  intro y hy
  have hmem := S.larger_room _ _ _ hy.1.1 hy.2 hy.1.2
  exact (S.field.analytic _ hmem).comp_of_eq
    (srf_analyticOnNhd_stableArgs
      {y | y.1 ∈ stableSlowBox S S.timeSlack S.parameterRadius ∧ ‖y.2‖ < S.stateRadius} y hy) rfl

private def srf_C0 {S : StableSpec} (N : StableFormalNormalization S) : ℝ :=
  max 1 N.constant

private lemma srf_one_le_C0 {S : StableSpec} (N : StableFormalNormalization S) :
    1 ≤ srf_C0 N := le_max_left _ _

private lemma srf_C0_pos {S : StableSpec} (N : StableFormalNormalization S) :
    0 < srf_C0 N := lt_of_lt_of_le one_pos (srf_one_le_C0 N)

private lemma srf_constant_le_C0 {S : StableSpec} (N : StableFormalNormalization S) :
    N.constant ≤ srf_C0 N := le_max_right _ _

private def srf_dummy {S : StableSpec} (N : StableFormalNormalization S) : ℝ :=
  min (1 / (8 * srf_C0 N)) (N.fiberRadius / (32 * srf_C0 N ^ 2))

private lemma srf_dummy_pos {S : StableSpec} (N : StableFormalNormalization S) :
    0 < srf_dummy N := by
  have hC := srf_C0_pos N
  have hR := N.fiber_positive
  exact lt_min (by positivity) (by positivity)

private lemma srf_dummy_le_inv {S : StableSpec} (N : StableFormalNormalization S) :
    8 * srf_C0 N * srf_dummy N ≤ 1 := by
  have hC := srf_C0_pos N
  have h1 : srf_dummy N ≤ 1 / (8 * srf_C0 N) := min_le_left _ _
  calc 8 * srf_C0 N * srf_dummy N ≤ 8 * srf_C0 N * (1 / (8 * srf_C0 N)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 := by field_simp

private lemma srf_dummy_le_fiber {S : StableSpec} (N : StableFormalNormalization S) :
    32 * srf_C0 N ^ 2 * srf_dummy N ≤ N.fiberRadius := by
  have hC := srf_C0_pos N
  have h1 : srf_dummy N ≤ N.fiberRadius / (32 * srf_C0 N ^ 2) := min_le_right _ _
  calc 32 * srf_C0 N ^ 2 * srf_dummy N ≤
        32 * srf_C0 N ^ 2 * (N.fiberRadius / (32 * srf_C0 N ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = N.fiberRadius := by field_simp

private def srf_radius {S : StableSpec} (N : StableFormalNormalization S) : ℝ :=
  Real.exp (-(2 * srf_C0 N))

private lemma srf_radius_pos {S : StableSpec} (N : StableFormalNormalization S) :
    0 < srf_radius N := Real.exp_pos _

private lemma srf_factorial_le_pow {j M : ℕ} (hj : j ≤ M) :
    (j.factorial : ℝ) ≤ (M : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.factorial_succ, pow_succ']
    push_cast
    have hjM : (j + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
    have ih' := ih (Nat.le_of_succ_le hj)
    exact mul_le_mul hjM ih' (by positivity) (by positivity)

private lemma srf_sum_Ico_gevrey_le {S : StableSpec} (N : StableFormalNormalization S)
    {a b M : ℕ} (hbM : b ≤ M) {h : ℂ} (hh : srf_C0 N * (M : ℝ) * ‖h‖ ≤ 1 / 2)
    {f : ℕ → ℂ} (hf : ∀ j ∈ Finset.Ico a b, ‖f j‖ ≤ srf_C0 N ^ (j + 1) * (j.factorial : ℝ)) :
    ‖∑ j ∈ Finset.Ico a b, h ^ j * f j‖ ≤
      2 * srf_C0 N ^ (a + 1) * (M : ℝ) ^ a * ‖h‖ ^ a := by
  have hC0 := (srf_C0_pos N).le
  calc ‖∑ j ∈ Finset.Ico a b, h ^ j * f j‖
      ≤ ∑ j ∈ Finset.Ico a b, ‖h ^ j * f j‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (b - a), ‖h ^ (a + k) * f (a + k)‖ := by
        rw [Finset.sum_Ico_eq_sum_range]
    _ ≤ ∑ k ∈ Finset.range (b - a),
          (srf_C0 N ^ (a + 1) * (M : ℝ) ^ a * ‖h‖ ^ a) * (1 / 2 : ℝ) ^ k := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hklt : k < b - a := Finset.mem_range.mp hk
        have hab : a + k < b := by omega
        have hmem : a + k ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨Nat.le_add_right a k, hab⟩
        have hfj := hf (a + k) hmem
        have hfact : ((a + k).factorial : ℝ) ≤ (M : ℝ) ^ (a + k) :=
          srf_factorial_le_pow (hab.le.trans hbM)
        have hterm : ‖h ^ (a + k) * f (a + k)‖ ≤
            ‖h‖ ^ (a + k) * (srf_C0 N ^ (a + k + 1) * (M : ℝ) ^ (a + k)) := by
          rw [norm_mul, norm_pow]
          refine mul_le_mul_of_nonneg_left (hfj.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left hfact (by positivity)
        have hid : ‖h‖ ^ (a + k) * (srf_C0 N ^ (a + k + 1) * (M : ℝ) ^ (a + k)) =
            (srf_C0 N ^ (a + 1) * (M : ℝ) ^ a * ‖h‖ ^ a) *
              (srf_C0 N * (M : ℝ) * ‖h‖) ^ k := by
          rw [pow_add ‖h‖ a k, show a + k + 1 = (a + 1) + k by omega,
            pow_add (srf_C0 N) (a + 1) k, pow_add (M : ℝ) a k, mul_pow, mul_pow]
          ring
        rw [hid] at hterm
        exact hterm.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hh k) (by positivity))
    _ = (srf_C0 N ^ (a + 1) * (M : ℝ) ^ a * ‖h‖ ^ a) *
          ∑ k ∈ Finset.range (b - a), (1 / 2 : ℝ) ^ k := by rw [← Finset.mul_sum]
    _ ≤ (srf_C0 N ^ (a + 1) * (M : ℝ) ^ a * ‖h‖ ^ a) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hs : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        have hle := hs.sum_le_tsum (Finset.range (b - a)) fun _ _ => by positivity
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
        linarith
    _ = 2 * srf_C0 N ^ (a + 1) * (M : ℝ) ^ a * ‖h‖ ^ a := by ring

private def srf_fiberSeries {S : StableSpec} (N : StableFormalNormalization S) (j : ℕ)
    (x : StableSlowPoint S) (u : ℂ) : ℂ :=
  ∑' m : ℕ, N.transform j m x * u ^ m

private lemma srf_fiberSeries_summable {S : StableSpec} (N : StableFormalNormalization S)
    (j : ℕ) {x : StableSlowPoint S} (hx : x ∈ srf_box4 N) {u : ℂ} (hu : ‖u‖ ≤ N.fiberRadius) :
    Summable (fun m : ℕ => N.transform j m x * u ^ m) := by
  refine Summable.of_norm_bounded (N.summable j) fun m => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul (N.majorizes j m x hx) (pow_le_pow_left₀ (norm_nonneg u) hu m)
    (by positivity) (N.majorant_nonnegative j m)

private lemma srf_fiberSeries_norm_le {S : StableSpec} (N : StableFormalNormalization S)
    (j : ℕ) {x : StableSlowPoint S} (hx : x ∈ srf_box4 N) {u : ℂ} (hu : ‖u‖ ≤ N.fiberRadius) :
    ‖srf_fiberSeries N j x u‖ ≤ srf_C0 N ^ (j + 1) * (j.factorial : ℝ) := by
  have hb : ∀ m : ℕ, ‖N.transform j m x * u ^ m‖ ≤ N.majorant j m * N.fiberRadius ^ m := fun m => by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (N.majorizes j m x hx) (pow_le_pow_left₀ (norm_nonneg u) hu m)
      (by positivity) (N.majorant_nonnegative j m)
  calc ‖srf_fiberSeries N j x u‖
      ≤ ∑' m : ℕ, N.majorant j m * N.fiberRadius ^ m :=
        tsum_of_norm_bounded (N.summable j).hasSum hb
    _ ≤ N.constant ^ (j + 1) * (j.factorial : ℝ) := N.gevrey j
    _ ≤ srf_C0 N ^ (j + 1) * (j.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ N.constant_positive.le (srf_constant_le_C0 N) _) (by positivity)

private lemma srf_fiberSeries_sub_sum_le {S : StableSpec} (N : StableFormalNormalization S)
    (j M : ℕ) {x : StableSlowPoint S} (hx : x ∈ srf_box4 N) {u : ℂ} (hu : ‖u‖ ≤ N.fiberRadius) :
    ‖srf_fiberSeries N j x u - ∑ m ∈ Finset.range M, N.transform j m x * u ^ m‖ ≤
      (srf_C0 N ^ (j + 1) * (j.factorial : ℝ) / N.fiberRadius ^ M) * ‖u‖ ^ M := by
  have hR := N.fiber_positive
  have hsum := srf_fiberSeries_summable N j hx hu
  have hsplit : srf_fiberSeries N j x u - ∑ m ∈ Finset.range M, N.transform j m x * u ^ m =
      ∑' k : ℕ, N.transform j (k + M) x * u ^ (k + M) := by
    unfold srf_fiberSeries
    rw [← hsum.sum_add_tsum_nat_add M, add_sub_cancel_left]
  rw [hsplit]
  have hmaj_shift : Summable (fun k : ℕ => N.majorant j (k + M) * N.fiberRadius ^ (k + M)) :=
    (summable_nat_add_iff M).mpr (N.summable j)
  have hterm : ∀ k : ℕ, ‖N.transform j (k + M) x * u ^ (k + M)‖ ≤
      (‖u‖ ^ M / N.fiberRadius ^ M) * (N.majorant j (k + M) * N.fiberRadius ^ (k + M)) := by
    intro k
    rw [norm_mul, norm_pow, pow_add ‖u‖ k M, pow_add N.fiberRadius k M]
    have h1 : ‖N.transform j (k + M) x‖ ≤ N.majorant j (k + M) := N.majorizes j (k + M) x hx
    have h2 : ‖u‖ ^ k ≤ N.fiberRadius ^ k := pow_le_pow_left₀ (norm_nonneg u) hu k
    calc ‖N.transform j (k + M) x‖ * (‖u‖ ^ k * ‖u‖ ^ M)
        = (‖N.transform j (k + M) x‖ * ‖u‖ ^ k) * ‖u‖ ^ M := by ring
      _ ≤ (N.majorant j (k + M) * N.fiberRadius ^ k) * ‖u‖ ^ M :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (by positivity) (N.majorant_nonnegative _ _)) (by positivity)
      _ = (‖u‖ ^ M / N.fiberRadius ^ M) *
            (N.majorant j (k + M) * (N.fiberRadius ^ k * N.fiberRadius ^ M)) := by
          have : N.fiberRadius ^ M ≠ 0 := pow_ne_zero M hR.ne'
          field_simp
  have hbd := tsum_of_norm_bounded (hmaj_shift.hasSum.mul_left (‖u‖ ^ M / N.fiberRadius ^ M)) hterm
  have hshift_le : (∑' k : ℕ, N.majorant j (k + M) * N.fiberRadius ^ (k + M)) ≤
      ∑' m : ℕ, N.majorant j m * N.fiberRadius ^ m := by
    rw [← (N.summable j).sum_add_tsum_nat_add M]
    have hnonneg : 0 ≤ ∑ m ∈ Finset.range M, N.majorant j m * N.fiberRadius ^ m :=
      Finset.sum_nonneg fun m _ => mul_nonneg (N.majorant_nonnegative j m) (by positivity)
    linarith
  have hgev : (∑' k : ℕ, N.majorant j (k + M) * N.fiberRadius ^ (k + M)) ≤
      srf_C0 N ^ (j + 1) * (j.factorial : ℝ) :=
    hshift_le.trans ((N.gevrey j).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ N.constant_positive.le (srf_constant_le_C0 N) _) (by positivity)))
  calc ‖∑' k : ℕ, N.transform j (k + M) x * u ^ (k + M)‖
      ≤ (‖u‖ ^ M / N.fiberRadius ^ M) *
          ∑' k : ℕ, N.majorant j (k + M) * N.fiberRadius ^ (k + M) := hbd
    _ ≤ (‖u‖ ^ M / N.fiberRadius ^ M) * (srf_C0 N ^ (j + 1) * (j.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hgev (by positivity)
    _ = (srf_C0 N ^ (j + 1) * (j.factorial : ℝ) / N.fiberRadius ^ M) * ‖u‖ ^ M := by ring

private theorem srf_fiberSeries_analytic {S : StableSpec} (N : StableFormalNormalization S)
    (j : ℕ) :
    AnalyticOnNhd ℂ (fun p : StableSlowPoint S × ℂ => srf_fiberSeries N j p.1 p.2)
      (srf_box4 N ×ˢ Metric.ball 0 N.fiberRadius) := by
  refine srf_analyticOnNhd_tsum_of_bound
    ((srf_isOpen_stableSlowBox S _ _).prod Metric.isOpen_ball)
    (fun m p hp => ((N.analytic j m p.1 hp.1).comp analyticAt_fst).mul (analyticAt_snd.pow m))
    (N.summable j) fun m p hp => ?_
  have hu : ‖p.2‖ ≤ N.fiberRadius := (mem_ball_zero_iff.mp hp.2).le
  rw [norm_mul, norm_pow]
  exact mul_le_mul (N.majorizes j m p.1 hp.1) (pow_le_pow_left₀ (norm_nonneg p.2) hu m)
    (by positivity) (N.majorant_nonnegative j m)

private lemma srf_fiberSeries_zero_order {S : StableSpec} (N : StableFormalNormalization S)
    {x : StableSlowPoint S} (hx : x ∈ srf_box4 N) (u : ℂ) :
    srf_fiberSeries N 0 x u = u := by
  unfold srf_fiberSeries
  have heq : (fun m : ℕ => N.transform 0 m x * u ^ m) = fun m => if m = 1 then u else 0 := by
    funext m
    rw [N.equations.at_zero m x hx]
    split_ifs with hm
    · subst hm; simp
    · simp
  rw [heq, tsum_ite_eq]

private def srf_truncPerturb {S : StableSpec} (N : StableFormalNormalization S) (J : ℕ)
    (x : StableSlowPoint S) (h u : ℂ) : ℂ :=
  ∑ j ∈ Finset.Ico 1 J, h ^ j * srf_fiberSeries N j x u

private def srf_truncTransform {S : StableSpec} (N : StableFormalNormalization S) (J : ℕ)
    (x : StableSlowPoint S) (h u : ℂ) : ℂ :=
  u + srf_truncPerturb N J x h u

private def srf_truncSlope {S : StableSpec} (N : StableFormalNormalization S) (J : ℕ)
    (x : StableSlowPoint S) (h : ℂ) : ℂ :=
  ∑ j ∈ Finset.range J, h ^ j * N.slope j x

private lemma srf_truncTransform_eq_sum {S : StableSpec} (N : StableFormalNormalization S)
    {J : ℕ} (hJ : 1 ≤ J) {x : StableSlowPoint S} (hx : x ∈ srf_box4 N) (h u : ℂ) :
    srf_truncTransform N J x h u = ∑ j ∈ Finset.range J, h ^ j * srf_fiberSeries N j x u := by
  rw [← Finset.sum_range_add_sum_Ico _ hJ, Finset.sum_range_one, pow_zero, one_mul,
    srf_fiberSeries_zero_order N hx u]
  rfl

private theorem srf_truncPerturb_analytic {S : StableSpec} (N : StableFormalNormalization S)
    (J : ℕ) :
    AnalyticOnNhd ℂ (fun p : StableSlowPoint S × ℂ × ℂ =>
      srf_truncPerturb N J p.1 p.2.1 p.2.2)
      (srf_box4 N ×ˢ (Set.univ ×ˢ Metric.ball 0 N.fiberRadius)) := by
  refine Finset.analyticOnNhd_fun_sum _ fun j _ p hp => ?_
  have hh : AnalyticAt ℂ (fun p : StableSlowPoint S × ℂ × ℂ => p.2.1 ^ j) p :=
    (analyticAt_fst.comp analyticAt_snd).pow j
  have hmap : AnalyticAt ℂ (fun p : StableSlowPoint S × ℂ × ℂ => (p.1, p.2.2)) p :=
    analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)
  have hf : AnalyticAt ℂ (fun p : StableSlowPoint S × ℂ × ℂ => srf_fiberSeries N j p.1 p.2.2) p :=
    (srf_fiberSeries_analytic N j (p.1, p.2.2) ⟨hp.1, hp.2.2⟩).comp_of_eq hmap rfl
  exact hh.mul hf

private theorem srf_truncTransform_analytic {S : StableSpec} (N : StableFormalNormalization S)
    (J : ℕ) :
    AnalyticOnNhd ℂ (fun p : StableSlowPoint S × ℂ × ℂ =>
      srf_truncTransform N J p.1 p.2.1 p.2.2)
      (srf_box4 N ×ˢ (Set.univ ×ˢ Metric.ball 0 N.fiberRadius)) :=
  fun p hp => (analyticAt_snd.comp analyticAt_snd).add (srf_truncPerturb_analytic N J p hp)

private lemma srf_dummy_half_cond {S : StableSpec} (N : StableFormalNormalization S)
    {M : ℕ} {h : ℂ} (hh : (M : ℝ) * ‖h‖ ≤ 2 * srf_dummy N) :
    srf_C0 N * (M : ℝ) * ‖h‖ ≤ 1 / 2 := by
  have h1 := srf_dummy_le_inv N
  have hC := srf_C0_pos N
  calc srf_C0 N * (M : ℝ) * ‖h‖ = srf_C0 N * ((M : ℝ) * ‖h‖) := by ring
    _ ≤ srf_C0 N * (2 * srf_dummy N) := mul_le_mul_of_nonneg_left hh hC.le
    _ = (8 * srf_C0 N * srf_dummy N) / 4 := by ring
    _ ≤ 1 / 4 := by linarith
    _ ≤ 1 / 2 := by norm_num

private lemma srf_truncPerturb_norm_le {S : StableSpec} (N : StableFormalNormalization S)
    (J : ℕ) {x : StableSlowPoint S} (hx : x ∈ srf_box4 N) {h u : ℂ}
    (hh : ((J : ℝ) + 1) * ‖h‖ ≤ 2 * srf_dummy N) (hu : ‖u‖ ≤ N.fiberRadius) :
    ‖srf_truncPerturb N J x h u‖ ≤ 2 * srf_C0 N ^ 2 * ((J : ℝ) + 1) * ‖h‖ := by
  have hh' : ((J + 1 : ℕ) : ℝ) * ‖h‖ ≤ 2 * srf_dummy N := by push_cast; exact hh
  have hgev := srf_sum_Ico_gevrey_le N (a := 1) (b := J) (M := J + 1) (Nat.le_succ J)
    (srf_dummy_half_cond N hh') fun j _ => srf_fiberSeries_norm_le N j hx hu
  simpa [srf_truncPerturb, pow_one, Nat.cast_add, Nat.cast_one, mul_assoc] using hgev

private lemma srf_truncPerturb_le_sixteenth {S : StableSpec} (N : StableFormalNormalization S)
    (J : ℕ) {x : StableSlowPoint S} (hx : x ∈ srf_box4 N) {h u : ℂ}
    (hh : ((J : ℝ) + 1) * ‖h‖ ≤ srf_dummy N) (hu : ‖u‖ ≤ N.fiberRadius) :
    ‖srf_truncPerturb N J x h u‖ ≤ N.fiberRadius / 16 := by
  have hd := srf_dummy_pos N
  have hC := srf_C0_pos N
  have hh2 : ((J : ℝ) + 1) * ‖h‖ ≤ 2 * srf_dummy N := by linarith
  have h1 := srf_truncPerturb_norm_le N J hx hh2 hu
  have h2 := srf_dummy_le_fiber N
  have h3 : 2 * srf_C0 N ^ 2 * (((J : ℝ) + 1) * ‖h‖) ≤ 2 * srf_C0 N ^ 2 * srf_dummy N :=
    mul_le_mul_of_nonneg_left hh (by positivity)
  linarith

private lemma srf_truncPerturb_le_eighth {S : StableSpec} (N : StableFormalNormalization S)
    (J : ℕ) {x : StableSlowPoint S} (hx : x ∈ srf_box4 N) {h u : ℂ}
    (hh : ((J : ℝ) + 1) * ‖h‖ ≤ 2 * srf_dummy N) (hu : ‖u‖ ≤ N.fiberRadius) :
    ‖srf_truncPerturb N J x h u‖ ≤ N.fiberRadius / 8 := by
  have hC := srf_C0_pos N
  have h1 := srf_truncPerturb_norm_le N J hx hh hu
  have h2 := srf_dummy_le_fiber N
  have h3 : 2 * srf_C0 N ^ 2 * (((J : ℝ) + 1) * ‖h‖) ≤ 2 * srf_C0 N ^ 2 * (2 * srf_dummy N) :=
    mul_le_mul_of_nonneg_left hh (by positivity)
  linarith

private lemma srf_truncSlope_norm_le {S : StableSpec} (N : StableFormalNormalization S)
    (J : ℕ) {x : StableSlowPoint S} (hx : x ∈ srf_box4 N) {h : ℂ}
    (hh : ((J : ℝ) + 1) * ‖h‖ ≤ 2 * srf_dummy N) :
    ‖srf_truncSlope N J x h‖ ≤ 2 * srf_C0 N := by
  have hh' : ((J + 1 : ℕ) : ℝ) * ‖h‖ ≤ 2 * srf_dummy N := by push_cast; exact hh
  have hgev := srf_sum_Ico_gevrey_le N (a := 0) (b := J) (M := J + 1) (Nat.le_succ J)
    (srf_dummy_half_cond N hh') fun j _ =>
      (N.slope_gevrey j x hx).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ N.constant_positive.le (srf_constant_le_C0 N) _) (by positivity))
  simpa [srf_truncSlope] using hgev

private lemma srf_truncPerturb_deriv_u_le {S : StableSpec} (N : StableFormalNormalization S)
    (J : ℕ) {x : StableSlowPoint S} (hx : x ∈ srf_box4 N) {h : ℂ} {B₀ : ℝ}
    (hB : ∀ w ∈ Metric.ball (0 : ℂ) N.fiberRadius, ‖srf_truncPerturb N J x h w‖ ≤ B₀)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (N.fiberRadius / 2)) :
    ‖deriv (fun w => srf_truncPerturb N J x h w) z‖ ≤ 4 * B₀ / N.fiberRadius := by
  have hR := N.fiber_positive
  let δ : ℝ := N.fiberRadius / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hsub : closure (Metric.ball z δ) ⊆ Metric.ball (0 : ℂ) N.fiberRadius := by
    rw [closure_ball _ hδ.ne']
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff] at hz ⊢
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < N.fiberRadius := by dsimp [δ] at hw; linarith
  have hdiff : DifferentiableOn ℂ (fun w => srf_truncPerturb N J x h w)
      (Metric.ball (0 : ℂ) N.fiberRadius) := fun w hw => by
    have hmap : AnalyticAt ℂ (fun w' : ℂ => (x, h, w')) w :=
      analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
    exact ((srf_truncPerturb_analytic N J (x, h, w) ⟨hx, trivial, hw⟩).comp_of_eq
      hmap rfl).differentiableAt.differentiableWithinAt
  have hdc : DiffContOnCl ℂ (fun w => srf_truncPerturb N J x h w) (Metric.ball z δ) :=
    (hdiff.mono hsub).diffContOnCl
  have hsph : ∀ w ∈ Metric.sphere z δ, ‖srf_truncPerturb N J x h w‖ ≤ B₀ := fun w hw =>
    hB w (hsub (by rw [closure_ball _ hδ.ne']; exact Metric.sphere_subset_closedBall hw))
  calc ‖deriv (fun w => srf_truncPerturb N J x h w) z‖
      ≤ B₀ / δ := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdc hsph
    _ = 4 * B₀ / N.fiberRadius := by dsimp [δ]; field_simp

private lemma srf_truncPerturb_lipschitz {S : StableSpec} (N : StableFormalNormalization S)
    (J : ℕ) {x : StableSlowPoint S} (hx : x ∈ srf_box4 N) {h : ℂ}
    (hh : ((J : ℝ) + 1) * ‖h‖ ≤ srf_dummy N)
    {u u' : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) (N.fiberRadius / 2))
    (hu' : u' ∈ Metric.ball (0 : ℂ) (N.fiberRadius / 2)) :
    ‖srf_truncPerturb N J x h u - srf_truncPerturb N J x h u'‖ ≤ (1 / 4 : ℝ) * ‖u - u'‖ := by
  have hR := N.fiber_positive
  have hdiff : ∀ z ∈ Metric.ball (0 : ℂ) (N.fiberRadius / 2),
      DifferentiableAt ℂ (fun w => srf_truncPerturb N J x h w) z := fun z hz => by
    have hz' : z ∈ Metric.ball (0 : ℂ) N.fiberRadius := by
      rw [mem_ball_zero_iff] at hz ⊢; linarith
    have hmap : AnalyticAt ℂ (fun w' : ℂ => (x, h, w')) z :=
      analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
    exact ((srf_truncPerturb_analytic N J (x, h, z) ⟨hx, trivial, hz'⟩).comp_of_eq
      hmap rfl).differentiableAt
  have hder : ∀ z ∈ Metric.ball (0 : ℂ) (N.fiberRadius / 2),
      ‖deriv (fun w => srf_truncPerturb N J x h w) z‖ ≤ (1 / 4 : ℝ) := fun z hz => by
    have hb := srf_truncPerturb_deriv_u_le N J hx
      (fun w hw => srf_truncPerturb_le_sixteenth N J hx hh (mem_ball_zero_iff.mp hw).le) hz
    calc ‖deriv (fun w => srf_truncPerturb N J x h w) z‖
        ≤ 4 * (N.fiberRadius / 16) / N.fiberRadius := hb
      _ = 1 / 4 := by field_simp; norm_num
  exact (convex_ball (0 : ℂ) (N.fiberRadius / 2)).norm_image_sub_le_of_norm_deriv_le
    hdiff hder hu' hu

/-! ### Input inverse, slope integral, reduced value, and stability -/

private lemma srf_two_input_lt_fiber {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) :
    2 * B.inputRadius < N.fiberRadius / 8 := by
  have h := B.input_room
  have hm : min S.stateRadius N.fiberRadius ≤ N.fiberRadius := min_le_right _ _
  linarith [N.fiber_positive]

private lemma srf_two_param_lt_two {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) :
    2 * B.parameterRadius < 2 * N.parameterRadius := by
  have h := B.parameter_room
  have hm : min S.parameterRadius N.parameterRadius ≤ N.parameterRadius := min_le_right _ _
  linarith [N.parameter_positive]

private lemma srf_real_time_mem_box2 {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {w : StableBoundedPoint S}
    (hw : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) :
    ((σ : ℂ), w.2) ∈ srf_box2 N := by
  refine ⟨⟨σ, hσ, ?_⟩, ?_⟩
  · simp [N.time_positive]
  · linarith [hw.2, srf_two_param_lt_two B]

private lemma srf_real_time_mem_box4 {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {w : StableBoundedPoint S}
    (hw : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) :
    ((σ : ℂ), w.2) ∈ srf_box4 N :=
  srf_box2_subset_box4 N (srf_real_time_mem_box2 B hσ hw)

private abbrev srf_inputDomain {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) (J : ℕ) : Set (ℂ × StableBoundedPoint S) :=
  Metric.ball (0 : ℂ) (srf_dummy N / ((J : ℝ) + 1)) ×ˢ
    stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)

private lemma srf_inputDomain_norm_le {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {J : ℕ} {p : ℂ × StableBoundedPoint S}
    (hp : p ∈ srf_inputDomain B J) :
    ((J : ℝ) + 1) * ‖p.1‖ ≤ srf_dummy N := by
  have hlt : ‖p.1‖ < srf_dummy N / ((J : ℝ) + 1) := mem_ball_zero_iff.mp hp.1
  have hJ1 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  linarith [(lt_div_iff₀ hJ1).mp hlt]

private theorem srf_exists_inputInverse {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) (J : ℕ) :
    ∃ u : ℂ × StableBoundedPoint S → ℂ,
      AnalyticOnNhd ℂ u (srf_inputDomain B J) ∧
      ∀ p ∈ srf_inputDomain B J,
        srf_truncTransform N J ((0 : ℂ), p.2.2) p.1 (u p) = p.2.1 ∧
        ‖u p‖ ≤ N.fiberRadius / 4 := by
  have hR := N.fiber_positive
  have hUopen : IsOpen (srf_inputDomain B J) :=
    Metric.isOpen_ball.prod (srf_isOpen_stableBoundedBox S _ _)
  let F : (ℂ × StableBoundedPoint S) → ℂ → ℂ :=
    fun p u => p.2.1 - srf_truncPerturb N J ((0 : ℂ), p.2.2) p.1 u
  have hF : AnalyticOnNhd ℂ (fun q : (ℂ × StableBoundedPoint S) × ℂ => F q.1 q.2)
      (srf_inputDomain B J ×ˢ Metric.ball (0 : ℂ) (N.fiberRadius / 2)) := by
    intro q hq
    have hproj : AnalyticAt ℂ (fun q : (ℂ × StableBoundedPoint S) × ℂ => q.1.2.1) q :=
      analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
    have hmap : AnalyticAt ℂ (fun q : (ℂ × StableBoundedPoint S) × ℂ =>
        (((0 : ℂ), q.1.2.2), q.1.1, q.2)) q :=
      (analyticAt_const.prod (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))).prod
        ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd)
    have hx4 : ((0 : ℂ), q.1.2.2) ∈ srf_box4 N := by
      simpa using srf_real_time_mem_box4 B (σ := 0) ⟨le_rfl, zero_le_one⟩ hq.1.2
    have hu_mem : q.2 ∈ Metric.ball (0 : ℂ) N.fiberRadius := by
      have hlt := mem_ball_zero_iff.mp hq.2
      exact mem_ball_zero_iff.mpr (by linarith)
    have hpert : AnalyticAt ℂ (fun q : (ℂ × StableBoundedPoint S) × ℂ =>
        srf_truncPerturb N J ((0 : ℂ), q.1.2.2) q.1.1 q.2) q :=
      (srf_truncPerturb_analytic N J (((0 : ℂ), q.1.2.2), q.1.1, q.2)
        ⟨hx4, trivial, hu_mem⟩).comp_of_eq hmap rfl
    exact hproj.sub hpert
  have hmaps : ∀ p ∈ srf_inputDomain B J, ∀ y ∈ Metric.ball (0 : ℂ) (N.fiberRadius / 2),
      ‖F p y - 0‖ ≤ N.fiberRadius / 4 := by
    intro p hp y hy
    have hx4 : ((0 : ℂ), p.2.2) ∈ srf_box4 N := by
      simpa using srf_real_time_mem_box4 B (σ := 0) ⟨le_rfl, zero_le_one⟩ hp.2
    have hy_le : ‖y‖ ≤ N.fiberRadius := by
      have hlt := mem_ball_zero_iff.mp hy
      linarith
    have hpert := srf_truncPerturb_le_sixteenth N J hx4 (srf_inputDomain_norm_le hp) hy_le
    have hinp : ‖p.2.1‖ < N.fiberRadius / 8 := hp.2.1.trans (srf_two_input_lt_fiber B)
    rw [sub_zero]
    calc ‖p.2.1 - srf_truncPerturb N J ((0 : ℂ), p.2.2) p.1 y‖
        ≤ ‖p.2.1‖ + ‖srf_truncPerturb N J ((0 : ℂ), p.2.2) p.1 y‖ := norm_sub_le _ _
      _ ≤ N.fiberRadius / 4 := by linarith
  have hlip : ∀ p ∈ srf_inputDomain B J, ∀ y ∈ Metric.ball (0 : ℂ) (N.fiberRadius / 2),
      ∀ y' ∈ Metric.ball (0 : ℂ) (N.fiberRadius / 2),
      ‖F p y - F p y'‖ ≤ ‖y - y'‖ / 2 := by
    intro p hp y hy y' hy'
    have hx4 : ((0 : ℂ), p.2.2) ∈ srf_box4 N := by
      simpa using srf_real_time_mem_box4 B (σ := 0) ⟨le_rfl, zero_le_one⟩ hp.2
    have hl := srf_truncPerturb_lipschitz N J hx4 (srf_inputDomain_norm_le hp) hy hy'
    have heq : F p y - F p y' =
        -(srf_truncPerturb N J ((0 : ℂ), p.2.2) p.1 y -
          srf_truncPerturb N J ((0 : ℂ), p.2.2) p.1 y') := by
      dsimp [F]; ring
    rw [heq, norm_neg]
    linarith [norm_nonneg (y - y')]
  obtain ⟨u, huan, hufix⟩ := srf_exists_analytic_fixedPoint hUopen
    (c := 0) (R₀ := N.fiberRadius / 2) (R₁ := N.fiberRadius / 4)
    (by linarith) (by linarith) hF hmaps hlip
  refine ⟨u, huan, fun p hp => ?_⟩
  obtain ⟨hfp, hbd⟩ := hufix p hp
  refine ⟨?_, by simpa using hbd⟩
  have hfp' : u p = p.2.1 - srf_truncPerturb N J ((0 : ℂ), p.2.2) p.1 (u p) := hfp
  unfold srf_truncTransform
  linear_combination hfp'

private def srf_inputInverse {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) (J : ℕ) : ℂ × StableBoundedPoint S → ℂ :=
  Classical.choose (srf_exists_inputInverse B J)

private theorem srf_inputInverse_analytic {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) (J : ℕ) :
    AnalyticOnNhd ℂ (srf_inputInverse B J) (srf_inputDomain B J) :=
  (Classical.choose_spec (srf_exists_inputInverse B J)).1

private theorem srf_inputInverse_eq {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) (J : ℕ) {p : ℂ × StableBoundedPoint S}
    (hp : p ∈ srf_inputDomain B J) :
    srf_truncTransform N J ((0 : ℂ), p.2.2) p.1 (srf_inputInverse B J p) = p.2.1 :=
  ((Classical.choose_spec (srf_exists_inputInverse B J)).2 p hp).1

private theorem srf_inputInverse_norm_le {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) (J : ℕ) {p : ℂ × StableBoundedPoint S}
    (hp : p ∈ srf_inputDomain B J) :
    ‖srf_inputInverse B J p‖ ≤ N.fiberRadius / 4 :=
  ((Classical.choose_spec (srf_exists_inputInverse B J)).2 p hp).2

private abbrev srf_paramBall {S : StableSpec} (N : StableFormalNormalization S) :
    Set (ComplexSpace S.ordinaryDimension) :=
  Metric.ball (complexify S.parameterCenter) (4 * N.parameterRadius)

private lemma srf_mem_box4_of_paramBall {S : StableSpec} (N : StableFormalNormalization S)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {η : ComplexSpace S.ordinaryDimension}
    (hη : η ∈ srf_paramBall N) :
    ((σ : ℂ), η) ∈ srf_box4 N :=
  ⟨⟨σ, hσ, by simp [N.time_positive]⟩, by simpa [Metric.mem_ball, dist_eq_norm] using hη⟩

private def srf_slopeCoeffIntegral {S : StableSpec} (N : StableFormalNormalization S)
    (j : ℕ) (η : ComplexSpace S.ordinaryDimension) : ℂ :=
  ∫ σ in (0 : ℝ)..1, N.slope j ((σ : ℂ), η)

private theorem srf_slopeCoeffIntegral_analytic {S : StableSpec}
    (N : StableFormalNormalization S) (j : ℕ) :
    AnalyticOnNhd ℂ (srf_slopeCoeffIntegral N j) (srf_paramBall N) := by
  have hPA : Hilbert16.AdditivePrimitives.ParamAnalytic (srf_paramBall N)
      (fun σ η => N.slope j ((σ : ℂ), η)) 0 1 := by
    refine ⟨fun σ hσ η hη => ?_, ?_⟩
    · exact (N.slope_analytic j ((σ : ℂ), η) (srf_mem_box4_of_paramBall N hσ hη)).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl
    · exact (N.slope_analytic j).continuousOn.comp
        ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun q hq => srf_mem_box4_of_paramBall N hq.1 hq.2
  exact hPA.analyticOnNhd_integral Metric.isOpen_ball zero_le_one

private lemma srf_slopeCoeffIntegral_norm_le {S : StableSpec}
    (N : StableFormalNormalization S) (j : ℕ) {η : ComplexSpace S.ordinaryDimension}
    (hη : η ∈ srf_paramBall N) :
    ‖srf_slopeCoeffIntegral N j η‖ ≤ srf_C0 N ^ (j + 1) * (j.factorial : ℝ) := by
  have hb : ∀ σ ∈ Set.Ioc (0 : ℝ) 1,
      ‖N.slope j ((σ : ℂ), η)‖ ≤ srf_C0 N ^ (j + 1) * (j.factorial : ℝ) := fun σ hσ =>
    (N.slope_gevrey j ((σ : ℂ), η)
      (srf_mem_box4_of_paramBall N (Set.Ioc_subset_Icc_self hσ) hη)).trans
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ N.constant_positive.le (srf_constant_le_C0 N) _) (by positivity))
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := srf_C0 N ^ (j + 1) * (j.factorial : ℝ)) fun σ hσ =>
      hb σ (by rwa [Set.uIoc_of_le zero_le_one] at hσ)
  simpa [srf_slopeCoeffIntegral] using hint

private def srf_slopeIntegral {S : StableSpec} (N : StableFormalNormalization S)
    (J : ℕ) (h : ℂ) (η : ComplexSpace S.ordinaryDimension) : ℂ :=
  ∑ j ∈ Finset.range J, h ^ j * srf_slopeCoeffIntegral N j η

private theorem srf_slopeIntegral_analytic {S : StableSpec} (N : StableFormalNormalization S)
    (J : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace S.ordinaryDimension =>
      srf_slopeIntegral N J p.1 p.2) (Set.univ ×ˢ srf_paramBall N) := by
  refine Finset.analyticOnNhd_fun_sum _ fun j _ p hp => ?_
  exact (analyticAt_fst.pow j).mul
    ((srf_slopeCoeffIntegral_analytic N j p.2 hp.2).comp analyticAt_snd)

private lemma srf_slopeIntegral_eq_integral {S : StableSpec} (N : StableFormalNormalization S)
    (J : ℕ) (h : ℂ) {η : ComplexSpace S.ordinaryDimension} (hη : η ∈ srf_paramBall N) :
    srf_slopeIntegral N J h η = ∫ σ in (0 : ℝ)..1, srf_truncSlope N J ((σ : ℂ), η) h := by
  unfold srf_slopeIntegral srf_truncSlope srf_slopeCoeffIntegral
  have hint : ∀ j ∈ Finset.range J,
      IntervalIntegrable (fun σ : ℝ => h ^ j * N.slope j ((σ : ℂ), η))
        MeasureTheory.volume 0 1 := by
    intro j _
    have hc : ContinuousOn (fun σ : ℝ => h ^ j * N.slope j ((σ : ℂ), η)) (Icc 0 1) :=
      continuousOn_const.mul ((N.slope_analytic j).continuousOn.comp
        (Complex.continuous_ofReal.prodMk continuous_const).continuousOn
        fun σ hσ => srf_mem_box4_of_paramBall N hσ hη)
    exact hc.intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_finsetSum hint]
  exact Finset.sum_congr rfl fun j _ => (intervalIntegral.integral_const_mul _ _).symm

private lemma srf_slopeIntegral_norm_le {S : StableSpec} (N : StableFormalNormalization S)
    (J : ℕ) {h : ℂ} (hh : ((J : ℝ) + 1) * ‖h‖ ≤ 2 * srf_dummy N)
    {η : ComplexSpace S.ordinaryDimension} (hη : η ∈ srf_paramBall N) :
    ‖srf_slopeIntegral N J h η‖ ≤ 2 * srf_C0 N := by
  have hh' : ((J + 1 : ℕ) : ℝ) * ‖h‖ ≤ 2 * srf_dummy N := by push_cast; exact hh
  have hgev := srf_sum_Ico_gevrey_le N (a := 0) (b := J) (M := J + 1) (Nat.le_succ J)
    (srf_dummy_half_cond N hh') fun j _ => srf_slopeCoeffIntegral_norm_le N j hη
  simpa [srf_slopeIntegral] using hgev

private def srf_outArg {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) (J : ℕ) (x : ℂ × ℂ × ℂ) (w : StableBoundedPoint S) : ℂ :=
  x.1 * Complex.exp (srf_slopeIntegral N J x.2.2 w.2) * srf_inputInverse B J (x.2.2, w)

private def srf_value {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) (J : ℕ) (x : ℂ × ℂ × ℂ) (w : StableBoundedPoint S) : ℂ :=
  srf_truncTransform N J ((1 : ℂ), w.2) x.2.2 (srf_outArg B J x w)

private lemma srf_reducedPolydisc_mono {ρ r : ℝ} {J J' : ℕ} (hJ : J ≤ J') (hr : 0 ≤ r) :
    reducedPolydisc ρ r J' ⊆ reducedPolydisc ρ r J := by
  rintro x ⟨h1, h2, h3⟩
  refine ⟨h1, h2, lt_of_lt_of_le h3 ?_⟩
  have hJr : (J : ℝ) ≤ J' := by exact_mod_cast hJ
  exact div_le_div_of_nonneg_left hr (by positivity) (by linarith)

private lemma srf_reducedPolydisc_inputMem {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) {J : ℕ} {x : ℂ × ℂ × ℂ}
    (hx : x ∈ reducedPolydisc (srf_radius N) (srf_dummy N) J) {w : StableBoundedPoint S}
    (hw : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) :
    (x.2.2, w) ∈ srf_inputDomain B J :=
  ⟨mem_ball_zero_iff.mpr hx.2.2, hw⟩

private lemma srf_param_mem_ball {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) {w : StableBoundedPoint S}
    (hw : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) :
    w.2 ∈ srf_paramBall N := by
  rw [Metric.mem_ball, dist_eq_norm]
  linarith [hw.2, srf_two_param_lt_two B, N.parameter_positive]

private lemma srf_damped_factor_le_one {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) {J : ℕ} {x : ℂ × ℂ × ℂ}
    (hx : x ∈ reducedPolydisc (srf_radius N) (srf_dummy N) J) {w : StableBoundedPoint S}
    (hw : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) :
    ‖x.1 * Complex.exp (srf_slopeIntegral N J x.2.2 w.2)‖ ≤ 1 := by
  have hd := srf_dummy_pos N
  have hh : ((J : ℝ) + 1) * ‖x.2.2‖ ≤ 2 * srf_dummy N := by
    have := srf_inputDomain_norm_le (srf_reducedPolydisc_inputMem B hx hw)
    linarith
  have hb := srf_slopeIntegral_norm_le N J hh (srf_param_mem_ball B hw)
  have hexp : ‖Complex.exp (srf_slopeIntegral N J x.2.2 w.2)‖ ≤ Real.exp (2 * srf_C0 N) := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hb)
  have hx1 : ‖x.1‖ ≤ Real.exp (-(2 * srf_C0 N)) := hx.1.le
  rw [norm_mul]
  calc ‖x.1‖ * ‖Complex.exp (srf_slopeIntegral N J x.2.2 w.2)‖
      ≤ Real.exp (-(2 * srf_C0 N)) * Real.exp (2 * srf_C0 N) :=
        mul_le_mul hx1 hexp (norm_nonneg _) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

private lemma srf_outArg_norm_le {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) {J : ℕ} {x : ℂ × ℂ × ℂ}
    (hx : x ∈ reducedPolydisc (srf_radius N) (srf_dummy N) J) {w : StableBoundedPoint S}
    (hw : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) :
    ‖srf_outArg B J x w‖ ≤ N.fiberRadius / 4 := by
  unfold srf_outArg
  rw [norm_mul]
  have h1 := srf_damped_factor_le_one B hx hw
  have h2 := srf_inputInverse_norm_le B J (srf_reducedPolydisc_inputMem B hx hw)
  calc ‖x.1 * Complex.exp (srf_slopeIntegral N J x.2.2 w.2)‖ *
        ‖srf_inputInverse B J (x.2.2, w)‖
      ≤ 1 * (N.fiberRadius / 4) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = N.fiberRadius / 4 := one_mul _

private theorem srf_value_analytic {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) (J : ℕ) :
    AnalyticOnNhd ℂ (Function.uncurry (srf_value B J))
      (reducedPolydisc (srf_radius N) (srf_dummy N) J ×ˢ
        stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) := by
  intro q hq
  have hR := N.fiber_positive
  have hx1_an : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ) × StableBoundedPoint S => q.1.1) q :=
    analyticAt_fst.comp analyticAt_fst
  have hmap_sl : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ) × StableBoundedPoint S =>
      (q.1.2.2, q.2.2)) q :=
    (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)).prod
      (analyticAt_snd.comp analyticAt_snd)
  have hsl_an : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ) × StableBoundedPoint S =>
      srf_slopeIntegral N J q.1.2.2 q.2.2) q :=
    (srf_slopeIntegral_analytic N J (q.1.2.2, q.2.2)
      ⟨trivial, srf_param_mem_ball B (w := q.2) hq.2⟩).comp_of_eq hmap_sl rfl
  have hexp_an : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ) × StableBoundedPoint S =>
      Complex.exp (srf_slopeIntegral N J q.1.2.2 q.2.2)) q :=
    analyticAt_cexp.comp hsl_an
  have hmap_in : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ) × StableBoundedPoint S =>
      (q.1.2.2, q.2)) q :=
    (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd
  have hin_an : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ) × StableBoundedPoint S =>
      srf_inputInverse B J (q.1.2.2, q.2)) q :=
    (srf_inputInverse_analytic B J (q.1.2.2, q.2)
      (srf_reducedPolydisc_inputMem B hq.1 hq.2)).comp_of_eq hmap_in rfl
  have hout_an : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ) × StableBoundedPoint S =>
      srf_outArg B J q.1 q.2) q :=
    (hx1_an.mul hexp_an).mul hin_an
  have hmap_val : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ) × StableBoundedPoint S =>
      (((1 : ℂ), q.2.2), q.1.2.2, srf_outArg B J q.1 q.2)) q :=
    (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)).prod
      ((analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)).prod hout_an)
  have hx4 : ((1 : ℂ), q.2.2) ∈ srf_box4 N := by
    simpa using srf_real_time_mem_box4 B (σ := 1) ⟨zero_le_one, le_rfl⟩ hq.2
  have hout_mem : srf_outArg B J q.1 q.2 ∈ Metric.ball (0 : ℂ) N.fiberRadius := by
    have hb := srf_outArg_norm_le B hq.1 hq.2
    exact mem_ball_zero_iff.mpr (by linarith)
  exact (srf_truncTransform_analytic N J (((1 : ℂ), q.2.2), q.1.2.2, srf_outArg B J q.1 q.2)
    ⟨hx4, trivial, hout_mem⟩).comp_of_eq hmap_val rfl

private theorem srf_value_bounded {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) (J : ℕ) {x : ℂ × ℂ × ℂ}
    (hx : x ∈ reducedPolydisc (srf_radius N) (srf_dummy N) J) {w : StableBoundedPoint S}
    (hw : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) :
    ‖srf_value B J x w‖ ≤ N.fiberRadius := by
  have hR := N.fiber_positive
  have hout := srf_outArg_norm_le B hx hw
  have hx4 : ((1 : ℂ), w.2) ∈ srf_box4 N := by
    simpa using srf_real_time_mem_box4 B (σ := 1) ⟨zero_le_one, le_rfl⟩ hw
  have hh := srf_inputDomain_norm_le (srf_reducedPolydisc_inputMem B hx hw)
  have hout_le : ‖srf_outArg B J x w‖ ≤ N.fiberRadius := by linarith
  have hpert := srf_truncPerturb_le_sixteenth N J hx4 hh hout_le
  unfold srf_value srf_truncTransform
  calc ‖srf_outArg B J x w + srf_truncPerturb N J ((1 : ℂ), w.2) x.2.2 (srf_outArg B J x w)‖
      ≤ ‖srf_outArg B J x w‖ +
          ‖srf_truncPerturb N J ((1 : ℂ), w.2) x.2.2 (srf_outArg B J x w)‖ := norm_add_le _ _
    _ ≤ N.fiberRadius := by linarith

private lemma srf_cexp_lipschitz {R : ℝ} {z z' : ℂ}
    (hz : ‖z‖ ≤ R) (hz' : ‖z'‖ ≤ R) :
    ‖Complex.exp z - Complex.exp z'‖ ≤ Real.exp (R + 1) * ‖z - z'‖ := by
  have _hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hdiff : ∀ w ∈ Metric.ball (0 : ℂ) (R + 1), DifferentiableAt ℂ Complex.exp w :=
    fun w _ => Complex.differentiableAt_exp
  have hder : ∀ w ∈ Metric.ball (0 : ℂ) (R + 1),
      ‖deriv Complex.exp w‖ ≤ Real.exp (R + 1) := by
    intro w hw
    rw [Complex.deriv_exp, Complex.norm_exp]
    have hlt := mem_ball_zero_iff.mp hw
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans hlt.le)
  have hz_mem : z ∈ Metric.ball (0 : ℂ) (R + 1) := mem_ball_zero_iff.mpr (by linarith)
  have hz'_mem : z' ∈ Metric.ball (0 : ℂ) (R + 1) := mem_ball_zero_iff.mpr (by linarith)
  exact (convex_ball (0 : ℂ) (R + 1)).norm_image_sub_le_of_norm_deriv_le
    hdiff hder hz'_mem hz_mem

private theorem srf_value_order_consistent {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) {J J' : ℕ} (hJ : J ≤ J') {w : StableBoundedPoint S}
    (hw : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) :
    ∃ C : ℝ, ∀ x ∈ reducedPolydisc (srf_radius N) (srf_dummy N) J',
      ‖srf_value B J x w - srf_value B J' x w‖ ≤ C * ‖x.2.2‖ ^ J := by
  have hR := N.fiber_positive
  have hd := srf_dummy_pos N
  have hC0 := srf_C0_pos N
  by_cases hJ0 : J = 0
  · subst hJ0
    refine ⟨2 * N.fiberRadius, fun x hx => ?_⟩
    have hx0 : x ∈ reducedPolydisc (srf_radius N) (srf_dummy N) 0 :=
      srf_reducedPolydisc_mono (Nat.zero_le J') hd.le hx
    have hb0 := srf_value_bounded B 0 hx0 hw
    have hbJ' := srf_value_bounded B J' hx hw
    rw [pow_zero, mul_one]
    calc ‖srf_value B 0 x w - srf_value B J' x w‖
        ≤ ‖srf_value B 0 x w‖ + ‖srf_value B J' x w‖ := norm_sub_le _ _
      _ ≤ 2 * N.fiberRadius := by linarith
  · have hJ1 : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr hJ0
    let Kt : ℝ := 2 * srf_C0 N ^ (J + 1) * ((J' + 1 : ℕ) : ℝ) ^ J
    have hKt : 0 ≤ Kt := by dsimp [Kt]; positivity
    refine ⟨(2 * (2 + Real.exp 1 * N.fiberRadius) + 1) * Kt, fun x hx => ?_⟩
    have hxJ : x ∈ reducedPolydisc (srf_radius N) (srf_dummy N) J :=
      srf_reducedPolydisc_mono hJ hd.le hx
    set h := x.2.2
    have hhJ' : ((J' + 1 : ℕ) : ℝ) * ‖h‖ ≤ 2 * srf_dummy N := by
      have := srf_inputDomain_norm_le (srf_reducedPolydisc_inputMem B hx hw)
      push_cast
      linarith
    have hhJ : ((J : ℝ) + 1) * ‖h‖ ≤ srf_dummy N :=
      srf_inputDomain_norm_le (srf_reducedPolydisc_inputMem B hxJ hw)
    have hcond : srf_C0 N * ((J' + 1 : ℕ) : ℝ) * ‖h‖ ≤ 1 / 2 :=
      srf_dummy_half_cond N hhJ'
    -- Tail bound for truncPerturb
    have hpert_tail : ∀ y ∈ srf_box4 N, ∀ u : ℂ, ‖u‖ ≤ N.fiberRadius →
        ‖srf_truncPerturb N J' y h u - srf_truncPerturb N J y h u‖ ≤ Kt * ‖h‖ ^ J := by
      intro y hy u hu
      have hsplit : srf_truncPerturb N J' y h u - srf_truncPerturb N J y h u =
          ∑ j ∈ Finset.Ico J J', h ^ j * srf_fiberSeries N j y u := by
        unfold srf_truncPerturb
        rw [← Finset.sum_Ico_consecutive _ hJ1 hJ, add_sub_cancel_left]
      rw [hsplit]
      exact srf_sum_Ico_gevrey_le N (a := J) (b := J') (M := J' + 1) (Nat.le_succ J')
        hcond fun j _ => srf_fiberSeries_norm_le N j hy hu
    -- Difference of input inverses
    set I₁ := srf_inputInverse B J (h, w)
    set I₂ := srf_inputInverse B J' (h, w)
    have hI₁_le : ‖I₁‖ ≤ N.fiberRadius / 4 :=
      srf_inputInverse_norm_le B J (srf_reducedPolydisc_inputMem B hxJ hw)
    have hI₂_le : ‖I₂‖ ≤ N.fiberRadius / 4 :=
      srf_inputInverse_norm_le B J' (srf_reducedPolydisc_inputMem B hx hw)
    have hx0 : ((0 : ℂ), w.2) ∈ srf_box4 N := by
      simpa using srf_real_time_mem_box4 B (σ := 0) ⟨le_rfl, zero_le_one⟩ hw
    have hI_diff : ‖I₁ - I₂‖ ≤ 2 * Kt * ‖h‖ ^ J := by
      have heq1 := srf_inputInverse_eq B J (srf_reducedPolydisc_inputMem B hxJ hw)
      have heq2 := srf_inputInverse_eq B J' (srf_reducedPolydisc_inputMem B hx hw)
      unfold srf_truncTransform at heq1 heq2
      have hsub : I₁ - I₂ =
          (srf_truncPerturb N J' ((0 : ℂ), w.2) h I₂ -
            srf_truncPerturb N J ((0 : ℂ), w.2) h I₂) +
          (srf_truncPerturb N J ((0 : ℂ), w.2) h I₂ -
            srf_truncPerturb N J ((0 : ℂ), w.2) h I₁) := by
        linear_combination heq1 - heq2
      have ht := hpert_tail ((0 : ℂ), w.2) hx0 I₂ (by linarith)
      have hl := srf_truncPerturb_lipschitz N J hx0 hhJ
        (mem_ball_zero_iff.mpr (by linarith)) (mem_ball_zero_iff.mpr (by linarith))
        (u := I₂) (u' := I₁)
      rw [norm_sub_rev I₂ I₁] at hl
      have hn : ‖I₁ - I₂‖ ≤ Kt * ‖h‖ ^ J + (1 / 4 : ℝ) * ‖I₁ - I₂‖ := by
        calc ‖I₁ - I₂‖ ≤ ‖srf_truncPerturb N J' ((0 : ℂ), w.2) h I₂ -
                srf_truncPerturb N J ((0 : ℂ), w.2) h I₂‖ +
              ‖srf_truncPerturb N J ((0 : ℂ), w.2) h I₂ -
                srf_truncPerturb N J ((0 : ℂ), w.2) h I₁‖ := by
              rw [hsub]; exact norm_add_le _ _
          _ ≤ Kt * ‖h‖ ^ J + (1 / 4 : ℝ) * ‖I₁ - I₂‖ := add_le_add ht hl
      have : 0 ≤ Kt * ‖h‖ ^ J := by positivity
      linarith
    -- Difference of slope integrals
    set B₁ := srf_slopeIntegral N J h w.2
    set B₂ := srf_slopeIntegral N J' h w.2
    have hη := srf_param_mem_ball B hw
    have hB₁_le : ‖B₁‖ ≤ 2 * srf_C0 N :=
      srf_slopeIntegral_norm_le N J (by linarith) hη
    have hB₂_le : ‖B₂‖ ≤ 2 * srf_C0 N := by
      have hhJ'' : ((J' : ℝ) + 1) * ‖h‖ ≤ 2 * srf_dummy N := by push_cast at hhJ'; linarith
      exact srf_slopeIntegral_norm_le N J' hhJ'' hη
    have hB_diff : ‖B₁ - B₂‖ ≤ Kt * ‖h‖ ^ J := by
      have hsplit : B₂ - B₁ = ∑ j ∈ Finset.Ico J J', h ^ j * srf_slopeCoeffIntegral N j w.2 := by
        dsimp [B₁, B₂, srf_slopeIntegral]
        rw [← Finset.sum_range_add_sum_Ico _ hJ, add_sub_cancel_left]
      rw [norm_sub_rev, hsplit]
      exact srf_sum_Ico_gevrey_le N (a := J) (b := J') (M := J' + 1) (Nat.le_succ J')
        hcond fun j _ => srf_slopeCoeffIntegral_norm_le N j hη
    have hexp_diff : ‖Complex.exp B₁ - Complex.exp B₂‖ ≤
        Real.exp (2 * srf_C0 N + 1) * (Kt * ‖h‖ ^ J) :=
      (srf_cexp_lipschitz hB₁_le hB₂_le).trans
        (mul_le_mul_of_nonneg_left hB_diff (Real.exp_pos _).le)
    -- Difference of output fiber arguments
    set U₁ := srf_outArg B J x w
    set U₂ := srf_outArg B J' x w
    have hU₁_le : ‖U₁‖ ≤ N.fiberRadius / 4 := srf_outArg_norm_le B hxJ hw
    have hU₂_le : ‖U₂‖ ≤ N.fiberRadius / 4 := srf_outArg_norm_le B hx hw
    have hU_diff : ‖U₁ - U₂‖ ≤ (2 + Real.exp 1 * N.fiberRadius) * Kt * ‖h‖ ^ J := by
      have hsplit : U₁ - U₂ =
          (x.1 * Complex.exp B₁) * (I₁ - I₂) +
          x.1 * (Complex.exp B₁ - Complex.exp B₂) * I₂ := by
        dsimp [U₁, U₂, srf_outArg, B₁, B₂, I₁, I₂, h]; ring
      have hdamp1 := srf_damped_factor_le_one B hxJ hw
      have hx1 : ‖x.1‖ ≤ Real.exp (-(2 * srf_C0 N)) := hx.1.le
      have hterm1 : ‖(x.1 * Complex.exp B₁) * (I₁ - I₂)‖ ≤ 2 * Kt * ‖h‖ ^ J := by
        rw [norm_mul]
        calc ‖x.1 * Complex.exp B₁‖ * ‖I₁ - I₂‖
            ≤ 1 * (2 * Kt * ‖h‖ ^ J) := mul_le_mul hdamp1 hI_diff (norm_nonneg _) zero_le_one
          _ = 2 * Kt * ‖h‖ ^ J := one_mul _
      have hterm2 : ‖x.1 * (Complex.exp B₁ - Complex.exp B₂) * I₂‖ ≤
          Real.exp 1 * N.fiberRadius * Kt * ‖h‖ ^ J := by
        rw [norm_mul, norm_mul]
        have hp1 : ‖x.1‖ * ‖Complex.exp B₁ - Complex.exp B₂‖ ≤
            Real.exp 1 * (Kt * ‖h‖ ^ J) := by
          calc ‖x.1‖ * ‖Complex.exp B₁ - Complex.exp B₂‖
              ≤ Real.exp (-(2 * srf_C0 N)) * (Real.exp (2 * srf_C0 N + 1) * (Kt * ‖h‖ ^ J)) :=
                mul_le_mul hx1 hexp_diff (norm_nonneg _) (Real.exp_pos _).le
            _ = (Real.exp (-(2 * srf_C0 N)) * Real.exp (2 * srf_C0 N + 1)) * (Kt * ‖h‖ ^ J) := by
                ring
            _ = Real.exp 1 * (Kt * ‖h‖ ^ J) := by rw [← Real.exp_add]; ring_nf
        calc ‖x.1‖ * ‖Complex.exp B₁ - Complex.exp B₂‖ * ‖I₂‖
            ≤ (Real.exp 1 * (Kt * ‖h‖ ^ J)) * N.fiberRadius :=
              mul_le_mul hp1 (by linarith) (norm_nonneg _) (by positivity)
          _ = Real.exp 1 * N.fiberRadius * Kt * ‖h‖ ^ J := by ring
      calc ‖U₁ - U₂‖
          ≤ ‖(x.1 * Complex.exp B₁) * (I₁ - I₂)‖ +
              ‖x.1 * (Complex.exp B₁ - Complex.exp B₂) * I₂‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ ≤ 2 * Kt * ‖h‖ ^ J + Real.exp 1 * N.fiberRadius * Kt * ‖h‖ ^ J :=
            add_le_add hterm1 hterm2
        _ = (2 + Real.exp 1 * N.fiberRadius) * Kt * ‖h‖ ^ J := by ring
    -- Difference of endpoint values
    have hx1_box : ((1 : ℂ), w.2) ∈ srf_box4 N := by
      simpa using srf_real_time_mem_box4 B (σ := 1) ⟨zero_le_one, le_rfl⟩ hw
    have hval_split : srf_value B J x w - srf_value B J' x w =
        (U₁ - U₂) +
        (srf_truncPerturb N J ((1 : ℂ), w.2) h U₁ -
          srf_truncPerturb N J ((1 : ℂ), w.2) h U₂) +
        (srf_truncPerturb N J ((1 : ℂ), w.2) h U₂ -
          srf_truncPerturb N J' ((1 : ℂ), w.2) h U₂) := by
      dsimp [srf_value, srf_truncTransform, U₁, U₂, h]; ring
    have hplip := srf_truncPerturb_lipschitz N J hx1_box hhJ
      (mem_ball_zero_iff.mpr (by linarith)) (mem_ball_zero_iff.mpr (by linarith))
      (u := U₁) (u' := U₂)
    have hptail := hpert_tail ((1 : ℂ), w.2) hx1_box U₂ (by linarith)
    rw [norm_sub_rev] at hptail
    calc ‖srf_value B J x w - srf_value B J' x w‖
        ≤ ‖U₁ - U₂‖ +
            ‖srf_truncPerturb N J ((1 : ℂ), w.2) h U₁ -
              srf_truncPerturb N J ((1 : ℂ), w.2) h U₂‖ +
            ‖srf_truncPerturb N J ((1 : ℂ), w.2) h U₂ -
              srf_truncPerturb N J' ((1 : ℂ), w.2) h U₂‖ := by
          rw [hval_split]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖U₁ - U₂‖ + (1 / 4 : ℝ) * ‖U₁ - U₂‖ + Kt * ‖h‖ ^ J :=
          add_le_add (add_le_add le_rfl hplip) hptail
      _ ≤ 2 * ‖U₁ - U₂‖ + Kt * ‖h‖ ^ J := by linarith [norm_nonneg (U₁ - U₂)]
      _ ≤ 2 * ((2 + Real.exp 1 * N.fiberRadius) * Kt * ‖h‖ ^ J) + Kt * ‖h‖ ^ J := by
          gcongr
      _ = (2 * (2 + Real.exp 1 * N.fiberRadius) + 1) * Kt * ‖h‖ ^ J := by ring

/-! ### Normalization residual, formal cancellation, and Schwarz bound -/

private lemma srf_stableFieldAt_norm_le {S : StableSpec} {x : StableSlowPoint S}
    (hx : x ∈ stableSlowBox S S.timeSlack S.parameterRadius) {v : ℂ} (hv : ‖v‖ < S.stateRadius) :
    ‖stableFieldAt S x v‖ ≤ S.field.bound :=
  S.field.bounded _ (S.larger_room x.1 v x.2 hx.1 hv hx.2)

private lemma srf_stableFieldAt_lipschitz {S : StableSpec} {x : StableSlowPoint S}
    (hx : x ∈ stableSlowBox S S.timeSlack S.parameterRadius)
    {v v' : ℂ} (hv : v ∈ Metric.ball (0 : ℂ) (S.stateRadius / 2))
    (hv' : v' ∈ Metric.ball (0 : ℂ) (S.stateRadius / 2)) :
    ‖stableFieldAt S x v - stableFieldAt S x v'‖ ≤
      (4 * S.field.bound / S.stateRadius) * ‖v - v'‖ := by
  have hR := S.stateRadius_positive
  have hdiff : ∀ z ∈ Metric.ball (0 : ℂ) (S.stateRadius / 2),
      DifferentiableAt ℂ (stableFieldAt S x) z := fun z hz => by
    have hz' : ‖z‖ < S.stateRadius := by have := mem_ball_zero_iff.mp hz; linarith
    exact ((srf_analyticOnNhd_stableField S (x, z) ⟨hx, hz'⟩).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
  have hder : ∀ z ∈ Metric.ball (0 : ℂ) (S.stateRadius / 2),
      ‖deriv (stableFieldAt S x) z‖ ≤ 4 * S.field.bound / S.stateRadius := fun z hz => by
    let δ : ℝ := S.stateRadius / 4
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hsub : closure (Metric.ball z δ) ⊆ Metric.ball (0 : ℂ) S.stateRadius := by
      rw [closure_ball _ hδ.ne']
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hzlt := mem_ball_zero_iff.mp hz
      rw [mem_ball_zero_iff]
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ < S.stateRadius := by dsimp [δ] at hw; linarith
    have hdo : DifferentiableOn ℂ (stableFieldAt S x) (Metric.ball (0 : ℂ) S.stateRadius) :=
      fun w hw => ((srf_analyticOnNhd_stableField S (x, w)
        ⟨hx, mem_ball_zero_iff.mp hw⟩).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.differentiableWithinAt
    have hdc : DiffContOnCl ℂ (stableFieldAt S x) (Metric.ball z δ) := (hdo.mono hsub).diffContOnCl
    have hsph : ∀ w ∈ Metric.sphere z δ, ‖stableFieldAt S x w‖ ≤ S.field.bound := fun w hw =>
      srf_stableFieldAt_norm_le hx (mem_ball_zero_iff.mp
        (hsub (by rw [closure_ball _ hδ.ne']; exact Metric.sphere_subset_closedBall hw)))
    calc ‖deriv (stableFieldAt S x) z‖
        ≤ S.field.bound / δ := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdc hsph
      _ = 4 * S.field.bound / S.stateRadius := by dsimp [δ]; field_simp
  exact (convex_ball (0 : ℂ) (S.stateRadius / 2)).norm_image_sub_le_of_norm_deriv_le
    hdiff hder hv' hv

private lemma srf_eq_zero_of_le_mul_pos {A B r₀ : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hr₀ : 0 < r₀)
    (h : ∀ ρ, 0 < ρ → ρ ≤ r₀ → A ≤ B * ρ) : A = 0 := by
  by_contra hne
  have hA : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hne)
  let ρ : ℝ := min r₀ (A / (2 * (B + 1)))
  have hρ0 : 0 < ρ := lt_min hr₀ (by positivity)
  have h1 : A ≤ B * ρ := h ρ hρ0 (min_le_left _ _)
  have h2 : B * ρ ≤ (B + 1) * (A / (2 * (B + 1))) :=
    (mul_le_mul_of_nonneg_right (by linarith) hρ0.le).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  have h3 : (B + 1) * (A / (2 * (B + 1))) = A / 2 := by field_simp
  linarith

private lemma srf_pow_sub_pow_le {z w : ℂ} {B : ℝ} (hB1 : 1 ≤ B) (hz : ‖z‖ ≤ B) (hw : ‖w‖ ≤ B)
    (k : ℕ) : ‖z ^ k - w ^ k‖ ≤ (k : ℝ) * B ^ k * ‖z - w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : z ^ (k + 1) - w ^ (k + 1) = (z - w) * z ^ k + w * (z ^ k - w ^ k) := by
      simp only [pow_succ']; ring
    have hzk : ‖z ^ k‖ ≤ B ^ k := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) hz k
    have hBk : B ^ k ≤ B ^ (k + 1) := by
      rw [pow_succ']; exact le_mul_of_one_le_left (by positivity) hB1
    calc ‖z ^ (k + 1) - w ^ (k + 1)‖
        ≤ ‖(z - w) * z ^ k‖ + ‖w * (z ^ k - w ^ k)‖ := by rw [hsplit]; exact norm_add_le _ _
      _ = ‖z - w‖ * ‖z ^ k‖ + ‖w‖ * ‖z ^ k - w ^ k‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖z - w‖ * B ^ (k + 1) + B * ((k : ℝ) * B ^ k * ‖z - w‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (hzk.trans hBk) (norm_nonneg _))
            (mul_le_mul hw ih (norm_nonneg _) (by positivity))
      _ = ((k + 1 : ℕ) : ℝ) * B ^ (k + 1) * ‖z - w‖ := by push_cast; rw [pow_succ']; ring

private lemma srf_hasFPowerSeriesAt_poly (K : ℕ) (a : ℕ → ℂ) :
    HasFPowerSeriesAt (fun z : ℂ => ∑ k ∈ Finset.range (K + 1), a k * z ^ k)
      (FormalMultilinearSeries.ofScalars ℂ (fun n => if n ≤ K then a n else 0)) 0 := by
  let q : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun n => if n ≤ K then a n else 0)
  have hsumNorm : Summable (fun n : ℕ => ‖if n ≤ K then a n else 0‖ * ((1 : NNReal) : ℝ) ^ n) := by
    refine (hasSum_sum_of_ne_finset_zero (s := Finset.range (K + 1)) fun n hn => ?_).summable
    have hnk : ¬ n ≤ K := fun h => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp [hnk]
  have hrad : ENNReal.ofNNReal 1 ≤ q.radius :=
    q.le_radius_of_summable (by simpa [q, FormalMultilinearSeries.ofScalars_norm] using hsumNorm)
  refine ⟨ENNReal.ofNNReal 1, hrad, ENNReal.coe_pos.mpr zero_lt_one, ?_⟩
  intro z _
  rw [zero_add]
  have h1 : HasSum (fun n : ℕ => (if n ≤ K then a n else 0) * z ^ n)
      (∑ k ∈ Finset.range (K + 1), (if k ≤ K then a k else 0) * z ^ k) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    have hnk : ¬ n ≤ K := fun h => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp [hnk]
  have h2 : (∑ k ∈ Finset.range (K + 1), (if k ≤ K then a k else 0) * z ^ k) =
      ∑ k ∈ Finset.range (K + 1), a k * z ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkK : k ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    simp [hkK]
  rw [h2] at h1
  convert h1 using 1
  ext n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma srf_analyticAt_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℂ} {x : E}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun y => ∑ i ∈ s, f i y) x := by
  induction s using Finset.cons_induction with
  | empty => simpa using analyticAt_const
  | cons a t _ ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a t)).add
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private lemma srf_iteratedDeriv_sub_zero {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ)
    (h : iteratedDeriv n (fun z => f z - g z) 0 = 0) :
    iteratedDeriv n f 0 = iteratedDeriv n g 0 := by
  let pf := FormalMultilinearSeries.ofScalars ℂ (fun k => iteratedDeriv k f 0 / k.factorial)
  let pg := FormalMultilinearSeries.ofScalars ℂ (fun k => iteratedDeriv k g 0 / k.factorial)
  let pd := FormalMultilinearSeries.ofScalars ℂ
    (fun k => iteratedDeriv k (fun z => f z - g z) 0 / k.factorial)
  have h0 : HasFPowerSeriesAt (fun _ : ℂ => (0 : ℂ)) (pd - (pf - pg)) 0 := by
    convert (hf.sub hg).hasFPowerSeriesAt.sub (hf.hasFPowerSeriesAt.sub hg.hasFPowerSeriesAt)
      using 1
    ext z; simp
  have heq : pd = pf - pg := sub_eq_zero.mp (HasFPowerSeriesAt.eq_zero h0)
  have hc : pd.coeff n = (pf - pg).coeff n := congrArg (fun p => p.coeff n) heq
  have hsub : (pf - pg).coeff n = pf.coeff n - pg.coeff n := rfl
  rw [hsub, FormalMultilinearSeries.coeff_ofScalars, FormalMultilinearSeries.coeff_ofScalars,
    FormalMultilinearSeries.coeff_ofScalars, h, zero_div, eq_comm, sub_eq_zero] at hc
  have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (div_left_inj' hne).mp hc

private lemma srf_taylor_remainder_zero_le {r M : ℝ} (hr : 0 < r) (hM0 : 0 ≤ M) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hM : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖f z‖ ≤ M) (K : ℕ) {z : ℂ} (hz : ‖z‖ < r / 2) :
    ‖f z - ∑ k ∈ Finset.range (K + 1), (iteratedDeriv k f 0 / (k.factorial : ℂ)) * z ^ k‖ ≤
      (((K : ℝ) + 2) * M / (r / 2) ^ (K + 1)) * ‖z‖ ^ (K + 1) := by
  have hr2 : 0 < r / 2 := half_pos hr
  let a : ℕ → ℂ := fun k => iteratedDeriv k f 0 / (k.factorial : ℂ)
  let P : ℂ → ℂ := fun w => ∑ k ∈ Finset.range (K + 1), a k * w ^ k
  let g : ℂ → ℂ := fun w => f w - P w
  have hf0 : AnalyticAt ℂ f 0 :=
    hf.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hP0 : AnalyticAt ℂ P 0 :=
    srf_analyticAt_sum _ fun k _ => analyticAt_const.mul (analyticAt_id.pow k)
  have hzero : ∀ i ≤ K, iteratedDeriv i g 0 = 0 := by
    let pf := FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n f 0 / n.factorial)
    let q := FormalMultilinearSeries.ofScalars ℂ (fun n => if n ≤ K then a n else 0)
    let pg := FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n g 0 / n.factorial)
    have h0 : HasFPowerSeriesAt (fun _ : ℂ => (0 : ℂ)) (pg - (pf - q)) 0 := by
      convert (hf0.sub hP0).hasFPowerSeriesAt.sub
        (hf0.hasFPowerSeriesAt.sub (srf_hasFPowerSeriesAt_poly K a)) using 1
      ext w; dsimp [g, P]; ring
    have heq : pg = pf - q := sub_eq_zero.mp (HasFPowerSeriesAt.eq_zero h0)
    intro i hi
    have hc : pg.coeff i = (pf - q).coeff i := congrArg (fun p => p.coeff i) heq
    have hsub : (pf - q).coeff i = pf.coeff i - q.coeff i := rfl
    rw [hsub, FormalMultilinearSeries.coeff_ofScalars, FormalMultilinearSeries.coeff_ofScalars,
      FormalMultilinearSeries.coeff_ofScalars] at hc
    simp only [a, hi, ↓reduceIte, sub_self] at hc
    have hne : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    exact (div_eq_zero_iff.mp hc).resolve_right hne
  have hsub_ball : closure (Metric.ball (0 : ℂ) (r / 2)) ⊆ Metric.ball (0 : ℂ) r := by
    rw [closure_ball _ hr2.ne']
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    exact mem_ball_zero_iff.mpr (by linarith)
  have hdc : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) (r / 2)) := (hf.mono hsub_ball).diffContOnCl
  have hsph : ∀ w ∈ Metric.sphere (0 : ℂ) (r / 2), ‖f w‖ ≤ M := fun w hw =>
    hM w (hsub_ball (by rw [closure_ball _ hr2.ne']; exact Metric.sphere_subset_closedBall hw))
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) (r / 2)) := by
    refine (hf.mono fun w hw => ?_).sub ?_
    · exact mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hw])
    · exact (Finset.analyticOnNhd_fun_sum _
        (fun k _ _ _ => analyticAt_const.mul (analyticAt_id.pow k))).differentiableOn
  have hg_bd : ∀ w ∈ Metric.ball (0 : ℂ) (r / 2), ‖g w‖ ≤ ((K : ℝ) + 2) * M := by
    intro w hw
    have hwlt := mem_ball_zero_iff.mp hw
    have hfw : ‖f w‖ ≤ M := hM w (mem_ball_zero_iff.mpr (by linarith))
    have hPw : ‖P w‖ ≤ ((K : ℝ) + 1) * M := by
      calc ‖P w‖ ≤ ∑ k ∈ Finset.range (K + 1), ‖a k * w ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range (K + 1), M := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hc := srf_norm_iteratedDeriv_le_of_sphere_bound k hr2 hdc hsph
            have hfact_pos : (0 : ℝ) < k.factorial := by positivity
            have hak : ‖a k‖ ≤ M / (r / 2) ^ k := by
              dsimp [a]
              rw [norm_div, Complex.norm_natCast, div_le_iff₀ hfact_pos]
              calc ‖iteratedDeriv k f 0‖ ≤ (k.factorial : ℝ) * M / (r / 2) ^ k := hc
                _ = M / (r / 2) ^ k * (k.factorial : ℝ) := by ring
            rw [norm_mul, norm_pow]
            calc ‖a k‖ * ‖w‖ ^ k ≤ (M / (r / 2) ^ k) * (r / 2) ^ k :=
                  mul_le_mul hak (pow_le_pow_left₀ (norm_nonneg w) hwlt.le k)
                    (by positivity) (by positivity)
              _ = M := by field_simp
        _ = ((K : ℝ) + 1) * M := by simp [Nat.cast_add, Nat.cast_one]
    calc ‖g w‖ ≤ ‖f w‖ + ‖P w‖ := norm_sub_le _ _
      _ ≤ M + ((K : ℝ) + 1) * M := add_le_add hfw hPw
      _ = ((K : ℝ) + 2) * M := by ring
  have hsch := srf_norm_le_of_iteratedDeriv_eq_zero hg_diff hg_bd hzero hz
  refine hsch.trans_eq ?_
  rw [div_pow]
  ring

private lemma srf_iteratedDeriv_eq_zero_of_order {R r₀ C : ℝ} {J j : ℕ}
    (hj : j < J) (hr₀ : 0 < r₀) (hrR : r₀ < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hb : ∀ h : ℂ, ‖h‖ ≤ r₀ → ‖f h‖ ≤ C * ‖h‖ ^ J) :
    iteratedDeriv j f 0 = 0 := by
  let C' : ℝ := max C 0
  have hC'0 : 0 ≤ C' := le_max_right _ _
  let r₁ : ℝ := min 1 r₀
  have hr₁ : 0 < r₁ := lt_min zero_lt_one hr₀
  have hzero : ‖iteratedDeriv j f 0‖ = 0 := by
    refine srf_eq_zero_of_le_mul_pos (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg j.factorial) hC'0) hr₁ fun ρ hρ hρ1 => ?_
    have hρr₀ : ρ ≤ r₀ := hρ1.trans (min_le_right _ _)
    have hρ_le_one : ρ ≤ 1 := hρ1.trans (min_le_left _ _)
    have hsub : closure (Metric.ball (0 : ℂ) ρ) ⊆ Metric.ball (0 : ℂ) R := by
      rw [closure_ball _ hρ.ne']
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      exact mem_ball_zero_iff.mpr (by linarith)
    have hdc : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) ρ) := (hf.mono hsub).diffContOnCl
    have hsph : ∀ w ∈ Metric.sphere (0 : ℂ) ρ, ‖f w‖ ≤ C' * ρ ^ J := by
      intro w hw
      have hwn : ‖w‖ = ρ := by simpa using hw
      rw [← hwn]
      exact (hb w (hwn.le.trans hρr₀)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hc := srf_norm_iteratedDeriv_le_of_sphere_bound j hρ hdc hsph
    have hpow : ρ ^ J ≤ ρ ^ j * ρ := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj)
      rw [hk, pow_add, pow_succ]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hρ.le hρ_le_one)
    calc ‖iteratedDeriv j f 0‖
        ≤ (j.factorial : ℝ) * (C' * ρ ^ J) / ρ ^ j := hc
      _ ≤ (j.factorial : ℝ) * (C' * (ρ ^ j * ρ)) / ρ ^ j := by gcongr
      _ = ((j.factorial : ℝ) * C') * ρ := by
          have : ρ ^ j ≠ 0 := pow_ne_zero j hρ.ne'
          field_simp
  exact norm_eq_zero.mp hzero

private lemma srf_box2_time_ball {S : StableSpec} (N : StableFormalNormalization S)
    {x : StableSlowPoint S} (hx : x ∈ srf_box2 N) {s : ℂ}
    (hs : s ∈ Metric.ball x.1 (2 * N.timeRadius)) :
    (s, x.2) ∈ srf_box4 N := by
  rcases hx with ⟨⟨t, ht, h1⟩, h2⟩
  rw [Metric.mem_ball, dist_eq_norm] at hs
  refine ⟨⟨t, ht, ?_⟩, by linarith [N.parameter_positive]⟩
  calc ‖s - (t : ℂ)‖ = ‖(s - x.1) + (x.1 - (t : ℂ))‖ := by ring_nf
    _ ≤ ‖s - x.1‖ + ‖x.1 - (t : ℂ)‖ := norm_add_le _ _
    _ < 4 * N.timeRadius := by linarith

private def srf_stableResidual {S : StableSpec} (N : StableFormalNormalization S) (J : ℕ)
    (x : StableSlowPoint S) (u h : ℂ) : ℂ :=
  h * deriv (fun s => srf_truncTransform N J (s, x.2) h u) x.1 +
    (-1 + h * srf_truncSlope N J x h) * (u * deriv (fun v => srf_truncTransform N J x h v) u) +
    srf_truncTransform N J x h u -
    h * stableFieldAt S x (srf_truncTransform N J x h u)

private abbrev srf_resBall {S : StableSpec} (N : StableFormalNormalization S) (J : ℕ) :
    Set (ℂ × ℂ) :=
  Metric.ball (0 : ℂ) (N.fiberRadius / 2) ×ˢ
    Metric.ball (0 : ℂ) (2 * srf_dummy N / ((J : ℝ) + 1))

private lemma srf_resBall_cond {S : StableSpec} (N : StableFormalNormalization S) {J : ℕ}
    {p : ℂ × ℂ} (hp : p ∈ srf_resBall N J) :
    ‖p.1‖ < N.fiberRadius / 2 ∧ ((J : ℝ) + 1) * ‖p.2‖ ≤ 2 * srf_dummy N ∧ ‖p.2‖ ≤ 1 := by
  have h1 : ‖p.1‖ < N.fiberRadius / 2 := mem_ball_zero_iff.mp hp.1
  have h2lt : ‖p.2‖ < 2 * srf_dummy N / ((J : ℝ) + 1) := mem_ball_zero_iff.mp hp.2
  have hJ1 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  have h2 : ((J : ℝ) + 1) * ‖p.2‖ ≤ 2 * srf_dummy N := by
    linarith [(lt_div_iff₀ hJ1).mp h2lt]
  have h3 : ‖p.2‖ ≤ 1 := by
    have hd := srf_dummy_le_inv N
    have hC1 := srf_one_le_C0 N
    have hle : 1 * ‖p.2‖ ≤ ((J : ℝ) + 1) * ‖p.2‖ :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) J]) (norm_nonneg _)
    nlinarith [srf_dummy_pos N, norm_nonneg p.2]
  exact ⟨h1, h2, h3⟩

private lemma srf_norm_h_le_inv_four_C0 {S : StableSpec} (N : StableFormalNormalization S)
    {J : ℕ} {h : ℂ} (hh : ((J : ℝ) + 1) * ‖h‖ ≤ 2 * srf_dummy N) :
    ‖h‖ ≤ 1 / (4 * srf_C0 N) := by
  have hd := srf_dummy_le_inv N
  have hC := srf_C0_pos N
  have h1 : ‖h‖ ≤ 2 * srf_dummy N := by
    have hJ : 1 * ‖h‖ ≤ ((J : ℝ) + 1) * ‖h‖ :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) J]) (norm_nonneg h)
    linarith
  rw [le_div_iff₀ (by positivity)]
  calc ‖h‖ * (4 * srf_C0 N) ≤ (2 * srf_dummy N) * (4 * srf_C0 N) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 8 * srf_C0 N * srf_dummy N := by ring
    _ ≤ 1 := hd

private theorem srf_stableResidual_analytic {S : StableSpec} (N : StableFormalNormalization S)
    (J : ℕ) {x : StableSlowPoint S} (hx : x ∈ srf_box2 N) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => srf_stableResidual N J x p.1 p.2) (srf_resBall N J) := by
  have hR := N.fiber_positive
  have hx4 : x ∈ srf_box4 N := srf_box2_subset_box4 N hx
  have hWopen : IsOpen (srf_resBall N J) := Metric.isOpen_ball.prod Metric.isOpen_ball
  -- Slow derivative term
  let U_s : Set (ℂ × (ℂ × ℂ)) := Metric.ball x.1 (2 * N.timeRadius) ×ˢ srf_resBall N J
  have hUs_open : IsOpen U_s := Metric.isOpen_ball.prod hWopen
  have hGs : AnalyticOnNhd ℂ (fun q : ℂ × (ℂ × ℂ) =>
      srf_truncTransform N J (q.1, x.2) q.2.2 q.2.1) U_s := by
    intro q hq
    have hmap : AnalyticAt ℂ (fun q : ℂ × (ℂ × ℂ) => ((q.1, x.2), q.2.2, q.2.1)) q :=
      (analyticAt_fst.prod analyticAt_const).prod
        ((analyticAt_snd.comp analyticAt_snd).prod (analyticAt_fst.comp analyticAt_snd))
    have hu_mem : q.2.1 ∈ Metric.ball (0 : ℂ) N.fiberRadius := by
      have := mem_ball_zero_iff.mp hq.2.1; exact mem_ball_zero_iff.mpr (by linarith)
    exact (srf_truncTransform_analytic N J ((q.1, x.2), q.2.2, q.2.1)
      ⟨srf_box2_time_ball N hx hq.1, trivial, hu_mem⟩).comp_of_eq hmap rfl
  have hds_joint := srf_analyticOnNhd_deriv_fst hUs_open hGs
  -- Fiber derivative term
  let U_u : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) N.fiberRadius ×ˢ Set.univ
  have hUu_open : IsOpen U_u := Metric.isOpen_ball.prod isOpen_univ
  have hGu : AnalyticOnNhd ℂ (fun q : ℂ × ℂ => srf_truncTransform N J x q.2 q.1) U_u := by
    intro q hq
    have hmap : AnalyticAt ℂ (fun q : ℂ × ℂ => (x, q.2, q.1)) q :=
      analyticAt_const.prod (analyticAt_snd.prod analyticAt_fst)
    exact (srf_truncTransform_analytic N J (x, q.2, q.1) ⟨hx4, trivial, hq.1⟩).comp_of_eq hmap rfl
  have hdu_joint := srf_analyticOnNhd_deriv_fst hUu_open hGu
  intro p hp
  obtain ⟨hu_lt, hh_le, _⟩ := srf_resBall_cond N hp
  have hu_mem : p.1 ∈ Metric.ball (0 : ℂ) N.fiberRadius :=
    mem_ball_zero_iff.mpr (by linarith)
  have hds_p : AnalyticAt ℂ (fun p : ℂ × ℂ =>
      deriv (fun s => srf_truncTransform N J (s, x.2) p.2 p.1) x.1) p :=
    (hds_joint (x.1, p) ⟨Metric.mem_ball_self (by linarith [N.time_positive]), hp⟩).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have hdu_p : AnalyticAt ℂ (fun p : ℂ × ℂ =>
      deriv (fun v => srf_truncTransform N J x p.2 v) p.1) p :=
    (hdu_joint p ⟨hu_mem, trivial⟩).comp_of_eq analyticAt_id rfl
  have hsl_p : AnalyticAt ℂ (fun p : ℂ × ℂ => srf_truncSlope N J x p.2) p :=
    srf_analyticAt_sum _ fun j _ => (analyticAt_snd.pow j).mul analyticAt_const
  have hT_p : AnalyticAt ℂ (fun p : ℂ × ℂ => srf_truncTransform N J x p.2 p.1) p :=
    (srf_truncTransform_analytic N J (x, p.2, p.1) ⟨hx4, trivial, hu_mem⟩).comp_of_eq
      (analyticAt_const.prod (analyticAt_snd.prod analyticAt_fst)) rfl
  have hT_norm : ‖srf_truncTransform N J x p.2 p.1‖ < S.stateRadius := by
    have hpert := srf_truncPerturb_le_eighth N J hx4 hh_le (u := p.1) (by linarith)
    unfold srf_truncTransform
    calc ‖p.1 + srf_truncPerturb N J x p.2 p.1‖
        ≤ ‖p.1‖ + ‖srf_truncPerturb N J x p.2 p.1‖ := norm_add_le _ _
      _ < S.stateRadius := by linarith [N.fiber_inside]
  have hf_p : AnalyticAt ℂ (fun p : ℂ × ℂ =>
      stableFieldAt S x (srf_truncTransform N J x p.2 p.1)) p :=
    (srf_analyticOnNhd_stableField S (x, srf_truncTransform N J x p.2 p.1)
      ⟨srf_box4_subset_fieldRoom N hx4, hT_norm⟩).comp_of_eq
      (analyticAt_const.prod hT_p) rfl
  exact (((analyticAt_snd.mul hds_p).add
    ((analyticAt_const.add (analyticAt_snd.mul hsl_p)).mul (analyticAt_fst.mul hdu_p))).add
      hT_p).sub (analyticAt_snd.mul hf_p)

private lemma srf_stableResidual_uniform_le {S : StableSpec} (N : StableFormalNormalization S)
    (J : ℕ) {x : StableSlowPoint S} (hx : x ∈ srf_box2 N) {p : ℂ × ℂ}
    (hp : p ∈ srf_resBall N J) :
    ‖srf_stableResidual N J x p.1 p.2‖ ≤
      N.fiberRadius / N.timeRadius + 3 * N.fiberRadius + S.field.bound := by
  have hR := N.fiber_positive
  have ht := N.time_positive
  have hx4 : x ∈ srf_box4 N := srf_box2_subset_box4 N hx
  obtain ⟨hu_lt, hh_le, hh1⟩ := srf_resBall_cond N hp
  set u := p.1
  set h := p.2
  have hu_le : ‖u‖ ≤ N.fiberRadius := by linarith
  -- Bound 1: h * deriv_s T_J
  have hds_le : ‖h * deriv (fun s => srf_truncTransform N J (s, x.2) h u) x.1‖ ≤
      N.fiberRadius / N.timeRadius := by
    have hsub : closure (Metric.ball x.1 N.timeRadius) ⊆ Metric.ball x.1 (2 * N.timeRadius) := by
      rw [closure_ball _ ht.ne']
      intro s hs
      rw [Metric.mem_closedBall, dist_eq_norm] at hs
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
    have hdo : DifferentiableOn ℂ (fun s => srf_truncTransform N J (s, x.2) h u)
        (Metric.ball x.1 (2 * N.timeRadius)) := fun s hs => by
      have hmap : AnalyticAt ℂ (fun s' : ℂ => ((s', x.2), h, u)) s :=
        (analyticAt_id.prod analyticAt_const).prod (analyticAt_const.prod analyticAt_const)
      exact ((srf_truncTransform_analytic N J ((s, x.2), h, u)
        ⟨srf_box2_time_ball N hx hs, trivial, mem_ball_zero_iff.mpr (by linarith)⟩).comp_of_eq
          hmap rfl).differentiableAt.differentiableWithinAt
    have hdc : DiffContOnCl ℂ (fun s => srf_truncTransform N J (s, x.2) h u)
        (Metric.ball x.1 N.timeRadius) := (hdo.mono hsub).diffContOnCl
    have hsph : ∀ s ∈ Metric.sphere x.1 N.timeRadius,
        ‖srf_truncTransform N J (s, x.2) h u‖ ≤ N.fiberRadius := by
      intro s hs
      have hs4 := srf_box2_time_ball N hx
        (hsub (by rw [closure_ball _ ht.ne']; exact Metric.sphere_subset_closedBall hs))
      have hpert := srf_truncPerturb_le_eighth N J hs4 hh_le hu_le
      unfold srf_truncTransform
      calc ‖u + srf_truncPerturb N J (s, x.2) h u‖
          ≤ ‖u‖ + ‖srf_truncPerturb N J (s, x.2) h u‖ := norm_add_le _ _
        _ ≤ N.fiberRadius := by linarith
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le ht hdc hsph
    rw [norm_mul]
    calc ‖h‖ * ‖deriv (fun s => srf_truncTransform N J (s, x.2) h u) x.1‖
        ≤ 1 * (N.fiberRadius / N.timeRadius) := mul_le_mul hh1 hc (norm_nonneg _) zero_le_one
      _ = N.fiberRadius / N.timeRadius := one_mul _
  -- Bound 2: (-1 + h * b_J) * (u * deriv_u T_J)
  have hdu_le : ‖(-1 + h * srf_truncSlope N J x h) *
      (u * deriv (fun v => srf_truncTransform N J x h v) u)‖ ≤ 2 * N.fiberRadius := by
    have hb_le := srf_truncSlope_norm_le N J hx4 hh_le
    have hh_inv : ‖h‖ ≤ 1 / (4 * srf_C0 N) := srf_norm_h_le_inv_four_C0 N hh_le
    have hhb : ‖h * srf_truncSlope N J x h‖ ≤ 1 / 2 := by
      have hC := srf_C0_pos N
      rw [norm_mul]
      calc ‖h‖ * ‖srf_truncSlope N J x h‖
          ≤ (1 / (4 * srf_C0 N)) * (2 * srf_C0 N) :=
            mul_le_mul hh_inv hb_le (norm_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp; norm_num
    have hfac1 : ‖-1 + h * srf_truncSlope N J x h‖ ≤ 2 := by
      calc ‖-1 + h * srf_truncSlope N J x h‖
          ≤ ‖(-1 : ℂ)‖ + ‖h * srf_truncSlope N J x h‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 2 := by rw [norm_neg, norm_one]; linarith
        _ ≤ 2 := by norm_num
    have hp_der := srf_truncPerturb_deriv_u_le N J hx4
      (fun w hw => srf_truncPerturb_le_eighth N J hx4 hh_le (mem_ball_zero_iff.mp hw).le) hp.1
    have hp_diff : DifferentiableAt ℂ (fun v => srf_truncPerturb N J x h v) u :=
      ((srf_truncPerturb_analytic N J (x, h, u)
        ⟨hx4, trivial, mem_ball_zero_iff.mpr (by linarith)⟩).comp_of_eq
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt
    have hT_der : deriv (fun v => srf_truncTransform N J x h v) u =
        1 + deriv (fun v => srf_truncPerturb N J x h v) u := by
      unfold srf_truncTransform
      exact ((hasDerivAt_id' u).fun_add hp_diff.hasDerivAt).deriv
    have hder2 : ‖deriv (fun v => srf_truncTransform N J x h v) u‖ ≤ 2 := by
      rw [hT_der]
      calc ‖1 + deriv (fun v => srf_truncPerturb N J x h v) u‖
          ≤ 1 + ‖deriv (fun v => srf_truncPerturb N J x h v) u‖ := by
            simpa using norm_add_le (1 : ℂ) _
        _ ≤ 1 + 4 * (N.fiberRadius / 8) / N.fiberRadius := add_le_add le_rfl hp_der
        _ ≤ 2 := by field_simp; norm_num
    rw [norm_mul, norm_mul]
    calc ‖-1 + h * srf_truncSlope N J x h‖ * (‖u‖ * ‖deriv (fun v => srf_truncTransform N J x h v) u‖)
        ≤ 2 * ((N.fiberRadius / 2) * 2) :=
          mul_le_mul hfac1 (mul_le_mul hu_lt.le hder2 (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ = 2 * N.fiberRadius := by ring
  -- Bound 3 & 4: T_J and h * g(x, T_J)
  have hpert := srf_truncPerturb_le_eighth N J hx4 hh_le hu_le
  have hT_le : ‖srf_truncTransform N J x h u‖ ≤ N.fiberRadius := by
    unfold srf_truncTransform
    calc ‖u + srf_truncPerturb N J x h u‖
        ≤ ‖u‖ + ‖srf_truncPerturb N J x h u‖ := norm_add_le _ _
      _ ≤ N.fiberRadius := by linarith
  have hf_le : ‖h * stableFieldAt S x (srf_truncTransform N J x h u)‖ ≤ S.field.bound := by
    rw [norm_mul]
    have hg := srf_stableFieldAt_norm_le (srf_box4_subset_fieldRoom N hx4)
      (lt_of_le_of_lt hT_le (by linarith [N.fiber_inside]))
    calc ‖h‖ * ‖stableFieldAt S x (srf_truncTransform N J x h u)‖
        ≤ 1 * S.field.bound := mul_le_mul hh1 hg (norm_nonneg _) zero_le_one
      _ = S.field.bound := one_mul _
  -- Combine all 4 bounds
  unfold srf_stableResidual
  calc ‖h * deriv (fun s => srf_truncTransform N J (s, x.2) h u) x.1 +
          (-1 + h * srf_truncSlope N J x h) * (u * deriv (fun v => srf_truncTransform N J x h v) u) +
          srf_truncTransform N J x h u -
          h * stableFieldAt S x (srf_truncTransform N J x h u)‖
      ≤ ‖h * deriv (fun s => srf_truncTransform N J (s, x.2) h u) x.1‖ +
          ‖(-1 + h * srf_truncSlope N J x h) *
            (u * deriv (fun v => srf_truncTransform N J x h v) u)‖ +
          ‖srf_truncTransform N J x h u‖ +
          ‖h * stableFieldAt S x (srf_truncTransform N J x h u)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ N.fiberRadius / N.timeRadius + 2 * N.fiberRadius + N.fiberRadius + S.field.bound :=
        add_le_add (add_le_add (add_le_add hds_le hdu_le) hT_le) hf_le
    _ = N.fiberRadius / N.timeRadius + 3 * N.fiberRadius + S.field.bound := by ring

private lemma srf_stableResidual_iteratedDeriv_congr {S : StableSpec}
    (N : StableFormalNormalization S) {J J' j : ℕ} (hJ1 : 1 ≤ J) (hJJ' : J ≤ J') (hj : j < J)
    {x : StableSlowPoint S} (hx : x ∈ srf_box2 N) {u : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) (N.fiberRadius / 2)) :
    iteratedDeriv j (fun h => srf_stableResidual N J x u h) 0 =
      iteratedDeriv j (fun h => srf_stableResidual N J' x u h) 0 := by
  have hR := N.fiber_positive
  have ht := N.time_positive
  have hd := srf_dummy_pos N
  have hx4 : x ∈ srf_box4 N := srf_box2_subset_box4 N hx
  have hu_lt : ‖u‖ < N.fiberRadius / 2 := mem_ball_zero_iff.mp hu
  have hu_le : ‖u‖ ≤ N.fiberRadius := by linarith
  let R_h : ℝ := 2 * srf_dummy N / ((J' : ℝ) + 1)
  let r₀ : ℝ := srf_dummy N / ((J' : ℝ) + 1)
  have hRh : 0 < R_h := by dsimp [R_h]; positivity
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hrR : r₀ < R_h := by
    dsimp [r₀, R_h]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hJJ'_r : (J : ℝ) ≤ J' := by exact_mod_cast hJJ'
  have hRh_le : R_h ≤ 2 * srf_dummy N / ((J : ℝ) + 1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hanJ' : AnalyticOnNhd ℂ (fun h => srf_stableResidual N J' x u h) (Metric.ball 0 R_h) :=
    fun h hh => (srf_stableResidual_analytic N J' hx (u, h) ⟨hu, hh⟩).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have hanJ : AnalyticOnNhd ℂ (fun h => srf_stableResidual N J x u h) (Metric.ball 0 R_h) :=
    fun h hh => (srf_stableResidual_analytic N J hx (u, h)
      ⟨hu, Metric.ball_subset_ball hRh_le hh⟩).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl
  let Kt : ℝ := 2 * srf_C0 N ^ (J + 1) * ((J' + 1 : ℕ) : ℝ) ^ J
  let L_f : ℝ := 4 * S.field.bound / S.stateRadius
  let C_tot : ℝ := Kt / N.timeRadius + 8 * Kt + 2 * N.fiberRadius * Kt + Kt + L_f * Kt
  have hdiff_zero : iteratedDeriv j
      (fun h => srf_stableResidual N J x u h - srf_stableResidual N J' x u h) 0 = 0 := by
    refine srf_iteratedDeriv_eq_zero_of_order (C := C_tot) hj hr₀ hrR
      (hanJ.sub hanJ').differentiableOn fun h hh => ?_
    have hhJ' : ((J' : ℝ) + 1) * ‖h‖ ≤ srf_dummy N := by
      have hpos : (0 : ℝ) < (J' : ℝ) + 1 := by positivity
      linarith [(le_div_iff₀ hpos).mp hh]
    have hhJ'2 : ((J' + 1 : ℕ) : ℝ) * ‖h‖ ≤ 2 * srf_dummy N := by push_cast; linarith
    have hhJ2 : ((J : ℝ) + 1) * ‖h‖ ≤ 2 * srf_dummy N := by nlinarith [norm_nonneg h]
    have hcond : srf_C0 N * ((J' + 1 : ℕ) : ℝ) * ‖h‖ ≤ 1 / 2 := srf_dummy_half_cond N hhJ'2
    have hh_memJ' : (u, h) ∈ srf_resBall N J' :=
      ⟨hu, mem_ball_zero_iff.mpr (lt_of_le_of_lt hh hrR)⟩
    have hh_memJ : (u, h) ∈ srf_resBall N J :=
      ⟨hu, Metric.ball_subset_ball hRh_le hh_memJ'.2⟩
    obtain ⟨_, _, hh1⟩ := srf_resBall_cond N hh_memJ'
    -- Tail of truncTransform uniformly on box4 × ball 0 fiberRadius
    have hT_tail : ∀ y ∈ srf_box4 N, ∀ v : ℂ, ‖v‖ ≤ N.fiberRadius →
        ‖srf_truncTransform N J y h v - srf_truncTransform N J' y h v‖ ≤ Kt * ‖h‖ ^ J := by
      intro y hy v hv
      have hsplit : srf_truncTransform N J' y h v - srf_truncTransform N J y h v =
          ∑ a ∈ Finset.Ico J J', h ^ a * srf_fiberSeries N a y v := by
        unfold srf_truncTransform srf_truncPerturb
        rw [← Finset.sum_Ico_consecutive _ hJ1 hJJ']
        ring
      rw [norm_sub_rev, hsplit]
      exact srf_sum_Ico_gevrey_le N (a := J) (b := J') (M := J' + 1) (Nat.le_succ J')
        hcond fun a _ => srf_fiberSeries_norm_le N a hy hv
    -- 1. Slow derivative difference
    have hds_diff : ‖h * deriv (fun s => srf_truncTransform N J (s, x.2) h u) x.1 -
        h * deriv (fun s => srf_truncTransform N J' (s, x.2) h u) x.1‖ ≤
        (Kt / N.timeRadius) * ‖h‖ ^ J := by
      have hsub : closure (Metric.ball x.1 N.timeRadius) ⊆ Metric.ball x.1 (2 * N.timeRadius) := by
        rw [closure_ball _ ht.ne']
        intro s hs; rw [Metric.mem_closedBall, dist_eq_norm] at hs
        rw [Metric.mem_ball, dist_eq_norm]; linarith
      have han_s : ∀ K₀, AnalyticOnNhd ℂ (fun s => srf_truncTransform N K₀ (s, x.2) h u)
          (Metric.ball x.1 (2 * N.timeRadius)) := fun K₀ s hs =>
        (srf_truncTransform_analytic N K₀ ((s, x.2), h, u)
          ⟨srf_box2_time_ball N hx hs, trivial, mem_ball_zero_iff.mpr (by linarith)⟩).comp_of_eq
            ((analyticAt_id.prod analyticAt_const).prod
              (analyticAt_const.prod analyticAt_const)) rfl
      have hder_eq : deriv (fun s => srf_truncTransform N J (s, x.2) h u) x.1 -
          deriv (fun s => srf_truncTransform N J' (s, x.2) h u) x.1 =
          deriv (fun s => srf_truncTransform N J (s, x.2) h u -
            srf_truncTransform N J' (s, x.2) h u) x.1 := by
        have h1 := (han_s J x.1 (Metric.mem_ball_self (by linarith))).differentiableAt.hasDerivAt
        have h2 := (han_s J' x.1 (Metric.mem_ball_self (by linarith))).differentiableAt.hasDerivAt
        exact (h1.sub h2).deriv.symm
      have hdc : DiffContOnCl ℂ (fun s => srf_truncTransform N J (s, x.2) h u -
          srf_truncTransform N J' (s, x.2) h u) (Metric.ball x.1 N.timeRadius) :=
        (((han_s J).sub (han_s J')).differentiableOn.mono hsub).diffContOnCl
      have hsph : ∀ s ∈ Metric.sphere x.1 N.timeRadius,
          ‖srf_truncTransform N J (s, x.2) h u - srf_truncTransform N J' (s, x.2) h u‖ ≤
            Kt * ‖h‖ ^ J := fun s hs =>
        hT_tail (s, x.2) (srf_box2_time_ball N hx
          (hsub (by rw [closure_ball _ ht.ne']; exact Metric.sphere_subset_closedBall hs))) u hu_le
      have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le ht hdc hsph
      rw [← mul_sub, hder_eq, norm_mul]
      calc ‖h‖ * ‖deriv (fun s => srf_truncTransform N J (s, x.2) h u -
              srf_truncTransform N J' (s, x.2) h u) x.1‖
          ≤ 1 * ((Kt * ‖h‖ ^ J) / N.timeRadius) := mul_le_mul hh1 hc (norm_nonneg _) zero_le_one
        _ = (Kt / N.timeRadius) * ‖h‖ ^ J := by ring
    -- 2. Fiber derivative and slope product difference
    have hdu_diff : ‖(-1 + h * srf_truncSlope N J x h) *
          (u * deriv (fun v => srf_truncTransform N J x h v) u) -
        (-1 + h * srf_truncSlope N J' x h) *
          (u * deriv (fun v => srf_truncTransform N J' x h v) u)‖ ≤
        (8 * Kt + 2 * N.fiberRadius * Kt) * ‖h‖ ^ J := by
      let δu : ℝ := N.fiberRadius / 4
      have hδu : 0 < δu := by dsimp [δu]; linarith
      have hsub_u : closure (Metric.ball u δu) ⊆ Metric.ball (0 : ℂ) N.fiberRadius := by
        rw [closure_ball _ hδu.ne']
        intro v hv; rw [Metric.mem_closedBall, dist_eq_norm] at hv
        rw [mem_ball_zero_iff]
        calc ‖v‖ = ‖(v - u) + u‖ := by ring_nf
          _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
          _ < N.fiberRadius := by dsimp [δu] at hv; linarith
      have han_u : ∀ K₀, AnalyticOnNhd ℂ (fun v => srf_truncTransform N K₀ x h v)
          (Metric.ball 0 N.fiberRadius) := fun K₀ v hv =>
        (srf_truncTransform_analytic N K₀ (x, h, v) ⟨hx4, trivial, hv⟩).comp_of_eq
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl
      have hu_memR : u ∈ Metric.ball (0 : ℂ) N.fiberRadius := mem_ball_zero_iff.mpr (by linarith)
      have hder_u_eq : deriv (fun v => srf_truncTransform N J x h v) u -
          deriv (fun v => srf_truncTransform N J' x h v) u =
          deriv (fun v => srf_truncTransform N J x h v - srf_truncTransform N J' x h v) u :=
        (((han_u J u hu_memR).differentiableAt.hasDerivAt).sub
          ((han_u J' u hu_memR).differentiableAt.hasDerivAt)).deriv.symm
      have hdc_u : DiffContOnCl ℂ
          (fun v => srf_truncTransform N J x h v - srf_truncTransform N J' x h v)
          (Metric.ball u δu) :=
        (((han_u J).sub (han_u J')).differentiableOn.mono hsub_u).diffContOnCl
      have hsph_u : ∀ v ∈ Metric.sphere u δu,
          ‖srf_truncTransform N J x h v - srf_truncTransform N J' x h v‖ ≤ Kt * ‖h‖ ^ J :=
        fun v hv => hT_tail x hx4 v (mem_ball_zero_iff.mp
          (hsub_u (by rw [closure_ball _ hδu.ne']; exact Metric.sphere_subset_closedBall hv))).le
      have hc_u := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδu hdc_u hsph_u
      have hudu_diff : ‖u * deriv (fun v => srf_truncTransform N J x h v) u -
          u * deriv (fun v => srf_truncTransform N J' x h v) u‖ ≤ 4 * Kt * ‖h‖ ^ J := by
        rw [← mul_sub, hder_u_eq, norm_mul]
        calc ‖u‖ * ‖deriv (fun v => srf_truncTransform N J x h v -
                srf_truncTransform N J' x h v) u‖
            ≤ N.fiberRadius * ((Kt * ‖h‖ ^ J) / δu) :=
              mul_le_mul hu_le hc_u (norm_nonneg _) hR.le
          _ = 4 * Kt * ‖h‖ ^ J := by dsimp [δu]; field_simp
      have hsl_diff : ‖(-1 + h * srf_truncSlope N J x h) -
          (-1 + h * srf_truncSlope N J' x h)‖ ≤ Kt * ‖h‖ ^ J := by
        have heq : (-1 + h * srf_truncSlope N J' x h) - (-1 + h * srf_truncSlope N J x h) =
            h * ∑ a ∈ Finset.Ico J J', h ^ a * N.slope a x := by
          unfold srf_truncSlope
          rw [← Finset.sum_range_add_sum_Ico _ hJJ']
          ring
        rw [norm_sub_rev, heq, norm_mul]
        have hb_tail := srf_sum_Ico_gevrey_le N (a := J) (b := J') (M := J' + 1) (Nat.le_succ J')
          hcond fun a _ => (N.slope_gevrey a x hx4).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ N.constant_positive.le (srf_constant_le_C0 N) _) (by positivity))
        calc ‖h‖ * ‖∑ a ∈ Finset.Ico J J', h ^ a * N.slope a x‖
            ≤ 1 * (Kt * ‖h‖ ^ J) := mul_le_mul hh1 hb_tail (norm_nonneg _) zero_le_one
          _ = Kt * ‖h‖ ^ J := one_mul _
      have hfac1 : ‖-1 + h * srf_truncSlope N J x h‖ ≤ 2 := by
        have hb_le := srf_truncSlope_norm_le N J hx4 hhJ2
        have hC := srf_C0_pos N
        have hh_inv : ‖h‖ ≤ 1 / (4 * srf_C0 N) := srf_norm_h_le_inv_four_C0 N hhJ2
        calc ‖-1 + h * srf_truncSlope N J x h‖
            ≤ 1 + ‖h‖ * ‖srf_truncSlope N J x h‖ := by
              simpa [norm_mul] using norm_add_le (-1 : ℂ) (h * srf_truncSlope N J x h)
          _ ≤ 1 + (1 / (4 * srf_C0 N)) * (2 * srf_C0 N) :=
              add_le_add le_rfl (mul_le_mul hh_inv hb_le (norm_nonneg _) (by positivity))
          _ ≤ 2 := by field_simp; norm_num
      have huduJ' : ‖u * deriv (fun v => srf_truncTransform N J' x h v) u‖ ≤ 2 * N.fiberRadius := by
        have hp_der := srf_truncPerturb_deriv_u_le N J' hx4
          (fun w hw => srf_truncPerturb_le_eighth N J' hx4 (h := h)
            (by push_cast at hhJ'2; linarith) (mem_ball_zero_iff.mp hw).le) hu
        have hp_diff : DifferentiableAt ℂ (fun v => srf_truncPerturb N J' x h v) u :=
          ((srf_truncPerturb_analytic N J' (x, h, u) ⟨hx4, trivial, hu_memR⟩).comp_of_eq
            (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt
        have hT_der : deriv (fun v => srf_truncTransform N J' x h v) u =
            1 + deriv (fun v => srf_truncPerturb N J' x h v) u := by
          unfold srf_truncTransform
          exact ((hasDerivAt_id' u).fun_add hp_diff.hasDerivAt).deriv
        have hd2 : ‖deriv (fun v => srf_truncTransform N J' x h v) u‖ ≤ 2 := by
          rw [hT_der]
          calc ‖1 + deriv (fun v => srf_truncPerturb N J' x h v) u‖
              ≤ 1 + 4 * (N.fiberRadius / 8) / N.fiberRadius := by
                refine (norm_add_le (1 : ℂ) _).trans ?_; simpa using hp_der
            _ ≤ 2 := by field_simp; norm_num
        rw [norm_mul]
        exact (mul_le_mul hu_le hd2 (norm_nonneg _) hR.le).trans_eq (by ring)
      have hprod_split : (-1 + h * srf_truncSlope N J x h) *
            (u * deriv (fun v => srf_truncTransform N J x h v) u) -
          (-1 + h * srf_truncSlope N J' x h) *
            (u * deriv (fun v => srf_truncTransform N J' x h v) u) =
          (-1 + h * srf_truncSlope N J x h) *
            (u * deriv (fun v => srf_truncTransform N J x h v) u -
              u * deriv (fun v => srf_truncTransform N J' x h v) u) +
          ((-1 + h * srf_truncSlope N J x h) - (-1 + h * srf_truncSlope N J' x h)) *
            (u * deriv (fun v => srf_truncTransform N J' x h v) u) := by ring
      rw [hprod_split]
      calc ‖(-1 + h * srf_truncSlope N J x h) *
              (u * deriv (fun v => srf_truncTransform N J x h v) u -
                u * deriv (fun v => srf_truncTransform N J' x h v) u) +
            ((-1 + h * srf_truncSlope N J x h) - (-1 + h * srf_truncSlope N J' x h)) *
              (u * deriv (fun v => srf_truncTransform N J' x h v) u)‖
          ≤ ‖-1 + h * srf_truncSlope N J x h‖ *
              ‖u * deriv (fun v => srf_truncTransform N J x h v) u -
                u * deriv (fun v => srf_truncTransform N J' x h v) u‖ +
            ‖(-1 + h * srf_truncSlope N J x h) - (-1 + h * srf_truncSlope N J' x h)‖ *
              ‖u * deriv (fun v => srf_truncTransform N J' x h v) u‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
        _ ≤ 2 * (4 * Kt * ‖h‖ ^ J) + (Kt * ‖h‖ ^ J) * (2 * N.fiberRadius) :=
            add_le_add (mul_le_mul hfac1 hudu_diff (norm_nonneg _) (by positivity))
              (mul_le_mul hsl_diff huduJ' (norm_nonneg _)
                (by dsimp [Kt]; have := srf_C0_pos N; positivity))
        _ = (8 * Kt + 2 * N.fiberRadius * Kt) * ‖h‖ ^ J := by ring
    -- 3 & 4. Transform and field difference
    have hT_diff := hT_tail x hx4 u hu_le
    have hf_diff : ‖h * stableFieldAt S x (srf_truncTransform N J x h u) -
        h * stableFieldAt S x (srf_truncTransform N J' x h u)‖ ≤ (L_f * Kt) * ‖h‖ ^ J := by
      have hTJ_mem : srf_truncTransform N J x h u ∈ Metric.ball (0 : ℂ) (S.stateRadius / 2) := by
        have hp := srf_truncPerturb_le_eighth N J hx4 hhJ2 hu_le
        unfold srf_truncTransform
        exact mem_ball_zero_iff.mpr
          (lt_of_le_of_lt (norm_add_le _ _) (by linarith [N.fiber_inside]))
      have hTJ'_mem : srf_truncTransform N J' x h u ∈ Metric.ball (0 : ℂ) (S.stateRadius / 2) := by
        have hp := srf_truncPerturb_le_eighth N J' hx4 (h := h)
          (by push_cast at hhJ'2; linarith) hu_le
        unfold srf_truncTransform
        exact mem_ball_zero_iff.mpr
          (lt_of_le_of_lt (norm_add_le _ _) (by linarith [N.fiber_inside]))
      have hlip := srf_stableFieldAt_lipschitz (srf_box4_subset_fieldRoom N hx4) hTJ_mem hTJ'_mem
      have hLf0 : 0 ≤ L_f := by
        dsimp [L_f]; have := S.field.bound_positive; have := S.stateRadius_positive; positivity
      rw [← mul_sub, norm_mul]
      calc ‖h‖ * ‖stableFieldAt S x (srf_truncTransform N J x h u) -
              stableFieldAt S x (srf_truncTransform N J' x h u)‖
          ≤ 1 * (L_f * (Kt * ‖h‖ ^ J)) :=
            mul_le_mul hh1 (hlip.trans (mul_le_mul_of_nonneg_left hT_diff hLf0))
              (norm_nonneg _) zero_le_one
        _ = (L_f * Kt) * ‖h‖ ^ J := by ring
    -- Assemble residual difference
    have hres_split : srf_stableResidual N J x u h - srf_stableResidual N J' x u h =
        (h * deriv (fun s => srf_truncTransform N J (s, x.2) h u) x.1 -
          h * deriv (fun s => srf_truncTransform N J' (s, x.2) h u) x.1) +
        ((-1 + h * srf_truncSlope N J x h) * (u * deriv (fun v => srf_truncTransform N J x h v) u) -
          (-1 + h * srf_truncSlope N J' x h) *
            (u * deriv (fun v => srf_truncTransform N J' x h v) u)) +
        (srf_truncTransform N J x h u - srf_truncTransform N J' x h u) -
        (h * stableFieldAt S x (srf_truncTransform N J x h u) -
          h * stableFieldAt S x (srf_truncTransform N J' x h u)) := by
      unfold srf_stableResidual; ring
    rw [hres_split]
    calc ‖(h * deriv (fun s => srf_truncTransform N J (s, x.2) h u) x.1 -
              h * deriv (fun s => srf_truncTransform N J' (s, x.2) h u) x.1) +
            ((-1 + h * srf_truncSlope N J x h) *
                (u * deriv (fun v => srf_truncTransform N J x h v) u) -
              (-1 + h * srf_truncSlope N J' x h) *
                (u * deriv (fun v => srf_truncTransform N J' x h v) u)) +
            (srf_truncTransform N J x h u - srf_truncTransform N J' x h u) -
            (h * stableFieldAt S x (srf_truncTransform N J x h u) -
              h * stableFieldAt S x (srf_truncTransform N J' x h u))‖
        ≤ ‖h * deriv (fun s => srf_truncTransform N J (s, x.2) h u) x.1 -
              h * deriv (fun s => srf_truncTransform N J' (s, x.2) h u) x.1‖ +
            ‖(-1 + h * srf_truncSlope N J x h) *
                (u * deriv (fun v => srf_truncTransform N J x h v) u) -
              (-1 + h * srf_truncSlope N J' x h) *
                (u * deriv (fun v => srf_truncTransform N J' x h v) u)‖ +
            ‖srf_truncTransform N J x h u - srf_truncTransform N J' x h u‖ +
            ‖h * stableFieldAt S x (srf_truncTransform N J x h u) -
              h * stableFieldAt S x (srf_truncTransform N J' x h u)‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (Kt / N.timeRadius) * ‖h‖ ^ J + (8 * Kt + 2 * N.fiberRadius * Kt) * ‖h‖ ^ J +
            Kt * ‖h‖ ^ J + (L_f * Kt) * ‖h‖ ^ J :=
          add_le_add (add_le_add (add_le_add hds_diff hdu_diff) hT_diff) hf_diff
      _ = C_tot * ‖h‖ ^ J := by dsimp [C_tot]; ring
  exact srf_iteratedDeriv_sub_zero (hanJ 0 (Metric.mem_ball_self hRh))
    (hanJ' 0 (Metric.mem_ball_self hRh)) j hdiff_zero

private def srf_idx (a p : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin 2 => if i = 0 then a else p)

@[simp] private lemma srf_idx_zero (a p : ℕ) : srf_idx a p 0 = a := by
  simp [srf_idx]

@[simp] private lemma srf_idx_one (a p : ℕ) : srf_idx a p 1 = p := by
  simp [srf_idx]

private lemma srf_idx_eta (α : Fin 2 →₀ ℕ) : srf_idx (α 0) (α 1) = α := by
  ext i
  fin_cases i <;> simp

private lemma srf_eval_monomial_two (α : Fin 2 →₀ ℕ) (c h u : ℂ) :
    MvPolynomial.eval ![h, u] (MvPolynomial.monomial α c) = c * h ^ (α 0) * u ^ (α 1) := by
  rw [MvPolynomial.eval_monomial,
    Finsupp.prod_fintype α (fun i k => (![h, u] i) ^ k) (fun _ => by simp),
    Fin.prod_univ_two]
  simp [mul_assoc]

private lemma srf_coeff_X0_pow_mul (k a p : ℕ) (P : MvPolynomial (Fin 2) ℂ) :
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ k * P).coeff (srf_idx a p) =
      if k ≤ a then P.coeff (srf_idx (a - k) p) else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
  have hle : Finsupp.single (0 : Fin 2) k ≤ srf_idx a p ↔ k ≤ a := by
    simp [Finsupp.single_le_iff]
  by_cases hk : k ≤ a
  · have hk' : Finsupp.single (0 : Fin 2) k ≤ srf_idx a p := hle.mpr hk
    simp only [hk', hk, ↓reduceIte, one_mul]
    congr 1
    ext i; fin_cases i <;> simp
  · have hk' : ¬ Finsupp.single (0 : Fin 2) k ≤ srf_idx a p := mt hle.mp hk
    simp [hk', hk]

private lemma srf_coeff_X0_mul (a p : ℕ) (P : MvPolynomial (Fin 2) ℂ) :
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * P).coeff (srf_idx a p) =
      if a = 0 then 0 else P.coeff (srf_idx (a - 1) p) := by
  rw [← pow_one (MvPolynomial.X (0 : Fin 2)), srf_coeff_X0_pow_mul]
  by_cases ha : a = 0
  · subst ha; simp
  · simp [ha, Nat.one_le_iff_ne_zero.mpr ha]

private def srf_rectPoly (N₀ : ℕ) (f : ℕ → ℕ → ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ a ∈ Finset.range (N₀ + 1), ∑ p ∈ Finset.range (N₀ + 1),
    MvPolynomial.monomial (srf_idx a p) (f a p)

private lemma srf_eval_rectPoly (N₀ : ℕ) (f : ℕ → ℕ → ℂ) (h u : ℂ) :
    MvPolynomial.eval ![h, u] (srf_rectPoly N₀ f) =
      ∑ a ∈ Finset.range (N₀ + 1), h ^ a * ∑ p ∈ Finset.range (N₀ + 1), f a p * u ^ p := by
  unfold srf_rectPoly
  simp only [map_sum, srf_eval_monomial_two, srf_idx_zero, srf_idx_one, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => by ring

private lemma srf_coeff_rectPoly (N₀ : ℕ) (f : ℕ → ℕ → ℂ) (a p : ℕ) :
    (srf_rectPoly N₀ f).coeff (srf_idx a p) = if a ≤ N₀ ∧ p ≤ N₀ then f a p else 0 := by
  unfold srf_rectPoly
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases h : a ≤ N₀ ∧ p ≤ N₀
  · simp only [h]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      have hne : srf_idx a q ≠ srf_idx a p := fun he =>
        hqp (by simpa using congrArg (fun x => x 1) he)
      simp [hne]
    · intro hp; exact (hp (Finset.mem_range.mpr (Nat.lt_succ_of_le h.2))).elim
    · intro b _ hba
      refine Finset.sum_eq_zero fun q _ => ?_
      have hne : srf_idx b q ≠ srf_idx a p := fun he =>
        hba (by simpa using congrArg (fun x => x 0) he)
      simp [hne]
    · intro ha; exact (ha (Finset.mem_range.mpr (Nat.lt_succ_of_le h.1))).elim
  · simp only [h]
    refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun q hq => ?_
    have hbN : b ≤ N₀ := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    have hqN : q ≤ N₀ := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
    have hne : srf_idx b q ≠ srf_idx a p := by
      intro he
      have hba : b = a := by simpa using congrArg (fun x => x 0) he
      have hqp : q = p := by simpa using congrArg (fun x => x 1) he
      exact h ⟨hba ▸ hbN, hqp ▸ hqN⟩
    simp [hne]

private lemma srf_coeff_mul_congr_of_le {P Q P' Q' : MvPolynomial (Fin 2) ℂ}
    {m : Fin 2 →₀ ℕ}
    (hP : ∀ a ≤ m, P.coeff a = P'.coeff a) (hQ : ∀ a ≤ m, Q.coeff a = Q'.coeff a) :
    (P * Q).coeff m = (P' * Q').coeff m := by
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hP p.1 (h ▸ le_self_add), hQ p.2 (h ▸ le_add_self)]

private lemma srf_coeff_pow_congr_of_le {P P' : MvPolynomial (Fin 2) ℂ}
    {m : Fin 2 →₀ ℕ} (hP : ∀ a ≤ m, P.coeff a = P'.coeff a) (r : ℕ) :
    (P ^ r).coeff m = (P' ^ r).coeff m := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', pow_succ']
    exact srf_coeff_mul_congr_of_le hP fun a ha => ih fun b hb => hP b (hb.trans ha)

private lemma srf_coeff_pow_zero_of_lt {P : MvPolynomial (Fin 2) ℂ} (h0 : P.coeff 0 = 0) :
    ∀ r : ℕ, ∀ m : Fin 2 →₀ ℕ, m 0 + m 1 < r → (P ^ r).coeff m = 0 := by
  intro r
  induction r with
  | zero => intro m hm; omega
  | succ r ih =>
    intro m hm
    rw [pow_succ', MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h0_sum : p.1 0 + p.2 0 = m 0 := by simpa using congrArg (fun x => x 0) h
    have h1_sum : p.1 1 + p.2 1 = m 1 := by simpa using congrArg (fun x => x 1) h
    by_cases hp1 : p.1 = 0
    · rw [hp1, h0, zero_mul]
    · have hpos : 0 < p.1 0 + p.1 1 := by
        by_contra hz
        apply hp1
        rw [← srf_idx_eta p.1]
        ext i; fin_cases i <;> simp <;> omega
      rw [ih p.2 (by omega), mul_zero]

private def srf_polyResidual {S : StableSpec} (N : StableFormalNormalization S)
    (N₀ : ℕ) (x : StableSlowPoint S) : MvPolynomial (Fin 2) ℂ :=
  let P_T := srf_rectPoly N₀ (fun a p => N.transform a p x)
  let P_ds := srf_rectPoly N₀ (fun a p => deriv (fun s => N.transform a p (s, x.2)) x.1)
  let P_du := srf_rectPoly N₀ (fun a p => (p : ℂ) * N.transform a p x)
  let P_b : MvPolynomial (Fin 2) ℂ :=
    ∑ k ∈ Finset.range (N₀ + 1), MvPolynomial.C (N.slope k x) * (MvPolynomial.X 0) ^ k
  let P_g : MvPolynomial (Fin 2) ℂ :=
    ∑ k ∈ Finset.range (N₀ + 1),
      MvPolynomial.C (iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)) * P_T ^ k
  MvPolynomial.X 0 * P_ds + (-1 + MvPolynomial.X 0 * P_b) * P_du + P_T -
    MvPolynomial.X 0 * P_g

private lemma srf_polyResidual_coeff_zero {S : StableSpec} (N : StableFormalNormalization S)
    (N₀ : ℕ) {x : StableSlowPoint S} (hx4 : x ∈ srf_box4 N) {a p : ℕ} (hap : a + p ≤ N₀) :
    (srf_polyResidual N N₀ x).coeff (srf_idx a p) = 0 := by
  let P_T := srf_rectPoly N₀ (fun b q => N.transform b q x)
  let P_ds := srf_rectPoly N₀ (fun b q => deriv (fun s => N.transform b q (s, x.2)) x.1)
  let P_du := srf_rectPoly N₀ (fun b q => (q : ℂ) * N.transform b q x)
  let P_b : MvPolynomial (Fin 2) ℂ :=
    ∑ k ∈ Finset.range (N₀ + 1), MvPolynomial.C (N.slope k x) * (MvPolynomial.X 0) ^ k
  let P_g : MvPolynomial (Fin 2) ℂ :=
    ∑ k ∈ Finset.range (N₀ + 1),
      MvPolynomial.C (iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)) * P_T ^ k
  have hrew : srf_polyResidual N N₀ x =
      MvPolynomial.X 0 * P_ds - P_du + MvPolynomial.X 0 * (P_b * P_du) + P_T -
        MvPolynomial.X 0 * P_g := by
    unfold srf_polyResidual
    dsimp only [P_T, P_ds, P_du, P_b, P_g]
    ring
  have haN : a ≤ N₀ := by omega
  have hpN : p ≤ N₀ := by omega
  -- Term 1: X 0 * P_ds
  have ht1 : (MvPolynomial.X 0 * P_ds).coeff (srf_idx a p) =
      if a = 0 then 0 else deriv (fun s => N.transform (a - 1) p (s, x.2)) x.1 := by
    rw [srf_coeff_X0_mul]
    split_ifs with ha0
    · rfl
    · dsimp [P_ds]
      rw [srf_coeff_rectPoly]
      have hcond : a - 1 ≤ N₀ ∧ p ≤ N₀ := ⟨by omega, hpN⟩
      simp [hcond]
  -- Term 2: P_du
  have ht2 : P_du.coeff (srf_idx a p) = (p : ℂ) * N.transform a p x := by
    dsimp [P_du]
    rw [srf_coeff_rectPoly]
    have hcond : a ≤ N₀ ∧ p ≤ N₀ := ⟨haN, hpN⟩
    simp [hcond]
  -- Term 3: X 0 * (P_b * P_du)
  have ht3 : (MvPolynomial.X 0 * (P_b * P_du)).coeff (srf_idx a p) =
      (p : ℂ) * ∑ r ∈ Finset.range a, N.slope r x * N.transform (a - 1 - r) p x := by
    rw [srf_coeff_X0_mul]
    by_cases ha0 : a = 0
    · subst ha0; simp
    · simp only [ha0, ↓reduceIte]
      have hexp : P_b * P_du = ∑ r ∈ Finset.range (N₀ + 1),
          MvPolynomial.C (N.slope r x) * ((MvPolynomial.X 0) ^ r * P_du) := by
        dsimp [P_b]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [hexp, ← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le haN),
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
      have htail0 : ∑ r ∈ Finset.Ico a (N₀ + 1),
          (MvPolynomial.C (N.slope r x) * ((MvPolynomial.X 0) ^ r * P_du)).coeff
            (srf_idx (a - 1) p) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have har : a ≤ r := (Finset.mem_Ico.mp hr).1
        have hnr : ¬ r ≤ a - 1 := by omega
        rw [MvPolynomial.coeff_C_mul, srf_coeff_X0_pow_mul]
        simp [hnr]
      rw [htail0, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hra : r ≤ a - 1 := by have := Finset.mem_range.mp hr; omega
      have hsubN : a - 1 - r ≤ N₀ ∧ p ≤ N₀ := ⟨by omega, hpN⟩
      rw [MvPolynomial.coeff_C_mul, srf_coeff_X0_pow_mul]
      dsimp [P_du]
      simp only [hra, ↓reduceIte, srf_coeff_rectPoly, hsubN, and_self]
      ring
  -- Term 4: P_T
  have ht4 : P_T.coeff (srf_idx a p) = N.transform a p x := by
    dsimp [P_T]
    rw [srf_coeff_rectPoly]
    have hcond : a ≤ N₀ ∧ p ≤ N₀ := ⟨haN, hpN⟩
    simp [hcond]
  -- Term 5: X 0 * P_g
  have ht5 : (MvPolynomial.X 0 * P_g).coeff (srf_idx a p) =
      if a = 0 then 0 else stableComposition S N.transform 0 (a - 1) p x := by
    rw [srf_coeff_X0_mul]
    by_cases ha0 : a = 0
    · subst ha0; simp
    · simp only [ha0, ↓reduceIte]
      let M : ℕ := (a - 1) + p
      have hMN₀ : M ≤ N₀ := by dsimp [M]; omega
      have hPT0 : P_T.coeff 0 = 0 := by
        have h00 : (0 : Fin 2 →₀ ℕ) = srf_idx 0 0 := (srf_idx_eta 0).symm
        rw [h00]
        dsimp [P_T]
        rw [srf_coeff_rectPoly]
        simp [N.equations.at_zero 0 x hx4]
      dsimp [P_g]
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hMN₀),
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
      have htail0 : ∑ k ∈ Finset.Ico (M + 1) (N₀ + 1),
          (MvPolynomial.C (iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)) *
            P_T ^ k).coeff (srf_idx (a - 1) p) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hMk : M < k := Nat.lt_of_succ_le (Finset.mem_Ico.mp hk).1
        rw [MvPolynomial.coeff_C_mul, srf_coeff_pow_zero_of_lt hPT0 k (srf_idx (a - 1) p)
          (by simpa [M] using hMk), mul_zero]
      rw [htail0, add_zero]
      unfold stableComposition
      dsimp only
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, Nat.add_zero]
      have hidx_eq : (Finsupp.equivFunOnFinite.symm fun i : Fin 2 =>
          if i = 0 then a - 1 else p) = srf_idx (a - 1) p := rfl
      rw [hidx_eq]
      congr 1
      refine srf_coeff_pow_congr_of_le (fun β hβ => ?_) k
      have hβ0 : β 0 ≤ a - 1 := by simpa using (Finsupp.le_def.mp hβ) 0
      have hβ1 : β 1 ≤ p := by simpa using (Finsupp.le_def.mp hβ) 1
      have hβM : β 0 + β 1 ≤ a - 1 + p := by omega
      have hβN : β 0 ≤ N₀ ∧ β 1 ≤ N₀ := ⟨by omega, by omega⟩
      conv_lhs => rw [← srf_idx_eta β]
      dsimp [P_T, stableFormalPolynomial]
      rw [srf_coeff_rectPoly, srf_finiteFastPolynomial_coeff, Fin.sum_univ_two]
      simp [hβN, hβM]
  rw [hrew,
    AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    ht1, ht2, ht3, ht4, ht5]
  have hconj := N.equations.conjugacy a p x hx4
  linear_combination hconj

private lemma srf_polyResidual_eval_le {S : StableSpec} (N : StableFormalNormalization S)
    (N₀ : ℕ) {x : StableSlowPoint S} (hx4 : x ∈ srf_box4 N) :
    ∃ C_Q : ℝ, 0 ≤ C_Q ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ h u : ℂ, ‖h‖ ≤ r → ‖u‖ ≤ r →
      ‖MvPolynomial.eval ![h, u] (srf_polyResidual N N₀ x)‖ ≤ C_Q * r ^ (N₀ + 1) := by
  set Q := srf_polyResidual N N₀ x
  refine ⟨∑ α ∈ Q.support, ‖Q.coeff α‖, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun r hr0 hr1 h u hh hu => ?_⟩
  conv_lhs => rw [Q.as_sum, map_sum]
  calc ‖∑ α ∈ Q.support, MvPolynomial.eval ![h, u] (MvPolynomial.monomial α (Q.coeff α))‖
      ≤ ∑ α ∈ Q.support, ‖MvPolynomial.eval ![h, u] (MvPolynomial.monomial α (Q.coeff α))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ α ∈ Q.support, ‖Q.coeff α‖ * r ^ (N₀ + 1) := by
        refine Finset.sum_le_sum fun α hα => ?_
        have hne : Q.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
        have hdeg : N₀ + 1 ≤ α 0 + α 1 := by
          by_contra hlt
          apply hne
          rw [← srf_idx_eta α]
          exact srf_polyResidual_coeff_zero N N₀ hx4 (by omega)
        rw [srf_eval_monomial_two, norm_mul, norm_mul, norm_pow, norm_pow, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖h‖ ^ (α 0) * ‖u‖ ^ (α 1)
            ≤ r ^ (α 0) * r ^ (α 1) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg h) hh _)
                (pow_le_pow_left₀ (norm_nonneg u) hu _) (by positivity) (by positivity)
          _ = r ^ (α 0 + α 1) := (pow_add r (α 0) (α 1)).symm
          _ ≤ r ^ (N₀ + 1) := pow_le_pow_of_le_one hr0 hr1 hdeg
    _ = (∑ α ∈ Q.support, ‖Q.coeff α‖) * r ^ (N₀ + 1) := (Finset.sum_mul _ _ _).symm

private lemma srf_deriv_s_eval_rectPoly {S : StableSpec} (N : StableFormalNormalization S)
    (N₀ : ℕ) {x : StableSlowPoint S} (hx4 : x ∈ srf_box4 N) (h u : ℂ) :
    deriv (fun s => MvPolynomial.eval ![h, u]
      (srf_rectPoly N₀ (fun a p => N.transform a p (s, x.2)))) x.1 =
      MvPolynomial.eval ![h, u]
        (srf_rectPoly N₀ (fun a p => deriv (fun s => N.transform a p (s, x.2)) x.1)) := by
  have hfun : (fun s => MvPolynomial.eval ![h, u]
      (srf_rectPoly N₀ (fun a p => N.transform a p (s, x.2)))) =
      fun s => ∑ a ∈ Finset.range (N₀ + 1), ∑ p ∈ Finset.range (N₀ + 1),
        N.transform a p (s, x.2) * (h ^ a * u ^ p) := by
    funext s
    rw [srf_eval_rectPoly]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hd : HasDerivAt (fun s => ∑ a ∈ Finset.range (N₀ + 1), ∑ p ∈ Finset.range (N₀ + 1),
      N.transform a p (s, x.2) * (h ^ a * u ^ p))
      (∑ a ∈ Finset.range (N₀ + 1), ∑ p ∈ Finset.range (N₀ + 1),
        deriv (fun s => N.transform a p (s, x.2)) x.1 * (h ^ a * u ^ p)) x.1 := by
    refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun p _ => ?_
    have hs_an : AnalyticAt ℂ (fun s => N.transform a p (s, x.2)) x.1 :=
      (N.analytic a p x hx4).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    exact hs_an.differentiableAt.hasDerivAt.mul_const _
  rw [hfun, hd.deriv, srf_eval_rectPoly]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

private lemma srf_u_mul_deriv_eval_rectPoly (N₀ : ℕ) (f : ℕ → ℕ → ℂ) (h u : ℂ) :
    u * deriv (fun v => MvPolynomial.eval ![h, v] (srf_rectPoly N₀ f)) u =
      MvPolynomial.eval ![h, u] (srf_rectPoly N₀ (fun a p => (p : ℂ) * f a p)) := by
  have hfun : (fun v => MvPolynomial.eval ![h, v] (srf_rectPoly N₀ f)) =
      fun v => ∑ a ∈ Finset.range (N₀ + 1), ∑ p ∈ Finset.range (N₀ + 1),
        (f a p * h ^ a) * v ^ p := by
    funext v
    rw [srf_eval_rectPoly]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hd : HasDerivAt (fun v => ∑ a ∈ Finset.range (N₀ + 1), ∑ p ∈ Finset.range (N₀ + 1),
      (f a p * h ^ a) * v ^ p)
      (∑ a ∈ Finset.range (N₀ + 1), ∑ p ∈ Finset.range (N₀ + 1),
        (f a p * h ^ a) * ((p : ℂ) * u ^ (p - 1))) u :=
    HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun p _ => (hasDerivAt_pow p u).const_mul _
  rw [hfun, hd.deriv, srf_eval_rectPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases p with
  | zero => simp
  | succ p => simp only [Nat.add_sub_cancel, pow_succ']; ring

private lemma srf_stableResidual_sub_poly_le {S : StableSpec} (N : StableFormalNormalization S)
    (N₀ J' : ℕ) (hN₀J' : N₀ + 1 ≤ J') {x : StableSlowPoint S} (hx : x ∈ srf_box2 N) :
    ∃ C_rem r₀ : ℝ, 0 ≤ C_rem ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ r₀ < N.fiberRadius / 4 ∧
      r₀ < 2 * srf_dummy N / ((J' : ℝ) + 1) ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ u h : ℂ, ‖u‖ = r → ‖h‖ = r →
        ‖srf_stableResidual N J' x u h -
            MvPolynomial.eval ![h, u] (srf_polyResidual N N₀ x)‖ ≤ C_rem * r ^ (N₀ + 1) := by
  have hR := N.fiber_positive
  have ht := N.time_positive
  have hsR := S.stateRadius_positive
  have hd := srf_dummy_pos N
  have hC0 := srf_C0_pos N
  have hC1 := srf_one_le_C0 N
  have hx4 : x ∈ srf_box4 N := srf_box2_subset_box4 N hx
  have hJ'1 : 1 ≤ J' := by omega
  let C_T : ℝ := 1 + 2 * srf_C0 N ^ 2 * ((J' : ℝ) + 1)
  have hCT_pos : 0 < C_T := by dsimp [C_T]; positivity
  let r₀ : ℝ := min (min 1 (N.fiberRadius / 8))
    (min (srf_dummy N / ((J' : ℝ) + 1)) (S.stateRadius / (8 * C_T)))
  have hr₀_pos : 0 < r₀ :=
    lt_min (lt_min zero_lt_one (by positivity)) (lt_min (by positivity) (by positivity))
  have hr₀_1 : r₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_fib8 : r₀ ≤ N.fiberRadius / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀_dum : r₀ ≤ srf_dummy N / ((J' : ℝ) + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_st : r₀ ≤ S.stateRadius / (8 * C_T) := (min_le_right _ _).trans (min_le_right _ _)
  let K_h : ℝ := 2 * srf_C0 N ^ (N₀ + 2) * ((J' + 1 : ℕ) : ℝ) ^ (N₀ + 1)
  let K_u : ℝ := ((N₀ : ℝ) + 1) *
    (srf_C0 N ^ (N₀ + 1) * (N₀.factorial : ℝ) / N.fiberRadius ^ (N₀ + 1)) *
      (2 : ℝ) ^ (N₀ + 1)
  let K₁ : ℝ := K_h + K_u
  let M_du : ℝ := ∑ a ∈ Finset.range (N₀ + 1), ∑ p ∈ Finset.range (N₀ + 1),
    (p : ℝ) * ‖N.transform a p x‖
  let C_4a : ℝ := (((N₀ : ℝ) + 2) * S.field.bound / (S.stateRadius / 4) ^ (N₀ + 1)) *
    C_T ^ (N₀ + 1)
  let B_pow : ℝ := 1 + N.fiberRadius + K₁
  let C_4b : ℝ := ∑ k ∈ Finset.range (N₀ + 1),
    ‖iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)‖ *
      ((N₀ : ℝ) * B_pow ^ N₀ * K₁)
  let C_rem : ℝ := K₁ / N.timeRadius + (2 * K₁ + K_h * M_du) + K₁ + (C_4a + C_4b)
  have hK₁_0 : 0 ≤ K₁ := by dsimp [K₁, K_h, K_u]; positivity
  have hMdu_0 : 0 ≤ M_du := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hC4a_0 : 0 ≤ C_4a := by dsimp [C_4a]; have := S.field.bound_positive; positivity
  have hC4b_0 : 0 ≤ C_4b :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (by dsimp [B_pow]; positivity)
  have hCrem_0 : 0 ≤ C_rem := by dsimp [C_rem]; positivity
  refine ⟨C_rem, r₀, hCrem_0, hr₀_pos, hr₀_1, by linarith,
    lt_of_le_of_lt hr₀_dum (div_lt_div_of_pos_right (by linarith) (by positivity)),
    fun r hr_pos hr_le u h hu_r hh_r => ?_⟩
  have hr1 : r ≤ 1 := hr_le.trans hr₀_1
  have hr_fib8 : r ≤ N.fiberRadius / 8 := hr_le.trans hr₀_fib8
  have hr_dum : ((J' : ℝ) + 1) * ‖h‖ ≤ srf_dummy N := by
    rw [hh_r]
    have hpos : (0 : ℝ) < (J' : ℝ) + 1 := by positivity
    linarith [(le_div_iff₀ hpos).mp (hr_le.trans hr₀_dum)]
  have hr_dum2' : ((J' : ℝ) + 1) * ‖h‖ ≤ 2 * srf_dummy N := by linarith
  have hr_dum2 : ((J' + 1 : ℕ) : ℝ) * ‖h‖ ≤ 2 * srf_dummy N := by push_cast; linarith
  have hcond : srf_C0 N * ((J' + 1 : ℕ) : ℝ) * ‖h‖ ≤ 1 / 2 := srf_dummy_half_cond N hr_dum2
  have hh1 : ‖h‖ ≤ 1 := by rw [hh_r]; exact hr1
  -- Core uniform bound: truncTransform vs rectPoly on y ∈ box4, ‖v‖ ≤ 2 * r
  have hD_T : ∀ y ∈ srf_box4 N, ∀ v : ℂ, ‖v‖ ≤ 2 * r →
      ‖srf_truncTransform N J' y h v -
          MvPolynomial.eval ![h, v] (srf_rectPoly N₀ (fun a p => N.transform a p y))‖ ≤
        K₁ * r ^ (N₀ + 1) := by
    intro y hy v hv
    have hv_fib : ‖v‖ ≤ N.fiberRadius := by linarith
    rw [srf_truncTransform_eq_sum N hJ'1 hy h v, srf_eval_rectPoly,
      ← Finset.sum_range_add_sum_Ico _ hN₀J']
    have hsub_sum : ∑ a ∈ Finset.range (N₀ + 1), h ^ a * srf_fiberSeries N a y v -
        ∑ a ∈ Finset.range (N₀ + 1), h ^ a *
          ∑ p ∈ Finset.range (N₀ + 1), N.transform a p y * v ^ p =
        ∑ a ∈ Finset.range (N₀ + 1), h ^ a *
          (srf_fiberSeries N a y v -
            ∑ p ∈ Finset.range (N₀ + 1), N.transform a p y * v ^ p) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => (mul_sub _ _ _).symm
    have hsplit : (∑ a ∈ Finset.range (N₀ + 1), h ^ a * srf_fiberSeries N a y v +
          ∑ a ∈ Finset.Ico (N₀ + 1) J', h ^ a * srf_fiberSeries N a y v) -
        ∑ a ∈ Finset.range (N₀ + 1), h ^ a *
          ∑ p ∈ Finset.range (N₀ + 1), N.transform a p y * v ^ p =
        (∑ a ∈ Finset.Ico (N₀ + 1) J', h ^ a * srf_fiberSeries N a y v) +
        ∑ a ∈ Finset.range (N₀ + 1), h ^ a *
          (srf_fiberSeries N a y v -
            ∑ p ∈ Finset.range (N₀ + 1), N.transform a p y * v ^ p) := by
      rw [← hsub_sum]; ring
    have htail_h : ‖∑ a ∈ Finset.Ico (N₀ + 1) J', h ^ a * srf_fiberSeries N a y v‖ ≤
        K_h * r ^ (N₀ + 1) := by
      have hg := srf_sum_Ico_gevrey_le N (a := N₀ + 1) (b := J') (M := J' + 1) (Nat.le_succ J')
        hcond fun a _ => srf_fiberSeries_norm_le N a hy hv_fib
      simpa [K_h, hh_r] using hg
    have htail_u : ‖∑ a ∈ Finset.range (N₀ + 1), h ^ a *
        (srf_fiberSeries N a y v -
          ∑ p ∈ Finset.range (N₀ + 1), N.transform a p y * v ^ p)‖ ≤
        K_u * r ^ (N₀ + 1) := by
      calc ‖∑ a ∈ Finset.range (N₀ + 1), h ^ a *
              (srf_fiberSeries N a y v -
                ∑ p ∈ Finset.range (N₀ + 1), N.transform a p y * v ^ p)‖
          ≤ ∑ a ∈ Finset.range (N₀ + 1), ‖h ^ a *
              (srf_fiberSeries N a y v -
                ∑ p ∈ Finset.range (N₀ + 1), N.transform a p y * v ^ p)‖ := norm_sum_le _ _
        _ ≤ ∑ _a ∈ Finset.range (N₀ + 1),
              (srf_C0 N ^ (N₀ + 1) * (N₀.factorial : ℝ) / N.fiberRadius ^ (N₀ + 1)) *
                (2 : ℝ) ^ (N₀ + 1) * r ^ (N₀ + 1) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have haN : a ≤ N₀ := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
            have hha : ‖h ^ a‖ ≤ 1 := by rw [norm_pow, hh_r]; exact pow_le_one₀ hr_pos.le hr1
            have hfs := srf_fiberSeries_sub_sum_le N a (N₀ + 1) hy hv_fib
            have hCpow : srf_C0 N ^ (a + 1) ≤ srf_C0 N ^ (N₀ + 1) :=
              pow_le_pow_right₀ hC1 (Nat.succ_le_succ haN)
            have hfac : (a.factorial : ℝ) ≤ (N₀.factorial : ℝ) := by
              exact_mod_cast Nat.factorial_le haN
            have hvpow : ‖v‖ ^ (N₀ + 1) ≤ (2 : ℝ) ^ (N₀ + 1) * r ^ (N₀ + 1) := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (norm_nonneg v) hv (N₀ + 1)
            have hcoeff_le : srf_C0 N ^ (a + 1) * (a.factorial : ℝ) / N.fiberRadius ^ (N₀ + 1) ≤
                srf_C0 N ^ (N₀ + 1) * (N₀.factorial : ℝ) / N.fiberRadius ^ (N₀ + 1) :=
              div_le_div_of_nonneg_right
                (mul_le_mul hCpow hfac (by positivity) (by positivity)) (by positivity)
            rw [norm_mul]
            calc ‖h ^ a‖ * ‖srf_fiberSeries N a y v -
                    ∑ p ∈ Finset.range (N₀ + 1), N.transform a p y * v ^ p‖
                ≤ 1 * ((srf_C0 N ^ (a + 1) * (a.factorial : ℝ) / N.fiberRadius ^ (N₀ + 1)) *
                    ‖v‖ ^ (N₀ + 1)) := mul_le_mul hha hfs (norm_nonneg _) zero_le_one
              _ ≤ (srf_C0 N ^ (N₀ + 1) * (N₀.factorial : ℝ) / N.fiberRadius ^ (N₀ + 1)) *
                    ((2 : ℝ) ^ (N₀ + 1) * r ^ (N₀ + 1)) := by
                  rw [one_mul]
                  exact mul_le_mul hcoeff_le hvpow (by positivity) (by positivity)
              _ = (srf_C0 N ^ (N₀ + 1) * (N₀.factorial : ℝ) / N.fiberRadius ^ (N₀ + 1)) *
                    (2 : ℝ) ^ (N₀ + 1) * r ^ (N₀ + 1) := by ring
        _ = K_u * r ^ (N₀ + 1) := by simp [K_u, Nat.cast_add, Nat.cast_one, mul_assoc]
    rw [hsplit]
    calc ‖(∑ a ∈ Finset.Ico (N₀ + 1) J', h ^ a * srf_fiberSeries N a y v) +
            ∑ a ∈ Finset.range (N₀ + 1), h ^ a *
              (srf_fiberSeries N a y v -
                ∑ p ∈ Finset.range (N₀ + 1), N.transform a p y * v ^ p)‖
        ≤ ‖∑ a ∈ Finset.Ico (N₀ + 1) J', h ^ a * srf_fiberSeries N a y v‖ +
            ‖∑ a ∈ Finset.range (N₀ + 1), h ^ a *
              (srf_fiberSeries N a y v -
                ∑ p ∈ Finset.range (N₀ + 1), N.transform a p y * v ^ p)‖ := norm_add_le _ _
      _ ≤ K_h * r ^ (N₀ + 1) + K_u * r ^ (N₀ + 1) := add_le_add htail_h htail_u
      _ = K₁ * r ^ (N₀ + 1) := by dsimp [K₁]; ring
  -- Abbreviations for polynomial parts evaluated at ![h, u]
  let P_T := srf_rectPoly N₀ (fun a p => N.transform a p x)
  let P_ds := srf_rectPoly N₀ (fun a p => deriv (fun s => N.transform a p (s, x.2)) x.1)
  let P_du := srf_rectPoly N₀ (fun a p => (p : ℂ) * N.transform a p x)
  -- Piece 1: h * deriv_s
  have hp1 : ‖h * deriv (fun s => srf_truncTransform N J' (s, x.2) h u) x.1 -
      h * MvPolynomial.eval ![h, u] P_ds‖ ≤ (K₁ / N.timeRadius) * r ^ (N₀ + 1) := by
    have hsub : closure (Metric.ball x.1 N.timeRadius) ⊆ Metric.ball x.1 (2 * N.timeRadius) := by
      rw [closure_ball _ ht.ne']
      intro s hs; rw [Metric.mem_closedBall, dist_eq_norm] at hs
      rw [Metric.mem_ball, dist_eq_norm]; linarith
    have han_T : AnalyticOnNhd ℂ (fun s => srf_truncTransform N J' (s, x.2) h u)
        (Metric.ball x.1 (2 * N.timeRadius)) := fun s hs =>
      (srf_truncTransform_analytic N J' ((s, x.2), h, u)
        ⟨srf_box2_time_ball N hx hs, trivial,
          mem_ball_zero_iff.mpr (by rw [hu_r]; linarith)⟩).comp_of_eq
          ((analyticAt_id.prod analyticAt_const).prod
            (analyticAt_const.prod analyticAt_const)) rfl
    have han_P : AnalyticOnNhd ℂ
        (fun s => MvPolynomial.eval ![h, u] (srf_rectPoly N₀ (fun a p => N.transform a p (s, x.2))))
        (Metric.ball x.1 (2 * N.timeRadius)) := by
      intro s hs
      have hs4 := srf_box2_time_ball N hx hs
      have hfun : (fun s' => MvPolynomial.eval ![h, u]
          (srf_rectPoly N₀ (fun a p => N.transform a p (s', x.2)))) =
          fun s' => ∑ a ∈ Finset.range (N₀ + 1), h ^ a *
            ∑ p ∈ Finset.range (N₀ + 1), N.transform a p (s', x.2) * u ^ p := by
        funext s'; exact srf_eval_rectPoly N₀ _ h u
      rw [hfun]
      exact srf_analyticAt_sum _ fun a _ => analyticAt_const.mul
        (srf_analyticAt_sum _ fun p _ =>
          ((N.analytic a p (s, x.2) hs4).comp_of_eq
            (analyticAt_id.prod analyticAt_const) rfl).mul analyticAt_const)
    have hx1_mem : x.1 ∈ Metric.ball x.1 (2 * N.timeRadius) := Metric.mem_ball_self (by linarith)
    have hder_eq : deriv (fun s => srf_truncTransform N J' (s, x.2) h u) x.1 -
        MvPolynomial.eval ![h, u] P_ds =
        deriv (fun s => srf_truncTransform N J' (s, x.2) h u -
          MvPolynomial.eval ![h, u]
            (srf_rectPoly N₀ (fun a p => N.transform a p (s, x.2)))) x.1 := by
      dsimp [P_ds]
      rw [← srf_deriv_s_eval_rectPoly N N₀ hx4 h u]
      exact (((han_T x.1 hx1_mem).differentiableAt.hasDerivAt).sub
        ((han_P x.1 hx1_mem).differentiableAt.hasDerivAt)).deriv.symm
    have hdc : DiffContOnCl ℂ (fun s => srf_truncTransform N J' (s, x.2) h u -
        MvPolynomial.eval ![h, u] (srf_rectPoly N₀ (fun a p => N.transform a p (s, x.2))))
        (Metric.ball x.1 N.timeRadius) :=
      (((han_T.sub han_P).differentiableOn).mono hsub).diffContOnCl
    have hsph : ∀ s ∈ Metric.sphere x.1 N.timeRadius,
        ‖srf_truncTransform N J' (s, x.2) h u -
          MvPolynomial.eval ![h, u] (srf_rectPoly N₀ (fun a p => N.transform a p (s, x.2)))‖ ≤
          K₁ * r ^ (N₀ + 1) := fun s hs =>
      hD_T (s, x.2) (srf_box2_time_ball N hx
        (hsub (by rw [closure_ball _ ht.ne']; exact Metric.sphere_subset_closedBall hs))) u
        (by rw [hu_r]; linarith)
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le ht hdc hsph
    rw [← mul_sub, hder_eq, norm_mul]
    calc ‖h‖ * ‖deriv (fun s => srf_truncTransform N J' (s, x.2) h u -
            MvPolynomial.eval ![h, u]
              (srf_rectPoly N₀ (fun a p => N.transform a p (s, x.2)))) x.1‖
        ≤ 1 * ((K₁ * r ^ (N₀ + 1)) / N.timeRadius) := mul_le_mul hh1 hc (norm_nonneg _) zero_le_one
      _ = (K₁ / N.timeRadius) * r ^ (N₀ + 1) := by ring
  -- Piece 2: (-1 + h * b) * (u * deriv_u)
  have hp2 : ‖(-1 + h * srf_truncSlope N J' x h) *
        (u * deriv (fun v => srf_truncTransform N J' x h v) u) -
      (-1 + h * ∑ k ∈ Finset.range (N₀ + 1), N.slope k x * h ^ k) *
        MvPolynomial.eval ![h, u] P_du‖ ≤
      (2 * K₁ + K_h * M_du) * r ^ (N₀ + 1) := by
    have hsub_u : closure (Metric.ball u r) ⊆ Metric.ball (0 : ℂ) N.fiberRadius := by
      rw [closure_ball _ hr_pos.ne']
      intro v hv; rw [Metric.mem_closedBall, dist_eq_norm] at hv
      rw [mem_ball_zero_iff]
      calc ‖v‖ = ‖(v - u) + u‖ := by ring_nf
        _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
        _ < N.fiberRadius := by rw [hu_r] at *; linarith
    have han_Tu : AnalyticOnNhd ℂ (fun v => srf_truncTransform N J' x h v)
        (Metric.ball 0 N.fiberRadius) := fun v hv =>
      (srf_truncTransform_analytic N J' (x, h, v) ⟨hx4, trivial, hv⟩).comp_of_eq
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl
    have han_Pu : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval ![h, v] P_T)
        (Metric.ball 0 N.fiberRadius) := by
      intro v _
      have hfun : (fun v' => MvPolynomial.eval ![h, v'] P_T) =
          fun v' => ∑ a ∈ Finset.range (N₀ + 1), h ^ a *
            ∑ p ∈ Finset.range (N₀ + 1), N.transform a p x * v' ^ p := by
        funext v'; exact srf_eval_rectPoly N₀ _ h v'
      rw [hfun]
      exact srf_analyticAt_sum _ fun a _ => analyticAt_const.mul
        (srf_analyticAt_sum _ fun p _ => analyticAt_const.mul (analyticAt_id.pow p))
    have hu_memR : u ∈ Metric.ball (0 : ℂ) N.fiberRadius :=
      mem_ball_zero_iff.mpr (by rw [hu_r]; linarith)
    have hudu_eq : u * deriv (fun v => srf_truncTransform N J' x h v) u -
        MvPolynomial.eval ![h, u] P_du =
        u * deriv (fun v => srf_truncTransform N J' x h v - MvPolynomial.eval ![h, v] P_T) u := by
      dsimp [P_du, P_T]
      rw [← srf_u_mul_deriv_eval_rectPoly N₀ (fun a p => N.transform a p x) h u, ← mul_sub]
      congr 1
      exact (((han_Tu u hu_memR).differentiableAt.hasDerivAt).sub
        ((han_Pu u hu_memR).differentiableAt.hasDerivAt)).deriv.symm
    have hdc_u : DiffContOnCl ℂ
        (fun v => srf_truncTransform N J' x h v - MvPolynomial.eval ![h, v] P_T)
        (Metric.ball u r) :=
      (((han_Tu.sub han_Pu).differentiableOn).mono hsub_u).diffContOnCl
    have hsph_u : ∀ v ∈ Metric.sphere u r,
        ‖srf_truncTransform N J' x h v - MvPolynomial.eval ![h, v] P_T‖ ≤
          K₁ * r ^ (N₀ + 1) := by
      intro v hv
      have hvn : ‖v - u‖ = r := by simpa [dist_eq_norm] using hv
      have hv2r : ‖v‖ ≤ 2 * r := by
        calc ‖v‖ = ‖(v - u) + u‖ := by ring_nf
          _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
          _ = 2 * r := by rw [hvn, hu_r]; ring
      exact hD_T x hx4 v hv2r
    have hc_u := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos hdc_u hsph_u
    have hudu_le : ‖u * deriv (fun v => srf_truncTransform N J' x h v) u -
        MvPolynomial.eval ![h, u] P_du‖ ≤ K₁ * r ^ (N₀ + 1) := by
      rw [hudu_eq, norm_mul, hu_r]
      calc r * ‖deriv (fun v => srf_truncTransform N J' x h v -
              MvPolynomial.eval ![h, v] P_T) u‖
          ≤ r * ((K₁ * r ^ (N₀ + 1)) / r) := mul_le_mul_of_nonneg_left hc_u hr_pos.le
        _ = K₁ * r ^ (N₀ + 1) := by field_simp
    have hsl_le : ‖(-1 + h * srf_truncSlope N J' x h) -
        (-1 + h * ∑ k ∈ Finset.range (N₀ + 1), N.slope k x * h ^ k)‖ ≤
        K_h * r ^ (N₀ + 1) := by
      have heq : (-1 + h * srf_truncSlope N J' x h) -
          (-1 + h * ∑ k ∈ Finset.range (N₀ + 1), N.slope k x * h ^ k) =
          h * ∑ k ∈ Finset.Ico (N₀ + 1) J', h ^ k * N.slope k x := by
        unfold srf_truncSlope
        rw [← Finset.sum_range_add_sum_Ico _ hN₀J']
        have hcomm : ∑ k ∈ Finset.range (N₀ + 1), h ^ k * N.slope k x =
            ∑ k ∈ Finset.range (N₀ + 1), N.slope k x * h ^ k :=
          Finset.sum_congr rfl fun k _ => mul_comm _ _
        rw [hcomm]; ring
      rw [heq, norm_mul]
      have hb_tail := srf_sum_Ico_gevrey_le N (a := N₀ + 1) (b := J') (M := J' + 1)
        (Nat.le_succ J') hcond fun k _ => (N.slope_gevrey k x hx4).trans
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ N.constant_positive.le (srf_constant_le_C0 N) _) (by positivity))
      calc ‖h‖ * ‖∑ k ∈ Finset.Ico (N₀ + 1) J', h ^ k * N.slope k x‖
          ≤ 1 * (K_h * ‖h‖ ^ (N₀ + 1)) := mul_le_mul hh1 hb_tail (norm_nonneg _) zero_le_one
        _ = K_h * r ^ (N₀ + 1) := by rw [one_mul, hh_r]
    have hfac1 : ‖-1 + h * srf_truncSlope N J' x h‖ ≤ 2 := by
      have hb_le := srf_truncSlope_norm_le N J' hx4 hr_dum2'
      have hh_inv : ‖h‖ ≤ 1 / (4 * srf_C0 N) := srf_norm_h_le_inv_four_C0 N hr_dum2'
      calc ‖-1 + h * srf_truncSlope N J' x h‖
          ≤ 1 + ‖h‖ * ‖srf_truncSlope N J' x h‖ := by
            simpa [norm_mul] using norm_add_le (-1 : ℂ) (h * srf_truncSlope N J' x h)
        _ ≤ 1 + (1 / (4 * srf_C0 N)) * (2 * srf_C0 N) :=
            add_le_add le_rfl (mul_le_mul hh_inv hb_le (norm_nonneg _) (by positivity))
        _ ≤ 2 := by field_simp; norm_num
    have hPdu_le : ‖MvPolynomial.eval ![h, u] P_du‖ ≤ M_du := by
      dsimp [P_du, M_du]
      rw [srf_eval_rectPoly]
      calc ‖∑ a ∈ Finset.range (N₀ + 1), h ^ a *
              ∑ p ∈ Finset.range (N₀ + 1), ((p : ℂ) * N.transform a p x) * u ^ p‖
          ≤ ∑ a ∈ Finset.range (N₀ + 1), ‖h ^ a‖ *
              ∑ p ∈ Finset.range (N₀ + 1), ‖((p : ℂ) * N.transform a p x) * u ^ p‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
        _ ≤ ∑ a ∈ Finset.range (N₀ + 1), 1 *
              ∑ p ∈ Finset.range (N₀ + 1), (p : ℝ) * ‖N.transform a p x‖ * 1 := by
            refine Finset.sum_le_sum fun a _ => mul_le_mul ?_ ?_ (by positivity) zero_le_one
            · rw [norm_pow, hh_r]; exact pow_le_one₀ hr_pos.le hr1
            · refine Finset.sum_le_sum fun p _ => ?_
              rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, hu_r]
              exact mul_le_mul_of_nonneg_left (pow_le_one₀ hr_pos.le hr1) (by positivity)
        _ = ∑ a ∈ Finset.range (N₀ + 1), ∑ p ∈ Finset.range (N₀ + 1),
              (p : ℝ) * ‖N.transform a p x‖ := by simp
    have hprod_split : (-1 + h * srf_truncSlope N J' x h) *
          (u * deriv (fun v => srf_truncTransform N J' x h v) u) -
        (-1 + h * ∑ k ∈ Finset.range (N₀ + 1), N.slope k x * h ^ k) *
          MvPolynomial.eval ![h, u] P_du =
        (-1 + h * srf_truncSlope N J' x h) *
          (u * deriv (fun v => srf_truncTransform N J' x h v) u -
            MvPolynomial.eval ![h, u] P_du) +
        ((-1 + h * srf_truncSlope N J' x h) -
          (-1 + h * ∑ k ∈ Finset.range (N₀ + 1), N.slope k x * h ^ k)) *
          MvPolynomial.eval ![h, u] P_du := by ring
    rw [hprod_split]
    calc ‖(-1 + h * srf_truncSlope N J' x h) *
            (u * deriv (fun v => srf_truncTransform N J' x h v) u -
              MvPolynomial.eval ![h, u] P_du) +
          ((-1 + h * srf_truncSlope N J' x h) -
            (-1 + h * ∑ k ∈ Finset.range (N₀ + 1), N.slope k x * h ^ k)) *
            MvPolynomial.eval ![h, u] P_du‖
        ≤ ‖-1 + h * srf_truncSlope N J' x h‖ *
            ‖u * deriv (fun v => srf_truncTransform N J' x h v) u -
              MvPolynomial.eval ![h, u] P_du‖ +
          ‖(-1 + h * srf_truncSlope N J' x h) -
            (-1 + h * ∑ k ∈ Finset.range (N₀ + 1), N.slope k x * h ^ k)‖ *
            ‖MvPolynomial.eval ![h, u] P_du‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ 2 * (K₁ * r ^ (N₀ + 1)) + (K_h * r ^ (N₀ + 1)) * M_du :=
          add_le_add (mul_le_mul hfac1 hudu_le (norm_nonneg _) (by positivity))
            (mul_le_mul hsl_le hPdu_le (norm_nonneg _) (by dsimp [K_h]; positivity))
      _ = (2 * K₁ + K_h * M_du) * r ^ (N₀ + 1) := by ring
  -- Piece 3: T_{J'} - eval P_T
  have hp3 : ‖srf_truncTransform N J' x h u - MvPolynomial.eval ![h, u] P_T‖ ≤
      K₁ * r ^ (N₀ + 1) := hD_T x hx4 u (by rw [hu_r]; linarith)
  -- Piece 4: Field composition vs Taylor polynomial
  have hp4 : ‖h * stableFieldAt S x (srf_truncTransform N J' x h u) -
      h * ∑ k ∈ Finset.range (N₀ + 1),
        (iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)) *
          (MvPolynomial.eval ![h, u] P_T) ^ k‖ ≤
      (C_4a + C_4b) * r ^ (N₀ + 1) := by
    set T_val := srf_truncTransform N J' x h u
    set R_val := MvPolynomial.eval ![h, u] P_T
    have hT_r : ‖T_val‖ ≤ C_T * r := by
      have hp_norm := srf_truncPerturb_norm_le N J' hx4 hr_dum2' (by rw [hu_r]; linarith)
      dsimp [T_val]
      unfold srf_truncTransform
      calc ‖u + srf_truncPerturb N J' x h u‖
          ≤ ‖u‖ + ‖srf_truncPerturb N J' x h u‖ := norm_add_le _ _
        _ ≤ r + 2 * srf_C0 N ^ 2 * ((J' : ℝ) + 1) * r := by
            rw [hu_r, hh_r] at *; linarith
        _ = C_T * r := by dsimp [C_T]; ring
    have hT_lt4 : ‖T_val‖ < S.stateRadius / 4 := by
      have h1 : C_T * r ≤ C_T * (S.stateRadius / (8 * C_T)) :=
        mul_le_mul_of_nonneg_left (hr_le.trans hr₀_st) hCT_pos.le
      have h2 : C_T * (S.stateRadius / (8 * C_T)) = S.stateRadius / 8 := by field_simp
      linarith
    have hf_diff : DifferentiableOn ℂ (stableFieldAt S x)
        (Metric.ball 0 (S.stateRadius / 2)) := fun z hz => by
      have hz' : ‖z‖ < S.stateRadius := by have := mem_ball_zero_iff.mp hz; linarith
      exact ((srf_analyticOnNhd_stableField S (x, z)
        ⟨srf_box4_subset_fieldRoom N hx4, hz'⟩).comp_of_eq
          (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.differentiableWithinAt
    have hf_bd : ∀ z ∈ Metric.ball (0 : ℂ) (S.stateRadius / 2),
        ‖stableFieldAt S x z‖ ≤ S.field.bound := fun z hz =>
      srf_stableFieldAt_norm_le (srf_box4_subset_fieldRoom N hx4)
        (by have := mem_ball_zero_iff.mp hz; linarith)
    have htay := srf_taylor_remainder_zero_le (r := S.stateRadius / 2)
      (by linarith) S.field.bound_positive.le hf_diff hf_bd N₀
      (show ‖T_val‖ < (S.stateRadius / 2) / 2 by linarith)
    have h4a : ‖stableFieldAt S x T_val - ∑ k ∈ Finset.range (N₀ + 1),
        (iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)) * T_val ^ k‖ ≤
        C_4a * r ^ (N₀ + 1) := by
      have hdiv : (S.stateRadius / 2) / 2 = S.stateRadius / 4 := by ring
      rw [hdiv] at htay
      calc ‖stableFieldAt S x T_val - ∑ k ∈ Finset.range (N₀ + 1),
              (iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)) * T_val ^ k‖
          ≤ (((N₀ : ℝ) + 2) * S.field.bound / (S.stateRadius / 4) ^ (N₀ + 1)) *
              ‖T_val‖ ^ (N₀ + 1) := htay
        _ ≤ (((N₀ : ℝ) + 2) * S.field.bound / (S.stateRadius / 4) ^ (N₀ + 1)) *
              (C_T * r) ^ (N₀ + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hT_r _)
              (by have := S.field.bound_positive; positivity)
        _ = C_4a * r ^ (N₀ + 1) := by dsimp [C_4a]; rw [mul_pow]; ring
    have hT_fib : ‖T_val‖ ≤ N.fiberRadius := by
      have hp_8 := srf_truncPerturb_le_eighth N J' hx4 hr_dum2' (by rw [hu_r]; linarith)
      dsimp [T_val]; unfold srf_truncTransform
      calc ‖u + srf_truncPerturb N J' x h u‖
          ≤ ‖u‖ + ‖srf_truncPerturb N J' x h u‖ := norm_add_le _ _
        _ ≤ N.fiberRadius := by rw [hu_r]; linarith
    have hB1 : 1 ≤ B_pow := by dsimp [B_pow]; linarith
    have hTB : ‖T_val‖ ≤ B_pow := by dsimp [B_pow]; linarith
    have hRB : ‖R_val‖ ≤ B_pow := by
      have h1 : ‖R_val‖ ≤ ‖T_val‖ + ‖T_val - R_val‖ := by
        calc ‖R_val‖ = ‖T_val - (T_val - R_val)‖ := by ring_nf
          _ ≤ ‖T_val‖ + ‖T_val - R_val‖ := norm_sub_le _ _
      have h2 : K₁ * r ^ (N₀ + 1) ≤ K₁ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hr_pos.le hr1) hK₁_0
      dsimp [B_pow]; linarith [hp3]
    have h4b : ‖∑ k ∈ Finset.range (N₀ + 1),
        (iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)) * T_val ^ k -
        ∑ k ∈ Finset.range (N₀ + 1),
          (iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)) * R_val ^ k‖ ≤
        C_4b * r ^ (N₀ + 1) := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ k ∈ Finset.range (N₀ + 1),
              ((iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)) * T_val ^ k -
                (iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)) * R_val ^ k)‖
          ≤ ∑ k ∈ Finset.range (N₀ + 1),
              ‖(iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)) *
                (T_val ^ k - R_val ^ k)‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [← mul_sub]
        _ ≤ ∑ k ∈ Finset.range (N₀ + 1),
              ‖iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)‖ *
                ((N₀ : ℝ) * B_pow ^ N₀ * K₁) * r ^ (N₀ + 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkN : k ≤ N₀ := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
            have hk_cast : (k : ℝ) ≤ N₀ := by exact_mod_cast hkN
            have hBpow : B_pow ^ k ≤ B_pow ^ N₀ := pow_le_pow_right₀ hB1 hkN
            have hpow_diff := srf_pow_sub_pow_le hB1 hTB hRB k
            rw [norm_mul, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc ‖T_val ^ k - R_val ^ k‖
                ≤ (k : ℝ) * B_pow ^ k * (K₁ * r ^ (N₀ + 1)) :=
                  hpow_diff.trans
                    (mul_le_mul_of_nonneg_left hp3 (by positivity))
              _ ≤ (N₀ : ℝ) * B_pow ^ N₀ * (K₁ * r ^ (N₀ + 1)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul hk_cast hBpow (by positivity) (by positivity))
                    (by positivity)
              _ = ((N₀ : ℝ) * B_pow ^ N₀ * K₁) * r ^ (N₀ + 1) := by ring
        _ = C_4b * r ^ (N₀ + 1) := (Finset.sum_mul _ _ _).symm
    rw [← mul_sub, norm_mul]
    have hfg : ‖stableFieldAt S x T_val - ∑ k ∈ Finset.range (N₀ + 1),
        (iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)) * R_val ^ k‖ ≤
        (C_4a + C_4b) * r ^ (N₀ + 1) := by
      calc ‖stableFieldAt S x T_val - ∑ k ∈ Finset.range (N₀ + 1),
              (iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)) * R_val ^ k‖
          ≤ ‖stableFieldAt S x T_val - ∑ k ∈ Finset.range (N₀ + 1),
              (iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)) * T_val ^ k‖ +
            ‖∑ k ∈ Finset.range (N₀ + 1),
              (iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)) * T_val ^ k -
              ∑ k ∈ Finset.range (N₀ + 1),
                (iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)) * R_val ^ k‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ C_4a * r ^ (N₀ + 1) + C_4b * r ^ (N₀ + 1) := add_le_add h4a h4b
        _ = (C_4a + C_4b) * r ^ (N₀ + 1) := by ring
    calc ‖h‖ * ‖stableFieldAt S x T_val - ∑ k ∈ Finset.range (N₀ + 1),
            (iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)) * R_val ^ k‖
        ≤ 1 * ((C_4a + C_4b) * r ^ (N₀ + 1)) := mul_le_mul hh1 hfg (norm_nonneg _) zero_le_one
      _ = (C_4a + C_4b) * r ^ (N₀ + 1) := one_mul _
  -- Combine all 4 pieces
  have heval_Q : MvPolynomial.eval ![h, u] (srf_polyResidual N N₀ x) =
      h * MvPolynomial.eval ![h, u] P_ds +
      (-1 + h * ∑ k ∈ Finset.range (N₀ + 1), N.slope k x * h ^ k) *
        MvPolynomial.eval ![h, u] P_du +
      MvPolynomial.eval ![h, u] P_T -
      h * ∑ k ∈ Finset.range (N₀ + 1),
        (iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)) *
          (MvPolynomial.eval ![h, u] P_T) ^ k := by
    unfold srf_polyResidual
    dsimp only [P_T, P_ds, P_du]
    simp [MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hres_diff : srf_stableResidual N J' x u h -
      MvPolynomial.eval ![h, u] (srf_polyResidual N N₀ x) =
      (h * deriv (fun s => srf_truncTransform N J' (s, x.2) h u) x.1 -
        h * MvPolynomial.eval ![h, u] P_ds) +
      ((-1 + h * srf_truncSlope N J' x h) *
          (u * deriv (fun v => srf_truncTransform N J' x h v) u) -
        (-1 + h * ∑ k ∈ Finset.range (N₀ + 1), N.slope k x * h ^ k) *
          MvPolynomial.eval ![h, u] P_du) +
      (srf_truncTransform N J' x h u - MvPolynomial.eval ![h, u] P_T) -
      (h * stableFieldAt S x (srf_truncTransform N J' x h u) -
        h * ∑ k ∈ Finset.range (N₀ + 1),
          (iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)) *
            (MvPolynomial.eval ![h, u] P_T) ^ k) := by
    rw [heval_Q]; unfold srf_stableResidual; ring
  rw [hres_diff]
  calc ‖(h * deriv (fun s => srf_truncTransform N J' (s, x.2) h u) x.1 -
            h * MvPolynomial.eval ![h, u] P_ds) +
          ((-1 + h * srf_truncSlope N J' x h) *
              (u * deriv (fun v => srf_truncTransform N J' x h v) u) -
            (-1 + h * ∑ k ∈ Finset.range (N₀ + 1), N.slope k x * h ^ k) *
              MvPolynomial.eval ![h, u] P_du) +
          (srf_truncTransform N J' x h u - MvPolynomial.eval ![h, u] P_T) -
          (h * stableFieldAt S x (srf_truncTransform N J' x h u) -
            h * ∑ k ∈ Finset.range (N₀ + 1),
              (iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)) *
                (MvPolynomial.eval ![h, u] P_T) ^ k)‖
      ≤ ‖h * deriv (fun s => srf_truncTransform N J' (s, x.2) h u) x.1 -
            h * MvPolynomial.eval ![h, u] P_ds‖ +
          ‖(-1 + h * srf_truncSlope N J' x h) *
              (u * deriv (fun v => srf_truncTransform N J' x h v) u) -
            (-1 + h * ∑ k ∈ Finset.range (N₀ + 1), N.slope k x * h ^ k) *
              MvPolynomial.eval ![h, u] P_du‖ +
          ‖srf_truncTransform N J' x h u - MvPolynomial.eval ![h, u] P_T‖ +
          ‖h * stableFieldAt S x (srf_truncTransform N J' x h u) -
            h * ∑ k ∈ Finset.range (N₀ + 1),
              (iteratedDeriv k (stableFieldAt S x) 0 / (k.factorial : ℂ)) *
                (MvPolynomial.eval ![h, u] P_T) ^ k‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (K₁ / N.timeRadius) * r ^ (N₀ + 1) + (2 * K₁ + K_h * M_du) * r ^ (N₀ + 1) +
          K₁ * r ^ (N₀ + 1) + (C_4a + C_4b) * r ^ (N₀ + 1) :=
        add_le_add (add_le_add (add_le_add hp1 hp2) hp3) hp4
    _ = C_rem * r ^ (N₀ + 1) := by dsimp [C_rem]; ring

private theorem srf_stableResidual_iteratedDeriv_zero {S : StableSpec}
    (N : StableFormalNormalization S) {J j : ℕ} (hj : j < J)
    {x : StableSlowPoint S} (hx : x ∈ srf_box2 N)
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) (N.fiberRadius / 2)) :
    iteratedDeriv j (fun h => srf_stableResidual N J x u h) 0 = 0 := by
  have hR := N.fiber_positive
  have hd := srf_dummy_pos N
  have hx4 : x ∈ srf_box4 N := srf_box2_subset_box4 N hx
  have hJ1 : 1 ≤ J := by omega
  let c_j : ℂ → ℂ := fun v => iteratedDeriv j (fun h => srf_stableResidual N J x v h) 0
  have hWopen : IsOpen (srf_resBall N J) := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hc_an_set := srf_analyticOnNhd_iteratedDeriv_snd hWopen
    (srf_stableResidual_analytic N J hx) j
  have hset_eq : {v : ℂ | (v, (0 : ℂ)) ∈ srf_resBall N J} =
      Metric.ball (0 : ℂ) (N.fiberRadius / 2) := by
    ext v
    simp only [srf_resBall, Set.mem_ofPred, Set.mem_prod, Metric.mem_ball_self
      (show (0 : ℝ) < 2 * srf_dummy N / ((J : ℝ) + 1) by positivity), and_true]
  rw [hset_eq] at hc_an_set
  have hc_zero_jet : ∀ m : ℕ, iteratedDeriv m c_j 0 = 0 := by
    intro m
    let N₀ : ℕ := j + m
    let J' : ℕ := max J (N₀ + 1)
    have hJJ' : J ≤ J' := le_max_left _ _
    have hN₀J' : N₀ + 1 ≤ J' := le_max_right _ _
    obtain ⟨C_Q, hCQ0, hCQ⟩ := srf_polyResidual_eval_le N N₀ hx4
    obtain ⟨C_rem, r₀, hCrem0, hr₀_pos, hr₀_1, hr₀_fib4, hr₀_dum, hrem⟩ :=
      srf_stableResidual_sub_poly_le N N₀ J' hN₀J' hx
    let C_tot : ℝ := C_rem + C_Q
    have hCtot0 : 0 ≤ C_tot := add_nonneg hCrem0 hCQ0
    have hnorm0 : ‖iteratedDeriv m c_j 0‖ = 0 := by
      refine srf_eq_zero_of_le_mul_pos (norm_nonneg _)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg m.factorial) (Nat.cast_nonneg j.factorial))
          hCtot0) hr₀_pos fun ρ hρ hρ_le => ?_
      have hρ1 : ρ ≤ 1 := hρ_le.trans hr₀_1
      have hsub_u : closure (Metric.ball (0 : ℂ) ρ) ⊆
          Metric.ball (0 : ℂ) (N.fiberRadius / 2) := by
        rw [closure_ball _ hρ.ne']
        intro v hv; rw [Metric.mem_closedBall, dist_zero_right] at hv
        exact mem_ball_zero_iff.mpr (by linarith)
      have hdc_c : DiffContOnCl ℂ c_j (Metric.ball (0 : ℂ) ρ) :=
        (hc_an_set.differentiableOn.mono hsub_u).diffContOnCl
      have hsph_c : ∀ v ∈ Metric.sphere (0 : ℂ) ρ,
          ‖c_j v‖ ≤ ((j.factorial : ℝ) * C_tot) * ρ ^ (m + 1) := by
        intro v hv
        have hvr : ‖v‖ = ρ := by simpa using hv
        have hv_mem : v ∈ Metric.ball (0 : ℂ) (N.fiberRadius / 2) :=
          mem_ball_zero_iff.mpr (by rw [hvr]; linarith)
        have hcongr := srf_stableResidual_iteratedDeriv_congr N hJ1 hJJ' hj hx hv_mem
        have hsub_h : closure (Metric.ball (0 : ℂ) ρ) ⊆
            Metric.ball (0 : ℂ) (2 * srf_dummy N / ((J' : ℝ) + 1)) := by
          rw [closure_ball _ hρ.ne']
          intro h hh; rw [Metric.mem_closedBall, dist_zero_right] at hh
          exact mem_ball_zero_iff.mpr (by linarith)
        have han_h : DifferentiableOn ℂ (fun h => srf_stableResidual N J' x v h)
            (Metric.ball (0 : ℂ) (2 * srf_dummy N / ((J' : ℝ) + 1))) := fun h hh =>
          ((srf_stableResidual_analytic N J' hx (v, h) ⟨hv_mem, hh⟩).comp_of_eq
            (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.differentiableWithinAt
        have hdc_h : DiffContOnCl ℂ (fun h => srf_stableResidual N J' x v h)
            (Metric.ball (0 : ℂ) ρ) := (han_h.mono hsub_h).diffContOnCl
        have hsph_h : ∀ h ∈ Metric.sphere (0 : ℂ) ρ,
            ‖srf_stableResidual N J' x v h‖ ≤ C_tot * ρ ^ (N₀ + 1) := by
          intro h hh
          have hhr : ‖h‖ = ρ := by simpa using hh
          have h1 := hrem ρ hρ hρ_le v h hvr hhr
          have h2 := hCQ ρ hρ.le hρ1 h v hhr.le hvr.le
          calc ‖srf_stableResidual N J' x v h‖
              ≤ ‖srf_stableResidual N J' x v h -
                  MvPolynomial.eval ![h, v] (srf_polyResidual N N₀ x)‖ +
                ‖MvPolynomial.eval ![h, v] (srf_polyResidual N N₀ x)‖ :=
                norm_le_norm_sub_add _ _
            _ ≤ C_rem * ρ ^ (N₀ + 1) + C_Q * ρ ^ (N₀ + 1) := add_le_add h1 h2
            _ = C_tot * ρ ^ (N₀ + 1) := by dsimp [C_tot]; ring
        have hc_h := srf_norm_iteratedDeriv_le_of_sphere_bound j hρ hdc_h hsph_h
        dsimp [c_j]
        rw [hcongr]
        refine hc_h.trans_eq ?_
        have hpow_eq : ρ ^ (N₀ + 1) = ρ ^ j * ρ ^ (m + 1) := by
          dsimp [N₀]; rw [show j + m + 1 = j + (m + 1) by omega, pow_add]
        have hρj : ρ ^ j ≠ 0 := pow_ne_zero j hρ.ne'
        rw [hpow_eq]; field_simp
      have hc_m := srf_norm_iteratedDeriv_le_of_sphere_bound m hρ hdc_c hsph_c
      refine hc_m.trans_eq ?_
      have hρm : ρ ^ m ≠ 0 := pow_ne_zero m hρ.ne'
      rw [pow_succ]; field_simp
    exact norm_eq_zero.mp hnorm0
  -- Deduce c_j = 0 on ball 0 (fiberRadius / 2) by analytic continuation
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (N.fiberRadius / 2) :=
    Metric.mem_ball_self (by linarith)
  obtain ⟨r_ps, -, hr_ps_pos, hsum_ps⟩ := (hc_an_set 0 h0_mem).hasFPowerSeriesAt
  have hev : c_j =ᶠ[𝓝 0] 0 := by
    filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hr_ps_pos] with v hv
    have hs := hsum_ps hv
    rw [zero_add] at hs
    have hs0 : HasSum (fun m : ℕ =>
        (FormalMultilinearSeries.ofScalars ℂ (fun m => iteratedDeriv m c_j 0 / m.factorial)) m
          (fun _ => v)) 0 := by
      convert hasSum_zero (α := ℂ) (β := ℕ) using 1
      ext m
      rw [FormalMultilinearSeries.ofScalars_apply_eq, hc_zero_jet m, zero_div, zero_smul]
    exact hs.unique hs0
  exact hc_an_set.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) (N.fiberRadius / 2)).isPreconnected h0_mem hev hu

private theorem srf_stableResidual_schwarz_le {S : StableSpec}
    (N : StableFormalNormalization S) {J : ℕ} (hJ1 : 1 ≤ J)
    {x : StableSlowPoint S} (hx : x ∈ srf_box2 N)
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) (N.fiberRadius / 2))
    {h : ℂ} (hh : ((J : ℝ) + 1) * ‖h‖ ≤ srf_dummy N) :
    ‖srf_stableResidual N J x u h‖ ≤
      (N.fiberRadius / N.timeRadius + 3 * N.fiberRadius + S.field.bound) * (1 / 2 : ℝ) ^ J := by
  have hd := srf_dummy_pos N
  let R_h : ℝ := 2 * srf_dummy N / ((J : ℝ) + 1)
  have hRh : 0 < R_h := by dsimp [R_h]; positivity
  let M_res : ℝ := N.fiberRadius / N.timeRadius + 3 * N.fiberRadius + S.field.bound
  have hM0 : 0 ≤ M_res := by
    dsimp [M_res]
    have := N.fiber_positive; have := N.time_positive; have := S.field.bound_positive
    positivity
  have hdiff : DifferentiableOn ℂ (fun h' => srf_stableResidual N J x u h')
      (Metric.ball 0 R_h) := fun h' hh' =>
    ((srf_stableResidual_analytic N J hx (u, h') ⟨hu, hh'⟩).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.differentiableWithinAt
  have hbd : ∀ h' ∈ Metric.ball (0 : ℂ) R_h,
      ‖srf_stableResidual N J x u h'‖ ≤ M_res := fun h' hh' =>
    srf_stableResidual_uniform_le N J hx (p := (u, h')) ⟨hu, hh'⟩
  have hvan : ∀ i ≤ J - 1,
      iteratedDeriv i (fun h' => srf_stableResidual N J x u h') 0 = 0 := fun i hi =>
    srf_stableResidual_iteratedDeriv_zero N (by omega) hx hu
  have hh_half : ‖h‖ ≤ R_h / 2 := by
    dsimp [R_h]
    have hpos : (0 : ℝ) < (J : ℝ) + 1 := by positivity
    rw [show 2 * srf_dummy N / ((J : ℝ) + 1) / 2 = srf_dummy N / ((J : ℝ) + 1) by ring,
      le_div_iff₀ hpos]
    linarith
  have hh_lt : ‖h‖ < R_h := by linarith
  have hsch := srf_norm_le_of_iteratedDeriv_eq_zero hdiff hbd hvan hh_lt
  rw [Nat.sub_add_cancel hJ1] at hsch
  have hrat : ‖h‖ / R_h ≤ 1 / 2 := by rw [div_le_iff₀ hRh]; linarith
  exact hsch.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (norm_nonneg h) hRh.le) hrat J) hM0)

/-! ### Approximate damped trajectory and comparison -/

private def srf_clamp (t : ℝ) : ℝ :=
  Set.projIcc 0 1 zero_le_one t

private lemma srf_clamp_mem (t : ℝ) : srf_clamp t ∈ Icc (0 : ℝ) 1 :=
  (Set.projIcc 0 1 zero_le_one t).property

private lemma srf_clamp_eq_self {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : srf_clamp t = t := by
  simp only [srf_clamp, Set.projIcc_of_mem zero_le_one ht]

private lemma srf_clamp_continuous : Continuous srf_clamp :=
  continuous_subtype_val.comp continuous_projIcc

private lemma srf_integral_hasDerivAt {F : ℝ → ℂ} (hF : Continuous F) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => ∫ σ in (0 : ℝ)..τ, F σ) (F t) t :=
  intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 t)
    ((hF.continuousOn).stronglyMeasurableAtFilter isOpen_univ t (Set.mem_univ t))
    hF.continuousAt

private theorem srf_damped_comparison {q : ℂ} {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hq : L + 1 ≤ q.re) {Ω : Set ℂ} {G : ℝ → ℂ → ℂ} {y z R : ℝ → ℂ}
    (h0 : y 0 = z 0)
    (hy_cont : ContinuousOn y (Icc 0 1))
    (hGy_cont : ContinuousOn (fun σ => G σ (y σ)) (Icc 0 1))
    (hy_eq : ∀ s ∈ Icc (0 : ℝ) 1, y s = y 0 + ∫ σ in (0 : ℝ)..s, (-q * y σ + G σ (y σ)))
    (hz_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt z (-q * z s + G s (z s) + R s) s)
    (hy_mem : ∀ s ∈ Icc (0 : ℝ) 1, y s ∈ Ω)
    (hz_mem : ∀ s ∈ Icc (0 : ℝ) 1, z s ∈ Ω)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Ω, ∀ v' ∈ Ω, ‖G s v - G s v'‖ ≤ L * ‖v - v'‖)
    (hR_le : ∀ s ∈ Icc (0 : ℝ) 1, ‖R s‖ ≤ ε) :
    ‖y 1 - z 1‖ ≤ ε := by
  have hq_pos : 0 < q.re := by linarith
  have hz_cont : ContinuousOn z (Icc 0 1) :=
    fun s hs => (hz_deriv s hs).continuousAt.continuousWithinAt
  let F_y : ℝ → ℂ := fun τ => -q * y (srf_clamp τ) + G (srf_clamp τ) (y (srf_clamp τ))
  have hFy_cont : Continuous F_y :=
    (continuous_const.mul (hy_cont.comp_continuous srf_clamp_continuous srf_clamp_mem)).add
      (hGy_cont.comp_continuous srf_clamp_continuous srf_clamp_mem)
  let y_ext : ℝ → ℂ := fun τ => y 0 + ∫ σ in (0 : ℝ)..τ, F_y σ
  have hy_ext_eq : ∀ s ∈ Icc (0 : ℝ) 1, y_ext s = y s := by
    intro s hs
    dsimp [y_ext]
    rw [hy_eq s hs]
    congr 1
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [Set.uIcc_of_le hs.1] at hσ
    have hσI : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans hs.2⟩
    dsimp [F_y]
    rw [srf_clamp_eq_self hσI]
  have hy_ext_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt y_ext (-q * y s + G s (y s)) s := by
    intro s hs
    have hd := (srf_integral_hasDerivAt hFy_cont s).const_add (y 0)
    dsimp [F_y] at hd
    rwa [srf_clamp_eq_self hs] at hd
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) (hy_cont.sub hz_cont).norm
  let M : ℝ := ‖y s₀ - z s₀‖
  have hM0 : 0 ≤ M := norm_nonneg _
  have hLMε : 0 ≤ L * M + ε := add_nonneg (mul_nonneg hL hM0) hε
  let W : ℝ → ℂ := fun τ => Complex.exp (q * (τ : ℂ)) * (y_ext τ - z τ)
  let W' : ℝ → ℂ := fun σ => Complex.exp (q * (σ : ℂ)) * (G σ (y σ) - G σ (z σ) - R σ)
  have hW0 : W 0 = 0 := by
    dsimp [W]
    rw [hy_ext_eq 0 ⟨le_rfl, zero_le_one⟩, h0, sub_self, mul_zero]
  have hyz_s0 : y s₀ - z s₀ = Complex.exp (-q * (s₀ : ℂ)) * W s₀ := by
    dsimp [W]
    rw [hy_ext_eq s₀ hs₀, ← mul_assoc, ← Complex.exp_add]
    have hzero : -q * (s₀ : ℂ) + q * (s₀ : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero, one_mul]
  have hW_der : ∀ σ ∈ Icc (0 : ℝ) 1, HasDerivAt W (W' σ) σ := by
    intro σ hσ
    have hlin : HasDerivAt (fun τ : ℝ => q * (τ : ℂ)) q σ := by
      simpa [mul_one] using ((hasDerivAt_id' (σ : ℂ)).const_mul q).comp_ofReal
    have hexp : HasDerivAt (fun τ : ℝ => Complex.exp (q * (τ : ℂ)))
        (Complex.exp (q * (σ : ℂ)) * q) σ := hlin.cexp
    have hdiff := (hy_ext_deriv σ hσ).sub (hz_deriv σ hσ)
    convert hexp.mul hdiff using 1
    dsimp [W']
    rw [hy_ext_eq σ hσ]
    ring
  have hW_cont : ContinuousOn W (Icc 0 1) :=
    fun σ hσ => (hW_der σ hσ).continuousAt.continuousWithinAt
  have hW_right : ∀ σ ∈ Ico (0 : ℝ) 1, HasDerivWithinAt W (W' σ) (Ici σ) σ :=
    fun σ hσ => (hW_der σ ⟨hσ.1, hσ.2.le⟩).hasDerivWithinAt
  let B_maj : ℝ → ℝ := fun σ => (Real.exp (q.re * σ) / q.re) * (L * M + ε)
  let B_maj' : ℝ → ℝ := fun σ => Real.exp (q.re * σ) * (L * M + ε)
  have hW0_le : ‖W 0‖ ≤ B_maj 0 := by
    rw [hW0, norm_zero]
    dsimp [B_maj]
    exact mul_nonneg (div_nonneg (Real.exp_pos _).le hq_pos.le) hLMε
  have hB_der : ∀ σ : ℝ, HasDerivAt B_maj (B_maj' σ) σ := fun σ => by
    have hlin : HasDerivAt (fun τ : ℝ => q.re * τ) q.re σ := by
      simpa [mul_one] using (hasDerivAt_id σ).const_mul q.re
    have hdiv := hlin.exp.div_const q.re
    rw [mul_div_cancel_right₀ _ hq_pos.ne'] at hdiv
    exact hdiv.mul_const (L * M + ε)
  have hW'_bound : ∀ σ ∈ Ico (0 : ℝ) 1, ‖W' σ‖ ≤ B_maj' σ := by
    intro σ hσ
    have hσI : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.le⟩
    have hexp_norm : ‖Complex.exp (q * (σ : ℂ))‖ = Real.exp (q.re * σ) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re]
    have hG_norm : ‖G σ (y σ) - G σ (z σ) - R σ‖ ≤ L * M + ε := by
      calc ‖G σ (y σ) - G σ (z σ) - R σ‖
          ≤ ‖G σ (y σ) - G σ (z σ)‖ + ‖R σ‖ := norm_sub_le _ _
        _ ≤ L * ‖y σ - z σ‖ + ε :=
            add_le_add (hlip σ hσI (y σ) (hy_mem σ hσI) (z σ) (hz_mem σ hσI)) (hR_le σ hσI)
        _ ≤ L * M + ε := add_le_add (mul_le_mul_of_nonneg_left (hmax hσI) hL) le_rfl
    dsimp [W', B_maj']
    rw [norm_mul, hexp_norm]
    exact mul_le_mul_of_nonneg_left hG_norm (Real.exp_pos _).le
  have hWs0_le : ‖W s₀‖ ≤ B_maj s₀ :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary hW_cont hW_right hW0_le hB_der hW'_bound hs₀
  have hM_int : M ≤ (1 / q.re) * (L * M + ε) := by
    have hre_s0 : (-q * (s₀ : ℂ)).re = -q.re * s₀ := by simp [Complex.mul_re]
    have hM_eq : M = Real.exp (-q.re * s₀) * ‖W s₀‖ := by
      change ‖y s₀ - z s₀‖ = _
      rw [hyz_s0, norm_mul, Complex.norm_exp, hre_s0]
    have hexp_cancel : Real.exp (-q.re * s₀) * (Real.exp (q.re * s₀) / q.re) = 1 / q.re := by
      rw [← mul_div_assoc, ← Real.exp_add]
      have h0' : -q.re * s₀ + q.re * s₀ = 0 := by ring
      rw [h0', Real.exp_zero]
    calc M = Real.exp (-q.re * s₀) * ‖W s₀‖ := hM_eq
      _ ≤ Real.exp (-q.re * s₀) * B_maj s₀ :=
          mul_le_mul_of_nonneg_left hWs0_le (Real.exp_pos _).le
      _ = (Real.exp (-q.re * s₀) * (Real.exp (q.re * s₀) / q.re)) * (L * M + ε) := by
          dsimp [B_maj]; ring
      _ = (1 / q.re) * (L * M + ε) := by rw [hexp_cancel]
  have hM_qre : M * q.re ≤ L * M + ε :=
    (le_div_iff₀ hq_pos).mp (hM_int.trans_eq (one_div_mul_eq_div _ _))
  have hM_le : M ≤ ε := by
    have h1 : M * (L + 1) ≤ M * q.re := mul_le_mul_of_nonneg_left hq hM0
    nlinarith
  exact (hmax ⟨zero_le_one, le_rfl⟩).trans hM_le

private def srf_slopeClamped {S : StableSpec} (N : StableFormalNormalization S)
    (J : ℕ) (h : ℂ) (η : ComplexSpace S.ordinaryDimension) (σ : ℝ) : ℂ :=
  srf_truncSlope N J ((srf_clamp σ : ℂ), η) h

private lemma srf_slopeClamped_continuous {S : StableSpec} (N : StableFormalNormalization S)
    (J : ℕ) (h : ℂ) {η : ComplexSpace S.ordinaryDimension} (hη : η ∈ srf_paramBall N) :
    Continuous (srf_slopeClamped N J h η) := by
  unfold srf_slopeClamped srf_truncSlope
  refine continuous_finsetSum _ fun j _ => continuous_const.mul ?_
  have hmap : Continuous (fun σ : ℝ => ((srf_clamp σ : ℂ), η)) :=
    (Complex.continuous_ofReal.comp srf_clamp_continuous).prodMk continuous_const
  exact (N.slope_analytic j).continuousOn.comp_continuous hmap fun σ =>
    srf_mem_box4_of_paramBall N (srf_clamp_mem σ) hη

private def srf_uApp {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) (J : ℕ) (q : ℂ) (w : StableBoundedPoint S) (s : ℝ) : ℂ :=
  Complex.exp (-q * (s : ℂ) + ∫ σ in (0 : ℝ)..s, srf_slopeClamped N J q⁻¹ w.2 σ) *
    srf_inputInverse B J (q⁻¹, w)

private def srf_vApp {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) (J : ℕ) (q : ℂ) (w : StableBoundedPoint S) (s : ℝ) : ℂ :=
  srf_truncTransform N J ((s : ℂ), w.2) q⁻¹ (srf_uApp B J q w s)

private lemma srf_vApp_zero {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) {J : ℕ} {q : ℂ}
    (hh_lt : ‖q⁻¹‖ < srf_dummy N / ((J : ℝ) + 1)) {w : StableBoundedPoint S}
    (hw2 : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) :
    srf_vApp B J q w 0 = w.1 := by
  have hu0 : srf_uApp B J q w 0 = srf_inputInverse B J (q⁻¹, w) := by
    simp [srf_uApp]
  unfold srf_vApp
  rw [hu0, Complex.ofReal_zero]
  exact srf_inputInverse_eq B J ⟨mem_ball_zero_iff.mpr hh_lt, hw2⟩

private lemma srf_vApp_one {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) (J : ℕ) (q : ℂ) {w : StableBoundedPoint S}
    (hw2 : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) :
    srf_vApp B J q w 1 =
      srf_value B J (Complex.exp (-q), q * Complex.exp (-q), q⁻¹) w := by
  have hint_eq : (∫ σ in (0 : ℝ)..1, srf_slopeClamped N J q⁻¹ w.2 σ) =
      srf_slopeIntegral N J q⁻¹ w.2 := by
    rw [srf_slopeIntegral_eq_integral N J q⁻¹ (srf_param_mem_ball B hw2)]
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [Set.uIcc_of_le zero_le_one] at hσ
    dsimp [srf_slopeClamped]
    rw [srf_clamp_eq_self hσ]
  have hu1 : srf_uApp B J q w 1 =
      srf_outArg B J (Complex.exp (-q), q * Complex.exp (-q), q⁻¹) w := by
    unfold srf_uApp srf_outArg
    rw [hint_eq, Complex.ofReal_one, mul_one, Complex.exp_add]
  unfold srf_vApp srf_value
  rw [hu1, Complex.ofReal_one]

private lemma srf_uApp_norm_le {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) {J : ℕ} {q : ℂ} (hq_re : 2 * srf_C0 N ≤ q.re)
    (hh_lt : ‖q⁻¹‖ < srf_dummy N / ((J : ℝ) + 1)) {w : StableBoundedPoint S}
    (hw2 : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖srf_uApp B J q w s‖ ≤ N.fiberRadius / 4 := by
  have hd := srf_dummy_pos N
  have hC := srf_C0_pos N
  have hp_in : (q⁻¹, w) ∈ srf_inputDomain B J := ⟨mem_ball_zero_iff.mpr hh_lt, hw2⟩
  have hh2 : ((J : ℝ) + 1) * ‖q⁻¹‖ ≤ 2 * srf_dummy N := by
    have := srf_inputDomain_norm_le hp_in
    linarith
  have hη := srf_param_mem_ball B hw2
  have hb_le : ∀ σ ∈ Set.uIoc (0 : ℝ) s,
      ‖srf_slopeClamped N J q⁻¹ w.2 σ‖ ≤ 2 * srf_C0 N := fun σ _ =>
    srf_truncSlope_norm_le N J (srf_mem_box4_of_paramBall N (srf_clamp_mem σ) hη) hh2
  have hint_le : ‖∫ σ in (0 : ℝ)..s, srf_slopeClamped N J q⁻¹ w.2 σ‖ ≤
      2 * srf_C0 N * s := by
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const hb_le
    rwa [sub_zero, abs_of_nonneg hs.1] at hn
  have hexp_le : ‖Complex.exp (-q * (s : ℂ) +
      ∫ σ in (0 : ℝ)..s, srf_slopeClamped N J q⁻¹ w.2 σ)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have hre1 : (-q * (s : ℂ)).re = -q.re * s := by simp [Complex.mul_re]
    have hre2 := Complex.re_le_norm (∫ σ in (0 : ℝ)..s, srf_slopeClamped N J q⁻¹ w.2 σ)
    rw [Complex.add_re, hre1]
    nlinarith [hs.1]
  unfold srf_uApp
  rw [norm_mul]
  calc ‖Complex.exp (-q * (s : ℂ) + ∫ σ in (0 : ℝ)..s, srf_slopeClamped N J q⁻¹ w.2 σ)‖ *
        ‖srf_inputInverse B J (q⁻¹, w)‖
      ≤ 1 * (N.fiberRadius / 4) :=
        mul_le_mul hexp_le (srf_inputInverse_norm_le B J hp_in) (norm_nonneg _) zero_le_one
    _ = N.fiberRadius / 4 := one_mul _

private lemma srf_vApp_norm_lt {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) {J : ℕ} {q : ℂ} (hq_re : 2 * srf_C0 N ≤ q.re)
    (hh_lt : ‖q⁻¹‖ < srf_dummy N / ((J : ℝ) + 1)) {w : StableBoundedPoint S}
    (hw2 : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖srf_vApp B J q w s‖ < S.stateRadius / 2 := by
  have hR := N.fiber_positive
  have hu := srf_uApp_norm_le B hq_re hh_lt hw2 hs
  have hx4 := srf_real_time_mem_box4 B hs hw2
  have hh1 := srf_inputDomain_norm_le (p := (q⁻¹, w)) ⟨mem_ball_zero_iff.mpr hh_lt, hw2⟩
  have hpert := srf_truncPerturb_le_sixteenth N J hx4 hh1 (by linarith)
  unfold srf_vApp srf_truncTransform
  calc ‖srf_uApp B J q w s + srf_truncPerturb N J ((s : ℂ), w.2) q⁻¹ (srf_uApp B J q w s)‖
      ≤ ‖srf_uApp B J q w s‖ +
          ‖srf_truncPerturb N J ((s : ℂ), w.2) q⁻¹ (srf_uApp B J q w s)‖ := norm_add_le _ _
    _ < S.stateRadius / 2 := by linarith [N.fiber_inside]

private lemma srf_hasDerivAt_comp_two {Ψ : ℂ × ℂ → ℂ} {u : ℝ → ℂ} {u' : ℂ} {s : ℝ}
    (hΨ : AnalyticAt ℂ Ψ ((s : ℂ), u s)) (hu : HasDerivAt u u' s) :
    HasDerivAt (fun τ : ℝ => Ψ ((τ : ℂ), u τ))
      (deriv (fun z : ℂ => Ψ (z, u s)) (s : ℂ) +
        u' * deriv (fun v : ℂ => Ψ ((s : ℂ), v)) (u s)) s := by
  set d₁ : ℂ := deriv (fun z : ℂ => Ψ (z, u s)) (s : ℂ)
  set d₂ : ℂ := deriv (fun v : ℂ => Ψ ((s : ℂ), v)) (u s)
  let L : ℂ × ℂ →L[ℂ] ℂ := fderiv ℂ Ψ ((s : ℂ), u s)
  have hΨ_fd : HasFDerivAt Ψ L ((s : ℂ), u s) := hΨ.differentiableAt.hasFDerivAt
  have hd₁ : L (1, 0) = d₁ :=
    (hΨ_fd.comp_hasDerivAt_of_eq (s : ℂ)
      ((hasDerivAt_id' (s : ℂ)).prodMk (hasDerivAt_const (s : ℂ) (u s))) rfl).deriv.symm
  have hd₂ : L (0, 1) = d₂ :=
    (hΨ_fd.comp_hasDerivAt_of_eq (u s)
      ((hasDerivAt_const (u s) (s : ℂ)).prodMk (hasDerivAt_id' (u s))) rfl).deriv.symm
  have hL_eval : ∀ z w : ℂ, L (z, w) = z * d₁ + w * d₂ := fun z w => by
    have hv : ((z, w) : ℂ × ℂ) = z • ((1 : ℂ), (0 : ℂ)) + w • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    rw [hv, map_add, map_smul, map_smul, hd₁, hd₂, smul_eq_mul, smul_eq_mul]
  have hΨ_o := hasFDerivAt_iff_isLittleO_nhds_zero.mp hΨ_fd
  have hu_o := hasDerivAt_iff_isLittleO_nhds_zero.mp hu
  let p : ℝ → ℂ × ℂ := fun t => ((t : ℂ), u (s + t) - u s)
  have hp_tendsto : Filter.Tendsto p (𝓝 0) (𝓝 0) := by
    have hg : ContinuousAt u (s + 0) := by rw [add_zero]; exact hu.continuousAt
    have hshift : ContinuousAt (fun t : ℝ => u (s + t)) 0 :=
      hg.comp (continuous_const.add continuous_id).continuousAt
    have hp_cont : ContinuousAt p 0 :=
      Complex.continuous_ofReal.continuousAt.prodMk (hshift.sub continuousAt_const)
    have hp0 : p 0 = 0 := by dsimp [p]; ext <;> simp
    simpa [hp0] using hp_cont.tendsto
  refine hasDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.IsLittleO.of_bound fun c hc => ?_)
  let K : ℝ := 1 + ‖u'‖ + ‖d₂‖
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let ε : ℝ := min 1 (c / (2 * K))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_1 : ε ≤ 1 := min_le_left _ _
  have hε_c : 2 * K * ε ≤ c := by
    have hle : ε ≤ c / (2 * K) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 2 * K by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  filter_upwards [hp_tendsto.eventually (hΨ_o.def hε_pos), hu_o.def hε_pos] with t htΨ htu
  have hpt_add : ((s : ℂ), u s) + p t = (((s + t : ℝ) : ℂ), u (s + t)) := by
    dsimp [p]; ext <;> simp
  have hLp : L (p t) = (t : ℂ) * d₁ + (u (s + t) - u s) * d₂ := hL_eval _ _
  have hsplit : Ψ (((s + t : ℝ) : ℂ), u (s + t)) - Ψ ((s : ℂ), u s) - t • (d₁ + u' * d₂) =
      (Ψ (((s : ℂ), u s) + p t) - Ψ ((s : ℂ), u s) - L (p t)) +
        (u (s + t) - u s - t • u') * d₂ := by
    rw [← hpt_add, hLp, Complex.real_smul, Complex.real_smul]
    ring
  have hK_1 : 1 ≤ K := by change 1 ≤ 1 + ‖u'‖ + ‖d₂‖; linarith [norm_nonneg u', norm_nonneg d₂]
  have hK_u : 1 + ‖u'‖ ≤ K := by change 1 + ‖u'‖ ≤ 1 + ‖u'‖ + ‖d₂‖; linarith [norm_nonneg d₂]
  have hK_d : ‖d₂‖ ≤ K := by change ‖d₂‖ ≤ 1 + ‖u'‖ + ‖d₂‖; linarith [norm_nonneg u']
  have hu_diff_le : ‖u (s + t) - u s‖ ≤ K * ‖t‖ := by
    have heq : u (s + t) - u s = (u (s + t) - u s - t • u') + t • u' := by abel
    have hsm : ‖t • u'‖ = ‖t‖ * ‖u'‖ := by
      rw [Complex.real_smul, norm_mul, Complex.norm_real]
    calc ‖u (s + t) - u s‖
        = ‖(u (s + t) - u s - t • u') + t • u'‖ := congrArg norm heq
      _ ≤ ‖u (s + t) - u s - t • u'‖ + ‖t • u'‖ := norm_add_le _ _
      _ ≤ ε * ‖t‖ + ‖t‖ * ‖u'‖ := add_le_add htu hsm.le
      _ ≤ 1 * ‖t‖ + ‖t‖ * ‖u'‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hε_1 (norm_nonneg t)) le_rfl
      _ = (1 + ‖u'‖) * ‖t‖ := by ring
      _ ≤ K * ‖t‖ := mul_le_mul_of_nonneg_right hK_u (norm_nonneg t)
  have hp_norm_le : ‖p t‖ ≤ K * ‖t‖ := by
    rw [Prod.norm_def]
    dsimp only [p]
    rw [Complex.norm_real]
    refine max_le ?_ hu_diff_le
    calc ‖t‖ = 1 * ‖t‖ := (one_mul _).symm
      _ ≤ K * ‖t‖ := mul_le_mul_of_nonneg_right hK_1 (norm_nonneg t)
  calc ‖Ψ (((s + t : ℝ) : ℂ), u (s + t)) - Ψ ((s : ℂ), u s) - t • (d₁ + u' * d₂)‖
      ≤ ‖Ψ (((s : ℂ), u s) + p t) - Ψ ((s : ℂ), u s) - L (p t)‖ +
          ‖(u (s + t) - u s - t • u') * d₂‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ ε * ‖p t‖ + (ε * ‖t‖) * ‖d₂‖ := by
        rw [norm_mul]
        exact add_le_add htΨ (mul_le_mul_of_nonneg_right htu (norm_nonneg d₂))
    _ ≤ ε * (K * ‖t‖) + (ε * ‖t‖) * K :=
        add_le_add (mul_le_mul_of_nonneg_left hp_norm_le hε_pos.le)
          (mul_le_mul_of_nonneg_left hK_d (mul_nonneg hε_pos.le (norm_nonneg t)))
    _ = (2 * K * ε) * ‖t‖ := by ring
    _ ≤ c * ‖t‖ := mul_le_mul_of_nonneg_right hε_c (norm_nonneg t)

private lemma srf_residual_algebra {q : ℂ} (hq : q ≠ 0) (ds b u_s du v_s g : ℂ) :
    ds + ((-q + b) * u_s) * du =
      -q * v_s + g + q * (q⁻¹ * ds + (-1 + q⁻¹ * b) * (u_s * du) + v_s - q⁻¹ * g) := by
  linear_combination -(ds + b * u_s * du - g) * mul_inv_cancel₀ hq

private theorem srf_vApp_hasDerivAt {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) {J : ℕ} {q : ℂ} (hq_ne : q ≠ 0)
    (hq_re : 2 * srf_C0 N ≤ q.re) (hh_lt : ‖q⁻¹‖ < srf_dummy N / ((J : ℝ) + 1))
    {w : StableBoundedPoint S}
    (hw2 : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) :
    ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (srf_vApp B J q w)
        (-q * srf_vApp B J q w s + stableFieldAt S ((s : ℂ), w.2) (srf_vApp B J q w s) +
          q * srf_stableResidual N J ((s : ℂ), w.2) (srf_uApp B J q w s) q⁻¹) s := by
  intro s hs
  have hR := N.fiber_positive
  have hb_cont := srf_slopeClamped_continuous N J q⁻¹ (srf_param_mem_ball B hw2)
  have hlin : HasDerivAt (fun τ : ℝ => -q * (τ : ℂ)) (-q) s := by
    simpa [mul_one] using ((hasDerivAt_id' (s : ℂ)).const_mul (-q)).comp_ofReal
  have hint : HasDerivAt (fun τ : ℝ => ∫ σ in (0 : ℝ)..τ, srf_slopeClamped N J q⁻¹ w.2 σ)
      (srf_truncSlope N J ((s : ℂ), w.2) q⁻¹) s := by
    have hd := srf_integral_hasDerivAt hb_cont s
    dsimp only [srf_slopeClamped] at hd
    rwa [srf_clamp_eq_self hs] at hd
  have hsum : HasDerivAt
      (fun τ : ℝ => -q * (τ : ℂ) + ∫ σ in (0 : ℝ)..τ, srf_slopeClamped N J q⁻¹ w.2 σ)
      (-q + srf_truncSlope N J ((s : ℂ), w.2) q⁻¹) s :=
    hlin.add hint
  have hexp : HasDerivAt (srf_uApp B J q w)
      ((Complex.exp (-q * (s : ℂ) + ∫ σ in (0 : ℝ)..s, srf_slopeClamped N J q⁻¹ w.2 σ) *
        (-q + srf_truncSlope N J ((s : ℂ), w.2) q⁻¹)) * srf_inputInverse B J (q⁻¹, w)) s :=
    hsum.cexp.mul_const (srf_inputInverse B J (q⁻¹, w))
  have heq_u :
      (Complex.exp (-q * (s : ℂ) + ∫ σ in (0 : ℝ)..s, srf_slopeClamped N J q⁻¹ w.2 σ) *
        (-q + srf_truncSlope N J ((s : ℂ), w.2) q⁻¹)) * srf_inputInverse B J (q⁻¹, w) =
      (-q + srf_truncSlope N J ((s : ℂ), w.2) q⁻¹) * srf_uApp B J q w s :=
    (mul_assoc _ _ _).trans (mul_left_comm _ _ _)
  have hu_der : HasDerivAt (srf_uApp B J q w)
      ((-q + srf_truncSlope N J ((s : ℂ), w.2) q⁻¹) * srf_uApp B J q w s) s := by
    rw [← heq_u]
    exact hexp
  let Ψ : ℂ × ℂ → ℂ := fun p => srf_truncTransform N J (p.1, w.2) q⁻¹ p.2
  have hx4 : ((s : ℂ), w.2) ∈ srf_box4 N := srf_real_time_mem_box4 B hs hw2
  have hu_mem : srf_uApp B J q w s ∈ Metric.ball (0 : ℂ) N.fiberRadius := by
    have := srf_uApp_norm_le B hq_re hh_lt hw2 hs
    exact mem_ball_zero_iff.mpr (by linarith)
  have hΨ_an : AnalyticAt ℂ Ψ ((s : ℂ), srf_uApp B J q w s) := by
    have hmap : AnalyticAt ℂ (fun p : ℂ × ℂ => ((p.1, w.2), q⁻¹, p.2))
        ((s : ℂ), srf_uApp B J q w s) :=
      (analyticAt_fst.prod analyticAt_const).prod (analyticAt_const.prod analyticAt_snd)
    exact (srf_truncTransform_analytic N J (((s : ℂ), w.2), q⁻¹, srf_uApp B J q w s)
      ⟨hx4, trivial, hu_mem⟩).comp_of_eq hmap rfl
  have hder_raw : HasDerivAt (srf_vApp B J q w)
      (deriv (fun z : ℂ => srf_truncTransform N J (z, w.2) q⁻¹ (srf_uApp B J q w s)) (s : ℂ) +
        ((-q + srf_truncSlope N J ((s : ℂ), w.2) q⁻¹) * srf_uApp B J q w s) *
          deriv (fun v : ℂ => srf_truncTransform N J ((s : ℂ), w.2) q⁻¹ v)
            (srf_uApp B J q w s)) s :=
    srf_hasDerivAt_comp_two (Ψ := Ψ) (u := srf_uApp B J q w) hΨ_an hu_der
  have hformula := srf_residual_algebra hq_ne
    (deriv (fun z : ℂ => srf_truncTransform N J (z, w.2) q⁻¹ (srf_uApp B J q w s)) (s : ℂ))
    (srf_truncSlope N J ((s : ℂ), w.2) q⁻¹)
    (srf_uApp B J q w s)
    (deriv (fun v : ℂ => srf_truncTransform N J ((s : ℂ), w.2) q⁻¹ v) (srf_uApp B J q w s))
    (srf_vApp B J q w s)
    (stableFieldAt S ((s : ℂ), w.2) (srf_vApp B J q w s))
  rwa [hformula] at hder_raw

private theorem srf_comparison {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} (Φ : StableComplexPassage B) (K : ℕ) :
    ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ threshold slope decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q ∈ clockSector threshold slope,
        ∀ w ∈ stableBoundedBox S B.inputRadius B.parameterRadius,
        ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖Φ.output q w - srf_value B J (Complex.exp (-q), q * Complex.exp (-q), q⁻¹) w‖ ≤
            constant * ((1 + ‖q‖) ^ constant * ‖Complex.exp (-q)‖ ^ (K + 1) +
              Real.exp (-(decay * ‖q‖))) := by
  have hd := srf_dummy_pos N
  have hr := srf_radius_pos N
  refine ⟨srf_dummy N / 2, by positivity, fun proportion hprop_pos hprop_le => ?_⟩
  let ε₀ : ℝ := min (srf_radius N) (srf_dummy N / 4)
  have hε₀ : 0 < ε₀ := lt_min hr (by positivity)
  obtain ⟨T₁, hT₁5, hT₁⟩ := srf_clockSector_small hε₀
  let L_f : ℝ := 4 * S.field.bound / S.stateRadius
  have hLf0 : 0 ≤ L_f := by
    dsimp [L_f]
    have := S.field.bound_positive; have := S.stateRadius_positive
    positivity
  let M_res : ℝ := N.fiberRadius / N.timeRadius + 3 * N.fiberRadius + S.field.bound
  have hMres0 : 0 ≤ M_res := by
    dsimp [M_res]
    have := N.fiber_positive; have := N.time_positive; have := S.field.bound_positive
    positivity
  let a : ℝ := Real.log 2 * proportion / 4
  have ha : 0 < a := by
    dsimp [a]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  let threshold : ℝ := max (max T₁ Φ.sectorThreshold) (max (2 * srf_C0 N) (L_f + 1))
  let slope : ℝ := max 3 Φ.sectorSlope
  let constant : ℝ := max 1 (M_res * (1 + 1 / a))
  have hconst_pos : 0 < constant := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨threshold, slope, a, constant, ha, hconst_pos, fun q hq w hw J hJ_lo hJ_hi => ?_⟩
  have hT₁_le : T₁ ≤ threshold := (le_max_left _ _).trans (le_max_left _ _)
  have hΦT_le : Φ.sectorThreshold ≤ threshold := (le_max_right _ _).trans (le_max_left _ _)
  have h2C_le : 2 * srf_C0 N ≤ threshold := (le_max_left _ _).trans (le_max_right _ _)
  have hLf1_le : L_f + 1 ≤ threshold := (le_max_right _ _).trans (le_max_right _ _)
  have hq_re_5 : 5 < q.re := lt_of_le_of_lt (hT₁5.trans hT₁_le) hq.1
  have hq_norm_1 : 1 ≤ ‖q‖ := by linarith [Complex.re_le_norm q]
  have hq_norm_pos : 0 < ‖q‖ := by linarith
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq_norm_pos
  have hlog_nn : 0 ≤ Real.log ‖q‖ := Real.log_nonneg hq_norm_1
  have hq_sec3 : q ∈ clockSector T₁ 3 :=
    ⟨lt_of_le_of_lt hT₁_le hq.1,
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn) hq.2⟩
  have hq_secΦ : q ∈ clockSector Φ.sectorThreshold Φ.sectorSlope :=
    ⟨lt_of_le_of_lt hΦT_le hq.1,
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_nn) hq.2⟩
  obtain ⟨_, _, hq_inv_ε₀⟩ := hT₁ q hq_sec3
  -- Deduce 1 ≤ J and dummy disk membership for q⁻¹
  have hJ1 : 1 ≤ J := by
    by_contra hlt
    have hJ0 : J = 0 := by omega
    subst hJ0
    have : 0 < proportion * ‖q‖ := mul_pos hprop_pos hq_norm_pos
    simp at hJ_lo
    linarith
  have hq_dum : 4 / srf_dummy N < ‖q‖ := by
    have hle : ε₀ ≤ srf_dummy N / 4 := min_le_right _ _
    have hdiv : 4 / srf_dummy N ≤ 1 / ε₀ := by
      rw [show (4 : ℝ) / srf_dummy N = 1 / (srf_dummy N / 4) by ring]
      exact one_div_le_one_div_of_le hε₀ hle
    exact hdiv.trans_lt hq_inv_ε₀
  have hJ1_prod : ((J : ℝ) + 1) * ‖q⁻¹‖ < srf_dummy N := by
    have h1_lt : 1 < (srf_dummy N / 4) * ‖q‖ := by
      have := (div_lt_iff₀ hd).mp hq_dum
      linarith
    have hJ_le' : (J : ℝ) ≤ (srf_dummy N / 2) * ‖q‖ :=
      hJ_hi.trans (mul_le_mul_of_nonneg_right hprop_le hq_norm_pos.le)
    have hsum_lt : (J : ℝ) + 1 < srf_dummy N * ‖q‖ := by linarith
    rw [norm_inv, ← div_eq_mul_inv, div_lt_iff₀ hq_norm_pos]
    exact hsum_lt
  have hh_lt : ‖q⁻¹‖ < srf_dummy N / ((J : ℝ) + 1) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hw2 : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) :=
    ⟨by linarith [norm_nonneg w.1, hw.1],
      by linarith [norm_nonneg (w.2 - complexify S.parameterCenter), hw.2]⟩
  have hq_re_2C : 2 * srf_C0 N ≤ q.re := (h2C_le.trans hq.1.le)
  have hq_re_Lf : L_f + 1 ≤ q.re := (hLf1_le.trans hq.1.le)
  -- Set up actual and approximate damped solutions
  let y : ℝ → ℂ := Φ.solution (q, w)
  let z : ℝ → ℂ := srf_vApp B J q w
  let G : ℝ → ℂ → ℂ := fun σ v => stableFieldAt S ((σ : ℂ), w.2) v
  let R : ℝ → ℂ := fun σ => q * srf_stableResidual N J ((σ : ℂ), w.2) (srf_uApp B J q w σ) q⁻¹
  have hp_Φ : (q, w) ∈ clockSector Φ.sectorThreshold Φ.sectorSlope ×ˢ
      stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) := ⟨hq_secΦ, hw2⟩
  have hy0 : y 0 = w.1 := by
    have h := Φ.solution_equation (q, w) hp_Φ 0 ⟨le_rfl, zero_le_one⟩
    simpa [y] using h
  have hy_eq : ∀ s ∈ Icc (0 : ℝ) 1, y s = y 0 + ∫ σ in (0 : ℝ)..s, (-q * y σ + G σ (y σ)) := by
    intro s hs
    rw [hy0]
    exact Φ.solution_equation (q, w) hp_Φ s hs
  have hy_cont : ContinuousOn y (Icc 0 1) :=
    Φ.solution_continuous.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs => ⟨hp_Φ, hs⟩
  have hy_mem : ∀ s ∈ Icc (0 : ℝ) 1, y s ∈ Metric.ball (0 : ℂ) (S.stateRadius / 2) :=
    fun s hs => mem_ball_zero_iff.mpr (Φ.solution_states (q, w) hp_Φ s hs)
  have hz_mem : ∀ s ∈ Icc (0 : ℝ) 1, z s ∈ Metric.ball (0 : ℂ) (S.stateRadius / 2) :=
    fun s hs => mem_ball_zero_iff.mpr (srf_vApp_norm_lt B hq_re_2C hh_lt hw2 hs)
  have hz_deriv := srf_vApp_hasDerivAt B hq_ne hq_re_2C hh_lt hw2
  have hGy_cont : ContinuousOn (fun σ : ℝ => G σ (y σ)) (Icc 0 1) :=
    (srf_analyticOnNhd_stableField S).continuousOn.comp
      (((Complex.continuous_ofReal.prodMk continuous_const).continuousOn).prodMk hy_cont)
      fun σ hσ => ⟨srf_box4_subset_fieldRoom N (srf_real_time_mem_box4 B hσ hw2),
        lt_trans (Φ.solution_states (q, w) hp_Φ σ hσ) (by linarith [S.stateRadius_positive])⟩
  have hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Metric.ball (0 : ℂ) (S.stateRadius / 2),
      ∀ v' ∈ Metric.ball (0 : ℂ) (S.stateRadius / 2), ‖G s v - G s v'‖ ≤ L_f * ‖v - v'‖ :=
    fun s hs _ hv _ hv' =>
      srf_stableFieldAt_lipschitz (srf_box4_subset_fieldRoom N (srf_real_time_mem_box4 B hs hw2))
        hv hv'
  let ε : ℝ := ‖q‖ * M_res * (1 / 2 : ℝ) ^ J
  have hε0 : 0 ≤ ε := by dsimp [ε]; positivity
  have hR_le : ∀ s ∈ Icc (0 : ℝ) 1, ‖R s‖ ≤ ε := by
    intro s hs
    have hu_ball : srf_uApp B J q w s ∈ Metric.ball (0 : ℂ) (N.fiberRadius / 2) := by
      have := srf_uApp_norm_le B hq_re_2C hh_lt hw2 hs
      exact mem_ball_zero_iff.mpr (by linarith [N.fiber_positive])
    have hsch := srf_stableResidual_schwarz_le N hJ1 (srf_real_time_mem_box2 B hs hw2)
      hu_ball hJ1_prod.le
    dsimp [R, ε]
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsch (norm_nonneg q)
  have hcomp := srf_damped_comparison hLf0 hε0 hq_re_Lf
    (hy0.trans (srf_vApp_zero B hh_lt hw2).symm)
    hy_cont hGy_cont hy_eq hz_deriv hy_mem hz_mem hlip hR_le
  rw [Φ.output_eq q w, ← srf_vApp_one B J q hw2]
  have hhalf := srf_one_half_pow_le_exp (x := ‖q‖) hJ_lo
  have hdecay := srf_mul_exp_neg_two_le ha (norm_nonneg q)
  have hconst_M : M_res * (1 + 1 / a) ≤ constant := le_max_right _ _
  have hexp_term : ε ≤ constant * Real.exp (-(a * ‖q‖)) := by
    calc ε = M_res * (‖q‖ * (1 / 2 : ℝ) ^ J) := by dsimp [ε]; ring
      _ ≤ M_res * ((1 + ‖q‖) * (1 / 2 : ℝ) ^ J) := by gcongr; linarith
      _ ≤ M_res * ((1 + ‖q‖) * Real.exp (-(2 * a * ‖q‖))) := by gcongr
      _ ≤ M_res * ((1 + 1 / a) * Real.exp (-(a * ‖q‖))) := by gcongr
      _ = (M_res * (1 + 1 / a)) * Real.exp (-(a * ‖q‖)) := by ring
      _ ≤ constant * Real.exp (-(a * ‖q‖)) := by gcongr
  have hnonneg_charge : 0 ≤ (1 + ‖q‖) ^ constant * ‖Complex.exp (-q)‖ ^ (K + 1) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
  calc ‖y 1 - z 1‖ ≤ ε := hcomp
    _ ≤ constant * Real.exp (-(a * ‖q‖)) := hexp_term
    _ ≤ constant * ((1 + ‖q‖) ^ constant * ‖Complex.exp (-q)‖ ^ (K + 1) +
          Real.exp (-(a * ‖q‖))) := by
        nlinarith [hconst_pos]

/-- The reduced endpoint family of a stable passage exists: the approximate endpoint of the optimally truncated slow
graph/fiber normalization, holomorphic in the endpoint damping and the inverse clock, describes the passage up to an
exponentially small error. Source: `07-regular.tex:205–219,305–332,383–429`. -/
theorem exists_stableReducedFamily {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} (Φ : StableComplexPassage B) : Nonempty (StableReducedFamily Φ) := by
  exact ⟨{
    radius := fun _ => srf_radius N
    radius_positive := fun _ => srf_radius_pos N
    dummy := fun _ => srf_dummy N
    dummy_positive := fun _ => srf_dummy_pos N
    bound := fun _ => N.fiberRadius
    value := fun _ J x w => srf_value B J x w
    analytic := fun _ J => srf_value_analytic B J
    bounded := fun _ J _ _ hx hw => srf_value_bounded B J hx hw
    order_consistent := fun _ _ _ hJ _ hw => srf_value_order_consistent B hJ hw
    charge_consistent := fun _ _ _ _ _ _ => ⟨0, 1, zero_lt_one, fun _ _ _ _ => by simp⟩
    middle_free := fun _ _ _ _ _ => rfl
    comparison := srf_comparison Φ
  }⟩

end Hilbert16.OneRateLayers
