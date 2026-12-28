import Hilbert16.AdditivePrimitives.PolydiscCauchy
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
/-!
# Holomorphic fixed points of contractions
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

open Filter Metric
open scoped Topology
open Hilbert16.AdditivePrimitives.PolydiscCauchy

/-! ## Uniform limits of holomorphic functions

The Weierstrass theorem: a uniform limit of holomorphic functions on an open set is
holomorphic.  The proof uses the iterated Cauchy integral over a polydisc: on a small
polydisc the values of the holomorphic functions are Cauchy transforms of their boundary
values, the Cauchy transform is continuous in the boundary values, and it is analytic in the
interior point.  The case of `ℂⁿ` is then transferred to an arbitrary finite-dimensional
complex normed space through a continuous linear equivalence. -/

private theorem analyticOnNhd_of_tendstoUniformlyOn_fin {n : ℕ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) {f : ℕ → (Fin n → ℂ) → ℂ} {g : (Fin n → ℂ) → ℂ}
    (hf : ∀ k, AnalyticOnNhd ℂ (f k) U) (hfg : TendstoUniformlyOn f g atTop U) :
    AnalyticOnNhd ℂ g U := by
  intro x hx
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  have hmap : MapsTo (fun y : Fin n → ℂ => x + y) (closedBall 0 (r/2)) U := by
    intro y hy
    apply hrU
    have hy' : ‖y‖ < r := lt_of_le_of_lt (by simpa [dist_eq_norm] using mem_closedBall.mp hy)
      (half_lt_self hr)
    rw [mem_ball, dist_eq_norm]
    simpa using hy'
  let F : ℕ → (Fin n → ℂ) → ℂ := fun k y => f k (x + y)
  let G : (Fin n → ℂ) → ℂ := fun y => g (x + y)
  have hFG : TendstoUniformlyOn F G atTop (closedBall 0 (r/2)) :=
    (hfg.comp (fun y : Fin n → ℂ => x + y)).mono hmap
  have hFana : ∀ k, AnalyticOnNhd ℂ (F k) (closedBall 0 (r/2)) := by
    intro k
    exact (hf k).comp (analyticOnNhd_const.add analyticOnNhd_id) hmap
  have hGcont : ContinuousOn G (closedBall 0 (r/2)) :=
    hFG.continuousOn (Eventually.of_forall fun k => (hFana k).continuousOn).frequently
  have hEq : ∀ y ∈ ball 0 (r/2), G y =
      cauchyTransform (half_pos hr).le (torusBoundary (half_pos hr).le G hGcont) y := by
    intro y hy
    have h1 : Tendsto (fun k => F k y) atTop (𝓝 (G y)) :=
      hFG.tendsto_at (ball_subset_closedBall hy)
    have hBc : Tendsto (fun k => torusBoundary (half_pos hr).le (F k)
          (hFana k).differentiableOn.continuousOn) atTop
        (𝓝 (torusBoundary (half_pos hr).le G hGcont)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((Metric.tendstoUniformlyOn_iff.mp hFG) (ε/2) (half_pos hε))
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_eq_norm]
      have hle : ‖torusBoundary (half_pos hr).le (F k)
            (hFana k).differentiableOn.continuousOn -
          torusBoundary (half_pos hr).le G hGcont‖ ≤ ε/2 := by
        rw [ContinuousMap.norm_le _ (half_pos hε).le]
        intro ζ
        have hζ := hN k hk (torusVal n (r/2) ζ)
          (torusVal_mem_closedBall (half_pos hr).le ζ)
        simpa [torusBoundary, ContinuousMap.sub_apply, dist_eq_norm, norm_sub_rev] using le_of_lt hζ
      linarith
    have h2 : Tendsto
        (fun k => cauchyTransform (half_pos hr).le
          (torusBoundary (half_pos hr).le (F k)
            (hFana k).differentiableOn.continuousOn) y) atTop
        (𝓝 (cauchyTransform (half_pos hr).le (torusBoundary (half_pos hr).le G hGcont) y)) := by
      have hR : Tendsto (fun k => torusBoundary (half_pos hr).le (F k)
            (hFana k).differentiableOn.continuousOn *
            (∏ j, torusResolvent (R := r/2) j y)) atTop
          (𝓝 (torusBoundary (half_pos hr).le G hGcont *
            (∏ j, torusResolvent (R := r/2) j y))) :=
        hBc.mul tendsto_const_nhds
      exact ((iteratedCauchyFunctional (r/2) (half_pos hr).le n).cont.tendsto _).comp hR
    have h3 : Tendsto (fun k => F k y) atTop
        (𝓝 (cauchyTransform (half_pos hr).le (torusBoundary (half_pos hr).le G hGcont) y)) :=
      h2.congr' (Eventually.of_forall fun k =>
        cauchyTransform_eq (half_pos hr) (hFana k).differentiableOn hy)
    exact tendsto_nhds_unique (f := fun k => F k y) (l := atTop) h1 h3
  have hGan : AnalyticAt ℂ G 0 := by
    refine (analyticAt_cauchyTransform (half_pos hr) (torusBoundary (half_pos hr).le G hGcont)
      (mem_ball_self (x := (0 : Fin n → ℂ)) (half_pos hr))).congr ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : Fin n → ℂ)) (half_pos hr))]
      with y hy
    exact (hEq y hy).symm
  change AnalyticAt ℂ (fun y => g (x + y)) 0 at hGan
  have hGan' : AnalyticAt ℂ (fun y => g (x + y)) (x - x) := by
    simpa only [sub_self] using hGan
  have hcomp := hGan'.comp (f := fun y => y - x) (analyticAt_id.sub analyticAt_const)
  simpa only [Function.comp_def, add_sub_cancel] using hcomp

private theorem analyticOnNhd_of_tendstoUniformlyOn_fd
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {U : Set P} (hU : IsOpen U) {f : ℕ → P → ℂ} {g : P → ℂ}
    (hf : ∀ k, AnalyticOnNhd ℂ (f k) U) (hfg : TendstoUniformlyOn f g atTop U) :
    AnalyticOnNhd ℂ g U := by
  classical
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (𝕜 := ℂ) (E := P) (F := Fin (Module.finrank ℂ P) → ℂ) (by simp)
  have hU' : IsOpen (e '' U) := e.isOpenMap U hU
  let f' : ℕ → (Fin (Module.finrank ℂ P) → ℂ) → ℂ := fun k p => f k (e.symm p)
  let g' : (Fin (Module.finrank ℂ P) → ℂ) → ℂ := fun p => g (e.symm p)
  have hf' : ∀ k, AnalyticOnNhd ℂ (f' k) (e '' U) := by
    intro k
    exact (hf k).comp
      ((e.symm : (Fin (Module.finrank ℂ P) → ℂ) →L[ℂ] P).analyticOnNhd (e '' U))
      (fun p hp => by obtain ⟨u, hu, rfl⟩ := hp; simpa using hu)
  have hfg' : TendstoUniformlyOn f' g' atTop (e '' U) := by
    rw [Metric.tendstoUniformlyOn_iff] at hfg ⊢
    intro ε hε
    filter_upwards [hfg ε hε] with k hk p hp
    obtain ⟨u, hu, rfl⟩ := hp
    simp only [f', g']
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hk u hu
  have hg' : AnalyticOnNhd ℂ g' (e '' U) :=
    analyticOnNhd_of_tendstoUniformlyOn_fin hU' hf' hfg'
  have hcomp : AnalyticOnNhd ℂ (g' ∘ e) U :=
    hg'.comp ((e : P →L[ℂ] (Fin (Module.finrank ℂ P) → ℂ)).analyticOnNhd U)
      (fun p hp => ⟨p, hp, rfl⟩)
  simpa [g', Function.comp_def] using hcomp

/- Proof sketch. The Picard iterates `u₀ p = c`, `u (n+1) p = F p (u n p)` stay in `ball c R₀` and inside the closed ball of radius `R₁` about `c` (`hmaps`), are analytic on `U` (composition with the jointly analytic `F`, by induction), and satisfy `‖u (n+1) p - u n p‖ ≤ R₁ * (1/2) ^ n` (`hlip`). Summing the geometric series gives the uniform Cauchy estimate `‖u m p - u n p‖ ≤ 2 * R₁ * (1/2) ^ n` for `n ≤ m`, so the iterates converge uniformly on `U`; the limit is analytic by the Weierstrass theorem for uniform limits of holomorphic functions proved above, lies in the closed ball of radius `R₁`, and is a fixed point by continuity of `F p`. -/
/-- A family of half-contractions of a state ball into a smaller closed ball, holomorphic in parameters, has a holomorphic family of fixed points. -/
theorem exists_analytic_fixedPoint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] {U : Set P} (hU : IsOpen U) {c : ℂ} {R₀ R₁ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₀)
    {F : P → ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ (fun x : P × ℂ => F x.1 x.2) (U ×ˢ Metric.ball c R₀))
    (hmaps : ∀ p ∈ U, ∀ y ∈ Metric.ball c R₀, ‖F p y - c‖ ≤ R₁)
    (hlip : ∀ p ∈ U, ∀ y ∈ Metric.ball c R₀, ∀ y' ∈ Metric.ball c R₀,
      ‖F p y - F p y'‖ ≤ ‖y - y'‖ / 2) :
    ∃ u : P → ℂ, AnalyticOnNhd ℂ u U ∧ ∀ p ∈ U, u p = F p (u p) ∧ ‖u p - c‖ ≤ R₁ := by
  have hR₀ : 0 < R₀ := lt_of_le_of_lt hR₁ hR
  let u : ℕ → P → ℂ := fun k => Nat.rec (fun _ => c) (fun _ v => fun p => F p (v p)) k
  have hu0 : ∀ p, u 0 p = c := fun p => rfl
  have husucc : ∀ k p, u (k+1) p = F p (u k p) := fun k p => rfl
  have hball : ∀ k, ∀ p ∈ U, u k p ∈ Metric.ball c R₀ := by
    intro k
    induction k with
    | zero =>
        intro p hp
        rw [hu0 p]
        exact mem_ball_self hR₀
    | succ k ih =>
        intro p hp
        rw [husucc k p, mem_ball, dist_eq_norm]
        exact lt_of_le_of_lt
          (by simpa [norm_sub_rev] using hmaps p hp (u k p) (ih p hp)) hR
  have hstep : ∀ k, ∀ p ∈ U, ‖u (k+1) p - u k p‖ ≤ R₁ * (1/2)^k := by
    intro k
    induction k with
    | zero =>
        intro p hp
        rw [husucc 0 p, hu0 p]
        simpa using hmaps p hp c (mem_ball_self hR₀)
    | succ k ih =>
        intro p hp
        rw [husucc (k+1) p, husucc k p]
        calc ‖F p (u (k+1) p) - F p (u k p)‖ ≤ ‖u (k+1) p - u k p‖ / 2 :=
              hlip p hp (u (k+1) p) (hball (k+1) p hp) (u k p) (hball k p hp)
          _ ≤ (R₁ * (1/2)^k) / 2 := by linarith [ih p hp]
          _ = R₁ * (1/2)^(k+1) := by rw [pow_succ]; ring
  have hgeom : ∀ k n, ∀ p ∈ U,
      ‖u (n+k) p - u n p‖ ≤ R₁ * (∑ i ∈ Finset.range k, (1/2)^(n+i)) := by
    intro k
    induction k with
    | zero =>
        intro n p hp
        simp
    | succ k ih =>
        intro n p hp
        rw [Nat.add_succ]
        have h1 : ‖u ((n+k)+1) p - u (n+k) p‖ ≤ R₁ * (1/2)^(n+k) := hstep (n+k) p hp
        have h2 := ih n p hp
        have hsplit : u ((n+k)+1) p - u n p =
            (u ((n+k)+1) p - u (n+k) p) + (u (n+k) p - u n p) := by ring
        rw [hsplit]
        calc ‖(u ((n+k)+1) p - u (n+k) p) + (u (n+k) p - u n p)‖
            ≤ ‖u ((n+k)+1) p - u (n+k) p‖ + ‖u (n+k) p - u n p‖ := norm_add_le _ _
          _ ≤ R₁ * (1/2)^(n+k) + R₁ * (∑ i ∈ Finset.range k, (1/2)^(n+i)) :=
              add_le_add h1 h2
          _ = R₁ * (∑ i ∈ Finset.range (k+1), (1/2)^(n+i)) := by
              rw [Finset.sum_range_succ]; ring
  have hsum_le : ∀ n k, ∑ i ∈ Finset.range k, (1/2 : ℝ)^(n+i) ≤ 2 * (1/2)^n := by
    intro n k
    have hfac : ∑ i ∈ Finset.range k, (1/2 : ℝ)^(n+i)
        = (1/2)^n * ∑ i ∈ Finset.range k, (1/2)^i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← pow_add]
    rw [hfac]
    have hg : ∑ i ∈ Finset.range k, (1/2 : ℝ)^i ≤ 2 := by
      have hs : Summable (fun i : ℕ => (1/2 : ℝ)^i) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hle := hs.sum_le_tsum (Finset.range k) (fun i _ => by positivity)
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
      have htwo : (1 - (1:ℝ)/2)⁻¹ = 2 := by norm_num
      rw [htwo] at hle
      simpa [one_div, inv_pow] using hle
    calc (1/2)^n * ∑ i ∈ Finset.range k, (1/2 : ℝ)^i ≤ (1/2)^n * 2 :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = 2 * (1/2)^n := by ring
  have htail : ∀ n m, n ≤ m → ∀ p ∈ U, ‖u m p - u n p‖ ≤ 2 * R₁ * (1/2)^n := by
    intro n m hnm p hp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    calc ‖u (n+k) p - u n p‖ ≤ R₁ * (∑ i ∈ Finset.range k, (1/2)^(n+i)) := hgeom k n p hp
      _ ≤ R₁ * (2 * (1/2)^n) := mul_le_mul_of_nonneg_left (hsum_le n k) hR₁
      _ = 2 * R₁ * (1/2)^n := by ring
  have hucauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ p ∈ U, dist (u m p) (u n p) < ε := by
    intro ε hε
    have hlim : Tendsto (fun N : ℕ => 2 * R₁ * (1/2)^N) atTop (𝓝 0) := by
      have hp : Tendsto (fun N : ℕ => (1/2 : ℝ)^N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
      simpa [mul_assoc] using hp.const_mul (2 * R₁)
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim ε hε
    have hN' : 2 * R₁ * (1/2)^N < ε := by
      have h := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    refine ⟨N, fun m hm n hn p hp => ?_⟩
    rcases le_total n m with hmn | hmn
    · have h1 := htail n m hmn p hp
      have h2 : (1/2:ℝ)^n ≤ (1/2)^N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have h3 : 2 * R₁ * (1/2)^n ≤ 2 * R₁ * (1/2)^N :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (le_trans h1 h3) hN'
    · have h1 := htail m n hmn p hp
      have h2 : (1/2:ℝ)^m ≤ (1/2)^N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      have h3 : 2 * R₁ * (1/2)^m ≤ 2 * R₁ * (1/2)^N :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      rw [dist_eq_norm, norm_sub_rev]
      exact lt_of_le_of_lt (le_trans h1 h3) hN'
  have hcauchy : ∀ p ∈ U, CauchySeq (fun k => u k p) := by
    intro p hp
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hucauchy ε hε
    exact ⟨N, fun m hm n hn => hN m hm n hn p hp⟩
  let g : P → ℂ := fun p => limUnder atTop (fun k => u k p)
  have hg : ∀ p ∈ U, Tendsto (fun k => u k p) atTop (𝓝 (g p)) := by
    intro p hp
    exact (hcauchy p hp).tendsto_limUnder
  have huni : TendstoUniformlyOn u g atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hucauchy (ε/2) (half_pos hε)
    refine eventually_atTop.mpr ⟨N, fun n hn p hp => ?_⟩
    obtain ⟨k, hkg⟩ := Metric.tendsto_atTop.mp (hg p hp) (ε/2) (half_pos hε)
    have hkN : N ≤ max N k := le_max_left _ _
    have hkk : k ≤ max N k := le_max_right _ _
    have h1 : dist (u n p) (u (max N k) p) < ε/2 := hN n hn (max N k) hkN p hp
    have h2 : dist (u (max N k) p) (g p) < ε/2 := hkg (max N k) hkk
    calc dist (g p) (u n p) = dist (u n p) (g p) := dist_comm _ _
      _ ≤ dist (u n p) (u (max N k) p) + dist (u (max N k) p) (g p) := dist_triangle _ _ _
      _ < ε := by linarith
  have hana : ∀ k, AnalyticOnNhd ℂ (u k) U := by
    intro k
    induction k with
    | zero =>
        exact analyticOnNhd_const
    | succ k ih =>
        have hpair : AnalyticOnNhd ℂ (fun p : P => (p, u k p)) U :=
          analyticOnNhd_id.prod ih
        have hmaps' : MapsTo (fun p : P => (p, u k p)) U
            (U ×ˢ Metric.ball c R₀) :=
          fun p hp => ⟨hp, hball k p hp⟩
        have := hF.comp hpair hmaps'
        simpa [Function.comp_def, husucc] using this
  have hgan : AnalyticOnNhd ℂ g U :=
    analyticOnNhd_of_tendstoUniformlyOn_fd hU hana huni
  have hbound : ∀ p ∈ U, ‖g p - c‖ ≤ R₁ := by
    intro p hp
    have h3 : Tendsto (fun k => u (k+1) p) atTop (𝓝 (g p)) :=
      (hg p hp).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k => ‖u (k+1) p - c‖) atTop (𝓝 ‖g p - c‖) :=
      (h3.sub tendsto_const_nhds).norm
    refine le_of_tendsto h2 (Eventually.of_forall fun k => ?_)
    exact hmaps p hp (u k p) (hball k p hp)
  refine ⟨g, hgan, fun p hp => ⟨?_, hbound p hp⟩⟩
  · have hFcont : ContinuousAt (fun y : ℂ => F p y) (g p) := by
      have hmem : (p, g p) ∈ U ×ˢ Metric.ball c R₀ := by
        refine ⟨hp, ?_⟩
        rw [mem_ball, dist_eq_norm]
        exact lt_of_le_of_lt (by simpa [norm_sub_rev] using hbound p hp) hR
      have hcont := (hF (p, g p) hmem).continuousAt
      simpa [Function.comp_def] using
        hcont.comp (ContinuousAt.prodMk continuousAt_const continuousAt_id)
    have h1 : Tendsto (fun k => u (k+1) p) atTop (𝓝 (F p (g p))) := by
      have h2 : Tendsto (fun k => F p (u k p)) atTop (𝓝 (F p (g p))) :=
        hFcont.tendsto.comp (hg p hp)
      refine h2.congr' (Eventually.of_forall fun k => ?_)
      exact husucc k p
    have h3 : Tendsto (fun k => u (k+1) p) atTop (𝓝 (g p)) :=
      (hg p hp).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique (f := fun k => u (k+1) p) (l := atTop) h3 h1

end Hilbert16.OneRateLayers
