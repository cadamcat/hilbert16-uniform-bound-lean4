import Hilbert16.AdditivePrimitives.PolydiscCauchy
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.AnnularDiagonal
/-!
# The residual field of the annular action form
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint
open Filter
open scoped Topology
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC polyC mkArgC)

/-- Uniform limits of scalar holomorphic functions on a finite-dimensional
complex polydisc remain holomorphic. -/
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
      Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform (half_pos hr).le
        (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusBoundary (half_pos hr).le G hGcont) y := by
    intro y hy
    have h1 : Tendsto (fun k => F k y) atTop (𝓝 (G y)) :=
      hFG.tendsto_at (ball_subset_closedBall hy)
    have hBc : Tendsto
        (fun k => Hilbert16.AdditivePrimitives.PolydiscCauchy.torusBoundary (half_pos hr).le
          (F k) (hFana k).differentiableOn.continuousOn) atTop
        (𝓝 (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusBoundary (half_pos hr).le
          G hGcont)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((Metric.tendstoUniformlyOn_iff.mp hFG) (ε/2) (half_pos hε))
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_eq_norm]
      have hle : ‖Hilbert16.AdditivePrimitives.PolydiscCauchy.torusBoundary (half_pos hr).le
            (F k) (hFana k).differentiableOn.continuousOn -
          Hilbert16.AdditivePrimitives.PolydiscCauchy.torusBoundary (half_pos hr).le
            G hGcont‖ ≤ ε/2 := by
        rw [ContinuousMap.norm_le _ (half_pos hε).le]
        intro ζ
        have hζ := hN k hk
          (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n (r/2) ζ)
          (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal_mem_closedBall (half_pos hr).le ζ)
        simpa [Hilbert16.AdditivePrimitives.PolydiscCauchy.torusBoundary,
          ContinuousMap.sub_apply, dist_eq_norm, norm_sub_rev] using le_of_lt hζ
      exact lt_of_le_of_lt hle (half_lt_self hε)
    have h2 : Tendsto
        (fun k => Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform (half_pos hr).le
          (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusBoundary (half_pos hr).le
            (F k) (hFana k).differentiableOn.continuousOn) y) atTop
        (𝓝 (Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform (half_pos hr).le
          (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusBoundary (half_pos hr).le G hGcont) y)) := by
      have hR := hBc.mul_const
        (∏ j, Hilbert16.AdditivePrimitives.PolydiscCauchy.torusResolvent (R := r/2) j y)
      exact ((Hilbert16.AdditivePrimitives.PolydiscCauchy.iteratedCauchyFunctional
        (r/2) (half_pos hr).le n).continuous.tendsto _).comp hR
    have h3 : Tendsto (fun k => F k y) atTop
        (𝓝 (Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform (half_pos hr).le
          (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusBoundary (half_pos hr).le G hGcont) y)) :=
      h2.congr' (Eventually.of_forall fun k =>
        Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform_eq (half_pos hr)
          (hFana k).differentiableOn hy)
    exact tendsto_nhds_unique (f := fun k => F k y) (l := atTop) h1 h3
  have hGan : AnalyticAt ℂ G 0 := by
    refine (Hilbert16.AdditivePrimitives.PolydiscCauchy.analyticAt_cauchyTransform
      (half_pos hr) (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusBoundary
        (half_pos hr).le G hGcont) (mem_ball_self (half_pos hr))).congr ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hr))] with y hy
    exact (hEq y hy).symm
  change AnalyticAt ℂ (fun y => g (x + y)) 0 at hGan
  have hGan' : AnalyticAt ℂ (fun y => g (x + y)) (x - x) := by
    simpa only [sub_self] using hGan
  have hcomp := hGan'.comp (f := fun y => y - x) (analyticAt_id.sub analyticAt_const)
  simpa only [Function.comp_def, add_sub_cancel] using hcomp

/-- A uniformly contracting analytic family has an analytic fixed point. -/
private theorem exists_analytic_fixedPoint_pi {n m : ℕ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) {c : Fin m → ℂ} {R₀ R₁ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₀)
    {F : (Fin n → ℂ) → (Fin m → ℂ) → (Fin m → ℂ)}
    (hF : AnalyticOnNhd ℂ (fun q : (Fin n → ℂ) × (Fin m → ℂ) => F q.1 q.2)
      (U ×ˢ Metric.ball c R₀))
    (hmaps : ∀ p ∈ U, ∀ y ∈ Metric.ball c R₀, ‖F p y - c‖ ≤ R₁)
    (hlip : ∀ p ∈ U, ∀ y ∈ Metric.ball c R₀, ∀ y' ∈ Metric.ball c R₀,
      ‖F p y - F p y'‖ ≤ ‖y - y'‖ / 2)
    (paramEq : (Fin n → ℂ) → (Fin n → ℂ) → Prop)
    (hFcongr : ∀ p p', paramEq p p' → ∀ y, F p y = F p' y)
    (hrealF : ∀ p ∈ U, ∀ y ∈ Metric.ball c R₀,
      (∀ i, (p i).im = 0) → (∀ j, (y j).im = 0) → ∀ j, (F p y j).im = 0)
    (hrealC : ∀ j, (c j).im = 0) :
    ∃ u : (Fin n → ℂ) → (Fin m → ℂ), AnalyticOnNhd ℂ u U ∧
      (∀ p p', paramEq p p' → u p = u p') ∧
      (∀ p ∈ U, u p = F p (u p) ∧ ‖u p - c‖ ≤ R₁) ∧
      ∀ p ∈ U, (∀ i, (p i).im = 0) → ∀ j, (u p j).im = 0 := by
  have hR₀ : 0 < R₀ := lt_of_le_of_lt hR₁ hR
  let u : ℕ → (Fin n → ℂ) → (Fin m → ℂ) := fun k =>
    Nat.rec (fun _ => c) (fun _ v => fun p => F p (v p)) k
  have hu0 : ∀ p, u 0 p = c := fun _ => rfl
  have husucc : ∀ k p, u (k+1) p = F p (u k p) := fun _ _ => rfl
  have hiter_congr : ∀ k p p', paramEq p p' → u k p = u k p' := by
    intro k
    induction k with
    | zero => intro p p' h; rfl
    | succ k ih =>
      intro p p' hp
      rw [husucc k p, husucc k p']
      rw [ih p p' hp]
      exact hFcongr p p' hp (u k p')
  have hball : ∀ k, ∀ p ∈ U, u k p ∈ Metric.ball c R₀ := by
    intro k
    induction k with
    | zero => intro p hp; rw [hu0 p]; exact mem_ball_self hR₀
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
      calc
        ‖F p (u (k+1) p) - F p (u k p)‖ ≤ ‖u (k+1) p - u k p‖ / 2 :=
          hlip p hp (u (k+1) p) (hball (k+1) p hp) (u k p) (hball k p hp)
        _ ≤ (R₁ * (1/2)^k) / 2 := by linarith [ih p hp]
        _ = R₁ * (1/2)^(k+1) := by rw [pow_succ]; ring
  have hgeom : ∀ k n, ∀ p ∈ U,
      ‖u (n+k) p - u n p‖ ≤ R₁ * (∑ i ∈ Finset.range k, (1/2)^(n+i)) := by
    intro k
    induction k with
    | zero => intro n p hp; simp
    | succ k ih =>
      intro n p hp
      rw [Nat.add_succ]
      have h1 := hstep (n+k) p hp
      have h2 := ih n p hp
      have hsplit : u ((n+k)+1) p - u n p =
          (u ((n+k)+1) p - u (n+k) p) + (u (n+k) p - u n p) := by abel
      rw [hsplit]
      calc
        ‖(u ((n+k)+1) p - u (n+k) p) + (u (n+k) p - u n p)‖ ≤
            ‖u ((n+k)+1) p - u (n+k) p‖ + ‖u (n+k) p - u n p‖ := norm_add_le _ _
        _ ≤ R₁ * (1/2)^(n+k) + R₁ * (∑ i ∈ Finset.range k, (1/2)^(n+i)) := add_le_add h1 h2
        _ = R₁ * (∑ i ∈ Finset.range (k+1), (1/2)^(n+i) ) := by
            rw [Finset.sum_range_succ]; ring
  have hsum_le : ∀ n k, ∑ i ∈ Finset.range k, (1/2 : ℝ)^(n+i) ≤ 2 * (1/2)^n := by
    intro n k
    have hfac : ∑ i ∈ Finset.range k, (1/2 : ℝ)^(n+i) =
        (1/2)^n * ∑ i ∈ Finset.range k, (1/2 : ℝ)^i := by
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
    calc
      (1/2)^n * ∑ i ∈ Finset.range k, (1/2 : ℝ)^i ≤ (1/2)^n * 2 :=
        mul_le_mul_of_nonneg_left hg (by positivity)
      _ = 2 * (1/2)^n := by ring
  have htail : ∀ n m, n ≤ m → ∀ p ∈ U, ‖u m p - u n p‖ ≤ 2 * R₁ * (1/2)^n := by
    intro n m hnm p hp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    calc
      ‖u (n+k) p - u n p‖ ≤ R₁ * (∑ i ∈ Finset.range k, (1/2)^(n+i)) := hgeom k n p hp
      _ ≤ R₁ * (2 * (1/2)^n) := mul_le_mul_of_nonneg_left (hsum_le n k) hR₁
      _ = 2 * R₁ * (1/2)^n := by ring
  have hucauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ p ∈ U,
      dist (u m p) (u n p) < ε := by
    intro ε hε
    have hlim : Tendsto (fun N : ℕ => 2 * R₁ * (1/2 : ℝ)^N) atTop (𝓝 0) := by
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
    rcases le_total n m with hnm | hmn
    · rw [dist_eq_norm]
      have hpow : (1/2 : ℝ)^n ≤ (1/2)^N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      exact lt_of_le_of_lt (htail n m hnm p hp |>.trans
        (mul_le_mul_of_nonneg_left hpow (by positivity))) hN'
    · rw [dist_eq_norm, norm_sub_rev]
      have hpow : (1/2 : ℝ)^m ≤ (1/2)^N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      exact lt_of_le_of_lt (htail m n hmn p hp |>.trans
        (mul_le_mul_of_nonneg_left hpow (by positivity))) hN'
  have hcauchy : ∀ p ∈ U, CauchySeq (fun k => u k p) := by
    intro p hp
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hucauchy ε hε
    exact ⟨N, fun m hm n hn => hN m hm n hn p hp⟩
  let g : (Fin n → ℂ) → (Fin m → ℂ) := fun p => limUnder atTop (fun k => u k p)
  have hg : ∀ p ∈ U, Tendsto (fun k => u k p) atTop (𝓝 (g p)) := by
    intro p hp
    exact (hcauchy p hp).tendsto_limUnder
  have hcongr : ∀ p p', paramEq p p' → g p = g p' := by
    intro p p' hp
    change limUnder atTop (fun k => u k p) = limUnder atTop (fun k => u k p')
    have hseq : (fun k => u k p) = fun k => u k p' := by
      funext k
      exact hiter_congr k p p' hp
    rw [hseq]
  have hiter_real : ∀ k, ∀ p ∈ U, (∀ i, (p i).im = 0) → ∀ j, (u k p j).im = 0 := by
    intro k
    induction k with
    | zero => intro p hp hpr j; simpa [hu0] using hrealC j
    | succ k ih =>
      intro p hp hpr j
      rw [husucc]
      exact hrealF p hp (u k p) (hball k p hp) hpr (ih p hp hpr) j
  have huni : TendstoUniformlyOn u g atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hucauchy (ε/2) (half_pos hε)
    refine eventually_atTop.mpr ⟨N, fun n hn p hp => ?_⟩
    obtain ⟨k, hkg⟩ := Metric.tendsto_atTop.mp (hg p hp) (ε/2) (half_pos hε)
    have h1 : dist (u n p) (u (max N k) p) < ε/2 := hN n hn (max N k) (le_max_left _ _) p hp
    have h2 : dist (u (max N k) p) (g p) < ε/2 := hkg (max N k) (le_max_right _ _)
    calc dist (g p) (u n p) = dist (u n p) (g p) := dist_comm _ _
      _ ≤ dist (u n p) (u (max N k) p) + dist (u (max N k) p) (g p) := dist_triangle _ _ _
      _ < ε := by linarith
  have hana : ∀ k, AnalyticOnNhd ℂ (u k) U := by
    intro k
    induction k with
    | zero => exact analyticOnNhd_const
    | succ k ih =>
      have hpair : AnalyticOnNhd ℂ (fun p : Fin n → ℂ => (p, u k p)) U :=
        analyticOnNhd_id.prod ih
      have hmaps' : MapsTo (fun p : Fin n → ℂ => (p, u k p)) U
          (U ×ˢ Metric.ball c R₀) := fun p hp => ⟨hp, hball k p hp⟩
      have hc := hF.comp hpair hmaps'
      simpa [Function.comp_def, husucc] using hc
  have huni_coord (j : Fin m) : TendstoUniformlyOn
      (fun k p => u k p j) (fun p => g p j) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp huni ε hε] with k hk p hp
    rw [dist_eq_norm]
    have hvec : ‖g p - u k p‖ < ε := by
      simpa [dist_eq_norm, norm_sub_rev] using hk p hp
    exact (norm_le_pi_norm (g p - u k p) j).trans_lt hvec
  have hgan : AnalyticOnNhd ℂ g U := AnalyticOnNhd.pi fun j =>
    analyticOnNhd_of_tendstoUniformlyOn_fin hU
      (fun k => (analyticOnNhd_pi_iff.mp (hana k)) j) (huni_coord j)
  have hbound : ∀ p ∈ U, ‖g p - c‖ ≤ R₁ := by
    intro p hp
    have h3 : Tendsto (fun k => u (k+1) p) atTop (𝓝 (g p)) :=
      (hg p hp).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k => ‖u (k+1) p - c‖) atTop (𝓝 ‖g p - c‖) :=
      (h3.sub tendsto_const_nhds).norm
    refine le_of_tendsto h2 (Eventually.of_forall fun k => ?_)
    exact hmaps p hp (u k p) (hball k p hp)
  have hgreal : ∀ p ∈ U, (∀ i, (p i).im = 0) → ∀ j, (g p j).im = 0 := by
    intro p hp hpr j
    have hcont : Continuous (fun v : Fin m → ℂ => (v j).im) :=
      Complex.imCLM.continuous.comp (continuous_apply j)
    have hconv : Tendsto (fun k => (u k p j).im) atTop (𝓝 ((g p j).im)) :=
      hcont.continuousAt.tendsto.comp (hg p hp)
    have hzero : Tendsto (fun k : ℕ => (u k p j).im) atTop (𝓝 0) := by
      have heq : (fun k : ℕ => (u k p j).im) = fun _ => 0 := by
        funext k
        exact hiter_real k p hp hpr j
      rw [heq]
      exact tendsto_const_nhds
    have h := tendsto_nhds_unique hconv hzero
    exact h
  refine ⟨g, hgan, hcongr, fun p hp => ⟨?_, hbound p hp⟩, hgreal⟩
  · have hFcont : ContinuousAt (fun y : Fin m → ℂ => F p y) (g p) := by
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

private theorem norm_sub_le_of_bounded_holomorphic {m : ℕ}
    {F : ComplexSpace m → ℂ} {q : ComplexSpace m} {r B : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (ball q r))
    (hB : ∀ u ∈ ball q r, ‖F u‖ ≤ B)
    {u v : ComplexSpace m} (hu : u ∈ ball q (r/2)) (huv : ‖v-u‖ < r/2) :
    ‖F v - F u‖ ≤ 4 * B / r * ‖v-u‖ := by
  have hr2 : 0 < r/2 := by linarith
  have hball : ball u (r/2) ⊆ ball q r := by
    intro x hx
    rw [mem_ball] at hx ⊢
    have hxq : dist x q ≤ dist x u + dist u q := dist_triangle x u q
    have huq : dist u q < r/2 := mem_ball.mp hu
    linarith
  have hd : DifferentiableOn ℂ F (ball u (r/2)) := hF.mono hball
  have huq : u ∈ ball q r := ball_subset_ball (by linarith) hu
  have hmaps : MapsTo F (ball u (r/2)) (closedBall (F u) (2*B)) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm]
    have hxq := hball hx
    have h1 := hB x hxq
    have h2 := hB u huq
    calc ‖F x - F u‖ ≤ ‖F x‖ + ‖F u‖ := norm_sub_le _ _
      _ ≤ B+B := add_le_add h1 h2
      _ = 2*B := by ring
  have hv : v ∈ ball u (r/2) := by
    rw [mem_ball, dist_eq_norm]
    simpa [dist_eq_norm] using huv
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps hv
  rw [dist_eq_norm, dist_eq_norm] at h
  have hdiv : 2*B/(r/2) = 4*B/r := by field_simp <;> ring
  rw [hdiv] at h
  exact h

private theorem rpow_le_exp_abs_of_half_le {x u : ℝ}
    (hxlo : 1/2 ≤ x) (hxhi : x ≤ 3/2) : x ^ u ≤ Real.exp |u| := by
  have hxpos : 0 < x := by linarith
  have hlog : |Real.log x| ≤ 1 := by
    by_cases hxone : 1 ≤ x
    · rw [abs_of_nonneg (Real.log_nonneg hxone)]
      exact (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
    · have hxle : x ≤ 1 := le_of_not_ge hxone
      have hlognonpos : Real.log x ≤ 0 := (Real.log_nonpos_iff hxpos.le).2 hxle
      have hinv : x⁻¹ ≤ 2 := by
        have hmul : 1 ≤ 2*x := by linarith
        rw [← one_mul (x⁻¹ : ℝ)]
        rw [mul_inv_le_iff₀ hxpos]
        exact hmul
      rw [abs_of_nonpos hlognonpos, ← Real.log_inv]
      exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)).trans (by linarith)
  rw [Real.rpow_def_of_pos hxpos]
  apply Real.exp_le_exp.mpr
  calc
    Real.log x * u ≤ |Real.log x * u| := le_abs_self _
    _ = |Real.log x| * |u| := abs_mul _ _
    _ ≤ 1 * |u| := mul_le_mul_of_nonneg_right hlog (abs_nonneg _)
    _ = |u| := by ring

private theorem cpow_norm_le_exp_abs_near_one {s : ℂ} {u : ℝ}
    (hs : ‖s-1‖ ≤ 1/2) : ‖s ^ (u : ℂ)‖ ≤ Real.exp |u| := by
  have hs0 : s ≠ 0 := by
    intro h
    subst s
    norm_num at hs
  have hlower : 1 - ‖s-1‖ ≤ ‖s‖ := by
    have h := norm_sub_norm_le 1 s
    have h' : 1 - ‖s‖ ≤ ‖s-1‖ := by simpa [norm_sub_rev] using h
    linarith
  have hupper : ‖s‖ ≤ 3/2 := by
    have h := norm_sub_norm_le s 1
    have h' : ‖s‖ - 1 ≤ ‖s-1‖ := by simpa using h
    linarith [hs]
  have hnorm : ‖s‖ ^ u ≤ Real.exp |u| :=
    rpow_le_exp_abs_of_half_le (by linarith [hs, hlower]) hupper
  rw [Complex.norm_cpow_of_ne_zero hs0]
  simpa using hnorm

private theorem cpow_norm_le_two_of_log_bound {s : ℂ} {u A : ℝ}
    (hs : ‖s-1‖ ≤ 1/2) (hs0 : s ≠ 0) (hA : 0 ≤ A) (hu : |u| ≤ A)
    (hlog : ‖Complex.log s‖ ≤ Real.log 2 / (A+1)) :
    ‖s ^ (u : ℂ)‖ ≤ 2 := by
  rw [Complex.cpow_def_of_ne_zero hs0, Complex.norm_exp]
  have hre : (Complex.log s * (u : ℂ)).re = (Complex.log s).re * u := by
    simp [Complex.mul_re]
  rw [hre]
  have hreal : |(Complex.log s).re| ≤ ‖Complex.log s‖ := Complex.abs_re_le_norm _
  have hmul : |u| * (Real.log 2 / (A+1)) ≤ Real.log 2 := by
    rw [show |u| * (Real.log 2 / (A+1)) = (|u| * Real.log 2) / (A+1) by ring,
      div_le_iff₀ (by positivity)]
    nlinarith [hu, Real.log_pos (by norm_num : (1:ℝ) < 2)]
  calc
    Real.exp ((Complex.log s).re * u) ≤
        Real.exp (|u| * ‖Complex.log s‖) := by
          apply Real.exp_le_exp.mpr
          calc
            (Complex.log s).re * u ≤ |(Complex.log s).re| * |u| := by
              exact (le_abs_self _).trans_eq (by rw [abs_mul])
            _ ≤ ‖Complex.log s‖ * |u| := mul_le_mul_of_nonneg_right hreal (abs_nonneg _)
            _ = |u| * ‖Complex.log s‖ := by ring
    _ ≤ Real.exp (Real.log 2) := by
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left hlog (abs_nonneg _)).trans hmul
    _ = 2 := by rw [Real.exp_log (by norm_num)]

private theorem argOrdC_mkArgC_local {k r : ℕ} (ω : ComplexSpace k)
    (X : ComplexSpace r) (z : ℂ) : argOrdC (mkArgC ω X z) = ω := by
  funext i
  simp [argOrdC, mkArgC]

private theorem argProfC_mkArgC_local {k r : ℕ} (ω : ComplexSpace k)
    (X : ComplexSpace r) (z : ℂ) : argProfC (mkArgC ω X z) = X := by
  funext i
  simp [argProfC, mkArgC]

private theorem lastC_mkArgC_local {k r : ℕ} (ω : ComplexSpace k)
    (X : ComplexSpace r) (z : ℂ) : mkArgC ω X z (Fin.last (k+r)) = z := by
  have hlast : (Fin.last (k+r) : Fin (k+r+1)) = Fin.natAdd (k+r) (0 : Fin 1) := rfl
  rw [hlast]
  simp [mkArgC]

private theorem mkArgC_im_zero_local {k r : ℕ} (ω : ComplexSpace k) (X : ComplexSpace r)
    (hω : ∀ i, (ω i).im = 0) (hX : ∀ j, (X j).im = 0) :
    ∀ i, (mkArgC ω X 0 i).im = 0 := by
  intro i
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · simp only [mkArgC, Fin.append_left]
    refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp only [Fin.append_left]
      exact hω l
    · simp only [Fin.append_right]
      exact hX j
  · simp only [mkArgC, Fin.append_right]
    simp

private theorem complexify_re_of_im_zero {n : ℕ} (w : ComplexSpace n)
    (hw : ∀ i, (w i).im = 0) :
    complexify (fun i => (w i).re) = w := by
  funext i
  apply Complex.ext
  · simp [Hilbert16.Blueprint.complexify]
  · simp [Hilbert16.Blueprint.complexify, hw i]

set_option maxHeartbeats 0 in
private theorem exists_profile_inverse (D : ℕ) (Q : Finset (ℚ × ℚ))
    (ρc Ks : ℝ) (hρc : 0 < ρc) (hKs : 0 < Ks) (hKsρ : Ks*ρc ≤ 1/2) :
    ∃ ρ₄ ρ₆ C₀ : ℝ, 0 < ρ₄ ∧ ρ₄ ≤ ρc ∧ 0 < ρ₆ ∧ ρ₆ ≤ ρc ∧ 1 ≤ C₀ ∧
      ∀ (k r : ℕ), k+r+1 ≤ D → ∀ (a b : Fin r → ℚ),
      (∀ j, (a j,b j) ∈ Q) → ∀ (ω₀ : Space k) (shift : ComplexSpace (k+r+1) → ℂ),
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → shift w = shift w') →
        AnalyticOnNhd ℂ shift (baseBoxC (complexify ω₀) ρc) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρc,
          ‖shift w - 1‖ ≤ Ks * ‖argProfC w‖) →
        (∀ x : Space (k+r+1), complexify x ∈ baseBoxC (complexify ω₀) ρc →
          (shift (complexify x)).im = 0) →
        ∃ Ψ : ComplexSpace (k+r+1) → ComplexSpace r,
          (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → Ψ w = Ψ w') ∧
          AnalyticOnNhd ℂ Ψ
            {w | ‖argOrdC w - complexify ω₀‖ < ρ₄ ∧ ‖argProfC w‖ < 2*ρ₆} ∧
          (∀ w, ‖argOrdC w - complexify ω₀‖ < ρ₄ → ‖argProfC w‖ < 2*ρ₆ →
            ‖Ψ w‖ ≤ 2*‖argProfC w‖) ∧
          (∀ w, ‖argOrdC w - complexify ω₀‖ < ρ₄ → ‖argProfC w‖ < 2*ρ₆ →
            (∀ j, b j ≠ 0 → argProfC w j = 0) →
            ∀ j, b j ≠ 0 → Ψ w j = 0) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρ₄,
            ‖argProfC w‖ < ρ₆/C₀ →
            Ψ (mkArgC (argOrdC w)
              (fun j => argProfC w j * shift w ^ ((a j : ℚ) : ℂ)) 0) = argProfC w) ∧
          (∀ x : Space (k+r+1), ‖argOrdC (complexify x) - complexify ω₀‖ < ρ₄ →
            ‖argProfC (complexify x)‖ < 2*ρ₆ →
            ∀ j, (Ψ (complexify x) j).im = 0) := by
  let A : ℝ := ∑ q ∈ Q, |((q.1 : ℚ) : ℝ)|
  let C₀ : ℝ := Real.exp A
  let ρ₄ : ℝ := ρc/2
  have hA : 0 ≤ A := by
    dsimp [A]
    exact Finset.sum_nonneg fun q hq => abs_nonneg _
  have hC₀ : 1 ≤ C₀ := by
    dsimp [C₀]
    exact Real.one_le_exp_iff.mpr hA
  have hC₀pos : 0 < C₀ := by linarith
  have hεlog : 0 < Real.log 2 / (A+1) :=
    div_pos (Real.log_pos (by norm_num)) (by positivity)
  have hlogcont : ContinuousAt Complex.log (1 : ℂ) :=
    continuousAt_clog Complex.one_mem_slitPlane
  obtain ⟨δ, hδ, hδmap⟩ :=
    Metric.continuousAt_iff.mp hlogcont (Real.log 2 / (A+1)) hεlog
  let ρ₆ : ℝ := min (ρc/64)
    (min (ρc/(32*C₀)) (min (1/(64*Ks)) (δ/(16*Ks))))
  have hρ₄ : 0 < ρ₄ := by dsimp [ρ₄]; positivity
  have hρ₄c : ρ₄ ≤ ρc := by dsimp [ρ₄]; linarith
  have hρ₆ : 0 < ρ₆ := by
    dsimp [ρ₆]
    positivity
  have hρ₆c : ρ₆ ≤ ρc/64 := min_le_left _ _
  have hρ₆C : ρ₆ ≤ ρc/(32*C₀) := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₆s : ρ₆ ≤ 1/(64*Ks) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ₆δ : ρ₆ ≤ δ/(16*Ks) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hR₀c : 8*ρ₆ ≤ ρc := by nlinarith [hρ₆c]
  have hR₀small : 8*ρ₆ ≤ 1/(8*Ks) := by
    calc
      8*ρ₆ ≤ 8*(1/(64*Ks)) := mul_le_mul_of_nonneg_left hρ₆s (by norm_num)
      _ = 1/(8*Ks) := by ring
  have hR₀delta : 8*ρ₆ ≤ δ/(2*Ks) := by
    calc
      8*ρ₆ ≤ 8*(δ/(16*Ks)) := mul_le_mul_of_nonneg_left hρ₆δ (by norm_num)
      _ = δ/(2*Ks) := by ring
  have hR₀half : 8*ρ₆ ≤ ρc/8 := by nlinarith [hρ₆c]
  have hKsR₀ : Ks*(8*ρ₆) ≤ 1/8 := by
    calc Ks*(8*ρ₆) ≤ Ks*(1/(8*Ks)) := mul_le_mul_of_nonneg_left hR₀small hKs.le
      _ = 1/8 := by field_simp
  have hlogR₀ : Ks*(8*ρ₆) ≤ δ/2 := by
    calc Ks*(8*ρ₆) ≤ Ks*(δ/(2*Ks)) := mul_le_mul_of_nonneg_left hR₀delta hKs.le
      _ = δ/2 := by field_simp
  have hρ₆le : ρ₆ ≤ ρc := hρ₆c.trans (div_le_self hρc.le (by norm_num))
  refine ⟨ρ₄, ρ₆, C₀, hρ₄, hρ₄c, hρ₆, hρ₆le, hC₀, ?_⟩
  intro k r hk a b hQ ω₀ shift hread hshiftAnal hshiftLin hshiftReal
  have hA_bound : ∀ (a b : Fin r → ℚ), (∀ j, (a j,b j) ∈ Q) →
      ∀ j, |((a j : ℚ) : ℝ)| ≤ A := by
    intro a b hQ j
    dsimp [A]
    exact Finset.single_le_sum (fun q hq => abs_nonneg ((q.1 : ℚ) : ℝ)) (hQ j)
  let U : Set (ComplexSpace (k+r+1)) :=
    {p | ‖argOrdC p - complexify ω₀‖ < ρ₄ ∧ ‖argProfC p‖ < 2*ρ₆}
  have hU : IsOpen U := by
    have hordC : Continuous (argOrdC : ComplexSpace (k+r+1) → ComplexSpace k) := by
      apply continuous_pi
      intro i
      exact continuous_apply (Fin.castAdd 1 (Fin.castAdd r i))
    have hprofC : Continuous (argProfC : ComplexSpace (k+r+1) → ComplexSpace r) := by
      apply continuous_pi
      intro j
      exact continuous_apply (Fin.castAdd 1 (Fin.natAdd k j))
    have hord : Continuous fun p : ComplexSpace (k+r+1) => ‖argOrdC p - complexify ω₀‖ :=
      continuous_norm.comp (hordC.sub continuous_const)
    have hprof : Continuous fun p : ComplexSpace (k+r+1) => ‖argProfC p‖ :=
      continuous_norm.comp hprofC
    have h1 : IsOpen {p : ComplexSpace (k+r+1) | ‖argOrdC p - complexify ω₀‖ < ρ₄} :=
      isOpen_Iio.preimage hord
    have h2 : IsOpen {p : ComplexSpace (k+r+1) | ‖argProfC p‖ < 2*ρ₆} :=
      isOpen_Iio.preimage hprof
    change IsOpen {p | ‖argOrdC p - complexify ω₀‖ < ρ₄ ∧ ‖argProfC p‖ < 2*ρ₆}
    simpa only [Set.setOf_and] using h1.inter h2
  have haQ : ∀ j, |((a j : ℚ) : ℝ)| ≤ A := hA_bound a b hQ
  let R₀ : ℝ := 8*ρ₆
  let R₁ : ℝ := 4*ρ₆
  have hR₁nonneg : 0 ≤ R₁ := by dsimp [R₁]; positivity
  have hR₁R₀ : R₁ < R₀ := by dsimp [R₁, R₀]; linarith [hρ₆]
  have hR₀pos : 0 < R₀ := by dsimp [R₀]; positivity
  let F : ComplexSpace (k+r+1) → ComplexSpace r → ComplexSpace r := fun p X j =>
    argProfC p j * shift (mkArgC (argOrdC p) X 0) ^ (-((a j : ℚ) : ℂ))
  let farg : (ComplexSpace (k+r+1) × ComplexSpace r) → ComplexSpace (k+r+1) :=
    fun q => mkArgC (argOrdC q.1) q.2 0
  have hfstCoord (idx : Fin (k+r+1)) : AnalyticOnNhd ℂ
      (fun q : ComplexSpace (k+r+1) × ComplexSpace r => q.1 idx)
      (U ×ˢ Metric.ball (0 : ComplexSpace r) R₀) := by
    let L : (ComplexSpace (k+r+1) × ComplexSpace r) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) idx).comp
        (ContinuousLinearMap.fst ℂ (ComplexSpace (k+r+1)) (ComplexSpace r))
    have hL : AnalyticOnNhd ℂ (fun q => L q) (U ×ˢ Metric.ball (0 : ComplexSpace r) R₀) :=
      L.analyticOnNhd (U ×ˢ Metric.ball (0 : ComplexSpace r) R₀)
    have hEq : (fun q => L q) = (fun q => q.1 idx) := by
      funext q
      change (ContinuousLinearMap.proj (R := ℂ) idx)
        ((ContinuousLinearMap.fst ℂ (ComplexSpace (k+r+1)) (ComplexSpace r)) q) = q.1 idx
      rfl
    rw [hEq] at hL
    exact hL
  have hsndCoord (idx : Fin r) : AnalyticOnNhd ℂ
      (fun q : ComplexSpace (k+r+1) × ComplexSpace r => q.2 idx)
      (U ×ˢ Metric.ball (0 : ComplexSpace r) R₀) := by
    let L : (ComplexSpace (k+r+1) × ComplexSpace r) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) idx).comp
        (ContinuousLinearMap.snd ℂ (ComplexSpace (k+r+1)) (ComplexSpace r))
    have hL : AnalyticOnNhd ℂ (fun q => L q) (U ×ˢ Metric.ball (0 : ComplexSpace r) R₀) :=
      L.analyticOnNhd (U ×ˢ Metric.ball (0 : ComplexSpace r) R₀)
    have hEq : (fun q => L q) = (fun q => q.2 idx) := by
      funext q
      change (ContinuousLinearMap.proj (R := ℂ) idx)
        ((ContinuousLinearMap.snd ℂ (ComplexSpace (k+r+1)) (ComplexSpace r)) q) = q.2 idx
      rfl
    rw [hEq] at hL
    exact hL
  have hfarg : AnalyticOnNhd ℂ farg
      (U ×ˢ Metric.ball (0 : ComplexSpace r) R₀) := by
    apply AnalyticOnNhd.pi
    intro i
    refine Fin.addCases (fun m => ?_) (fun m => ?_) i
    · simp only [mkArgC, Fin.append_left]
      refine Fin.addCases (fun l => ?_) (fun j => ?_) m
      · simp only [Fin.append_left]
        exact hfstCoord (Fin.castAdd 1 (Fin.castAdd r l))
      · simp only [Fin.append_right]
        exact hsndCoord j
    · simp only [mkArgC, Fin.append_right]
      exact analyticOnNhd_const
  have hfargMaps : MapsTo farg (U ×ˢ Metric.ball (0 : ComplexSpace r) R₀)
      (baseBoxC (complexify ω₀) ρc) := by
    intro q hq
    rcases q with ⟨p, X⟩
    rcases hq with ⟨hp, hX⟩
    change ‖argOrdC p - complexify ω₀‖ < ρ₄ ∧ ‖argProfC p‖ < 2*ρ₆ at hp
    have hXnorm : ‖X‖ < R₀ := by
      simpa [mem_ball, dist_zero_right] using hX
    change ‖argOrdC (mkArgC (argOrdC p) X 0) - complexify ω₀‖ < ρc ∧
      ‖argProfC (mkArgC (argOrdC p) X 0)‖ < ρc
    rw [argOrdC_mkArgC_local, argProfC_mkArgC_local]
    exact ⟨hp.1.trans_le hρ₄c, lt_of_lt_of_le hXnorm hR₀c⟩
  have hshiftComp : AnalyticOnNhd ℂ (fun q => shift (farg q))
      (U ×ˢ Metric.ball (0 : ComplexSpace r) R₀) :=
    hshiftAnal.comp hfarg hfargMaps
  have hshiftSlit : ∀ q ∈ U ×ˢ Metric.ball (0 : ComplexSpace r) R₀,
      shift (farg q) ∈ Complex.slitPlane := by
    intro q hq
    have hbox := hfargMaps hq
    have hnear := hshiftLin (farg q) hbox
    rcases q with ⟨p, X⟩
    rcases hq with ⟨hp, hX⟩
    have hXnorm : ‖X‖ < R₀ := by simpa [mem_ball, dist_zero_right] using hX
    have hnearlt : ‖shift (farg (p, X)) - 1‖ < 1 := by
      calc
        ‖shift (farg (p, X)) - 1‖ ≤ Ks*‖X‖ := by
          simpa only [farg, argProfC_mkArgC_local] using hnear
        _ < Ks*R₀ := mul_lt_mul_of_pos_left hXnorm hKs
        _ ≤ 1/8 := by simpa [R₀] using hKsR₀
        _ < 1 := by norm_num
    have hmem := Complex.mem_slitPlane_of_norm_lt_one (z := shift (farg (p,X))-1) hnearlt
    simpa [farg, sub_add_cancel] using hmem
  have hshiftPowAnalytic : ∀ j,
      AnalyticOnNhd ℂ (fun q => shift (farg q) ^ (-((a j : ℚ) : ℂ)))
        (U ×ˢ Metric.ball (0 : ComplexSpace r) R₀) := by
    intro j
    exact hshiftComp.cpow analyticOnNhd_const (hshiftSlit)
  have hFanalytic : AnalyticOnNhd ℂ (fun q : ComplexSpace (k+r+1) × ComplexSpace r =>
        F q.1 q.2) (U ×ˢ Metric.ball (0 : ComplexSpace r) R₀) := by
    apply AnalyticOnNhd.pi
    intro j
    have hy : AnalyticOnNhd ℂ (fun q : ComplexSpace (k+r+1) × ComplexSpace r =>
        argProfC q.1 j) (U ×ˢ Metric.ball (0 : ComplexSpace r) R₀) := by
      simpa [argProfC] using hfstCoord (Fin.castAdd 1 (Fin.natAdd k j))
    exact hy.mul (hshiftPowAnalytic j)
  have hpowSmall : ∀ p ∈ U, ∀ X ∈ Metric.ball (0 : ComplexSpace r) R₀, ∀ j,
      ‖shift (mkArgC (argOrdC p) X 0) ^ (-((a j : ℚ) : ℂ))‖ ≤ 2 := by
    intro p hp X hX j
    have hXnorm : ‖X‖ < R₀ := by simpa [mem_ball, dist_zero_right] using hX
    have hpU : ‖argOrdC p - complexify ω₀‖ < ρ₄ ∧ ‖argProfC p‖ < 2*ρ₆ := hp
    have hbox : mkArgC (argOrdC p) X 0 ∈ baseBoxC (complexify ω₀) ρc := by
      change ‖argOrdC (mkArgC (argOrdC p) X 0) - complexify ω₀‖ < ρc ∧
        ‖argProfC (mkArgC (argOrdC p) X 0)‖ < ρc
      rw [argOrdC_mkArgC_local, argProfC_mkArgC_local]
      exact ⟨hpU.1.trans_le hρ₄c, lt_of_lt_of_le hXnorm hR₀c⟩
    have hnear := hshiftLin (mkArgC (argOrdC p) X 0) hbox
    have hnearlt : ‖shift (mkArgC (argOrdC p) X 0)-1‖ < δ := by
      calc
        ‖shift (mkArgC (argOrdC p) X 0)-1‖ ≤ Ks*‖X‖ := by
          simpa only [argProfC_mkArgC_local] using hnear
        _ < Ks*R₀ := mul_lt_mul_of_pos_left hXnorm hKs
        _ ≤ δ/2 := by simpa [R₀] using hlogR₀
        _ < δ := by linarith
    have hnearHalf : ‖shift (mkArgC (argOrdC p) X 0)-1‖ ≤ 1/2 := by
      calc
        ‖shift (mkArgC (argOrdC p) X 0)-1‖ ≤ Ks*‖X‖ := by
          simpa only [argProfC_mkArgC_local] using hnear
        _ ≤ Ks*R₀ := mul_le_mul_of_nonneg_left (le_of_lt hXnorm) hKs.le
        _ ≤ 1/8 := by simpa [R₀] using hKsR₀
        _ ≤ 1/2 := by norm_num
    have hlog : ‖Complex.log (shift (mkArgC (argOrdC p) X 0))‖ ≤ Real.log 2/(A+1) := by
      have hdist : dist (shift (mkArgC (argOrdC p) X 0)) 1 < δ := by
        rw [dist_eq_norm]
        exact hnearlt
      have hcont := hδmap hdist
      simpa [dist_eq_norm, Complex.log_one] using (le_of_lt hcont)
    have hs0 : shift (mkArgC (argOrdC p) X 0) ≠ 0 := by
      have hmem := Complex.mem_slitPlane_of_norm_lt_one
        (z := shift (mkArgC (argOrdC p) X 0)-1) (by linarith [hnearHalf])
      exact (Complex.mem_slitPlane_iff_arg.mp (by simpa [sub_add_cancel] using hmem)).2
    let u : ℝ := -((a j : ℚ) : ℝ)
    have huCast : (u : ℂ) = -((a j : ℚ) : ℂ) := by
      dsimp [u]
      push_cast
      rfl
    have hpow := cpow_norm_le_two_of_log_bound (u := u) hnearHalf hs0 hA
      (by simpa [u, abs_neg] using haQ j) hlog
    rw [huCast] at hpow
    exact hpow
  have hFmaps : ∀ p ∈ U, ∀ X ∈ Metric.ball (0 : ComplexSpace r) R₀,
      ‖F p X‖ ≤ R₁ := by
    intro p hp X hX
    have hY : ‖argProfC p‖ < 2*ρ₆ := hp.2
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
    intro j
    have h := hpowSmall p hp X hX j
    have hyj : ‖argProfC p j‖ ≤ ‖argProfC p‖ := norm_le_pi_norm _ _
    dsimp [F]
    rw [norm_mul]
    calc
      ‖argProfC p j‖ * ‖shift (mkArgC (argOrdC p) X 0) ^ (-((a j : ℚ) : ℂ))‖ ≤
          ‖argProfC p j‖ * 2 := mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ ≤ 2*‖argProfC p‖ := by nlinarith [hyj]
      _ ≤ 4*ρ₆ := by nlinarith [hY]
  have hFmaps' : ∀ p ∈ U, ∀ X ∈ Metric.ball (0 : ComplexSpace r) R₀,
      ‖F p X - 0‖ ≤ R₁ := by simpa using hFmaps
  have hF_lip : ∀ p ∈ U, ∀ X ∈ Metric.ball (0 : ComplexSpace r) R₀,
      ∀ X' ∈ Metric.ball (0 : ComplexSpace r) R₀,
      ‖F p X - F p X'‖ ≤ ‖X-X'‖/2 := by
    intro p hp X hX X' hX'
    have hprofBound : ‖argProfC p‖ < 2*ρ₆ := hp.2
    -- The scalar estimate below is proved coordinatewise for each profile exponent.
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
    intro j
    let g : ComplexSpace r → ℂ := fun V =>
      shift (mkArgC (argOrdC p) V 0) ^ (-((a j : ℚ) : ℂ))
    have harg : AnalyticOnNhd ℂ (fun V : ComplexSpace r => mkArgC (argOrdC p) V 0)
        (Metric.ball (0 : ComplexSpace r) ρc) := by
      apply AnalyticOnNhd.pi
      intro i
      refine Fin.addCases (fun m => ?_) (fun m => ?_) i
      · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
        · simp only [mkArgC, Fin.append_left, Fin.append_left]
          exact analyticOnNhd_const
        · simp only [mkArgC, Fin.append_left, Fin.append_right]
          exact (ContinuousLinearMap.proj (R := ℂ) j).analyticOnNhd
            (Metric.ball (0 : ComplexSpace r) ρc)
      · simp only [mkArgC, Fin.append_right]
        exact analyticOnNhd_const
    have hargMaps : MapsTo (fun V : ComplexSpace r => mkArgC (argOrdC p) V 0)
        (Metric.ball (0 : ComplexSpace r) ρc) (baseBoxC (complexify ω₀) ρc) := by
      intro V hV
      change ‖argOrdC (mkArgC (argOrdC p) V 0) - complexify ω₀‖ < ρc ∧
        ‖argProfC (mkArgC (argOrdC p) V 0)‖ < ρc
      rw [argOrdC_mkArgC_local, argProfC_mkArgC_local]
      exact ⟨hp.1.trans_le hρ₄c, by simpa [mem_ball, dist_zero_right] using hV⟩
    have hshiftV := hshiftAnal.comp harg hargMaps
    have hslitV : ∀ V ∈ Metric.ball (0 : ComplexSpace r) ρc,
        shift (mkArgC (argOrdC p) V 0) ∈ Complex.slitPlane := by
      intro V hV
      have hnear := hshiftLin (mkArgC (argOrdC p) V 0) (hargMaps hV)
      have hlt : ‖shift (mkArgC (argOrdC p) V 0)-1‖ < 1 := by
        calc ‖shift (mkArgC (argOrdC p) V 0)-1‖ ≤ Ks*‖V‖ := by
              simpa only [argProfC_mkArgC_local] using hnear
          _ < Ks*ρc := mul_lt_mul_of_pos_left (by simpa [mem_ball, dist_zero_right] using hV) hKs
          _ ≤ 1/2 := hKsρ
          _ < 1 := by norm_num
      have hmem := Complex.mem_slitPlane_of_norm_lt_one
        (z := shift (mkArgC (argOrdC p) V 0)-1) hlt
      simpa [sub_add_cancel] using hmem
    have hgan : AnalyticOnNhd ℂ g (Metric.ball (0 : ComplexSpace r) ρc) := by
      dsimp [g]
      exact hshiftV.cpow analyticOnNhd_const hslitV
    have hgbd : ∀ V ∈ Metric.ball (0 : ComplexSpace r) ρc, ‖g V‖ ≤ C₀ := by
      intro V hV
      have hnear := hshiftLin (mkArgC (argOrdC p) V 0) (hargMaps hV)
      have hnearhalf : ‖shift (mkArgC (argOrdC p) V 0)-1‖ ≤ 1/2 := by
        calc ‖shift (mkArgC (argOrdC p) V 0)-1‖ ≤ Ks*‖V‖ := by
              simpa only [argProfC_mkArgC_local] using hnear
          _ ≤ Ks*ρc := mul_le_mul_of_nonneg_left
              (le_of_lt (by simpa [mem_ball, dist_zero_right] using hV)) hKs.le
          _ ≤ 1/2 := hKsρ
      let u : ℝ := -((a j : ℚ) : ℝ)
      have hcast : (u : ℂ) = -((a j : ℚ) : ℂ) := by
        dsimp [u]
        push_cast
        rfl
      have hpow := cpow_norm_le_exp_abs_near_one (u := u) hnearhalf
      have hu : |(-((a j : ℚ) : ℝ))| ≤ A := by
        simpa [abs_neg] using haQ j
      change ‖shift (mkArgC (argOrdC p) V 0) ^ (-((a j : ℚ) : ℂ))‖ ≤ C₀
      have hpow' : ‖shift (mkArgC (argOrdC p) V 0) ^ (-((a j : ℚ) : ℂ))‖ ≤
          Real.exp |u| := by
        calc
          ‖shift (mkArgC (argOrdC p) V 0) ^ (-((a j : ℚ) : ℂ))‖ =
              ‖shift (mkArgC (argOrdC p) V 0) ^ (u : ℂ)‖ := by rw [← hcast]
          _ ≤ Real.exp |u| := hpow
      have hu' : |u| ≤ A := by simpa [u] using hu
      calc
        ‖shift (mkArgC (argOrdC p) V 0) ^ (-((a j : ℚ) : ℂ))‖ ≤ Real.exp |u| := hpow'
        _ ≤ Real.exp A := Real.exp_le_exp.mpr hu'
        _ = C₀ := rfl
    have hXhalf : X ∈ Metric.ball (0 : ComplexSpace r) (ρc/2) := by
      rw [mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (le_of_lt (by simpa [mem_ball, dist_zero_right] using hX))
        (by nlinarith [hR₀half])
    have hXX' : ‖X'-X‖ < ρc/2 := by
      have hxnorm : ‖X‖ < R₀ := by simpa [mem_ball, dist_zero_right] using hX
      have hxn' : ‖X'‖ < R₀ := by simpa [mem_ball, dist_zero_right] using hX'
      calc
        ‖X'-X‖ ≤ ‖X'‖+‖X‖ := norm_sub_le _ _
        _ < R₀+R₀ := add_lt_add hxn' hxnorm
        _ < ρc/2 := by dsimp [R₀]; nlinarith [hR₀half]
    have hGdiff := hgan.differentiableOn
    have hGlip := norm_sub_le_of_bounded_holomorphic hρc hGdiff hgbd hXhalf hXX'
    have hcoeff : (4*C₀/ρc)*‖argProfC p‖ ≤ 1/2 := by
      have hnum : 8*C₀*ρ₆ ≤ ρc/4 := by
        calc 8*C₀*ρ₆ ≤ 8*C₀*(ρc/(32*C₀)) :=
                  mul_le_mul_of_nonneg_left hρ₆C (by positivity)
          _ = ρc/4 := by field_simp; norm_num
      calc
        (4*C₀/ρc)*‖argProfC p‖ ≤ (4*C₀/ρc)*(2*ρ₆) :=
          mul_le_mul_of_nonneg_left (le_of_lt hprofBound) (by positivity)
        _ = (8*C₀*ρ₆)/ρc := by ring
        _ ≤ (ρc/4)/ρc := div_le_div_of_nonneg_right hnum (by positivity)
        _ = 1/4 := by field_simp
        _ ≤ 1/2 := by norm_num
    have hyj : ‖argProfC p j‖ ≤ ‖argProfC p‖ := norm_le_pi_norm _ _
    dsimp [F, g]
    have hfactor : ‖argProfC p j *
        (shift (mkArgC (argOrdC p) X 0) ^ (-((a j : ℚ) : ℂ))) -
        argProfC p j *
        (shift (mkArgC (argOrdC p) X' 0) ^ (-((a j : ℚ) : ℂ)))‖ =
        ‖argProfC p j‖ * ‖g X - g X'‖ := by
      rw [← mul_sub, norm_mul]
    rw [hfactor]
    calc
      ‖argProfC p j‖ * ‖g X-g X'‖ ≤
          ‖argProfC p j‖ * (4*C₀/ρc*‖X-X'‖) :=
            mul_le_mul_of_nonneg_left (by simpa [norm_sub_rev] using hGlip) (norm_nonneg _)
      _ = (4*C₀/ρc*‖argProfC p j‖) * ‖X-X'‖ := by ring
      _ ≤ (4*C₀/ρc*‖argProfC p‖) * ‖X-X'‖ := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hyj (by positivity)) (norm_nonneg _)
      _ ≤ (1/2) * ‖X-X'‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
      _ = ‖X-X'‖/2 := by ring
  have hrealF : ∀ p ∈ U, ∀ X ∈ Metric.ball (0 : ComplexSpace r) R₀,
      (∀ i, (p i).im = 0) → (∀ j, (X j).im = 0) →
      ∀ j, (F p X j).im = 0 := by
    intro p hp X hX hpReal hXReal j
    let w := mkArgC (argOrdC p) X 0
    let x : Space (k+r+1) := fun i => (w i).re
    have hwim : ∀ i, (w i).im = 0 := by
      intro i
      unfold w
      refine Fin.addCases (fun m => ?_) (fun m => ?_) i
      · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
        · simpa [mkArgC, argOrdC] using hpReal (Fin.castAdd 1 (Fin.castAdd r l))
        · simpa [mkArgC] using hXReal j
      · simp [mkArgC]
    have hwcx : complexify x = w := by
      simpa [x] using complexify_re_of_im_zero w hwim
    have hwBase : w ∈ baseBoxC (complexify ω₀) ρc := by
      have hpU : ‖argOrdC p - complexify ω₀‖ < ρ₄ ∧ ‖argProfC p‖ < 2*ρ₆ := hp
      have hXnorm : ‖X‖ < R₀ := by simpa [mem_ball, dist_zero_right] using hX
      change ‖argOrdC (mkArgC (argOrdC p) X 0) - complexify ω₀‖ < ρc ∧
        ‖argProfC (mkArgC (argOrdC p) X 0)‖ < ρc
      rw [argOrdC_mkArgC_local, argProfC_mkArgC_local]
      exact ⟨hpU.1.trans_le hρ₄c, lt_of_lt_of_le hXnorm hR₀c⟩
    have hsreal : (shift w).im = 0 := by
      have h := hshiftReal x (by simpa [hwcx] using hwBase)
      simpa [hwcx] using h
    have hnear : ‖shift w - 1‖ ≤ Ks*‖X‖ := by
      have h := hshiftLin w hwBase
      simpa only [w, argProfC_mkArgC_local] using h
    have hXnorm : ‖X‖ < R₀ := by simpa [mem_ball, dist_zero_right] using hX
    have hnearlt : ‖shift w - 1‖ < 1 := by
      calc ‖shift w - 1‖ ≤ Ks*‖X‖ := hnear
        _ < Ks*R₀ := mul_lt_mul_of_pos_left hXnorm hKs
        _ ≤ 1/8 := by simpa [R₀] using hKsR₀
        _ < 1 := by norm_num
    have hsreal' : shift w = ((shift w).re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa [hsreal]
    have hsabs : |(shift w).re - 1| < 1 := by
      have h := hnearlt
      rw [hsreal'] at h
      norm_cast at h
    have hspos : 0 < (shift w).re := by
      have hlt := (abs_lt.mp hsabs).1
      linarith
    let u : ℝ := -((a j : ℚ) : ℝ)
    have hpowcast : (u : ℂ) = -((a j : ℚ) : ℂ) := by
      dsimp [u]
      push_cast
      rfl
    have hpowU : shift w ^ (u : ℂ) =
        (((shift w).re ^ (-((a j : ℚ) : ℝ)) : ℝ) : ℂ) := by
      calc
        shift w ^ (u : ℂ) = ((shift w).re : ℂ) ^ (u : ℂ) :=
              congrArg (fun z : ℂ => z ^ (u : ℂ)) hsreal'
        _ = (((shift w).re ^ (-((a j : ℚ) : ℝ)) : ℝ) : ℂ) :=
              (Complex.ofReal_cpow hspos.le u).symm
    have hpow : shift w ^ (-((a j : ℚ) : ℂ)) =
        (((shift w).re ^ (-((a j : ℚ) : ℝ)) : ℝ) : ℂ) := by
      simpa only [← hpowcast] using hpowU
    have hYreal : (argProfC p j) = ((argProfC p j).re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa [argProfC] using hpReal (Fin.castAdd 1 (Fin.natAdd k j))
    dsimp [F]
    rw [hpow, hYreal]
    simp
  have hFcongr : ∀ p p',
      (argOrdC p = argOrdC p' ∧ argProfC p = argProfC p') →
      ∀ X, F p X = F p' X := by
    intro p p' hp X
    funext j
    have hshiftEq : shift (mkArgC (argOrdC p) X 0) =
        shift (mkArgC (argOrdC p') X 0) := by
      apply hread
      · simp only [argOrdC_mkArgC_local, hp.1]
      · simp only [argProfC_mkArgC_local]
    simp [F, hp.2, hshiftEq]
  obtain ⟨Ψ, hΨanalytic, hΨcongr, hΨfixed, hΨreal⟩ :=
    exists_analytic_fixedPoint_pi hU (c := (0 : ComplexSpace r))
      (R₀ := R₀) (R₁ := R₁) hR₁nonneg hR₁R₀ hFanalytic hFmaps' hF_lip
      (fun p p' => argOrdC p = argOrdC p' ∧ argProfC p = argProfC p')
      hFcongr hrealF (by intro j; simp)
  have hΨnorm : ∀ p ∈ U, ‖Ψ p‖ ≤ 2*‖argProfC p‖ := by
    intro p hp
    have hfix := (hΨfixed p hp).1
    have hball : Ψ p ∈ Metric.ball (0 : ComplexSpace r) R₀ := by
      rw [mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (by simpa using (hΨfixed p hp).2) (by dsimp [R₀,R₁]; linarith)
    rw [hfix]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
    intro j
    have hpj : ‖argProfC p j‖ ≤ ‖argProfC p‖ := norm_le_pi_norm _ _
    dsimp [F]
    rw [norm_mul]
    calc
      ‖argProfC p j‖ * ‖shift (mkArgC (argOrdC p) (Ψ p) 0) ^ (-((a j : ℚ) : ℂ))‖ ≤
          ‖argProfC p j‖*2 := mul_le_mul_of_nonneg_left
            (hpowSmall p hp (Ψ p) hball j) (norm_nonneg _)
      _ ≤ 2*‖argProfC p‖ := by nlinarith [hpj]
  refine ⟨Ψ, ?_, hΨanalytic, ?_, ?_, ?_, ?_⟩
  · intro w w' hOrd hProf
    exact hΨcongr w w' ⟨hOrd,hProf⟩
  · intro w hOrd hProf
    exact hΨnorm w ⟨hOrd,hProf⟩
  · intro w hOrd hProf hzero j hb
    rw [(hΨfixed w ⟨hOrd,hProf⟩).1]
    simp [F, hzero j hb]
  · intro w hw hsmall
    let X : ComplexSpace r := argProfC w
    let Y : ComplexSpace r := fun j =>
      argProfC w j * shift w ^ ((a j : ℚ) : ℂ)
    let q : ComplexSpace (k+r+1) := mkArgC (argOrdC w) Y 0
    have hwc : w ∈ baseBoxC (complexify ω₀) ρc :=
      ⟨hw.1.trans_le hρ₄c, hw.2.trans_le hρ₄c⟩
    have hnear : ‖shift w - 1‖ ≤ Ks*‖argProfC w‖ := hshiftLin w hwc
    have hnearhalf : ‖shift w - 1‖ ≤ 1/2 := by
      have hstrict : ‖shift w - 1‖ < 1/2 := by
        calc
        ‖shift w - 1‖ ≤ Ks*‖argProfC w‖ := hnear
        _ < Ks*ρc := mul_lt_mul_of_pos_left
          (lt_of_lt_of_le hw.2 hρ₄c) hKs
        _ ≤ 1/2 := hKsρ
      exact hstrict.le
    have hpowBound : ∀ j, ‖shift w ^ ((a j : ℚ) : ℂ)‖ ≤ C₀ := by
      intro j
      let u : ℝ := ((a j : ℚ) : ℝ)
      have huCast : (u : ℂ) = ((a j : ℚ) : ℂ) := by
        dsimp [u]
      have hu : |u| ≤ A := by simpa [u] using haQ j
      have hp := cpow_norm_le_exp_abs_near_one (u := u) hnearhalf
      have hp' : ‖shift w ^ ((a j : ℚ) : ℂ)‖ ≤ Real.exp |u| := by
        calc
          ‖shift w ^ ((a j : ℚ) : ℂ)‖ = ‖shift w ^ (u : ℂ)‖ := by rw [← huCast]
          _ ≤ Real.exp |u| := hp
      calc
        ‖shift w ^ ((a j : ℚ) : ℂ)‖ ≤ Real.exp |u| := hp'
        _ ≤ Real.exp A := Real.exp_le_exp.mpr hu
        _ = C₀ := rfl
    have hYnorm : ‖Y‖ ≤ C₀*‖X‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
      intro j
      dsimp [Y, X]
      rw [norm_mul]
      calc
        ‖argProfC w j‖*‖shift w ^ ((a j : ℚ) : ℂ)‖ ≤
            ‖argProfC w j‖*C₀ := mul_le_mul_of_nonneg_left (hpowBound j) (norm_nonneg _)
        _ ≤ ‖argProfC w‖*C₀ := mul_le_mul_of_nonneg_right
            (norm_le_pi_norm _ _) (by positivity)
        _ = C₀*‖argProfC w‖ := by ring
    have hYsmall : ‖Y‖ < ρ₆ := by
      calc
        ‖Y‖ ≤ C₀*‖X‖ := hYnorm
        _ < C₀*(ρ₆/C₀) := mul_lt_mul_of_pos_left hsmall hC₀pos
        _ = ρ₆ := by field_simp
    have hq : q ∈ {z | ‖argOrdC z - complexify ω₀‖ < ρ₄ ∧ ‖argProfC z‖ < 2*ρ₆} := by
      change ‖argOrdC (mkArgC (argOrdC w) Y 0) - complexify ω₀‖ < ρ₄ ∧
        ‖argProfC (mkArgC (argOrdC w) Y 0)‖ < 2*ρ₆
      rw [argOrdC_mkArgC_local, argProfC_mkArgC_local]
      exact ⟨hw.1, lt_trans hYsmall (by nlinarith [hρ₆])⟩
    have hqOrd : argOrdC q = argOrdC w := by
      simpa [q] using argOrdC_mkArgC_local (argOrdC w) Y 0
    have hqProf : argProfC q = Y := by
      simpa [q] using argProfC_mkArgC_local (argOrdC w) Y 0
    have hshiftEqX : shift (mkArgC (argOrdC w) X 0) = shift w := by
      apply hread _ _
        (argOrdC_mkArgC_local (argOrdC w) X 0)
        (by simpa [X] using argProfC_mkArgC_local (argOrdC w) X 0)
    have hs0 : shift w ≠ 0 := by
      intro heq
      have : ‖(0 : ℂ)-1‖ ≤ 1/2 := by simpa [heq] using hnearhalf
      norm_num at this
    have hpowInv : ∀ j,
        shift w ^ ((a j : ℚ) : ℂ) * shift w ^ (-((a j : ℚ) : ℂ)) = 1 := by
      intro j
      rw [← Complex.cpow_add _ _ hs0]
      simp
    have hfixX : F q X = X := by
      funext j
      dsimp [F]
      change argProfC q j * shift (mkArgC (argOrdC q) X 0) ^
        (-((a j : ℚ) : ℂ)) = X j
      rw [hqProf, hqOrd, hshiftEqX]
      dsimp [Y, X]
      calc
        argProfC w j * shift w ^ ((a j : ℚ) : ℂ) * shift w ^ (-((a j : ℚ) : ℂ)) =
            argProfC w j *
              (shift w ^ ((a j : ℚ) : ℂ) * shift w ^ (-((a j : ℚ) : ℂ))) := by ring
        _ = argProfC w j := by rw [hpowInv j, mul_one]
    have hΨball : Ψ q ∈ Metric.ball (0 : ComplexSpace r) R₀ := by
      rw [mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (by simpa using (hΨfixed q hq).2)
        (by dsimp [R₀, R₁]; linarith)
    have hXball : X ∈ Metric.ball (0 : ComplexSpace r) R₀ := by
      rw [mem_ball, dist_zero_right]
      calc
        ‖X‖ < ρ₆/C₀ := hsmall
        _ ≤ ρ₆ := div_le_self (le_of_lt hρ₆) (by linarith)
        _ < R₀ := by dsimp [R₀]; nlinarith [hρ₆]
    have huniq : ‖Ψ q - X‖ ≤ ‖Ψ q - X‖/2 := by
      have hleft : Ψ q = F q (Ψ q) := (hΨfixed q hq).1
      have hvec : Ψ q - X = F q (Ψ q) - F q X := by
        calc
          Ψ q-X = F q (Ψ q)-X := congrArg (fun z : ComplexSpace r => z-X) hleft
          _ = F q (Ψ q)-F q X :=
            (congrArg (fun z : ComplexSpace r => F q (Ψ q)-z) hfixX).symm
      calc
        ‖Ψ q-X‖ = ‖F q (Ψ q)-F q X‖ := congrArg norm hvec
        _ ≤ ‖Ψ q-X‖/2 := hF_lip q hq (Ψ q) hΨball X hXball
    have hzero : ‖Ψ q-X‖ = 0 := by nlinarith [norm_nonneg (Ψ q-X), huniq]
    have heq : Ψ q = X := sub_eq_zero.mp (norm_eq_zero.mp hzero)
    simpa [q, X, Y] using heq
  · intro x hxOrd hxProf j
    exact hΨreal (complexify x) ⟨hxOrd,hxProf⟩ (by intro i; simp [complexify]) j

private theorem analyticOnNhd_coordinate {n : ℕ} {s : Set (ComplexSpace n)} (i : Fin n) :
    AnalyticOnNhd ℂ (fun p : ComplexSpace n => p i) s :=
  (ContinuousLinearMap.proj (R := ℂ) i).analyticOnNhd s

private theorem analyticOnNhd_mkArgC_map {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℂ P] {s : Set P} {k r : ℕ}
    {ω : P → ComplexSpace k} {X : P → ComplexSpace r}
    (hω : AnalyticOnNhd ℂ ω s) (hX : AnalyticOnNhd ℂ X s) :
    AnalyticOnNhd ℂ (fun p => mkArgC (ω p) (X p) 0) s := by
  apply AnalyticOnNhd.pi
  intro i
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · simp only [mkArgC, Fin.append_left]
    refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp only [Fin.append_left]
      exact (analyticOnNhd_pi_iff.mp hω) l
    · simp only [Fin.append_right]
      exact (analyticOnNhd_pi_iff.mp hX) j
  · simp only [mkArgC, Fin.append_right]
    exact analyticOnNhd_const

private theorem analyticOnNhd_pureMask_local {k r : ℕ} (b : Fin r → ℚ) :
    AnalyticOnNhd ℂ (pureMask b : ComplexSpace (k+r+1) → ComplexSpace (k+r+1)) Set.univ := by
  apply AnalyticOnNhd.pi
  intro i
  simp only [pureMask]
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · simp only [mkArgC, Fin.append_left]
    refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp only [Fin.append_left]
      exact analyticOnNhd_coordinate (Fin.castAdd 1 (Fin.castAdd r l))
    · simp only [Fin.append_right]
      by_cases hb : b j = 0
      · simp [hb, argProfC]
        exact analyticOnNhd_coordinate (Fin.castAdd 1 (Fin.natAdd k j))
      · simp [hb]
        exact analyticOnNhd_const
  · simp only [mkArgC, Fin.append_right]
    exact analyticOnNhd_coordinate (Fin.last _)

/- Proof sketch. Let `amax = max |a|` over the finite list. The profile change
`X ↦ Y = (X_j h(ω, X)^{a_j})_j` reads only `(ω, X)` and is tangent to the identity:
`‖h^{a_j} - 1‖ ≤ c (amax) Ks ‖X‖` for `‖h - 1‖ ≤ Ks ‖X‖ ≤ 1/2` (principal powers near `1`).
On `‖ω - ω₀‖ < ρ₄`, `‖Y‖ < 2 ρ₆` (with `ρ₄ ≤ ρc` and `ρ₆` small depending on `Ks`, `amax`, `ρc`)
it has an analytic inverse `X = Ψ(ω, Y)`, `‖Ψ‖ ≤ 2 ‖Y‖`, from the contraction
`X ↦ (Y_j h(ω, X)^{-a_j})_j` (analytic dependence: uniform limit of analytic iterates, or the
holomorphic implicit function theorem plus uniqueness), real for real `(ω, Y)`, and
`Ψ(ω, Y(ω, X)) = X` for `‖X‖ < ρ₆ / C₀`. Define on the open set
`W = {‖ω - ω₀‖ < ρ₄, ‖(slots, δ')‖ < ρ₃, |z| < ρ₃}` (`ρ₃ ≤ ρ₆ e^{-B}`, `B = max |b| · 1`)
`G(ω, slots, δ', z) = (1 + δ') (factorAt E.value (mkArgC ω (Ψ(ω, Ŷ)) 0) /
  diagInput E.value b (mkArgC ω (Ψ(ω, Ŷ)) 0) - 1)` with `Ŷ_j = slots_j e^{b_j z}`.
It is analytic (all arguments in `polyC ω₀ 0 ρ ⊆ E.domain`; `‖F⁰ - 1‖ ≤ 1/2`), bounded by
`M = 2 (2 M₀ + 1)` (`|δ'| < 1`), real on reals, and vanishes when the fast slots vanish: then
`Ψ(ω, Ŷ)` has zero fast part (the shift reads only the pure profiles, so the contraction
preserves `{X_fast = 0}`), hence `factorAt = diagInput`. At a residual argument
`Ŷ = (X_j h^{a_j})_j` so `Ψ = X` and the identity holds. Sizes: `‖X_j h^{a_j}‖ ≤ (3/2)^{amax} ‖X_j‖`,
`‖R / (H₀ h)‖ ≤ Kh ‖X‖ / (mb / 2)`; take `C` the maximum of these constants, `e^{B}` and `1`. -/
set_option maxHeartbeats 0 in
/-- The residual field `G(ω, (Y, Ẽ), γ/w, z) = (1 + γ/w)(F / F⁰ - 1)` of the
annular action form, by inverting the profile change `Y = X h^a`. The radii, the
bound and the size constant depend only on the dimension bound, the finite list
of profile powers and the bounds of the inputs.
Source: 10-terminal.tex:470-517. -/
theorem exists_residual_field (D : ℕ) (Q : Finset (ℚ × ℚ)) (ρ M₀ ρc Kh Ks mb : ℝ)
    (hρ : 0 < ρ) (hM₀ : 0 < M₀) (hρc : 0 < ρc) (hρcρ : ρc ≤ ρ) (hKh : 0 < Kh) (hKs : 0 < Ks)
    (hmb : 0 < mb) (hKsρ : Ks * ρc ≤ 1 / 2) :
    ∃ ρ₄ ρ₃ M C : ℝ, 0 < ρ₄ ∧ ρ₄ ≤ ρc ∧ 0 < ρ₃ ∧ 0 < M ∧ 1 ≤ C ∧
      ∀ (k r : ℕ), k + r + 1 ≤ D → ∀ (a b : Fin r → ℚ), (∀ j, (a j, b j) ∈ Q) →
      ∀ (E : BoundedAnalyticField (k + r + 1)), E.bound ≤ M₀ →
      ∀ (ω₀ : Space k), polyC (complexify ω₀) 0 ρ ⊆ E.domain →
        (∀ w ∈ baseBoxC (complexify ω₀) ρc, ‖diagInput E.value b w - 1‖ ≤ 1 / 2) →
      ∀ (pot rest shift : ComplexSpace (k + r + 1) → ℂ),
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → pot w = pot w') →
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → rest w = rest w') →
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → shift w = shift w') →
        (∀ w, pot w = pot (pureMask b w)) → (∀ w, rest w = rest (pureMask b w)) →
        (∀ w, shift w = shift (pureMask b w)) →
        AnalyticOnNhd ℂ pot (baseBoxC (complexify ω₀) ρc) →
        AnalyticOnNhd ℂ rest (baseBoxC (complexify ω₀) ρc) →
        AnalyticOnNhd ℂ shift (baseBoxC (complexify ω₀) ρc) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρc, ‖pot w‖ ≤ Kh) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρc, ‖rest w‖ ≤ Kh * ‖argProfC w‖) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρc, mb ≤ ‖pot (zeroProfA w)‖) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρc, ‖shift w - 1‖ ≤ Ks * ‖argProfC w‖) →
        (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρc →
          (pot (complexify x)).im = 0 ∧ (rest (complexify x)).im = 0 ∧
            (shift (complexify x)).im = 0) →
        ∃ resid : BoundedAnalyticField (k + (r + 1) + 1), resid.bound = M ∧
          polyC (r := r + 1) (complexify ω₀) 0 ρ₄ ∩
            {w | ‖argProfC w‖ < ρ₃ ∧ ‖w (Fin.last _)‖ < ρ₃} ⊆ resid.domain ∧
          (∀ w ∈ resid.domain,
            (∀ j : Fin r, b j ≠ 0 → argProfC w (Fin.castSucc j) = 0) → resid.value w = 0) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρ₄, ∀ j,
            ‖argProfC w j * shift w ^ ((a j : ℚ) : ℂ)‖ ≤ C * ‖argProfC w j‖) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρ₄, ‖ratioA pot rest shift w‖ ≤ C * ‖argProfC w‖) ∧
          ∀ w ∈ baseBoxC (complexify ω₀) ρ₄, ∀ z : ℂ, ‖argProfC w‖ < ρ₃ / C → ‖z‖ < ρ₃ →
            resid.value (residArg a b pot rest shift w z) =
              (1 + ratioA pot rest shift w) * (factorAt E.value w / diagInput E.value b w - 1) := by
  let B : ℝ := 1 + ∑ q ∈ Q, |((q.2 : ℚ) : ℝ)|
  let eB : ℝ := Real.exp B
  let A : ℝ := ∑ q ∈ Q, |((q.1 : ℚ) : ℝ)|
  let eA : ℝ := Real.exp A
  let M : ℝ := 2*(2*M₀+1)
  have hB : 1 ≤ B := by
    dsimp [B]
    have hs : 0 ≤ ∑ q ∈ Q, |((q.2 : ℚ) : ℝ)| :=
      Finset.sum_nonneg fun q hq => abs_nonneg _
    linarith
  have heB : 1 ≤ eB := by
    dsimp [eB]
    exact Real.one_le_exp_iff.mpr (by linarith)
  have heBpos : 0 < eB := by linarith
  have hA : 0 ≤ A := by
    dsimp [A]
    exact Finset.sum_nonneg fun q hq => abs_nonneg _
  have heA : 0 < eA := by dsimp [eA]; positivity
  have heAge : 1 ≤ eA := by
    dsimp [eA]
    exact Real.one_le_exp_iff.mpr hA
  obtain ⟨ρ₄, ρ₆, C₀, hρ₄, hρ₄c, hρ₆, hρ₆le, hC₀, hInv⟩ :=
    exists_profile_inverse D Q ρc Ks hρc hKs hKsρ
  let ρ₃ : ℝ := min (min 1 (min ρc ρ)) (ρ₆/(8*eB))
  let C : ℝ := max (max 1 (max (eA*eB) (C₀*eB))) (2*Kh/mb)
  have hρ₃ : 0 < ρ₃ := by
    dsimp [ρ₃]
    positivity
  have hρ₃one : ρ₃ ≤ 1 := by dsimp [ρ₃]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hρ₃c : ρ₃ ≤ ρc := by
    dsimp [ρ₃]
    exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ₃ρ : ρ₃ ≤ ρ := by
    dsimp [ρ₃]
    exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ₃inv : ρ₃ ≤ ρ₆/(8*eB) := by dsimp [ρ₃]; exact min_le_right _ _
  have hM : 0 < M := by dsimp [M]; positivity
  have hC : 1 ≤ C := by dsimp [C]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hCpow : eA ≤ C := by
    have hmul : eA ≤ eA*eB := by nlinarith [heB, heA.le]
    dsimp [C]
    exact hmul.trans <| le_trans (le_max_left _ _) <| le_trans (le_max_right _ _) (le_max_left _ _)
  have hCslot : eA*eB ≤ C := by
    dsimp [C]
    exact le_trans (le_max_left _ _) <| le_trans (le_max_right _ _) (le_max_left _ _)
  have hC₀eB : C₀*eB ≤ C := by
    dsimp [C]
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hCratio : 2*Kh/mb ≤ C := by dsimp [C]; exact le_max_right _ _
  have hC₀C : C₀ ≤ C := by
    have hle : C₀ ≤ C₀*eB := by nlinarith [hC₀, heB]
    exact hle.trans hC₀eB
  refine ⟨ρ₄, ρ₃, M, C, hρ₄, hρ₄c, hρ₃, hM, hC, ?_⟩
  intro k r hk a b hQ E hE ω₀ hpoly hdiagNear pot rest shift
  intro hpotRead hrestRead hshiftRead hpotPure hrestPure hshiftPure hpotAnalytic hrestAnalytic
    hshiftAnalytic hpotBound hrestBound hpotLower hshiftBound hreal
  obtain ⟨Ψ, hΨRead, hΨAnalytic, hΨBound, hΨZero, hΨLeft, hΨReal⟩ :=
    hInv k r hk a b hQ ω₀ shift hshiftRead hshiftAnalytic hshiftBound
      (fun x hx => And.right (And.right (hreal x hx)))
  have hBbound : ∀ j, |((b j : ℚ) : ℝ)| ≤ B := by
    intro j
    dsimp [B]
    have hsum := Finset.single_le_sum
      (fun q hq => abs_nonneg ((q.2 : ℚ) : ℝ)) (hQ j)
    linarith
  have hAbound : ∀ j, |((a j : ℚ) : ℝ)| ≤ A := by
    intro j
    dsimp [A]
    exact Finset.single_le_sum
      (fun q hq => abs_nonneg ((q.1 : ℚ) : ℝ)) (hQ j)
  let P := ComplexSpace (k+(r+1)+1)
  let W : Set P := {p | ‖argOrdC p - complexify ω₀‖ < ρ₄ ∧
    ‖argProfC p‖ < ρ₃ ∧ ‖p (Fin.last (k+(r+1)))‖ < ρ₃}
  have hordCont : Continuous (fun p : P => argOrdC p) := by
    apply continuous_pi
    intro i
    exact continuous_apply (Fin.castAdd 1 (Fin.castAdd (r+1) i))
  have hprofCont : Continuous (fun p : P => argProfC p) := by
    apply continuous_pi
    intro i
    exact continuous_apply (Fin.castAdd 1 (Fin.natAdd k i))
  have hstateCont : Continuous (fun p : P => p (Fin.last (k+(r+1)))) :=
    continuous_apply _
  have hW : IsOpen W := by
    have h1 : IsOpen {p : P | ‖argOrdC p - complexify ω₀‖ < ρ₄} :=
      isOpen_Iio.preimage (continuous_norm.comp (hordCont.sub continuous_const))
    have h2 : IsOpen {p : P | ‖argProfC p‖ < ρ₃} :=
      isOpen_Iio.preimage (continuous_norm.comp hprofCont)
    have h3 : IsOpen {p : P | ‖p (Fin.last (k+(r+1)))‖ < ρ₃} :=
      isOpen_Iio.preimage (continuous_norm.comp hstateCont)
    change IsOpen {p : P | ‖argOrdC p - complexify ω₀‖ < ρ₄ ∧
      ‖argProfC p‖ < ρ₃ ∧ ‖p (Fin.last (k+(r+1)))‖ < ρ₃}
    simpa only [Set.setOf_and, and_assoc] using h1.inter (h2.inter h3)
  let slot : P → ComplexSpace r := fun p j => argProfC p (Fin.castSucc j)
  let delta : P → ℂ := fun p => argProfC p (Fin.last r)
  let zfun : P → ℂ := fun p => p (Fin.last (k+(r+1)))
  have hOrdAnalytic : AnalyticOnNhd ℂ (fun p : P => argOrdC p) W := by
    apply AnalyticOnNhd.pi
    intro i
    exact analyticOnNhd_coordinate (Fin.castAdd 1 (Fin.castAdd (r+1) i))
  have hslotAnalytic : AnalyticOnNhd ℂ slot W := by
    apply AnalyticOnNhd.pi
    intro j
    change AnalyticOnNhd ℂ (fun p : P => argProfC p (Fin.castSucc j)) W
    exact analyticOnNhd_coordinate
      (Fin.castAdd 1 (Fin.natAdd k (Fin.castSucc j)))
  have hdeltaAnalytic : AnalyticOnNhd ℂ delta W := by
    dsimp [delta]
    exact analyticOnNhd_coordinate (Fin.castAdd 1 (Fin.natAdd k (Fin.last r)))
  have hzAnalytic : AnalyticOnNhd ℂ zfun W := by
    dsimp [zfun]
    exact analyticOnNhd_coordinate (Fin.last (k+(r+1)))
  let yhat : P → ComplexSpace r := fun p j =>
    slot p j * Complex.exp (((b j : ℚ) : ℂ) * zfun p)
  have hyhatAnalytic : AnalyticOnNhd ℂ yhat W := by
    apply AnalyticOnNhd.pi
    intro j
    have hs : AnalyticOnNhd ℂ (fun p : P => slot p j) W :=
      (analyticOnNhd_pi_iff.mp hslotAnalytic) j
    have hexpArg : AnalyticOnNhd ℂ (fun p : P => ((b j : ℚ) : ℂ) * zfun p) W :=
      analyticOnNhd_const.mul hzAnalytic
    have hexp : AnalyticOnNhd ℂ (fun p : P => Complex.exp (((b j : ℚ) : ℂ) * zfun p)) W :=
      fun p hp => (hexpArg p hp).cexp
    simpa [yhat] using hs.mul hexp
  have hslotNorm : ∀ p, ‖slot p‖ ≤ ‖argProfC p‖ := by
    intro p
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
    intro j
    dsimp [slot]
    exact norm_le_pi_norm _ _
  have hexpBound : ∀ (j : Fin r) (z : ℂ), ‖z‖ < ρ₃ →
      ‖Complex.exp (((b j : ℚ) : ℂ) * z)‖ ≤ eB := by
    intro j z hz
    rw [Complex.norm_exp]
    have hβ : ‖((b j : ℚ) : ℂ)‖ = |((b j : ℚ) : ℝ)| := by simp
    have hre : (((b j : ℚ) : ℂ) * z).re ≤
        ‖((b j : ℚ) : ℂ) * z‖ := le_abs_self _ |>.trans (Complex.abs_re_le_norm _)
    calc
      Real.exp (((b j : ℚ) : ℂ) * z).re ≤ Real.exp ‖((b j : ℚ) : ℂ) * z‖ :=
        Real.exp_le_exp.mpr hre
      _ = Real.exp (|((b j : ℚ) : ℝ)| * ‖z‖) := by rw [norm_mul, hβ]
      _ ≤ Real.exp B := by
        apply Real.exp_le_exp.mpr
        have hzb : ‖z‖ ≤ 1 := le_trans (le_of_lt hz) hρ₃one
        nlinarith [hBbound j, abs_nonneg ((b j : ℚ) : ℝ), norm_nonneg z]
      _ = eB := rfl
  have hyhatSmall : ∀ p ∈ W, ‖yhat p‖ < ρ₆/8 := by
    intro p hp
    have hprof : ‖argProfC p‖ < ρ₃ := hp.2.1
    have hmul : ‖yhat p‖ ≤ eB*‖slot p‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
      intro j
      have hslot : ‖slot p j‖ ≤ ‖slot p‖ := norm_le_pi_norm _ _
      rw [norm_mul]
      calc
        ‖slot p j‖ * ‖Complex.exp (((b j : ℚ) : ℂ) * zfun p)‖ ≤
            ‖slot p j‖*eB := mul_le_mul_of_nonneg_left
              (hexpBound j (zfun p) hp.2.2) (norm_nonneg _)
        _ ≤ ‖slot p‖*eB := mul_le_mul_of_nonneg_right hslot (by positivity)
        _ = eB*‖slot p‖ := by ring
    calc
      ‖yhat p‖ ≤ eB*‖slot p‖ := hmul
      _ ≤ eB*‖argProfC p‖ := mul_le_mul_of_nonneg_left (hslotNorm p) heBpos.le
      _ < eB*ρ₃ := mul_lt_mul_of_pos_left hprof heBpos
      _ ≤ ρ₆/8 := by
        calc
          eB*ρ₃ ≤ eB*(ρ₆/(8*eB)) := mul_le_mul_of_nonneg_left hρ₃inv heBpos.le
          _ = ρ₆/8 := by field_simp
  let qmap : P → ComplexSpace (k+r+1) := fun p =>
    mkArgC (argOrdC p) (yhat p) 0
  have hqmapAnalytic : AnalyticOnNhd ℂ qmap W :=
    analyticOnNhd_mkArgC_map hOrdAnalytic hyhatAnalytic
  have hqmap : ∀ p ∈ W,
      ‖argOrdC (qmap p)-complexify ω₀‖ < ρ₄ ∧ ‖argProfC (qmap p)‖ < 2*ρ₆ := by
    intro p hp
    change ‖argOrdC (mkArgC (argOrdC p) (yhat p) 0)-complexify ω₀‖ < ρ₄ ∧
      ‖argProfC (mkArgC (argOrdC p) (yhat p) 0)‖ < 2*ρ₆
    rw [argOrdC_mkArgC_local,argProfC_mkArgC_local]
    exact ⟨hp.1, lt_trans (hyhatSmall p hp) (by nlinarith [hρ₆])⟩
  have hqmapMaps : MapsTo qmap W
      {q | ‖argOrdC q - complexify ω₀‖ < ρ₄ ∧ ‖argProfC q‖ < 2*ρ₆} := by
    intro p hp
    exact hqmap p hp
  let Xmap : P → ComplexSpace r := fun p => Ψ (qmap p)
  have hXmapAnalytic : AnalyticOnNhd ℂ Xmap W := by
    exact hΨAnalytic.comp hqmapAnalytic hqmapMaps
  let baseArg : P → ComplexSpace (k+r+1) := fun p => mkArgC (argOrdC p) (Xmap p) 0
  have hbaseArgAnalytic : AnalyticOnNhd ℂ baseArg W :=
    analyticOnNhd_mkArgC_map hOrdAnalytic hXmapAnalytic
  have hXmapSmall : ∀ p ∈ W, ‖Xmap p‖ < ρ₆/4 := by
    intro p hp
    rcases hqmap p hp with ⟨hord, hprof⟩
    have h := hΨBound (qmap p) hord hprof
    have hy := hyhatSmall p hp
    have h' : ‖Xmap p‖ ≤ 2*‖yhat p‖ := by
      simpa [Xmap, qmap, argProfC_mkArgC_local] using h
    calc ‖Xmap p‖ ≤ 2*‖yhat p‖ := h'
      _ < 2*(ρ₆/8) := by nlinarith [hy]
      _ = ρ₆/4 := by ring
  have hbaseArgPoly : ∀ p ∈ W, baseArg p ∈ polyC (complexify ω₀) 0 ρ := by
    intro p hp
    have hOrd := hp.1
    have hProf := hXmapSmall p hp
    change ‖argOrdC (mkArgC (argOrdC p) (Xmap p) 0)-complexify ω₀‖ < ρ ∧
      ‖argProfC (mkArgC (argOrdC p) (Xmap p) 0)‖ < ρ ∧
      ‖mkArgC (argOrdC p) (Xmap p) 0 (Fin.last _) - 0‖ < ρ
    rw [argOrdC_mkArgC_local, argProfC_mkArgC_local]
    simp only [lastC_mkArgC_local]
    refine ⟨hOrd.trans_le (hρ₄c.trans hρcρ), ?_, ?_⟩
    · exact hProf.trans_le (by linarith [hρ₆le.trans hρcρ])
    · simpa using hρ
  have hbaseArgBase : ∀ p ∈ W, baseArg p ∈ baseBoxC (complexify ω₀) ρc := by
    intro p hp
    have hOrd := hp.1.trans_le hρ₄c
    have hProf := hXmapSmall p hp
    change ‖argOrdC (mkArgC (argOrdC p) (Xmap p) 0)-complexify ω₀‖ < ρc ∧
      ‖argProfC (mkArgC (argOrdC p) (Xmap p) 0)‖ < ρc
    rw [argOrdC_mkArgC_local, argProfC_mkArgC_local]
    exact ⟨hOrd, hProf.trans_le (by linarith [hρ₆le])⟩
  have hbaseArgDomain : MapsTo baseArg W E.domain := by
    intro p hp
    exact hpoly (hbaseArgPoly p hp)
  have hactualAnalytic : AnalyticOnNhd ℂ (fun p => E.value (baseArg p)) W :=
    E.analytic.comp hbaseArgAnalytic hbaseArgDomain
  have hactualBound : ∀ p ∈ W, ‖E.value (baseArg p)‖ ≤ M₀ := by
    intro p hp
    exact (E.bounded (baseArg p) (hbaseArgDomain hp)).trans hE
  have hactualFact : ∀ p, factorAt E.value (baseArg p) = E.value (baseArg p) := by
    intro p
    simp [factorAt, baseArg, argOrdC_mkArgC_local, argProfC_mkArgC_local]
  let diagProf : P → ComplexSpace r := fun p j => if b j = 0 then Xmap p j else 0
  have hdiagProfAnalytic : AnalyticOnNhd ℂ diagProf W := by
    apply AnalyticOnNhd.pi
    intro j
    by_cases hb : b j = 0
    · simpa [diagProf, hb] using (analyticOnNhd_pi_iff.mp hXmapAnalytic) j
    · simp [diagProf, hb]
      exact analyticOnNhd_const
  have hdiagProfNorm : ∀ p, ‖diagProf p‖ ≤ ‖Xmap p‖ := by
    intro p
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
    intro j
    by_cases hb : b j = 0
    · simp [diagProf, hb]
      exact norm_le_pi_norm _ _
    · simp [diagProf, hb]
  let diagArg : P → ComplexSpace (k+r+1) := fun p => mkArgC (argOrdC p) (diagProf p) 0
  have hdiagArgAnalytic : AnalyticOnNhd ℂ diagArg W :=
    analyticOnNhd_mkArgC_map hOrdAnalytic hdiagProfAnalytic
  have hdiagArgPoly : ∀ p ∈ W, diagArg p ∈ polyC (complexify ω₀) 0 ρ := by
    intro p hp
    have hOrd := hp.1
    have hProf : ‖diagProf p‖ ≤ ‖Xmap p‖ := hdiagProfNorm p
    have hX := hXmapSmall p hp
    change ‖argOrdC (mkArgC (argOrdC p) (diagProf p) 0)-complexify ω₀‖ < ρ ∧
      ‖argProfC (mkArgC (argOrdC p) (diagProf p) 0)‖ < ρ ∧
      ‖mkArgC (argOrdC p) (diagProf p) 0 (Fin.last _) - 0‖ < ρ
    rw [argOrdC_mkArgC_local, argProfC_mkArgC_local]
    simp only [lastC_mkArgC_local]
    refine ⟨hOrd.trans_le (hρ₄c.trans hρcρ), ?_, ?_⟩
    · exact lt_of_le_of_lt hProf (hX.trans_le (by linarith [hρ₆le.trans hρcρ]))
    · simpa using hρ
  have hdiagArgDomain : MapsTo diagArg W E.domain := by
    intro p hp
    exact hpoly (hdiagArgPoly p hp)
  have hdiagAnalytic : AnalyticOnNhd ℂ (fun p => E.value (diagArg p)) W :=
    E.analytic.comp hdiagArgAnalytic hdiagArgDomain
  have hmaskArg : ∀ p, pureMask b (baseArg p) = diagArg p := by
    intro p
    have hOrdBase : argOrdC (baseArg p) = argOrdC p := by
      dsimp [baseArg]
      exact argOrdC_mkArgC_local _ _ _
    have hProfBase : argProfC (baseArg p) = Xmap p := by
      dsimp [baseArg]
      exact argProfC_mkArgC_local _ _ _
    have hLastBase : baseArg p (Fin.last _) = 0 := by
      dsimp [baseArg]
      exact lastC_mkArgC_local _ _ _
    change mkArgC (argOrdC (baseArg p))
      (fun j => if b j = 0 then argProfC (baseArg p) j else 0)
      (baseArg p (Fin.last _)) = mkArgC (argOrdC p) (diagProf p) 0
    rw [hOrdBase, hProfBase, hLastBase]
  have hfactorDiag : ∀ p, factorAt E.value (diagArg p) = E.value (diagArg p) := by
    intro p
    simp [factorAt, diagArg, argOrdC_mkArgC_local, argProfC_mkArgC_local]
  have hdiagEq : ∀ p, diagInput E.value b (baseArg p) = E.value (diagArg p) := by
    intro p
    change factorAt E.value (pureMask b (baseArg p)) = E.value (diagArg p)
    rw [hmaskArg p]
    exact hfactorDiag p
  have hdiagNear : ∀ p ∈ W, ‖E.value (diagArg p)-1‖ ≤ 1/2 := by
    intro p hp
    rw [← hdiagEq p]
    exact hdiagNear (baseArg p) (hbaseArgBase p hp)
  have hdiagNe : ∀ p ∈ W, E.value (diagArg p) ≠ 0 := by
    intro p hp hzero
    have h := hdiagNear p hp
    rw [hzero] at h
    norm_num at h
  have hratioAnalytic : AnalyticOnNhd ℂ
      (fun p => E.value (baseArg p) / E.value (diagArg p)) W :=
    hactualAnalytic.div hdiagAnalytic hdiagNe
  let G : P → ℂ := fun p => (1+delta p) *
    (E.value (baseArg p) / E.value (diagArg p) - 1)
  have hGanalytic : AnalyticOnNhd ℂ G W := by
    have houter : AnalyticOnNhd ℂ (fun p => 1 + delta p) W := analyticOnNhd_const.add hdeltaAnalytic
    have hinner : AnalyticOnNhd ℂ
      (fun p => E.value (baseArg p)/E.value (diagArg p)-1) W :=
      hratioAnalytic.sub analyticOnNhd_const
    simpa [G] using houter.mul hinner
  have hdiagLower : ∀ p ∈ W, 1/2 ≤ ‖E.value (diagArg p)‖ := by
    intro p hp
    have hnear := hdiagNear p hp
    have htriangle : 1-‖E.value (diagArg p)‖ ≤
        ‖E.value (diagArg p)-1‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (E.value (diagArg p))
      simpa [norm_one, norm_sub_rev] using h
    linarith
  have hdiagNonzero : ∀ p ∈ W, E.value (diagArg p) ≠ 0 := by
    intro p hp hzero
    have h := hdiagLower p hp
    rw [hzero, norm_zero] at h
    norm_num at h
  have hGbound : ∀ p ∈ W, ‖G p‖ ≤ M := by
    intro p hp
    have hδ : ‖delta p‖ ≤ ‖argProfC p‖ := by
      dsimp [delta]
      exact norm_le_pi_norm (argProfC p) (Fin.last r)
    have hδ1 : ‖1 + delta p‖ ≤ 2 := by
      calc
        ‖1 + delta p‖ ≤ ‖(1:ℂ)‖ + ‖delta p‖ := norm_add_le _ _
        _ ≤ 1+ρ₃ := by rw [norm_one]; exact add_le_add le_rfl (hδ.trans (le_of_lt hp.2.1))
        _ ≤ 2 := by linarith [hρ₃one]
    have hactual := hactualBound p hp
    have hdenInv : ‖E.value (diagArg p)‖⁻¹ ≤ 2 := by
      have hdenpos : 0 < ‖E.value (diagArg p)‖ :=
        lt_of_lt_of_le (by norm_num) (hdiagLower p hp)
      have hmul : (1:ℝ) ≤ 2*‖E.value (diagArg p)‖ := by nlinarith [hdiagLower p hp]
      have h := (mul_inv_le_iff₀ hdenpos).2 hmul
      simpa using h
    have hquot : ‖E.value (baseArg p) / E.value (diagArg p)‖ ≤ 2*M₀ := by
      rw [norm_div, div_eq_mul_inv]
      calc
        ‖E.value (baseArg p)‖ * ‖E.value (diagArg p)‖⁻¹ ≤ M₀*‖E.value (diagArg p)‖⁻¹ :=
          mul_le_mul_of_nonneg_right hactual (by positivity)
        _ ≤ M₀*2 := mul_le_mul_of_nonneg_left hdenInv (by linarith [hM₀])
        _ = 2*M₀ := by ring
    have hsub : ‖E.value (baseArg p) / E.value (diagArg p) - 1‖ ≤ 2*M₀+1 := by
      calc
        ‖E.value (baseArg p) / E.value (diagArg p) - 1‖ ≤
            ‖E.value (baseArg p) / E.value (diagArg p)‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
        _ ≤ 2*M₀+1 := by rw [norm_one]; exact add_le_add hquot le_rfl
    change ‖(1+delta p) *
      (E.value (baseArg p) / E.value (diagArg p) - 1)‖ ≤ M
    calc
      ‖(1+delta p) * (E.value (baseArg p) / E.value (diagArg p) - 1)‖ =
          ‖1+delta p‖ * ‖E.value (baseArg p) / E.value (diagArg p) - 1‖ := norm_mul _ _
      _ ≤ 2*(2*M₀+1) := mul_le_mul hδ1 hsub (norm_nonneg _) (by positivity)
      _ = M := rfl
  have hGreal : ∀ p ∈ W, (∀ i, (p i).im = 0) → (G p).im = 0 := by
    intro p hp hpReal
    have hOrdReal : ∀ i, (argOrdC p i).im = 0 := by
      intro i
      simpa [argOrdC] using hpReal (Fin.castAdd 1 (Fin.castAdd (r+1) i))
    have hSlotReal : ∀ j, (slot p j).im = 0 := by
      intro j
      simpa [slot, argProfC] using hpReal (Fin.castAdd 1 (Fin.natAdd k (Fin.castSucc j)))
    have hzReal : (zfun p).im = 0 := by
      simpa [zfun] using hpReal (Fin.last (k+(r+1)))
    have hExpReal : ∀ j, (Complex.exp (((b j : ℚ) : ℂ) * zfun p)).im = 0 := by
      intro j
      have hβ : (((b j : ℚ) : ℂ)).im = 0 := by simp
      have harg : ((((b j : ℚ) : ℂ) * zfun p).im) = 0 := by
        simp [Complex.mul_im, hβ, hzReal]
      have hargReal : ((b j : ℚ) : ℂ) * zfun p =
          ((((b j : ℚ) : ℂ) * zfun p).re : ℂ) := by
        apply Complex.ext
        · simp
        · exact harg
      rw [hargReal]
      exact Complex.exp_ofReal_im _
    have hYhatReal : ∀ j, (yhat p j).im = 0 := by
      intro j
      simp [yhat, Complex.mul_im, hSlotReal j, hExpReal j]
    have hqReal : ∀ i, (qmap p i).im = 0 := by
      simpa [qmap] using mkArgC_im_zero_local (argOrdC p) (yhat p) hOrdReal hYhatReal
    let xq : Space (k+r+1) := fun i => (qmap p i).re
    have hxq : complexify xq = qmap p := by
      simpa [xq] using complexify_re_of_im_zero (qmap p) hqReal
    rcases hqmap p hp with ⟨hqOrd,hqProf⟩
    have hXReal : ∀ j, (Xmap p j).im = 0 := by
      have hr := hΨReal xq (by simpa [hxq] using hqOrd) (by simpa [hxq] using hqProf)
      have hqΨ : ∀ j, (Ψ (qmap p) j).im = 0 := by
        simpa only [← hxq] using hr
      simpa [Xmap] using hqΨ
    have hBaseReal : ∀ i, (baseArg p i).im = 0 :=
      mkArgC_im_zero_local (argOrdC p) (Xmap p) hOrdReal hXReal
    let xBase : Space (k+r+1) := fun i => (baseArg p i).re
    have hxBase : complexify xBase = baseArg p := by
      simpa [xBase] using complexify_re_of_im_zero (baseArg p) hBaseReal
    have hactualIm : (E.value (baseArg p)).im = 0 := by
      have hdom : complexify xBase ∈ E.domain := by rw [hxBase]; exact hbaseArgDomain hp
      have h := E.real_values xBase hdom
      change (E.value (complexify xBase)).im = 0 at h
      rw [hxBase] at h
      exact h
    have hdiagProfReal : ∀ j, (diagProf p j).im = 0 := by
      intro j
      by_cases hb : b j = 0
      · simpa [diagProf,hb] using hXReal j
      · simp [diagProf,hb]
    have hDiagReal : ∀ i, (diagArg p i).im = 0 :=
      mkArgC_im_zero_local (argOrdC p) (diagProf p) hOrdReal hdiagProfReal
    let xDiag : Space (k+r+1) := fun i => (diagArg p i).re
    have hxDiag : complexify xDiag = diagArg p := by
      simpa [xDiag] using complexify_re_of_im_zero (diagArg p) hDiagReal
    have hdiagIm : (E.value (diagArg p)).im = 0 := by
      have hdom : complexify xDiag ∈ E.domain := by rw [hxDiag]; exact hdiagArgDomain hp
      have h := E.real_values xDiag hdom
      change (E.value (complexify xDiag)).im = 0 at h
      rw [hxDiag] at h
      exact h
    have hdeltaReal : (delta p).im = 0 := by
      simpa [delta,argProfC] using hpReal (Fin.castAdd 1 (Fin.natAdd k (Fin.last r)))
    have hquotReal : (E.value (baseArg p) / E.value (diagArg p)).im = 0 := by
      simp [Complex.div_im, hactualIm, hdiagIm]
    have hinnerReal : (E.value (baseArg p) / E.value (diagArg p) - 1).im = 0 := by
      simp [Complex.sub_im, hquotReal]
    simp [G, Complex.mul_im, hdeltaReal, hinnerReal]
  let resid : BoundedAnalyticField (k+(r+1)+1) := {
    domain := W
    domain_open := hW
    value := G
    analytic := hGanalytic
    bound := M
    bound_positive := hM
    bounded := hGbound
    real_values := by
      intro x hx
      exact hGreal (complexify x) hx (by intro i; simp [complexify])
  }
  refine ⟨resid, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases hp with ⟨hpolyC, hsmall⟩
    rcases hpolyC with ⟨hOrd, hprof, hstate⟩
    change ‖argOrdC p - complexify ω₀‖ < ρ₄ ∧
      ‖argProfC p‖ < ρ₃ ∧ ‖p (Fin.last _)‖ < ρ₃
    exact ⟨hOrd, hsmall.1, hsmall.2⟩
  · intro p hp hzero
    change p ∈ W at hp
    have hqfast : ∀ j, b j ≠ 0 → argProfC (qmap p) j = 0 := by
      intro j hj
      rw [argProfC_mkArgC_local]
      have hslotzero : slot p j = 0 := by
        simpa [slot] using hzero j hj
      simp [yhat, hslotzero]
    rcases hqmap p hp with ⟨hqo, hqp⟩
    have hXfast : ∀ j, b j ≠ 0 → Xmap p j = 0 := by
      intro j hj
      simpa [Xmap] using hΨZero (qmap p) hqo hqp hqfast j hj
    have hprofEq : diagProf p = Xmap p := by
      funext j
      by_cases hb : b j = 0
      · simp [diagProf, hb]
      · simp [diagProf, hb, hXfast j hb]
    have hdiagArgEq : diagArg p = baseArg p := by
      simp [diagArg, baseArg, hprofEq]
    have hden : E.value (baseArg p) ≠ 0 := by
      rw [← hdiagArgEq]
      exact hdiagNonzero p hp
    have hdiv : E.value (baseArg p) / E.value (diagArg p) = 1 := by
      rw [hdiagArgEq]
      exact div_self hden
    change (1+delta p) * (E.value (baseArg p) / E.value (diagArg p) - 1) = 0
    rw [hdiv]
    simp
  · intro w hw j
    have hwc : w ∈ baseBoxC (complexify ω₀) ρc := by
      exact ⟨hw.1.trans_le hρ₄c, hw.2.trans_le hρ₄c⟩
    have hshiftHalf : ‖shift w - 1‖ ≤ 1/2 := by
      calc
        ‖shift w - 1‖ ≤ Ks * ‖argProfC w‖ := hshiftBound w hwc
        _ ≤ Ks * ρc := mul_le_mul_of_nonneg_left
          (le_trans (le_of_lt hw.2) hρ₄c) hKs.le
        _ ≤ 1/2 := hKsρ
    have hcast : (((a j : ℚ) : ℝ) : ℂ) = ((a j : ℚ) : ℂ) := by norm_cast
    have hpow : ‖shift w ^ ((a j : ℚ) : ℂ)‖ ≤ Real.exp |((a j : ℚ) : ℝ)| := by
      rw [← hcast]
      exact cpow_norm_le_exp_abs_near_one hshiftHalf
    have hpowA : Real.exp |((a j : ℚ) : ℝ)| ≤ eA := by
      dsimp [eA]
      exact Real.exp_le_exp.mpr (hAbound j)
    calc
      ‖argProfC w j * shift w ^ ((a j : ℚ) : ℂ)‖ =
          ‖argProfC w j‖ * ‖shift w ^ ((a j : ℚ) : ℂ)‖ := norm_mul _ _
      _ ≤ ‖argProfC w j‖ * eA := mul_le_mul_of_nonneg_left (hpow.trans hpowA) (norm_nonneg _)
      _ = eA * ‖argProfC w j‖ := by ring
      _ ≤ C * ‖argProfC w j‖ := mul_le_mul_of_nonneg_right hCpow (norm_nonneg _)
  · intro w hw
    have hwc : w ∈ baseBoxC (complexify ω₀) ρc := by
      exact ⟨hw.1.trans_le hρ₄c, hw.2.trans_le hρ₄c⟩
    have hzeroBase : zeroProfA w ∈ baseBoxC (complexify ω₀) ρc := by
      change ‖argOrdC (zeroProfA w) - complexify ω₀‖ < ρc ∧
        ‖argProfC (zeroProfA w)‖ < ρc
      rw [zeroProfA, argOrdC_mkArgC_local, argProfC_mkArgC_local]
      exact ⟨hwc.1, by simp [hρc]⟩
    have hpotNorm : mb ≤ ‖pot (zeroProfA w)‖ := hpotLower w hwc
    have hshiftHalf : ‖shift w - 1‖ ≤ 1/2 := by
      calc
        ‖shift w - 1‖ ≤ Ks * ‖argProfC w‖ := hshiftBound w hwc
        _ ≤ Ks * ρc := mul_le_mul_of_nonneg_left
          (le_trans (le_of_lt hw.2) hρ₄c) hKs.le
        _ ≤ 1/2 := hKsρ
    have hshiftNorm : 1/2 ≤ ‖shift w‖ := by
      have htri : (1 : ℝ) ≤ ‖shift w - 1‖ + ‖shift w‖ := by
        have hsum : (1 : ℂ) = (1-shift w)+shift w := by ring
        calc
          (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
          _ = ‖(1 - shift w) + shift w‖ := congrArg norm hsum
          _ ≤ ‖1 - shift w‖ + ‖shift w‖ := norm_add_le _ _
          _ = ‖shift w - 1‖ + ‖shift w‖ := by rw [norm_sub_rev]
      linarith
    have hden : mb/2 ≤ ‖pot (zeroProfA w) * shift w‖ := by
      calc
        mb/2 = mb*(1/2) := by ring
        _ ≤ ‖pot (zeroProfA w)‖ * ‖shift w‖ :=
          mul_le_mul hpotNorm hshiftNorm (by norm_num) (by positivity)
        _ = ‖pot (zeroProfA w) * shift w‖ := (norm_mul _ _).symm
    have hdenPos : 0 < ‖pot (zeroProfA w) * shift w‖ :=
      lt_of_lt_of_le (by positivity : 0 < mb/2) hden
    have hdenInv : ‖pot (zeroProfA w) * shift w‖⁻¹ ≤ 2/mb := by
      have hmul : (1 : ℝ) ≤ (2/mb) * ‖pot (zeroProfA w) * shift w‖ := by
        calc
          (1 : ℝ) = (2/mb) * (mb/2) := by field_simp
          _ ≤ (2/mb) * ‖pot (zeroProfA w) * shift w‖ :=
            mul_le_mul_of_nonneg_left hden (by positivity)
      simpa using (mul_inv_le_iff₀ hdenPos).2 hmul
    have hrest := hrestBound w hwc
    calc
      ‖ratioA pot rest shift w‖ = ‖rest w‖ * ‖pot (zeroProfA w) * shift w‖⁻¹ := by
        simp [ratioA, norm_div, div_eq_mul_inv]
      _ ≤ (Kh * ‖argProfC w‖) * (2/mb) :=
        mul_le_mul hrest hdenInv (by positivity) (by positivity)
      _ = (2*Kh/mb) * ‖argProfC w‖ := by ring
      _ ≤ C * ‖argProfC w‖ :=
        mul_le_mul_of_nonneg_right hCratio (norm_nonneg _)
  · intro w hw z hsmall hz
    have hwc : w ∈ baseBoxC (complexify ω₀) ρc := by
      exact ⟨hw.1.trans_le hρ₄c, hw.2.trans_le hρ₄c⟩
    have hshiftHalf : ‖shift w - 1‖ ≤ 1/2 := by
      calc
        ‖shift w - 1‖ ≤ Ks * ‖argProfC w‖ := hshiftBound w hwc
        _ ≤ Ks * ρc := mul_le_mul_of_nonneg_left
          (le_trans (le_of_lt hw.2) hρ₄c) hKs.le
        _ ≤ 1/2 := hKsρ
    have hshiftNorm : 1/2 ≤ ‖shift w‖ := by
      have htri : (1 : ℝ) ≤ ‖shift w - 1‖ + ‖shift w‖ := by
        have hsum : (1 : ℂ) = (1-shift w)+shift w := by ring
        calc
          (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
          _ = ‖(1 - shift w) + shift w‖ := congrArg norm hsum
          _ ≤ ‖1 - shift w‖ + ‖shift w‖ := norm_add_le _ _
          _ = ‖shift w - 1‖ + ‖shift w‖ := by rw [norm_sub_rev]
      linarith
    have hden : mb/2 ≤ ‖pot (zeroProfA w) * shift w‖ := by
      calc
        mb/2 = mb*(1/2) := by ring
        _ ≤ ‖pot (zeroProfA w)‖ * ‖shift w‖ :=
          mul_le_mul (hpotLower w hwc) hshiftNorm (by norm_num) (by positivity)
        _ = ‖pot (zeroProfA w) * shift w‖ := (norm_mul _ _).symm
    have hdenPos : 0 < ‖pot (zeroProfA w) * shift w‖ :=
      lt_of_lt_of_le (by positivity : 0 < mb/2) hden
    have hdenInv : ‖pot (zeroProfA w) * shift w‖⁻¹ ≤ 2/mb := by
      have hmul : (1 : ℝ) ≤ (2/mb) * ‖pot (zeroProfA w) * shift w‖ := by
        calc
          (1 : ℝ) = (2/mb) * (mb/2) := by field_simp
          _ ≤ (2/mb) * ‖pot (zeroProfA w) * shift w‖ :=
            mul_le_mul_of_nonneg_left hden (by positivity)
      simpa using (mul_inv_le_iff₀ hdenPos).2 hmul
    have hratioBound : ‖ratioA pot rest shift w‖ ≤ C * ‖argProfC w‖ := by
      calc
        ‖ratioA pot rest shift w‖ = ‖rest w‖ * ‖pot (zeroProfA w) * shift w‖⁻¹ := by
          simp [ratioA, norm_div, div_eq_mul_inv]
        _ ≤ (Kh * ‖argProfC w‖) * (2/mb) :=
          mul_le_mul (hrestBound w hwc) hdenInv (by positivity) (by positivity)
        _ = (2*Kh/mb) * ‖argProfC w‖ := by ring
        _ ≤ C * ‖argProfC w‖ :=
          mul_le_mul_of_nonneg_right hCratio (norm_nonneg _)
    have hcast : ∀ j, (((a j : ℚ) : ℝ) : ℂ) = ((a j : ℚ) : ℂ) := by
      intro j
      norm_cast
    have hpow : ∀ j, ‖shift w ^ ((a j : ℚ) : ℂ)‖ ≤ eA := by
      intro j
      have hp := cpow_norm_le_exp_abs_near_one (s := shift w)
        (u := ((a j : ℚ) : ℝ)) hshiftHalf
      rw [hcast j] at hp
      have hpa : Real.exp |((a j : ℚ) : ℝ)| ≤ eA := by
        dsimp [eA]
        exact Real.exp_le_exp.mpr (hAbound j)
      exact hp.trans hpa
    have hexpNeg : ∀ j, ‖Complex.exp (-((b j : ℚ) : ℂ) * z)‖ ≤ eB := by
      intro j
      have harg : -((b j : ℚ) : ℂ) * z = ((b j : ℚ) : ℂ) * (-z) := by ring
      rw [harg]
      exact hexpBound j (-z) (by simpa using hz)
    have hslotTotal : ∀ j, ‖residSlots a b shift w z j‖ ≤ C * ‖argProfC w‖ := by
      intro j
      have hbase : ‖argProfC w j * shift w ^ ((a j : ℚ) : ℂ)‖ ≤
          eA * ‖argProfC w j‖ := by
        rw [norm_mul]
        calc
          ‖argProfC w j‖ * ‖shift w ^ ((a j : ℚ) : ℂ)‖ ≤
              ‖argProfC w j‖ * eA := mul_le_mul_of_nonneg_left (hpow j) (norm_nonneg _)
          _ = eA * ‖argProfC w j‖ := by ring
      calc
        ‖residSlots a b shift w z j‖ =
            ‖argProfC w j * shift w ^ ((a j : ℚ) : ℂ)‖ *
              ‖Complex.exp (-((b j : ℚ) : ℂ) * z)‖ := by
                simp [residSlots, norm_mul]
        _ ≤ (eA * ‖argProfC w j‖) * eB :=
          mul_le_mul hbase (hexpNeg j) (by positivity) (by positivity)
        _ ≤ (eA*eB) * ‖argProfC w‖ := by
          calc
            (eA * ‖argProfC w j‖) * eB = (eA*eB)*‖argProfC w j‖ := by ring
            _ ≤ (eA*eB)*‖argProfC w‖ :=
              mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by positivity)
        _ ≤ C * ‖argProfC w‖ :=
          mul_le_mul_of_nonneg_right hCslot (norm_nonneg _)
    let p := residArg a b pot rest shift w z
    have hpOrd : argOrdC p = argOrdC w := by
      dsimp [p, residArg]
      exact argOrdC_mkArgC_local _ _ _
    have hpProfile : argProfC p = Fin.snoc (residSlots a b shift w z)
        (ratioA pot rest shift w) := by
      dsimp [p, residArg]
      exact argProfC_mkArgC_local _ _ _
    have hpState : p (Fin.last (k+(r+1))) = z := by
      dsimp [p, residArg]
      exact lastC_mkArgC_local _ _ _
    have hPprof : ‖argProfC p‖ ≤ C * ‖argProfC w‖ := by
      rw [hpProfile]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [Fin.snoc_last] using hratioBound
      · simpa [Fin.snoc_castSucc] using hslotTotal j
    have hscaled : C * ‖argProfC w‖ < ρ₃ := by
      calc
        C * ‖argProfC w‖ < C * (ρ₃/C) := mul_lt_mul_of_pos_left hsmall (by linarith [hC])
        _ = ρ₃ := by field_simp
    have hPsmall : ‖argProfC (residArg a b pot rest shift w z)‖ < ρ₃ :=
      hPprof.trans_lt hscaled
    have hPsmall' : ‖argProfC p‖ < ρ₃ := by
      simpa [p] using hPsmall
    have hpW : p ∈ W := by
      change ‖argOrdC p - complexify ω₀‖ < ρ₄ ∧
        ‖argProfC p‖ < ρ₃ ∧ ‖p (Fin.last (k+(r+1)))‖ < ρ₃
      rw [hpOrd]
      refine ⟨hw.1, hPsmall', ?_⟩
      rw [hpState]
      exact hz
    have hρ₃leρ₆ : ρ₃ ≤ ρ₆ := by
      calc
        ρ₃ ≤ ρ₆/(8*eB) := hρ₃inv
        _ ≤ ρ₆ := div_le_self hρ₆.le (by nlinarith [heB])
    have hCpos : 0 < C := by linarith [hC]
    have hC₀pos : 0 < C₀ := by linarith [hC₀]
    have hΨsmall : ‖argProfC w‖ < ρ₆/C₀ := by
      apply lt_of_lt_of_le hsmall
      apply (div_le_div_iff₀ hCpos hC₀pos).2
      calc
        ρ₃*C₀ ≤ ρ₆*C₀ := mul_le_mul_of_nonneg_right hρ₃leρ₆ hC₀pos.le
        _ ≤ ρ₆*C := mul_le_mul_of_nonneg_left hC₀C hρ₆.le
    have hΨvalue := hΨLeft w hw hΨsmall
    have hpSlot : ∀ j, slot p j = residSlots a b shift w z j := by
      intro j
      change argProfC p (Fin.castSucc j) = residSlots a b shift w z j
      rw [hpProfile]
      simp
    have hpZ : zfun p = z := by
      change p (Fin.last (k+(r+1))) = z
      exact hpState
    have hexpCancel : ∀ j,
        Complex.exp (-((b j : ℚ) : ℂ) * z) *
          Complex.exp (((b j : ℚ) : ℂ) * z) = 1 := by
      intro j
      calc
        _ = Complex.exp (-((b j : ℚ) : ℂ) * z + ((b j : ℚ) : ℂ) * z) :=
          (Complex.exp_add _ _).symm
        _ = 1 := by congr 1 <;> ring_nf <;> simp
    have hyhatEq : yhat p = fun j => argProfC w j * shift w ^ ((a j : ℚ) : ℂ) := by
      funext j
      change slot p j * Complex.exp (((b j : ℚ) : ℂ) * zfun p) = _
      rw [hpSlot j, hpZ]
      change (argProfC w j * shift w ^ ((a j : ℚ) : ℂ) *
        Complex.exp (-((b j : ℚ) : ℂ) * z)) *
          Complex.exp (((b j : ℚ) : ℂ) * z) = _
      rw [show (argProfC w j * shift w ^ ((a j : ℚ) : ℂ) *
          Complex.exp (-((b j : ℚ) : ℂ) * z)) *
            Complex.exp (((b j : ℚ) : ℂ) * z) =
          argProfC w j * shift w ^ ((a j : ℚ) : ℂ) *
            (Complex.exp (-((b j : ℚ) : ℂ) * z) *
              Complex.exp (((b j : ℚ) : ℂ) * z)) by ac_rfl]
      rw [hexpCancel j]
      simp
    have hqmapEq : qmap p = mkArgC (argOrdC w)
        (fun j => argProfC w j * shift w ^ ((a j : ℚ) : ℂ)) 0 := by
      dsimp [qmap]
      rw [hpOrd, hyhatEq]
    have hXmapEq : Xmap p = argProfC w := by
      dsimp [Xmap]
      rw [hqmapEq]
      exact hΨvalue
    have hbaseArgEq : baseArg p = mkArgC (argOrdC w) (argProfC w) 0 := by
      dsimp [baseArg]
      rw [hpOrd, hXmapEq]
    have hactualEq : E.value (baseArg p) = factorAt E.value w := by
      rw [hbaseArgEq]
      rfl
    have hdiagInputEq : diagInput E.value b (baseArg p) = diagInput E.value b w := by
      have hBAOrd : argOrdC (baseArg p) = argOrdC w := by
        rw [hbaseArgEq]
        exact argOrdC_mkArgC_local _ _ _
      have hBAProf : argProfC (baseArg p) = argProfC w := by
        rw [hbaseArgEq]
        exact argProfC_mkArgC_local _ _ _
      have hpureOrd : argOrdC (pureMask b (baseArg p)) = argOrdC (pureMask b w) := by
        simp [pureMask, argOrdC_mkArgC_local, hBAOrd]
      have hpureProf : argProfC (pureMask b (baseArg p)) = argProfC (pureMask b w) := by
        simp [pureMask, argProfC_mkArgC_local, hBAProf]
      change E.value (mkArgC (argOrdC (pureMask b (baseArg p)))
          (argProfC (pureMask b (baseArg p))) 0) =
        E.value (mkArgC (argOrdC (pureMask b w)) (argProfC (pureMask b w)) 0)
      rw [hpureOrd, hpureProf]
    have hdiagValueEq : E.value (diagArg p) = diagInput E.value b w := by
      calc
        E.value (diagArg p) = diagInput E.value b (baseArg p) := (hdiagEq p).symm
        _ = diagInput E.value b w := hdiagInputEq
    have hratioEq : E.value (baseArg p) / E.value (diagArg p) =
        factorAt E.value w / diagInput E.value b w := by
      rw [hactualEq, hdiagValueEq]
    have hdeltaEq : delta p = ratioA pot rest shift w := by
      simp [delta, p, residArg, argProfC_mkArgC_local, Fin.snoc_last]
    change (1+delta p) * (E.value (baseArg p) / E.value (diagArg p) - 1) =
      (1 + ratioA pot rest shift w) * (factorAt E.value w / diagInput E.value b w - 1)
    rw [hdeltaEq, hratioEq]

end Hilbert16.PowerAnnuli
